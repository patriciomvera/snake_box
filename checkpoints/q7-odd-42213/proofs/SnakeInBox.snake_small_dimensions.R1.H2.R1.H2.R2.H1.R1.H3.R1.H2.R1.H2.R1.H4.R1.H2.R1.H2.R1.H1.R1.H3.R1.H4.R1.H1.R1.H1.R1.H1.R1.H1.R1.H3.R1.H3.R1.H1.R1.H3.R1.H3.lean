import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 56628540137479) (lf 125359358771296) (lf 56628540137479) (lf 56628540137479)) (lf 46734143692805) (lf 66527500755045)) (node (node (lf 9887797121271134789636) (lf 3285391) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 876621) (lf 16040960177)) (node (node (lf 47832446984211) (lf 10603487262) (lf 47832446984211) (lf 47832446984211)) (lf 12685058197) (lf 6107619411) (lf 2056379)) (node (node (lf 10551816850933027127318) (lf 116560447045686) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 106115557187765) (lf 68725987057693) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 16644923512) (lf 26940786647049) (lf 26940786647049)) (lf 7822338331541218279556) (lf 15638257833)) (node (node (lf 927837191354318991) (lf 3187075) (lf 927837191354318991) (lf 927837191354318991)) (lf 16040468655) (lf 6241787981) (lf 1666398938913718322)) (node (node (lf 1319063) (lf 11274616867) (lf 1319063) (lf 1319063)) (lf 16711606453) (lf 1098997070630109380) (lf 1139548161054703804)) (node (node (lf 10625612834976808796176) (lf 126456722931776) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1564735) (lf 1761487) (lf 3457321))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 113812943986823) (lf 876643)) (node (node (lf 3422740499) (lf 9663963152) (lf 3422740499) (lf 3422740499)) (lf 11879702697) (lf 7449731143) (lf 16980582645)) (node (node (lf 87421711769747) (lf 100066832859176) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 136903762043093) (lf 3260675)) (node (node (lf 15101075617) (lf 15436636262) (lf 15101075617) (lf 15101075617)) (lf 12819325111) (lf 1053968771944571074) (lf 3260721))) (node (node (node (lf 9731907719) (lf 3457381) (lf 9731907719) (lf 9731907719)) (lf 4094042157) (lf 12101532530700077023240) (lf 15906480301)) (node (node (lf 10182981046450943836164) (lf 10469269532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3691405331) (lf 123709085573321) (lf 16577781975)) (node (node (lf 51129237020685) (lf 12080144436) (lf 51129237020685) (lf 51129237020685)) (lf 35738222026805) (lf 16711885001) (lf 3326223)) (node (node (lf 88255274414894044026257412) (lf 138551887888456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953559217) (lf 9003074085041038983332) (lf 3309885)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 136354475212896) (lf 127005338443943) (lf 127005338443943)) (lf 97926090784102505085681668) (lf 66527500754985)) (node (node (lf 112710479126669) (lf 3359091) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 12175328519692063703106) (lf 15906709681)) (node (node (lf 47832446984199) (lf 105563719991326) (lf 47832446984199) (lf 47832446984199)) (lf 30239992635415) (lf 14698586323) (lf 8389615677)) (node (node (lf 7010483411371519295630) (lf 126456051843126) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100906021021) (lf 68725718491165) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 1630279) (lf 15638241481)) (node (node (lf 44531361882121) (lf 3342715) (lf 44531361882121) (lf 44531361882121)) (lf 12819226767) (lf 5167947789) (lf 2007251)) (node (node (lf 1777813) (lf 548899) (lf 1777813) (lf 1777813)) (lf 1499305) (lf 1098995421161226388) (lf 8389599329)) (node (node (lf 88521357631633) (lf 138551351017536) (lf 88521357631633) (lf 88521357631633)) (lf 35738356211743) (lf 1843297) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 127008023109831) (lf 1925347)) (node (node (lf 10403111059) (lf 105562780467216) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 14027448463) (lf 16980549861)) (node (node (lf 120407060603027) (lf 109962437656616) (lf 120407060603027) (lf 120407060603027)) (lf 4228341811) (lf 136903762043081) (lf 3350935)) (node (node (lf 417827) (lf 1925315) (lf 417827) (lf 417827)) (lf 12819226783) (lf 59930162274341) (lf 3391797))) (node (node (node (lf 9731907717) (lf 3408231) (lf 9731907717) (lf 9731907717)) (lf 3020201997) (lf 119311039013061) (lf 1957999)) (node (node (lf 117110136283283) (lf 105563585773596) (lf 117110136283283) (lf 117110136283283)) (lf 12550856883) (lf 14027432137) (lf 25233924200)) (node (node (lf 85837127663781805736230924) (lf 117659824472116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860061) (lf 12765696388745191374874) (lf 3277077)) (node (node (lf 125906229502117) (lf 126458065109076) (lf 125906229502117) (lf 125906229502117)) (lf 565315) (lf 13208364209916567371846) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 15772450916) (lf 127005338427527) (lf 127005338427527)) (lf 125907840344261) (lf 57731139051561)) (node (node (lf 918828892453707908) (lf 3375481) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 1925325) (lf 130857723101360)) (node (node (lf 14429642899) (lf 116558836432926) (lf 14429642899) (lf 14429642899)) (lf 1396146124410372118) (lf 1744981) (lf 8389500989)) (node (node (lf 53328528793629) (lf 138550679928886) (lf 53328528793629) (lf 53328528793629)) (lf 106115557073053) (lf 15101288607) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 47833655336967) (lf 128108474212521)) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189333009) (lf 15906513101) (lf 2023635)) (node (node (lf 972865490509791368) (lf 14362001443) (lf 972865490509791368) (lf 972865490509791368)) (lf 1581237) (lf 188022327492678) (lf 211114555015264)) (node (node (lf 15100813471) (lf 14228676692) (lf 15100813471) (lf 15100813471)) (lf 11732417495893935570990) (lf 15101272273) (lf 3391789))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 8486430125394151096454) (lf 68726792429613)) (node (node (lf 29139004465171) (lf 116557896908816) (lf 29139004465171) (lf 29139004465171)) (lf 11879653521) (lf 1695887) (lf 16443547829)) (node (node (lf 981886983818403986) (lf 125355600674856) (lf 981886983818403986) (lf 981886983818403986)) (lf 94905178124558541550665754) (lf 136904298930389) (lf 3547567)) (node (node (lf 55528357437477) (lf 16913031292) (lf 55528357437477) (lf 55528357437477)) (lf 4362592317) (lf 13134568224772871192612) (lf 3522869))) (node (node (node (lf 11342585993) (lf 3539303) (lf 11342585993) (lf 11342585993)) (lf 7315234829) (lf 7969930299079227113608) (lf 16040911055)) (node (node (lf 14295408773) (lf 116558702215196) (lf 14295408773) (lf 14295408773)) (lf 29140480991253) (lf 15101206729) (lf 8389615707)) (node (node (lf 720662262378037388) (lf 12080472116) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738221912093) (lf 53332555817045) (lf 3293463)) (node (node (lf 1026919682631049348) (lf 138552693194836) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1614019) (lf 128108608413863) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 15772467302) (lf 1384489) (lf 1384489)) (lf 125907571875973) (lf 128108608659657)) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (lf 7449468943) (lf 1925339) (lf 1007667)) (node (node (lf 118209782145171) (lf 126454441230366) (lf 118209782145171) (lf 118209782145171)) (lf 12819292327) (lf 1531274456545771540) (lf 139105000128748)) (node (node (lf 35736342732817) (lf 116561118134336) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971869) (lf 15101190303) (lf 3326247))) (node (node (node (lf 4764803079) (lf 3473751) (lf 4764803079) (lf 4764803079)) (lf 15637749925) (lf 98530627489893313900199942) (lf 136904835670185)) (node (node (lf 7674638256168252850312) (lf 3211649) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 1695823) (lf 1859795)) (node (node (lf 50029859676187) (lf 1925155) (lf 50029859676187) (lf 50029859676187)) (lf 1581225) (lf 14564384967) (lf 3187075)) (node (node (lf 15100813469) (lf 15033983072) (lf 15100813469) (lf 15100813469)) (lf 12953575607) (lf 1859683) (lf 3522863))) (node (node (node (lf 40134925950981) (lf 3309923) (lf 40134925950981) (lf 40134925950981)) (lf 1925307) (lf 40136939708425) (lf 15906676941)) (node (node (lf 46731190509573) (lf 15771762704) (lf 46731190509573) (lf 46731190509573)) (lf 3691421747) (lf 44535388905489) (lf 16712130775)) (node (node (lf 51129237069845) (lf 136350717116456) (lf 51129237069845) (lf 51129237069845)) (lf 12819325083) (lf 16711885013) (lf 3326217)) (node (node (lf 55528894341157) (lf 125357748158536) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238779502624) (lf 9003074085041039229092) (lf 3506487))) (node (node (node (lf 15944059559941) (lf 3342701) (lf 15944059559941) (lf 15944059559941)) (lf 15906250925) (lf 8560262142083443753096) (lf 16040714415)) (node (node (lf 117110136283269) (lf 126454307012636) (lf 117110136283269) (lf 117110136283269)) (lf 1387137825643986964) (lf 1728595) (lf 2072827)) (node (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 53332555767885) (lf 3490077)) (node (node (lf 30239321546759) (lf 14362173526) (lf 30239321546759) (lf 30239321546759)) (lf 1613893) (lf 9076843046387410583718) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 126458870415456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55530236715013) (lf 57731273498697)) (node (node (lf 86321394720901) (lf 3309935) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 745551) (lf 16040927441)) (node (node (lf 30238650327047) (lf 92369580261406) (lf 30238650327047) (lf 30238650327047)) (lf 9002857884217955877012) (lf 5839151123) (lf 2072701)) (node (node (lf 10551816850933027127310) (lf 117659958689846) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 106115557187741) (lf 68725718556749) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 16912449643) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8412634141899923931268) (lf 136904835915977)) (node (node (lf 927837191354310790) (lf 3219847) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 7315529805) (lf 2023669)) (node (node (lf 1237129) (lf 12080021539) (lf 1237129) (lf 1237129)) (lf 12953510057) (lf 972894631594852500) (lf 139104597409980)) (node (node (lf 10625756967207516225564) (lf 12885778496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 35738356244535) (lf 1761439) (lf 3522857))) (node (node (node (lf 9597689991) (lf 3178845) (lf 9597689991) (lf 9597689991)) (lf 368675) (lf 127008023060679) (lf 1007723)) (node (node (lf 82814444134824463330082835) (lf 92368640737296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783057) (lf 5302181903) (lf 16712114405)) (node (node (lf 102815008792731) (lf 105564391079976) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 14564384981) (lf 3293443)) (node (node (lf 8265006124671624773776) (lf 876611) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12819325087) (lf 1876069) (lf 3277107))) (node (node (node (lf 11342520455) (lf 3506533) (lf 11342520455) (lf 11342520455)) (lf 3288702989) (lf 12101532530700077006856) (lf 139104127590605)) (node (node (lf 10537312403) (lf 92369446043676) (lf 10537312403) (lf 10537312403)) (lf 92484965266054652776169490) (lf 14027448521) (lf 16577781943)) (node (node (lf 51131384569877) (lf 13087703092) (lf 51131384569877) (lf 51131384569877)) (lf 35738222026781) (lf 9150593986187843240136) (lf 3522833)) (node (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 12953559201) (lf 1892455) (lf 3326269)))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (lf 97926681079912863791333380) (lf 57731273269289)) (node (node (lf 112710479093893) (lf 3391859) (lf 112710479093893) (lf 112710479093893)) (lf 3288719375) (lf 1695949) (lf 130857723298000)) (node (node (lf 10256632915856606773254) (lf 10603749406) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 34638307581975) (lf 14295916691) (lf 68727732019293)) (node (node (lf 1318945) (lf 12214689846) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 105181121531399715726917660) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 47834058006599) (lf 15638241449)) (node (node (lf 26940249612297) (lf 3375485) (lf 26940249612297) (lf 26940249612297)) (lf 16040583343) (lf 7315628109) (lf 2007219)) (node (node (lf 1319049) (lf 1597475) (lf 1319049) (lf 1319049)) (lf 16711606441) (lf 1098997070629994644) (lf 8389599297)) (node (node (lf 106113677910173) (lf 13422362691) (lf 106113677910173) (lf 106113677910173)) (lf 35738356146207) (lf 6510321745) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (lf 876603) (lf 127007486173319) (lf 2056427)) (node (node (lf 14161240211) (lf 9664225296) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 1695943) (lf 16980549845)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 8254906427) (lf 14564384969) (lf 3416479)) (node (node (lf 811043) (lf 16643981379) (lf 811043) (lf 811043)) (lf 7084410014100092207262) (lf 13134568226422340206660) (lf 3424565))) (node (node (node (lf 11342520453) (lf 3424615) (lf 11342520453) (lf 11342520453)) (lf 7315234853) (lf 114912455598217) (lf 1648378493627318350)) (node (node (lf 10537312389) (lf 10469531676) (lf 10537312389) (lf 10537312389)) (lf 12550824083) (lf 15101206733) (lf 16712114409)) (node (node (lf 103914654638235) (lf 123157382692916) (lf 103914654638235) (lf 103914654638235)) (lf 35738221977645) (lf 2056411) (lf 3211543)) (node (node (lf 125906229436549) (lf 14227955796) (lf 125906229436549) (lf 125906229436549)) (lf 581699) (lf 13208364209916567371814) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3490121) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 136354743648356) (lf 127005875298439) (lf 127005875298439)) (lf 112713432342661) (lf 66527500509225)) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 1695939) (lf 130857454665904)) (node (node (lf 14429708439) (lf 117658348077086) (lf 14429708439) (lf 14429708439)) (lf 1396149973036613654) (lf 51132995624981) (lf 8389369917)) (node (node (lf 35736342749201) (lf 12885450816) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472877) (lf 15101255887) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (lf 11342766217) (lf 56629748359175) (lf 16712016073)) (node (node (lf 6493974569610265067656) (lf 3539325) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 15906480325) (lf 2056419)) (node (node (lf 1269787) (lf 15033172003) (lf 1269787) (lf 1269787)) (lf 16711688373) (lf 188022327492630) (lf 211114555015232)) (node (node (lf 106113677910161) (lf 14362001475) (lf 106113677910161) (lf 106113677910161)) (lf 11732417495893935505438) (lf 15101272225) (lf 3457325))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 8486466157489704943750) (lf 13429720636300764741676)) (node (node (lf 46731190509587) (lf 117657408552976) (lf 46731190509587) (lf 46731190509587)) (lf 12953460881) (lf 1712209) (lf 16443416757)) (node (node (lf 981886983952621714) (lf 126455112319016) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819341499) (lf 15101272277) (lf 3383707)) (node (node (lf 29139809902597) (lf 116561655005256) (lf 29139809902597) (lf 29139809902597)) (lf 4362592305) (lf 13134568226422339960868) (lf 3359031))) (node (node (node (lf 13490069641) (lf 3178861) (lf 13490069641) (lf 13490069641)) (lf 90673421238059478307602444) (lf 8560226109437932765320) (lf 16040911023)) (node (node (lf 14295670933) (lf 117658213859356) (lf 14295670933) (lf 14295670933)) (lf 33538661720085) (lf 123709085524113) (lf 8389615675)) (node (node (lf 846764701413228692) (lf 15772057652) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723839311901) (lf 68725718605909) (lf 3162395)) (node (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 131407143297191) (lf 3473729)))) (node (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 136354877866086) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 128108608659625)) (node (node (lf 9961593105863934074886) (lf 3506553) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91277957943850287122137102) (lf 1053962173398220994) (lf 811091)) (node (node (lf 100615985488007) (lf 15771877406) (lf 100615985488007) (lf 100615985488007)) (lf 9076653868811560468630) (lf 1531270608053633044) (lf 1139548161054703804)) (node (node (lf 53328528777233) (lf 117660629778496) (lf 53328528777233) (lf 53328528777233)) (lf 139100905906333) (lf 1843359) (lf 3375401))) (node (node (node (lf 4764852231) (lf 3490135) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 98531217785703672605851654) (lf 9150634525732254580904)) (node (node (lf 7674638256168252833928) (lf 3342721) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 5436465223) (lf 1859763)) (node (node (lf 10404368998033204142098) (lf 16643981347) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 2040001) (lf 9076770979996205891734) (lf 3195139)) (node (node (lf 123705863938193) (lf 15301640259) (lf 123705863938193) (lf 123705863938193)) (lf 106115691307167) (lf 6913040483) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (lf 128655344124076) (lf 44535120453641) (lf 15906676909)) (node (node (lf 46732801187861) (lf 136349106503696) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 53331750363153) (lf 2023655)) (node (node (lf 51131384569883) (lf 138549740404776) (lf 51131384569883) (lf 51131384569883)) (lf 16845856923) (lf 136904298930377) (lf 3244301)) (node (node (lf 55528894275589) (lf 126457259802696) (lf 55528894275589) (lf 55528894275589)) (lf 12953575613) (lf 8707908163813707907236) (lf 3522871))) (node (node (node (lf 24740957921293) (lf 3162479) (lf 24740957921293) (lf 24740957921293)) (lf 12684992677) (lf 647245) (lf 16040911055)) (node (node (lf 1237015) (lf 10469859356) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 5839167571) (lf 16980599003)) (node (node (lf 34636696870935) (lf 12214362166) (lf 34636696870935) (lf 34636696870935)) (lf 95509714830349899919622172) (lf 68725987057749) (lf 3522845)) (node (node (lf 56628540153895) (lf 15772336214) (lf 56628540153895) (lf 56628540153895)) (lf 46734412161093) (lf 9076870068535266164902) (lf 3227973))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 15033262176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 57731273498665)) (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 876623) (lf 16040927409)) (node (node (lf 47830836371463) (lf 98966650126366) (lf 47830836371463) (lf 47830836371463)) (lf 1499191) (lf 6107586579) (lf 8389615725)) (node (node (lf 10551816850933027094542) (lf 123157516910646) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 139101174472891) (lf 51132995575837) (lf 3211553))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 16913358972) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8412670170696942895236) (lf 136904835915945)) (node (node (lf 1187857) (lf 3277179) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 6241755205) (lf 2056437)) (node (node (lf 1319061) (lf 12214255651) (lf 1319061) (lf 1319061)) (lf 1581239) (lf 1098997070630109332) (lf 1958079)) (node (node (lf 10625756967207516209168) (lf 15772155968) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 35738356244511) (lf 1695903) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3195229) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 118210990497927) (lf 1941739)) (node (node (lf 10403094675) (lf 98965710602256) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 14027448519) (lf 16712114389)) (node (node (lf 120407194837147) (lf 11274838056) (lf 120407194837147) (lf 120407194837147)) (lf 4094124083) (lf 136904298930391) (lf 3318163)) (node (node (lf 303139) (lf 1925187) (lf 303139) (lf 303139)) (lf 12819292335) (lf 55531981545509) (lf 3309875))) (node (node (node (lf 13490004103) (lf 3539301) (lf 13490004103) (lf 13490004103)) (lf 7315267629) (lf 114912455614661) (lf 139104127590573)) (node (node (lf 14295408787) (lf 98966515908636) (lf 14295408787) (lf 14295408787)) (lf 12550840499) (lf 15101206735) (lf 16577650871)) (node (node (lf 85837127663781805736280084) (lf 109963242962996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 1794139) (lf 3358995)) (node (node (lf 125906229469349) (lf 123159530176596) (lf 125906229469349) (lf 125906229469349)) (lf 869299194305052832) (lf 57731273252903) (lf 3162431)))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 127004935774343) (lf 126459138850916) (lf 127004935774343) (lf 127004935774343)) (lf 97926681115943859833552900) (lf 66527500738633)) (node (node (lf 774704907479523460) (lf 3539315) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449485359) (lf 1679555) (lf 130857723297968)) (node (node (lf 10256777031044682629126) (lf 13087522846) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1396149973036711974) (lf 14698602707) (lf 68727732019261)) (node (node (lf 18144022470673) (lf 15772074038) (lf 18144022470673) (lf 18144022470673)) (lf 106115557138589) (lf 15101288663) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (lf 11879653543) (lf 56630151028807) (lf 136904835899593)) (node (node (lf 44533509398537) (lf 3391869) (lf 44533509398537) (lf 44533509398537)) (lf 1450033) (lf 100344827939109294114897932) (lf 2056439)) (node (node (lf 1777825) (lf 13422362659) (lf 1777825) (lf 1777825)) (lf 2039991) (lf 1761367) (lf 8389402689)) (node (node (lf 123705863954589) (lf 13423370312) (lf 123705863954589) (lf 123705863954589)) (lf 34638576148511) (lf 6510321697) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 127008023044231) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460909) (lf 16040714439) (lf 16980549813)) (node (node (lf 981871590655615122) (lf 117659019165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959840795) (lf 16711885015) (lf 3482023)) (node (node (lf 1351717) (lf 16644595832) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 13134568226422340206628) (lf 3473717))) (node (node (node (lf 13490004101) (lf 3457383) (lf 13490004101) (lf 13490004101)) (lf 4094009357) (lf 128106595131529) (lf 1648378493627121710)) (node (node (lf 12147990677) (lf 13087506460) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 123709085556881) (lf 1121531563521933528)) (node (node (lf 103914386186381) (lf 125356405981236) (lf 103914386186381) (lf 103914386186381)) (lf 35738221977629) (lf 1794203) (lf 3227927)) (node (node (lf 810742502202318980) (lf 15772319828) (lf 810742502202318980) (lf 810742502202318980)) (lf 680003) (lf 13208337187768711561254) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3539273) (lf 1597587) (lf 1597587)) (node (lf 819750800968704134) (lf 138553766936676) (lf 819750800968704134) (lf 819750800968704134)) (lf 125908377215173) (lf 15638257893)) (node (node (lf 17043571204103) (lf 3424633) (lf 17043571204103) (lf 17043571204103)) (lf 4228243471) (lf 1925327) (lf 129757943038128)) (node (node (lf 14429642887) (lf 123155906297886) (lf 14429642887) (lf 14429642887)) (lf 11437260579116744491030) (lf 51132995510293) (lf 68726792364093)) (node (node (lf 53328528793617) (lf 13087801408) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472861) (lf 1843415) (lf 3227943))) (node (node (node (lf 1105927) (lf 3408215) (lf 1105927) (lf 1105927)) (lf 11879653541) (lf 56630687948871) (lf 16712016041)) (node (node (lf 7674566190327676371080) (lf 3383707) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605737) (lf 13758931085) (lf 2056403)) (node (node (lf 17044376608787) (lf 15301640227) (lf 17044376608787) (lf 17044376608787)) (lf 1482921) (lf 1540278906820018198) (lf 211114554818624)) (node (node (lf 10805813393) (lf 14362894422) (lf 10805813393) (lf 10805813393)) (lf 11732412989545260630046) (lf 15101206689) (lf 3522861))) (node (node (node (lf 22541129293831) (lf 3539297) (lf 22541129293831) (lf 22541129293831)) (lf 1532079) (lf 1646665) (lf 13429788191944845393964)) (node (node (lf 46732801122323) (lf 123154966773776) (lf 46732801122323) (lf 46732801122323)) (lf 7084346957107568115856) (lf 53331750412361) (lf 2040055)) (node (node (lf 1286173) (lf 11275165736) (lf 1286173) (lf 1286173)) (lf 12685107379) (lf 136903762026697) (lf 3178761)) (node (node (lf 55528894308389) (lf 117661166649416) (lf 55528894308389) (lf 55528894308389)) (lf 4362575921) (lf 130307497435301) (lf 3408183))) (node (node (node (lf 13490266249) (lf 3244397) (lf 13490266249) (lf 13490266249)) (lf 11879686309) (lf 8560262138234951729288) (lf 1958095)) (node (node (lf 117108525670533) (lf 123155772080156) (lf 117108525670533) (lf 117108525670533)) (lf 1387141674136125476) (lf 15101206673) (lf 8255135803)) (node (node (lf 846763051944411276) (lf 136351522422836) (lf 846763051944411276) (lf 846763051944411276)) (lf 33538661785629) (lf 51133398294557) (lf 3244315)) (node (node (lf 30239724216359) (lf 125358687682646) (lf 30239724216359) (lf 30239724216359)) (lf 1728707) (lf 9076870068535266394310) (lf 3522881)))) (node (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 138553901154406) (lf 22542605918217) (lf 22542605918217)) (lf 117111747289221) (lf 16712016103)) (node (node (lf 96217938927759) (lf 3539321) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 1679437) (lf 811059)) (node (node (lf 118209782145159) (lf 136350046027806) (lf 118209782145159) (lf 118209782145159)) (lf 12953510069) (lf 12544200348022960848916) (lf 139105000128700)) (node (node (lf 53330676293661) (lf 123158187999296) (lf 53330676293661) (lf 53330676293661)) (lf 7084401006900703232156) (lf 1794263) (lf 3408169))) (node (node (node (lf 2617434119) (lf 3539287) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 98531217821735768159698950) (lf 893035)) (node (node (lf 1543675923) (lf 85771570872336) (lf 1543675923) (lf 1543675923)) (lf 11215841098488869093392) (lf 7449747535) (lf 1728691)) (node (node (lf 10404369013426366930962) (lf 16912449571) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 2039977) (lf 123709622509781) (lf 3227907)) (node (node (lf 12953329809) (lf 15302418532) (lf 12953329809) (lf 12953329809)) (lf 12953575599) (lf 106993846205060452603936802) (lf 3211569))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1417261) (lf 12101532530700077023300) (lf 16980484301)) (node (node (lf 46732801122309) (lf 138548129792016) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 12396576851988690042896) (lf 2023639)) (node (node (lf 51129505521685) (lf 100067638165556) (lf 51129505521685) (lf 51129505521685)) (lf 9224227824150620029082) (lf 15101272265) (lf 3244303)) (node (node (lf 88253503491431971867082756) (lf 15772221512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953575601) (lf 9003056068993060733092) (lf 3359035))) (node (node (node (lf 42333143965709) (lf 3211631) (lf 42333143965709) (lf 42333143965709)) (lf 11611185293) (lf 630851) (lf 16040911023)) (node (node (lf 30238650327059) (lf 136349911810076) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136010772) (lf 6107603027) (lf 16980598971)) (node (node (lf 34636696838159) (lf 13087719478) (lf 34636696838159) (lf 34636696838159)) (lf 95509714816837451367415836) (lf 53332555767837) (lf 3408159)) (node (node (lf 56627600613383) (lf 136353804124246) (lf 56627600613383) (lf 56627600613383)) (lf 55530505183301) (lf 9076870067985174806694) (lf 3260741))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 15772418144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55531042021381) (lf 66527500755017)) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 876635) (lf 16040730801)) (node (node (lf 47832447049751) (lf 100066161770526) (lf 47832447049751) (lf 47832447049751)) (lf 34638307680279) (lf 14430150867) (lf 8389615709)) (node (node (lf 10551816850382935736334) (lf 125356540198966) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 139100906021045) (lf 68725718556701) (lf 3244321))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331929608) (lf 138555109113976) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8412670172895966150788) (lf 16712016101)) (node (node (lf 44531361898505) (lf 3309947) (lf 44531361898505) (lf 44531361898505)) (lf 16040452263) (lf 7315497029) (lf 2007267)) (node (node (lf 1220745) (lf 12885426211) (lf 1220745) (lf 1220745)) (lf 16711688375) (lf 9002984002601856041108) (lf 137455464202430)) (node (node (lf 10805829789) (lf 136352327729216) (lf 10805829789) (lf 10805829789)) (lf 35738356211759) (lf 1008926177661403294) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (lf 385059) (lf 127007083520135) (lf 1958123)) (node (node (lf 12013707411) (lf 100065222246416) (lf 12013707411) (lf 12013707411)) (lf 11879702673) (lf 1712335) (lf 16712114357)) (node (node (lf 102814874558611) (lf 13087604776) (lf 102814874558611) (lf 102814874558611)) (lf 8254890043) (lf 15101272279) (lf 3326211)) (node (node (lf 319523) (lf 1597547) (lf 319523) (lf 319523)) (lf 12819292319) (lf 57731139018789) (lf 3375413))) (node (node (node (lf 110512261111943) (lf 3359079) (lf 110512261111943) (lf 110512261111943)) (lf 4094009381) (lf 128106595147913) (lf 9298226494919463764140)) (node (node (lf 117108525670547) (lf 100066027552796) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 123709085556937) (lf 2039929)) (node (node (lf 85837127663781805736280076) (lf 116560312827956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570860085) (lf 8255152219) (lf 3178773)) (node (node (lf 125905424130181) (lf 125358553464916) (lf 125905424130181) (lf 125905424130181)) (lf 1597507) (lf 56631493189671) (lf 3244351)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 15301697636) (lf 127005875364007) (lf 127005875364007)) (lf 117111747322053) (lf 66527500738601)) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 1794253) (lf 1071986469257216176)) (node (node (lf 10256777044238822162438) (lf 109961766567966) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1396149973036711958) (lf 14430134419) (lf 8389501021)) (node (node (lf 35736342749213) (lf 136351656640566) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472885) (lf 1843419) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 56630687899719) (lf 136904835899561)) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622121) (lf 14027432133) (lf 2023651)) (node (node (lf 1777801) (lf 14227767331) (lf 1777801) (lf 1777801)) (lf 12953493673) (lf 47834326425623) (lf 8120967233)) (node (node (lf 12953329823) (lf 14227767363) (lf 12953329823) (lf 12953329823)) (lf 34638307647519) (lf 1585320401323032608) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 7896134315035445444742) (lf 68726792429645)) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (lf 12953460905) (lf 1958095) (lf 16443547861)) (node (node (lf 981886983952629915) (lf 123156577386536) (lf 981886983952629915) (lf 981886983952629915)) (lf 8254873627) (lf 123709622493385) (lf 3514795)) (node (node (lf 29140078370853) (lf 16912449603) (lf 29140078370853) (lf 29140078370853)) (lf 35738356260913) (lf 13134550210374361710628) (lf 3506485))) (node (node (node (lf 110512261111941) (lf 3506535) (lf 110512261111941) (lf 110512261111941)) (lf 7315365933) (lf 8560262142083443769540) (lf 1958119)) (node (node (lf 14295474325) (lf 109961632350236) (lf 14295474325) (lf 14295474325)) (lf 33538661834773) (lf 14027432081) (lf 2056315)) (node (node (lf 6936696433977169445004) (lf 126455917625396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311925) (lf 16846119067) (lf 3277079)) (node (node (lf 1026915284316102788) (lf 136353669906516) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 811075) (lf 13208364209916567142438) (lf 3408193)))) (node (node (node (node (lf 106662426886276) (lf 3162443) (lf 106662426886276) (lf 106662426886276)) (node (lf 1035927981531660455) (lf 15435915366) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 117111478853765) (lf 136904835916005)) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 1794243) (lf 1007715)) (node (node (lf 14429905047) (lf 125354929586206) (lf 14429905047) (lf 14429905047)) (lf 12819292339) (lf 1531274456545771588) (lf 14020088513050138345532)) (node (node (lf 53330676293663) (lf 109964048269376) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 1843407) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (lf 11342749833) (lf 56630687883271) (lf 15638012073)) (node (node (lf 7674638256168252850316) (lf 3178881) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941055115281) (lf 1062963875027648652) (lf 2056371)) (node (node (lf 32437673631771) (lf 15435874339) (lf 32437673631771) (lf 32437673631771)) (lf 2039989) (lf 188022327394326) (lf 3162371)) (node (node (lf 12953329821) (lf 15033172035) (lf 12953329821) (lf 12953329821)) (lf 12953575611) (lf 123709555343520) (lf 3440943))) (node (node (node (lf 40134925950983) (lf 3162467) (lf 40134925950983) (lf 40134925950983)) (lf 1925295) (lf 44535120453701) (lf 16980484325)) (node (node (lf 29139004465157) (lf 126453501706256) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 53331750395977) (lf 16712130791)) (node (node (lf 33537051025429) (lf 15771959336) (lf 33537051025429) (lf 33537051025429)) (lf 12685107355) (lf 14564368585) (lf 3211529)) (node (node (lf 55528088969221) (lf 123158724870216) (lf 55528088969221) (lf 55528088969221)) (lf 4362575905) (lf 9003074085041039229124) (lf 3473719))) (node (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (lf 12685025453) (lf 8560262142083443769480) (lf 1958063)) (node (node (lf 117110136348821) (lf 125354795368476) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125460) (lf 8265082710607389065360) (lf 13946297033705294348346)) (node (node (lf 846764701413179532) (lf 138550545711156) (lf 846764701413179532) (lf 846764701413179532)) (lf 68723570810925) (lf 68725718605853) (lf 3440925)) (node (node (lf 56628003282983) (lf 126458199326806) (lf 56628003282983) (lf 56628003282983)) (lf 1859779) (lf 9076870068535266394278) (lf 3547567)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 16643981419) (lf 57727649128487) (lf 57727649128487)) (lf 125908377182341) (lf 15638257865)) (node (node (lf 927837190414786694) (lf 3162491) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 5436448837) (lf 679987)) (node (node (lf 7896026205551422750854) (lf 138549069316126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499317) (lf 1531274456545656852) (lf 139105000063164)) (node (node (lf 53330676293649) (lf 125357211287616) (lf 53330676293649) (lf 53330676293649)) (lf 9298023808194401697964) (lf 1794207) (lf 3424553))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 127007486189767) (lf 909419)) (node (node (lf 1812127763) (lf 86871082516496) (lf 1812127763) (lf 1812127763)) (lf 11215908654132681342992) (lf 5436465167) (lf 9224480056518695862450)) (node (node (lf 10404369013426501148690) (lf 98967321215016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1116998272919437480) (lf 119311441764553) (lf 3252619)) (node (node (lf 15100813457) (lf 15435874371) (lf 15100813457) (lf 15100813457)) (lf 12953575583) (lf 15504023779) (lf 3244337))) (node (node (node (lf 9740205152082650513412) (lf 3391845) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 3288703013) (lf 12101532526851584983048) (lf 16980484269)) (node (node (lf 10182836931262867980292) (lf 86871887822876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3959873587) (lf 12396644407632502292496) (lf 2023607)) (node (node (lf 51131384602653) (lf 105565196386356) (lf 51131384602653) (lf 51131384602653)) (lf 1548349) (lf 16711950553) (lf 3293455)) (node (node (lf 88255274378863047984037892) (lf 136352864600136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953575585) (lf 9003074083391570215076) (lf 3178813))) (node (node (node (lf 9887797121270329483268) (lf 3244399) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 745549) (lf 16040960233)) (node (node (lf 47830836371475) (lf 138548935098396) (lf 47830836371475) (lf 47830836371475)) (lf 12685058213) (lf 5704933395) (lf 2056411)) (node (node (lf 10551681742394114621454) (lf 109963377180726) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 95509714830349899516968988) (lf 53332555702301) (lf 3440927)) (node (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 55531042054213) (lf 1908841) (lf 3293509))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c237bc6430ded 0x10d42984a29885e 0x28b627d85329457 0xede1db83bd04b5) (w 0x1c7a517c8af10bd 0x20ca38fc7230d4a 0x28c64058723916a 0x28ce2f6869d0621)) (q (w 0x1d343a7886d0fb2 0x7ec29b88391076 0x1f4a3a6c42f0c16 0x22bc4564a35916a) (w 0x1c9c153831a915b 0xe241cd825b078a 0x1a9c2f04a378e3e 0xc421145db8bb6))) (q (q (w 0x1c6429085250cae 0x178628486cb0df6 0x5c40bb835702a5 0x28ee34f85329473) (w 0x148e29586a90a45 0x1b2c38c86b50a49 0x41c16c830e8a57 0x28fe37c8718947b)) (q (w 0x13ec28c4a418d96 0x291608385349487 0xcf44a14a4789f6 0x1b0451f4a49934e) (w 0x292e4ba8977147f 0x29364bb865712d9 0x250a527c6ad0e31 0x17a2528c3350662)))) (q (q (q (w 0x15844e94a538b76 0x155c4f74a558ab2 0x275a52aca5513be 0x277a52bc5610abe) (w 0x296652b8a090aba 0x296e4b2855712cd 0x149252ec6f90e39 0x22d44134a5f81e6)) (q (w 0x22bc3f74a619066 0x299619d8a4894c7 0x26a44cf86571481 0xce44ac4a679332) (w 0x622524ca4914ca 0x154c4a74a69877e 0x1b3452e4a6b9296 0x146a537c38f14db))) (q (q (w 0x29c627d853114c2 0x22263a988890d41 0x1bb2539c6c10dd9 0xcdc4ac4a758d8a) (w 0xe5c38e4a77866a 0x225c3e54a798df2 0x275c2a589f28f97 0x151c2ae89d494f7)) (q (w 0x11140284a7b94f6 0x21b4443883880a3 0x29fe51a87c694fb 0x19bc3934a81861a) (w 0x2a1634d85ce9507 0x2134543c8af1051 0x2a2e32b85d69513 0x2a364cb85571331))))) (q (q (q (q (w 0x25e2547c6310bad 0x2502548c9430652 0x2a4e54883250672 0x1f22428c85310a1) (w 0x14ea531c3d914c6 0x225c4154a958886 0x14743bbc7771057 0x6bc5344a9782d2)) (q (w 0x147c54485ae94d3 0x2a6620785209513 0x2a6e4cb855d1339 0x29dc49f833d12e9) (w 0x2a7637c871a94ef 0x280252fc6d314bd 0x6dc46f4a9f8c02 0x2a8e3b5810a9543))) (q (q (w 0x622552ca350fd9 0x1f2c17e4aa7834e 0x25d23e5c3d90fe2 0x238a554c9650ac2) (w 0xeda555c8e90672 0x19745204aad93da 0xa54148830c955f 0x2ac62078522852b)) (q (w 0x16da3e9c7d30619 0xb6417c4ab389e2 0x1b1c3608976956b 0x2ae632b871e956f) (w 0x1de23a2c7450ee1 0x1b2c4f7474f8e9e 0xce449f47718d82 0x259a3bcca5112be)))) (q (q (q (w 0x207255dc6cd0d96 0x93424487ad1092 0x191c33b825a957b 0x1b343608974957f) (w 0x2b0e33b868c9583 0x1c72562c6cb0e39 0x1c72563c6cd071e 0x1d243d74ac986be)) (q (w 0x2a0455a47af849a 0x2b2e07781309503 0x2b363e488af1125 0x2a02567c5070a49) (w 0x1a742e74a8185b2 0x2b4e366871c95a3 0x223c3b64ad58732 0x2b5e36585248edb))) (q (q (w 0x2b6649f832912b9 0x2b6419a831f1281 0x238c19488e695b3 0x11d4257847695b7) (w 0x2b7e45787c895bb 0x262a4e6c9cd002d 0x263a570c9550652 0x1c7a571c329067a)) (q (w 0x214c3e74ae58cba 0x2ba617c8ae7905e 0x2bb616c8aeb8a36 0x2bbe2a5856113f9) (w 0x2bbc4ef854d13a9 0x2184443882c95df 0x2bce2e7851b15e3 0x96a57ac6f915a9)))))) (q (q (q (q (q (w 0x1b545394af78782 0xbec34f851c95f3 0x20be429882e95f7 0x2bf64b581c112bd) (w 0x2bfe4f981c11335 0x267235ec6bd0a75 0x2452580c1b9036e 0x1c7a581c1b9034e)) (q (w 0x225c44a4b058c9a 0x2c1e45a8866912b 0x195c3454b0990ba 0x2c3658485ec9617) (w 0x932587c69f0a35 0x1b2c52e47ad8f5a 0x2c4e259868a9623 0x28dc58ac6ab0e31))) (q (q (w 0x197c1648694946f 0x24364868016962f 0x259a58cc58102d1 0xcdc4ae4b1b866e) (w 0xcb44c04b1d865a 0x1f24457879c963f 0x1fc2590c2230f93 0x17723cfc79f112e)) (q (w 0x13a423c4b23882a 0x2c9e34f82f6964b 0x1bb2594c5550dd9 0x225c4074b2b8dae) (w 0x2cb6447873c901f 0x96a597c0090f52 0x206a1cbc387072e 0x2cb62448009165a)))) (q (q (q (w 0xbd2598c0250449 0x223c40d4b3385b2 0x2cde16c830c966b 0x2ce61c4839b04b5) (w 0x1d1a59dc1d50b9d 0x1a6c2e547478e92 0x1d2c414885f0a2e 0x1d2e17486be8e93)) (q (w 0x1f6442fc8531075 0x88a59fc531167b 0x36c28c4b4183aa 0x18442e74b438afa) (w 0xffc4cb4b4583aa 0x13ec2984b47933e 0x1314330849a9693 0x2d2e1f986930d1a))) (q (q (w 0x9e634982790d15 0x2d3636285410dd9 0x199a5a7cb3d0a6d 0x8525a8c68b04f2) (w 0x96a5a9c29d045a 0x2cf41884b558e02 0x2d66262869296af 0x214c4094b5b889e)) (q (w 0x2d7e1ff851696bb 0x22415c82b1161 0x1f4a39ec73f0e7a 0x1b0c2eb473f8ea6) (w 0x23dc1ff88ee8ea7 0xbe434f85188fa7 0x1a4c25886669163 0xffc4b646678d1a))))) (q (q (q (q (w 0xffc4bf4b6192ca 0x1d443d14b63930e 0x1f6e3a887da8f47 0x1f425b2c20904b5) (w 0x2cbc12647518ea2 0x1ea63d4824c8fa3 0x1222597c69d0619 0xe0412d481b9036)) (q (w 0x2d9e13d81ec8703 0x20425b4ca2f1019 0x19942ec4811910e 0x1ce439b800896d7) (w 0x2adc0ea8a148e6f 0x221c3d047398d86 0x2db65ab85348f43 0x2d525b7c3b90e4d))) (q (q (w 0xea41894b558c96 0x2dce37c872696e3 0x14925bac2d90621 0x18441124b77819e) (w 0x21c05b4b7983aa 0x1dce450877296f7 0x250a5bec0cf0a51 0x2d625bfc9790416)) (q (w 0x1584196844f16a6 0xfcc36b86ed0a9a 0x2e062f985f1009e 0x1e6a05ac0690169) (w 0x15343764b83916a 0x2e1e2b086ec970b 0x8525c4c2bb11b9 0x93c3334b8b867a)))) (q (q (q (w 0x13c19e8b53042a 0x289419685f30be2 0x2d4e5c086c10d86 0x2cda5c0c0fb0621) (w 0x20c05a4b8d8752 0x2e3e1ab839e816b 0x14d25c8c37911d1 0xe0218ac315167a)) (q (w 0x13c5c543818716 0x2e2e2ac8a748717 0x2e4e37686c30ccd 0xfcc2a6856116b5) (w 0xa7402787031726 0xcb41c5824f04ae 0x2d4c36b85f10be6 0x17c653f82f68717))) (q (q (w 0x88a5a9c3f90a45 0x141c2934b5b8f46 0xbe434e85cc9727 0x1a4c258868c972b) (w 0xa9615280a2972f 0x14625ccc5871485 0x4e455e4b9b8b0e 0x19f412d4b9d826e)) (q (w 0x464287853a973f 0x298428c41198dca 0x28941c04ba1945a 0x214c4374ba3871e) (w 0xe0c1c8825a974b 0x2e9e1fc85de8707 0x21a2409cba51025 0x1a6c2f64ba5915e))))))) (q (q (q (q (q (q (w 0x2eae27884789753 0x17b2518ca3108bd 0x20ec34e885310de 0xde42c38afa9077) (w 0x20ec18a4afb81b6 0x139c2db483b8a6a 0x20ae4158716975b 0x172a5d7c63313b9)) (q (w 0x193438d4bb195e2 0x2ed641c85309767 0x20a2436c88710d9 0x2d8428d4ba5974a) (w 0x16da5dbc45509f6 0x2e0c4334bb989d6 0x2e0e31989d290cf 0x1f425ddc0971739))) (q (q (w 0x4dc09a8095012e 0x2560c68181030a 0x2bee41687cd15f5 0x14d2430c88710c1) (w 0x1c8c4484bbd9752 0x50c1ae4bbf8a6e 0x184c30489da9783 0x2f1632b871a9787)) (q (w 0x17e25e3c71b1449 0x1acc3934bc98092 0x2f3636d85fd1797 0x2f3e2df866f0bf9) (w 0x12c42db4bd18db6 0x18a4278869297a7 0x1d1e3a3800897ab 0x5940b4807b1739)))) (q (q (q (w 0x16c2314bd7831a 0x1a943518b6e97b3 0x20ee217883a97b7 0x22bc5eec8350a61) (w 0xf1457b48299052 0x145c0ac818095ef 0x225c413877f0a36 0x14cc4198837116a)) (q (w 0x17aa3bfc4fb07fe 0x111c23b48338b76 0x34005811e906f 0x1fd63fb87f4823f) (w 0x10bc5efc5bb0bd9 0x2f8e5aa872697c3 0x2f96278861f08ed 0x96a435c89710d5))) (q (q (w 0x2e6a44bc393070a 0x16fc2fa4b9b81b6 0x2e8627d8ba097cf 0x1e0a5f4c2c5112d) (w 0x111c5f247838fee 0x1cac30989e097d7 0x2cd43fd4bed8dd2 0x264259ac40b0912)) (q (w 0x177a5f7c91f020e 0x26225f8c7190d66 0x28525f9c919020e 0x7ba5fac9e107fe) (w 0xa925fbc02d04fa 0xfcc229404b8096 0x11461f98450854b 0x113a229c3f70b81))))) (q (q (q (q (w 0xfc4213444f87e6 0x10861f88420884f 0x1092211c3f10845 0x1b645a6442587e2) (w 0x1ce636087388b83 0x194a32ac63d0ca9 0x71c10146538c7a 0x81e0e382068407)) (q (w 0xb8a102c1c70409 0xfa420642e38392 0x102e1f4840a881b 0x10f221cc3eb0871) (w 0xfac21d443d87d6 0x7760e281dc8877 0x1022336c63f0cd9 0x18fc335440987d2))) (q (q (w 0x16f632085bc8cd7 0x7820efc1c503bd 0x1b3453c41e1838a 0x2c8e3678b2294f3) (w 0x2d25a6c6c916d5 0x180c5f040b5836a 0x29963738a6496d7 0x2fc25b8c10716e1)) (q (w 0x94c5a54be18d92 0x178624b85e09697 0x2251bc6f9146d 0x1cec00447438e86) (w 0x263a080088e77 0x932061c7650185 0x1e9c12647418f4a 0x9363d5824c8ecb)))) (q (q (q (w 0x9ca3d2c7b104e5 0x1ed413947a78f66 0x1eae3db829a84e7 0xb8a14dc7b90535) (w 0x1f1417147b18f86 0xd463ee835085c7 0x12223d9c8170911 0x207424447b59032)) (q (w 0x122640f84888f6f 0x15a2256c8210959 0x21042b447b9907e 0x1f0e42d85bc8ad3) (w 0x16f23e2c8590b79 0x222c35045bd90ae 0x1a8644686a08fbb 0x1bda40bc8a50ded))) (q (q (w 0x229c37b48199152 0x1bde44f86f6903b 0xd42061c8b50185 0x22d43dc4351916a) (w 0x1e9645787a48f73 0x15a2256c8af0959 0x22bc3ee4569915e 0x1e9e44387a68fbb)) (q (w 0x1dea3c0c8530f01 0x1fdc3b1477b8fee 0x9ce3fb82728ec7 0x1f9214dc7f70535) (w 0x22843c847e59142 0x1fde45088028f23 0x1d02401c8a110f5 0x22843d947419142)))))) (q (q (q (q (q (w 0x16f645085bc8f67 0x211237bc8a10ded 0x228c39d481f9146 0x1d9645187648e77) (w 0x1e2a3dac8a30f69 0x223c3ca478b911e 0x1fee44787fa8f2b 0x1ff2403c88f100d)) (q (w 0x22043e047fd9102 0x2644080088f83 0x1d7a126c8810499 0x21243ff475f9092) (w 0x1d0e42487428fff 0x1d823dbc8490f6d 0x1fac3c747618fd6 0x1e663f587988f1f))) (q (q (w 0x1f8a3acc7eb0eb1 0x272400b47e38fd6 0x124e24980168fd7 0x5a1fac3f5002d) (w 0x24ac00b43f187e2 0x20fe4e380169043 0x5a1f3c3e7002d 0xfdc00b43f387e6)) (q (w 0x1236246801687ef 0x5a24bc497002d 0x26f400b4841928e 0x21264d68016908b) (w 0x5a429c9b1002d 0x274400b4857932a 0x216e4da801690b3 0x5a43dc97d002d)))) (q (q (q (w 0x26e400b48819382 0x222e4b18016910f 0x5a446c8cd002d 0x5424d401791da) (w 0x3e007849a802b 0x1f0a009c0130935 0x72c3e2449b8396 0x16f60e585bc8f87)) (q (w 0x28da247c48f0bc1 0x7545ca45e18dbe 0x4c00783f48f8b 0x28f455283d8911f) (w 0x7542e9489f8752 0x75456882f49143 0x19742cb888e9147 0x14ac28585090c8a))) (q (q (w 0x2faa447c6cb0a4a 0xdbc47f48a580ca 0x183c4ec48a786da 0xb6c3e848a98c26) (w 0x105423c48af85ba 0x28bc45148b58c52 0x544e648a395be 0x2336510800f0026)) (q (w 0x18a4278841908f1 0xea4083830e91db 0x82c37185f89257 0x258e3ed830e928f) (w 0x1a5437e82c90739 0x1b2432b871f0e32 0x20a45cd497d8c56 0x1a2a414c42f09f6))))) (q (q (q (q (w 0x4a4cac65909d6 0x1c724d6c58f0b2e 0x18dc23b49b18502 0x129c55e49b589e2) (w 0x17342e7863d04ca 0x2594217896e9373 0x1884337868c937b 0x140c218873c9383)) (q (w 0x12b24e3c5330a6e 0x16241fe807d09b2 0x18344e944ad8c9e 0xea44bf44d993ce) (w 0x18344f04589921e 0x1e454b49c9942a 0x4d406149d1880e 0xfe42e540c385ba))) (q (q (w 0x6045dd8184946f 0x227a54bc1850132 0x17c451e489f86da 0x2a961d485f185b2) (w 0x17dc32d820916a9 0x1b6c33789c10e4e 0x14a2568c62b0b7e 0xaa40594b9587f2)) (q (w 0x1fe42044bbb853e 0x13fc27e8b2c97e3 0x2a1c58782f6965b 0x7f43e84bf995be) (w 0xb0c12d4bfb83ee 0x2fc09d42c38596 0x4ee35a853a817f 0x88a5fec1fb1065)))) (q (q (q (w 0xc3a5ffc1c7038a 0x1e8444c4c0185c2 0x3016067851a9807 0x88a603c5710a2d) (w 0x17143ee4c09840e 0x30362ce88cc9817 0x242607c6fd0e39 0x7ec2f64c11896a)) (q (w 0x3a407c83e69827 0x4c00a8856982b 0x7e41884c17801e 0x306e1df83e49833) (w 0x7140e585cd1269 0x2df61fc8b7c983b 0xd0c1d9824d0fd1 0x12d40178422849b))) (q (q (w 0xfb41f485168fd3 0xedc32f8a9c983f 0x308e32f83b69843 0x1952612c1ab1835) (w 0x309e31e87b310e6 0x1eee15f87410f75 0x208a614c0230ba5 0x99432a48238f66)) (q (w 0x10243a388009857 0x1732616c3e90046 0xa9c1cb4c2f8c82 0x1a742f64c318c8e) (w 0x30d6144830c9867 0x30de0e381c50449 0x1d2632784050e91 0x17b20d9c1b31835)))))))) (q (q (q (q (q (q (q (w 0xa1c4194c39807e 0xe3c1814c3b851a 0x218444c4c3d8d9a 0x16ec37485cd187f) (w 0x147c2028b2c9883 0x23fa621cc1f0a32 0x30e21c6c38f071a 0x224c3744c39807a)) (q (w 0x311e44e86e8988b 0x308a624c5a3123d 0x19bc3494c238c8a 0x31362dd85ca9897) (w 0x30a2627c13d0305 0xe5c1814c2983ae 0x22543744c518d9a 0x1e8444c86e8912b))) (q (q (w 0x315618e892698a7 0x315e25284ab0ba5 0x316618186b70e39 0x18f461587af10f1) (w 0x317625585ca98b7 0x17d262cc6cd18b1 0x317e337861f0886 0x30ba630c64d0e31)) (q (w 0xcc1f84c2f8c7a 0x319638a85d298c7 0x2112633c0210449 0x31a600780150026) (w 0x31ae283853f1529 0x226a07cc0f910b1 0x314c1144c6d96ba 0x31c6162825a98df)))) (q (q (q (w 0x305a03fc07f02cd 0x1ca44d44c17934a 0x314c1134c738e5e 0x18f432085ca98eb) (w 0x2266436889898ef 0x7cc18d4c798dd2 0x31f616683e498f7 0x1eb251bca370a51)) (q (w 0x17da63fc2af056a 0x216a640c673041e 0x27ec00a800f0026 0x13a420784709907) (w 0x14ec2ce8045119a 0x111428386dd0b42 0x32160ab87b8808b 0x89a643c4fd0a2d))) (q (q (w 0x1a5c38b4c8990ce 0x99412f82610b9a 0x2f8a645c8ad145e 0x2f8e16682c5076e) (w 0x1c7a646c40308bd 0x13042f64c8f8cbe 0x7ec2dd860517fa 0x187c3378b969923)) (q (w 0x11da649c66f17c6 0x233264ac61f0886 0x1c6a64bc4e309d2 0x1cb44f04c998dfa) (w 0x327633985fa9937 0x1c6a64fc72d1429 0x328612d83970cbe 0x318a651c72d1321))))) (q (q (q (q (w 0x3c2114c638026 0x329e3ed8870994b 0x1e6a603c4fd180d 0x1e7c1ec473f8e7e) (w 0x32a61cc8c588f3f 0x32ae28385410a41 0x32b628385410a49 0x17b2657c5a31215)) (q (w 0x18142dd81fb1912 0x31c61668c709913 0x852658c57b1321 0xa9e2fc85f5054e) (w 0x11ba229c64908a5 0x2eca659c4770056 0x19d45a84bb386be 0x32de33b8726996b))) (q (q (w 0x2da65cc72d13fd 0x1c9a65dc2c7013a 0x1bb265ec6770792 0xb9c1814cbf8daa) (w 0xc0e1cb8a6c85cf 0x307c4d74cc1997a 0x331625984229987 0x145a663c1cd047d)) (q (w 0xc32664c863105e 0xc42665c3a703fe 0x12ec2f44ccd8402 0x21f433644bd897a) (w 0xfa422e89aa999f 0x187c2fa4cd187d6 0x1b7462f4cd38cde 0x17d41c585f698bf)))) (q (q (q (w 0x54a66bc6d519ab 0x1dbc0854cd98192 0x9c0484cdb8012 0xa92048c0b70172) (w 0x1b7c5b94cdd8996 0x338632b871899bf 0x20bc28e4ce38d92 0x1b6c3378be28a3b)) (q (w 0x339e024845099cb 0x1a525e4c0471791 0x2740c44ce98cb2 0x62603283f4813b) (w 0x14ec675c4cb08a1 0x33be36c850f19db 0x254a678c1071459 0x102a679c9490c0e))) (q (q (w 0x28a267ac7370ff2 0x29845af4ba99752 0x16fc2ec4cf79452 0x33ee283853a99f3) (w 0x335267ec39514b9 0x335636b86170b7e 0x118267fc26b184d 0x13c434a4d019016)) (q (w 0x56e0ad81809a07 0x33ea5d8cbb10a35 0xffc28f4d05823a 0x71c0e4830c9a0f) (w 0x342e51a88909a13 0x1492686c2d905ed 0x1b14018c5210062 0x344619d89929a1f)))))) (q (q (q (q (q (w 0x307a689c33712c1 0x3141f34d158af6 0x26fc60989449a2f 0xfac2ff861d0c6a) (w 0x264a68cc86d07de 0x346e4e7833b0e5a 0x2d0c68ecae705ed 0x3c468b4d1f81b6)) (q (w 0x348619c89449a2f 0x154c52f4d238c26 0x349e44886e89a4b 0x105c2914d298e46) (w 0x10544d54d2b81ea 0x26ec30685ca9a5b 0xfbc1f4864d0cae 0x1ba461f85ca9a5f))) (q (q (w 0x34ce27889aa9a63 0x2912476c06d11d9 0x17d2522c3ed07d6 0x1b6c69ac67b087e) (w 0x34e630785ce9a6f 0x26da69dc72f1325 0x34fe4c98d3d8e5e 0x1c626a0c72b139d)) (q (w 0x22c51c4d439a5e 0x27141f3814d001e 0x6e40d8814c8117 0x258453689ce9a8b) (w 0xea43ed8a3d0e56 0x351c41e85349a8f 0x53c4858357020e 0xfb41f581b90362)))) (q (q (q (w 0x22a6a3c5951366 0x184c4a24d49802a 0xfac029806b08be 0xfac298406b87d2) (w 0x34fc2ca89b307da 0x1cac44789ce9a97 0x264c69f8d170aa6 0x166c2758d489a9b)) (q (w 0x35264e285b70b2e 0x34bc4dd86c90e31 0x35242ae89ab0c1a 0x33c39589cf0df2) (w 0x35344d7851b0dd2 0x1c8c5438a2f1122 0xfb46a38d4b106a 0x25ec4c9856d07d2))) (q (q (w 0x3c1f34d3f9a7e 0x35262728d47802a 0x1ba25e2c6c91789 0x36c17b4d4b9a46) (w 0x26dc39489ce9a9b 0x6dc0d7814c9a9f 0x1ac63686e89aa3 0x4c403689ab0c26)) (q (w 0x117a035c3e71aa2 0x354e1f483eb0c26 0x34e26aac6e10a75 0x34e61f783e903aa) (w 0x1b8422185bf054d 0x26ac4df89bb1aaf 0x17fc30986090c1e 0x28bc6224d59928a))))) (q (q (q (q (w 0x7b26aecd391ab7 0x354c6964d5f84fe 0x4c406580530a4e 0x3ec36781af00d6) (w 0x291429a89bb1216 0x28bc3918b5d1a72 0xfac44988911136 0xcc44b08d1707da)) (q (w 0x358629889b29a5b 0x1c8c1f683eb0a86 0xfac6b04d639122 0x35961f688910e46) (w 0x34bc6b3c3950e3d 0x34542be89cf11d6 0x28bc6b28547136e 0x2a1c6b18cc3135e))) (q (q (w 0x152c6b04d639126 0xfb41f58d631356 0x34826b0c8910e46 0x34e46904d2d9a5a) (w 0x141c29286cf1376 0x224c5178d2d1366 0x358419889611a2e 0x23ac2be8cc29a5b)) (q (w 0x26bc0e081b7136e 0x359633d85fc9ac7 0x44c370808b0892 0x14d44d9408b8192) (w 0x7ec4df85bf0116 0xfac07d831103e6 0x504475408b87da 0x146c035890b01b6)))) (q (q (q (w 0x1ae1f483ed148a 0x304a54ac6e11529 0x1c726b4c3ef07d6 0x23ac6b5c6c9072a) (w 0x26dc68a8b43139e 0x26cc37783ed0b2a 0x1f744dd808b00d6 0x25844a282d91a72)) (q (w 0xfbc1f683310672 0x1c8c517889d0fb6 0x358c4d78d611122 0x2a1c4bd856d1a5a) (w 0x26bc6028d3f1126 0xfb44498a871a5a 0x34fc2b6897b07d2 0x1ba419c8d5880d7))) (q (q (w 0x350a045c06b1a7e 0x273c4dd86c90df2 0x26dc4d587290c1a 0x351a602c5470a96) (w 0x16dc29184af098e 0x34b64e281c10aa6 0x5440a785a50029 0x297467e865d06ae)) (q (w 0x1ca44e786cb1482 0x345c4e28d2d136e 0x25143098d329a2f 0x34b60e085b70672) (w 0x26aa699c4eb1a91 0x348e696855d1a46 0x34b61f483eb14e1 0xedc4df8ce507c9))))))) (q (q (q (q (q (q (w 0x1c7c4dd865f0c02 0x23ac0db83951572 0x29bc4b08d2d01b6 0x348c4db8729139e) (w 0x26cc3748d17135e 0x15b44e2806b0116 0x29bc4e7406b9a7e 0x1754294408b8e52)) (q (w 0x345e20a85268bab 0x2dca691c6cb0e41 0xe4c38d4d2d876e 0xc3a69fc6c90df2) (w 0x199469f4d438742 0x35261ab871c9a7f 0x1c624b1c9631079 0x35240a84d598cba))) (q (q (w 0x358e37c86c11a93 0x35b61f783e91675 0xfbc1f686ef1111 0x5dc01381309adf) (w 0x1b0452e402781d6 0x35ce03589cb1ae3 0x1b546bac6f91979 0x35cc1ab8b3902a6)) (q (w 0x1ac4e589c51ac6 0x195c4dd4d638ada 0x35de3a888649ae7 0x14d26bcc4cb0a75) (w 0x32fa6bdc3ed07d6 0x1f1c17b4d7d8c66 0xdb406d8d7f9112 0x36061f783ed05b2)))) (q (q (q (w 0x31436085590a49 0x1bbc38c4d838196 0x1b046c189af1b02 0xe74140833712c2) (w 0xd5c0a088eb066e 0x217c52241419326 0x258416c892b0fb2 0x504485814f0732)) (q (w 0x33ba0a0c99306ae 0x4c437684670c3a 0x14ec06286c102d6 0x32406586d90a9a) (w 0x53c0bc8cae818b 0xcec0a089b3018a 0x25ec6b18d7106ae 0x31603589cb0ada))) (q (q (w 0x1c9a064cd1b136d 0x31406440cb899e 0x35a2062c06b1396 0x32f412d40c98c16) (w 0x25840fd8b8c8283 0xcec19b89451326 0x188c56e414f867a 0xcf44a2416b8886)) (q (w 0x34ce4e28d329a37 0x2cfe1d48b3f1479 0xcdc48589b312c2 0xcec4c9859b0b2a) (w 0x26ca6b1c3ed07d6 0x166c2ca890b167e 0x25ea59fc3ed07d6 0x1ac6b1c9cb1ac6))))) (q (q (q (q (w 0x1874376406b818a 0x2c246b440c58dae 0x360e3628cac9b03 0x32ba6c2c6270dd9) (w 0x35a443887db029e 0x26fc31a85ff128a 0x1bb20a7c97b0c3a 0x1b645c24caf8d52)) (q (w 0x361e3c087d8970b 0x26ec3028d811ad9 0xcdc5c289610d86 0x1b643764b859a36) (w 0x25ea6c0c6c11adb 0x4a5c2c14f170a 0x2b7429d84c70a1a 0x13436c854908ee))) (q (q (w 0x15143764047808e 0x1a9c6b645458db2 0x32bc29d4d6d8a9a 0x17e4026854d0db2) (w 0x2e144df844d1ada 0x53e36c806b029e 0x2a0a5c2c04d0a75 0x166c0a9835b06b2)) (q (w 0x1ac36b80110ada 0xfac68c8bb486b7 0x298468a4a8387da 0x1b044d789cf1692) (w 0x298665f83eb0d8a 0x25ec1ad89b71506 0x26da1adc14f1366 0x2ae44dd4a838abe)))) (q (q (q (w 0x335a657c395176b 0x1c8c5a44d6d8cde 0x2d146c5c85d1b13 0x36361f783e907d6) (w 0x26ec6c7c66f19a9 0x26ac19e89451b1a 0x36462ac8561135e 0xd6c4d9833712c2)) (q (w 0xbfc2ec435b829e 0x131c27580129b27 0x35126cac5b70ada 0x444e28d950ada) (w 0x2a0e0358a83136e 0x2be26a2c63314c1 0x35144d94d958c66 0x2a0e2b08a83029e))) (q (q (w 0x21bc6a2c85f1451 0x26ac68d83ed0192 0x25ec0a789b31506 0xbda0a7c35b137e) (w 0x1b3c68b435b86da 0x345e3658a989507 0x5426cbc5070a7e 0x14922b7c6fd0ade)) (q (w 0x150c6ccc6cb01de 0xde417b4d9b8a0e 0x258469c8cae9b3b 0x15f4045894511d6) (w 0x2a1c5178c1f0672 0x32ba6cfc729139e 0x15f44a288eb0c1e 0x1ca44e78c1f0672)))))) (q (q (q (q (q (w 0x14ec22289aa983f 0x1c7438f86a91a5e 0x23aa602c115180a 0xd7c1ca82d91a3e) (w 0x21840458c0512c2 0x224c3748c1f105a 0x1ca44e786f91b3e 0x532602c6dd07da)) (q (w 0x1242b68d511596 0x141c2d185430a76 0x4436e8c05135e 0x18044df414d822a) (w 0x1ac0a68d3a9597 0x5364bd814f1396 0x1cbc4c98d9f17b9 0x14c25eec3ed07d6))) (q (q (w 0x307e4488c058e46 0x32be4e58bdd1365 0x307e1f683eb183d 0x33f4697c56d1a91) (w 0x264c4e786cb0df2 0x26bc008872f0e52 0x354630986e89a93 0x1ac0a68caf1a91)) (q (w 0x5420a6c14f1396 0x34ba0a8c3570ada 0x1ac00886cb0ade 0x1c74008815086af) (w 0x15bc06d89610d9a 0x29c44d788eb0022 0xfa41f58357135e 0x2cfc4b0415180d6)))) (q (q (q (w 0x26dc0a886f915aa 0x2ed21abc97b029a 0xce437489450c1e 0xd5c4c98395183e) (w 0x5460a8814f1396 0xc3a1abc6b50e39 0x1c7a2b6c1811b0e 0x16544d9456f97a6)) (q (w 0x5460a689b702a2 0x29c60a789cb1a82 0x184c3748c6d1aa5 0x14c0318945176b) (w 0x3bc1bc88ea80c7 0x25844d782d905ee 0x4c406783310a36 0x26ca5e9c3e907da))) (q (q (w 0x307e07d81151af6 0x1c8c60f8d6117a5 0x224c4488751150e 0x70430986e9113a) (w 0x307e16c8d9c97a7 0x18e0318bd31a41 0x27142db84e71359 0x18c4d5855d0382)) (q (w 0x5444e78a711326 0x272c035814d136e 0x26aa031c97b029e 0x1ae6b0855d1a96) (w 0x1ba40a6cd891121 0x26bc2a389b307d6 0x1f1c17a414f8aa6 0x176438c81cd1ade))))) (q (q (q (q (w 0x2ae4364865706be 0x17fc6a0815185b2 0x26ec30389bf0b7e 0x1ac4c9814f0c1a) (w 0x1ae4bd855d1356 0x2514035833512c1 0x15744d5814f0c26 0x704395899280d7)) (q (w 0x340c150868a829f 0x273c55c8657072e 0x29c64e284f1029e 0x29c44d5805b1769) (w 0xcd44a281bf1196 0x2ed637c8ce094e3 0x13942c780131a65 0x2f4e4e285b709d6))) (q (q (w 0x31b607984150a45 0x29c60358a7117a5 0x134c46581bf0b6d 0x26ac6a98cd100b6) (w 0x3244378b5d1197 0x18ac4df89ab128a 0x29c42ff86150c52 0x26ca437c06b12f6)) (q (w 0x242c4c9859516e2 0x1f6c2db81b10382 0x29c66b481fb10e2 0xa7414f8bcb0bed) (w 0x19bc13c869305aa 0x2f4e0e081bf0db6 0x251453889bf0b6e 0x32be63c8d6894e3)))) (q (q (q (w 0x242e52281b11215 0x26d422289b31a52 0x26fc3008caf128a 0xc0c4e74a4597d6) (w 0xb3c16089930e56 0x331c2e84303938a 0x340c349864d0be6 0x18dc27883ef07d2)) (q (w 0x29144da830319ba 0x242c41a8a2f0a5a 0x1ba22e8c4f10b6e 0x17444a285f38c1e) (w 0x16dc48587231122 0xd0412d45d189e2 0x1e2416482c10e82 0x19a414981dd0d1e))) (q (q (w 0x17a42f6864d04d6 0x28bc58385cf0b96 0x18dc37488931122 0x26fc3008caf128a) (w 0xfac2e889b3192a 0x144e18929138a 0x13c417683ef07d2 0x1a3e28585248ba3)) (q (w 0x1a52485c6d3182a 0x242c21384b30606 0xac278806707ce 0x21bc4dd85d108da) (w 0x29c2015c97b00d6 0x11b401589450c1e 0x13c443789bb0ba2 0x2f4a015c97b00d6))))))))) (q (q (q (q (q (q (q (q (w 0x183c65789bf0c3e 0x11e2033c4f1128a 0xac033863700ea 0x1ac4bd84f10b6e) (w 0x1952015c86f1376 0x11f43c78879029e 0x19c46581dc80cf 0x334413584d30b6e)) (q (w 0x28bc5ae85cf0b96 0x183437488931136 0x21bc4dd802b1356 0x1ac1f783e9000a) (w 0x4c6a3400585da 0x19e32b8c988057 0x1a42015c9c50055 0x33c098414f853e))) (q (q (w 0xc0e2858a8284d7 0x146a236c1b902e5 0x1b2c67e447d9a3a 0x2cfc0e089928ba3) (w 0x165c01584eb0b6e 0x144b0806b0b1e 0x110c2fd400592f6 0x3244df402b8dc2)) (q (w 0x18cc30e89ab00d7 0x160028d628193 0x2a52437c36f05e9 0x11c2fc48cb8a1e) (w 0x188c22186d9054e 0x1439689b6808f 0x1b6437686c1139e 0x242e68885490c66)))) (q (q (q (w 0x144db856114c1 0x242e48589b30c66 0x344a494c5611b29 0x3244348a2f168a) (w 0xfbc48589ab12f6 0x189c4dd8635128a 0x3bc65640c987d2 0x36344dd49c38d8a)) (q (w 0x1bb44d786c3148b 0x251419b89611716 0x242c4d580c9067a 0x2bc45a24a618daa) (w 0x1b0c4e789bb1a2a 0x170437689af0d82 0x251453089b30db2 0x32419b833d12c2))) (q (q (w 0x144db83ef07d2 0x2582064c90b1356 0x26ac36386c3148a 0x26bc2a689b31216) (w 0x1aa363c0c90ab2 0x34544138d91160e 0x15644d7890b1356 0x144db854d1366)) (q (w 0xcdc4b0897b0192 0x1c64359815080d7 0x26ec03589cf0cae 0x26ac19b89611b1a) (w 0x26cc2ac89af1216 0x1b1c4bd80c90a9a 0x26fc41c8a2880d7 0xfb4035861d1a32))))) (q (q (q (q (w 0x15344d9890b1356 0x1ae68d897b0192 0x32627780890175 0x34f20a8c3991571) (w 0x1b1e03589cb000a 0x35d2485c4e30d25 0x86431d49ab8dba 0x298656586e8948b)) (q (w 0x29c60db80ed02e5 0x353a565c55718d9 0x2bc603589cb000a 0x2bc45ee8b11135d) (w 0x1ac4e58005136e 0xfa430085ca967f 0x19345178d7307de 0x1b6c5208835137e))) (q (q (w 0x347c39389af0a62 0x225c47583bd0cee 0xb6459f835f072a 0x264c04586f912c2) (w 0xfb44e283eb0e5e 0x1ac4e58005136e 0x34ea045caf112f6 0x28bc69c89450672)) (q (w 0x1ac4e58005136e 0x1cbc696899292f7 0x2bc400289b7138a 0x26cc370806b1396) (w 0x2bc432f866f0116 0x272c4bd889314c2 0x1b7465b497b80d6 0x225c1c983b70df2)))) (q (q (q (w 0x2714397871f1326 0x1ac4e58005136e 0x26fe04589b315e2 0x150c567497b92f6) (w 0xcd44a249c581e6 0x258454388930be6 0x1ae03589cb12f6 0xe643638a711325)) (q (w 0x25ec4b08af100c6 0x15f40358cc280c7 0x27144d7806311d6 0x26ec4bd89610d9a) (w 0x26cc5788005136e 0x195c4df40058116 0x175a002c00515e2 0x357c2eb40638d72))) (q (q (w 0x1ae35486b90bba 0x176a045c0e50605 0x1b2454543038cb6 0x23ae3648bb48d8f) (w 0x14824bdcc610b95 0x35744e549bf8d96 0x25841948945065a 0x273a530c005063e)) (q (w 0xc944c9872b11d6 0x26ec002832d1396 0x7b2530ca611377 0x183c4dd4a7184fa) (w 0xca44e5894514c2 0xc6a4ddc005065a 0x32d2530c6df078e 0x1a32545c48b09ca)))))) (q (q (q (q (q (w 0x2b3e32b8bc517d2 0x214a578ca3b0621 0x27b4009800f002a 0xe8c05e87d0967f) (w 0x2ed61868ccb0622 0x2ce433982c10d19 0x1241524bd38e3e 0x13362378479099a)) (q (w 0x117a5eec6db0be9 0x2fa65b5842f043a 0x17ea5f5c6e118d5 0x305633785fb8db6) (w 0x7b253ac55114e9 0x1d4c13d8c618066 0x2ae438c86b30bb2 0xe644744c6b8cae))) (q (q (w 0x251e2df894698db 0x67e0cf8197117d 0x325606a80dd0e8d 0x138627084e70025) (w 0xc3a273caf719bd 0xd4c12d4c999476 0x32b638e87190502 0x336a457c8af05ed)) (q (w 0xbf416c82dd004a 0x251a657c51505ee 0x1a9c54c49478c36 0x30640ef4a998d72) (w 0x1ea43a1878b0212 0x9541cf478b8f5a 0x10429a439f849e 0x22443ed87230622)))) (q (q (q (w 0x10ea65ac109113a 0x7244374cc38976 0x217c516486f838a 0x28f40838cc78fb2) (w 0x336e3db881c99a3 0x24ca66fc4290a6d 0x18cc4964ce18e5a 0x71c21785ec99fb)) (q (w 0x45c29d4d118396 0x345639589269a27 0x71468cc3ff0b9d 0x1cac49d4d1b8396) (w 0x34b639789269a43 0x24f2697c64d1839 0x19342e64d339a2a 0x24f433b84e69a73))) (q (q (w 0x249c12789390e56 0x34ee190893b063a 0x2e627a81bf0171 0x24e41c083971a65) (w 0xe0669d83211276 0x26b400a800f1041 0x1cac536893c9a67 0x31541c083211276)) (q (w 0xe0632e8a9c8643 0x24d262ac6e1054d 0x183c49689371aae 0x17fc49086130c12) (w 0x34f636689c49a77 0x33f2693ca351a4d 0xc4267ec5ff1a22 0x7240e386e91a16))))) (q (q (q (q (w 0x4c00a88209a17 0x13d42db4d41801e 0x23046a4c1bf1a8f 0x23066298bff0576) (w 0x7a4339806704b5 0x195c2ec868b05fe 0x24dc49a84f10b7e 0x184c304860f125a)) (q (w 0x248449388c10bfe 0xcdc19a83311276 0x240217fc6cd1272 0x342c08388c18b36) (w 0x24b419a89210c26 0x24c419089250aba 0xbfc2af893b0a8e 0xc865ab853285ff))) (q (q (w 0x2dca0f4c1e91699 0x2d5e3378b4d8db6 0xbfc49983311a59 0x342217fc3371276) (w 0x33f449b4c538742 0x13ec3ee4cfd8c3a 0x249a696c1cb0392 0x15ec5214d4b8e5a)) (q (w 0x24f419b8d209487 0xcc449342ff85fe 0x133c00942ff85fe 0x32761048c9c9a43) (w 0x1ba26a7c66f0ccd 0xde44704d538c12 0x72406780ef05f6 0xbee17f8923038a)))) (q (q (q (w 0x173c2e6864f0811 0x355e0e581c50006 0x3576307833b1275 0x35746b0c3391241) (w 0x3843b487fd1aae 0xdbc1bc892705f2 0x71400380030392 0x2b7c51782ff1246)) (q (w 0x155c541893505ea 0x248c0e281c9125a 0x24bc56f82fb05fe 0x2ffc02d82be85f7) (w 0x1ba444e87a3186e 0xce449d89210c26 0x249c12382430676 0xde407087690f82))) (q (q (w 0xbec43782f905ea 0x2b7c0e280070006 0xbfc49187dd09f2 0x242a001c1c90396) (w 0x1c2417a40078cea 0x248c0e281c90487 0xe56f800305fe 0x1cb4123c59b1265)) (q (w 0x1da667e8cbe85f7 0x41c48082fb124d 0xc3ea89250622 0x4c217dc1c9038e) (w 0x196c0f680f10052 0x1b3c20a8b230bae 0x24dc49a85570b7e 0x184c304860f125a))))))) (q (q (q (q (q (q (w 0x248449d86e90bfe 0xbec19c833b035e 0xc4408380fb1202 0xbfc0e481c7124a) (w 0xc44987d5125e 0xc9468a893a8007 0x2492001c003065a 0xcec6a542fb8622)) (q (w 0x249c5c688c08f83 0x71c3e089330676 0x346a3e0c2ff1246 0x24d449b8b6b1612) (w 0x18cc313861d125a 0x91a3fec5ff038e 0xc4408389010e52 0x7240e387c11276))) (q (q (w 0x2b7c1218d2c8f83 0x7140e487c10faa 0xe00182ff1246 0x1cac121c325124d) (w 0x24ea3e0c003124a 0xc49287c1065a 0x1f0667189348007 0x1f02437c6ef127a)) (q (w 0x314c49247c18c1e 0x23840db832507ca 0xd7c1ea80db124e 0x2ffc17a82f9055a) (w 0x1ba444e87a30ea2 0xc49e81c50f82 0x72444486ef146a 0x13ec17f89230396)))) (q (q (q (w 0x24941e88b369183 0x71c19c8329124e 0xbd4485c2ff1246 0x724374889d0ea2) (w 0x2c8e17f8923038a 0x24b4559c55d1565 0x15745d54c538c1a 0x21bc306892d00ea)) (q (w 0x21be2ff851b07f2 0x24dc49a865717a5 0x2acc49686070c1a 0x21bc06d88e10372) (w 0xce4493872f1266 0x23044908b230bfe 0x28d4001893d1272 0x248c0e581c91112))) (q (q (w 0x2c12437c4fb05fe 0x2f1421348c186be 0x14440bb802f096a 0x21be437893a896b) (w 0xce449086f90f81 0x6e462989348f83 0x1cbc49986f9178a 0x2c8c3e089269647)) (q (w 0x1ba406d835f11c2 0x1f1c44882f905ea 0x24f40e281c910de 0x24ec17f89230006) (w 0x183c5e289348f83 0x21bc485892090df 0x72417a86e906be 0x21be17f8923038a))))) (q (q (q (q (w 0x1d4444488930dde 0x20c44138a870fb6 0x72c0e4893b0f82 0x1f0627d8003127a) (w 0x242e4968d1b1269 0x34245ff83cf05e9 0x21c43ed87a30ea2 0x7140e4860b1a22)) (q (w 0xbd2591c2ff1246 0x248c0e281c91592 0x28bc68d4c5385fe 0x342449a87d50c22) (w 0x2d5c33783a119aa 0x15844968b23126e 0x249c49087fd197e 0x1f04360833b067a))) (q (q (w 0x24923fec003127a 0x1f063e087fd065a 0x2e2a3fec33b124d 0x2c8e3e0892f0daa) (w 0x348c67ec6b50a51 0x2d4e0678b529a23 0xd7c32683f91a21 0xbd460e85cf019e)) (q (w 0x21a43a88a2f05f2 0x24d449b8b6b10e2 0x18e43178625125a 0x72c0e281c9038e) (w 0x24bc36582ff1246 0x17fc001893d0f82 0x6bc49346259646 0xf3c06789010262)))) (q (q (q (w 0xbd407d810700a6 0xc4461b8bff05f2 0x1f6c3d187511a12 0x248c0e281c9038e) (w 0xcb449285ff05fe 0x156431289211646 0x1da2312c7c1125e 0x1564001893d0d96)) (q (w 0x189443887c1125e 0x18be56f8c448c4b 0x18bc49d463985ea 0xd7c52e47698c4a) (w 0x7143b482f51647 0x24f43e0892f0d96 0x72417f89230006 0x24ec39782468ed3))) (q (q (w 0xc4408389010c4a 0x225a123c1c9038e 0x2b3c5e28c1d8cee 0x17fc567c9390df2) (w 0x24f412389270ed2 0x35745ff47698006 0xce41f28921055a 0x1e8c3a882f506be)) (q (w 0xbfc49181c50392 0x2d5c49b4d11835e 0x227437486011a2b 0x249c3b489351a22) (w 0x24ec001893d048e 0x240468483a10c4a 0x7240e38311020e 0x1da603a8130848f)))))) (q (q (q (q (q (w 0x1b2c2a983570a49 0x18041db8d1486af 0x2b3c54e89350cbe 0x1cbc37489270bfe) (w 0x33c1af83571266 0x2b7c4488ab505ea 0x72412387d5146a 0x24bc36581c51272)) (q (w 0x24ec001893d0f82 0x91e17f89230c4a 0x91c492872f0485 0x16da121c6251276) (w 0x24060e08625898e 0xdb425989270026 0x1bec41088e1137e 0x3c407780e50d6a))) (q (q (w 0xd7c1ab871f0e3a 0x1b2c17f89231272 0x24e469943578aa6 0x139c267865d0b1e) (w 0x24e452e8a410502 0x24f412189330d96 0x24943e0892f0006 0x153c2db4003848e)) (q (w 0x1bac6b6424389e2 0x18746b642478d4e 0xc2ca89308f83 0x3386360893d19c2) (w 0x24c2688c6111a35 0x242a68ac0030a9a 0x1bb42ff86270c66 0x1b643e688611a2a)))) (q (q (q (w 0x242e67080031262 0x1e8c59b83cf17fd 0x24b468888650fb6 0x189c3198925126a) (w 0x1534376832d0bfe 0x7240e3890b05ea 0xc49886d9038a 0x248c19e892119c2)) (q (w 0x11642f643cf85fe 0x1e8443082250b9e 0x71c3e387cd160e 0xbe2485c1cb038a) (w 0x24b449b890b16ee 0x189c319861d126a 0x7140e485c10bfe 0x141c67082ff1246))) (q (q (w 0x24c41e7892f0a82 0x18d42e0490b8006 0x24bc485892119c3 0x1ff40018931079e) (w 0x1ff62ca8932879f 0x24ec00189310e5e 0x300c2f9490b879e 0x1244908d3b186e)) (q (w 0x4c419c832500a6 0x24ec00189310a76 0xce469d4c03879e 0x45c08a89251a16) (w 0xc4988c0301f6 0x249c0db83cf1276 0x33c06d88e11216 0x248c0e281c905f2))))) (q (q (q (q (w 0x24d435486a305fe 0x300e365892f0d92 0x346a61bc9391a81 0x342e1e7893b0c1a) (w 0x34461e786e91275 0x34443008c5f126d 0xf3c49d80031262 0x3ec08b82fa9a23)) (q (w 0x342c688892c85f7 0x1f3456f88611126 0x1b2449a86a71806 0x11d2601c6cb125e) (w 0x232a688c41900da 0x143469048cb8222 0x4545e48a9515ba 0x17d468888cb1042))) (q (q (w 0x24e437085bf0886 0xbea286c0031262 0xc49881c9038e 0x24d4286892c85f7) (w 0xf3c49d860f0c26 0x4c41ef8b568a1b 0x1f5c3d0822500a6 0x2d5a1efc1c5038e)) (q (w 0xf7c68488218742 0x33c4108a8087bf 0x7140e3850d07be 0xc9449282ff1246) (w 0xe0461b43df9ac2 0x19dc33a859d112e 0xc498893916e6 0x24c41d086dd0a1b)))) (q (q (q (w 0x34bc3464a818006 0x17ac1568669159e 0x28bc3d0886d17fe 0x2a0459b87d50fae) (w 0x24dc19c89210c12 0x71c192892507be 0x248c1e7893b0396 0xb520e3cc0305fe)) (q (w 0x242c49341cb84ee 0x308428641c7838e 0x24e439789270dba 0xf3c49d80031262) (w 0x238466c846c87bf 0x314c06d86fd0df6 0xf7c4998357125e 0xbe417a80cf06be))) (q (q (w 0x44c17d87d515be 0x7140e48c03038e 0xbfc49180031262 0x1d44449886e838f) (w 0x342c4328a2f0fb6 0x249c56786f9126a 0x24cc1e7893b0e5e 0x24b42a1892f0a8e)) (q (w 0xc49881c70a96 0xbee0198420838f 0xd5e32f866f09cd 0x11b632e84eb0d29) (w 0x72406d862f05f1 0x248c1e7893b038a 0xe5457241c585fe 0xedc33b8b728393)))))))) (q (q (q (q (q (q (q (w 0x1b7449c8393112e 0x24ba17fc0031262 0xbfc1ef86cb038a 0x168461b81c911c2) (w 0x24c439789270b3a 0x17fc1e7893b0006 0x24c43fe893d038e 0x1b3c3f441c58006)) (q (w 0x71e29281770a46 0xf3c49d87290ff9 0xe0018931038a 0x126a0e2c3ef0f85) (w 0xfbc2de42ff87de 0xf7e3608a9c879f 0x2712045c5570115 0x153c54c43ef8da6))) (q (q (w 0x14362a588ca8937 0x2f7a2dec55d1149 0x180441946d38c02 0x6ce16981b28f87) (w 0x19a0b5c54902d5 0x1b9468240678d92 0x1ff62ae88ec8fd3 0x30a437c6211939)) (q (w 0x63c44f40c381a2 0x22963008c40913f 0x2a2a008c01119dd 0x1b6c64948cb892a) (w 0x11629f804491c3 0x2742476c6c318d5 0x1b34650490b81b2 0x248e3108bd29243)))) (q (q (q (w 0x2382492c60517f9 0x160c3a448e18922 0x23b631388ec8e93 0x249e304860f1419) (w 0x24b62b885790911 0x1752497c5bb1675 0x1c7438f8c590d6a 0x318a2eac0f70732)) (q (w 0x1a4c33c8931802a 0x108c11c823508d2 0x96c01984b303de 0x1bec13f85250a52) (w 0x1c7c32586b50dfa 0x3dc1cc8ad518b2 0x2f0c67940f78d96 0x18046ad892e846b))) (q (q (w 0x228c46088a08473 0x18343748893145e 0x1ba45fc88928cf3 0x2f461c87d09267) (w 0xbe417a82890686 0x1d4459b83110446 0x7ec16c87db0f46 0x98417a47d18006)) (q (w 0x1e8c3a887d10446 0x88a3e8c1fb05b2 0x181461d82970e7e 0x1d0a39fc92503f6) (w 0xc440118c39017a 0x28bc51a82f90b9e 0xb643ce879b15be 0x7542dd8305000a))))) (q (q (q (q (w 0x24d600181fb0c0a 0x1d443e8801b05f1 0x1f46182800505b2 0x102437884ff0d41) (w 0x11642538c2b0e86 0x173c2e689b9003e 0x88c01c87d110ca 0x1ffc4398935044a)) (q (w 0xc1400287ad0e82 0x7ec30285ed1922 0x75416c873f0b76 0x1cfe00189250c7e) (w 0x141637a85050d41 0x1bcc2048b2d0d41 0x129c40d8c270ff6 0x13f45f844098006))) (q (q (w 0x1bd428286a10e6e 0x129c132873f0812 0x21942e785cd08b2 0x324418280050fa2) (w 0xe411189250c7e 0x7ec30285ed044a 0x19b2204c0030b76 0xbfc444450590fe)) (q (w 0x21fe0ed82f88ff7 0x54a49ac00319e9 0x5d40bb800d035a 0x2b52006cbf703de) (w 0x2e945b541538df6 0x21845f485ce82eb 0x209c4168b071022 0x6b62dd84fb16be)))) (q (q (q (w 0x2bc20f7c4b30e3d 0x16da408ca350e46 0x3254496493789e6 0x24e60018b5f0a36) (w 0x24ee17c8d770b9d 0xd0e1a183450619 0xa341448b2f0bd5 0x26e621785e8927b)) (q (w 0x26145018925129d 0x26e62dd89b8938b 0x1afa4e8ca1118d1 0x2742540c6f90dbe) (w 0x165c38c865d0b1e 0xc7c4c84a8b8df2 0x11d254cc977152b 0x10bc29a4acf8c3e))) (q (q (w 0x12242b9851695bb 0x404170831095e3 0x1cdc3b380de965f 0x97c0f040df8006) (w 0x2e9640888909677 0x34a45164bc38be6 0x2f7e33e85fa97a7 0x237a5f4c19b11b5)) (q (w 0x22f25f8c8bf0336 0x22f65f88191032a 0x1b6c2fe8647173d 0x3c00a888c973f) (w 0x37a446c8d90026 0x26fa5f8c1010212 0x28bc3e24bfd8a7a 0x300e404843a97ff)))))) (q (q (q (q (q (w 0x2e7204ac0030129 0xc5eb4b9d8006 0x2fee0018bfa97af 0x2239bc0030e6d) (w 0xc39d40098006 0x2cb60018b2c8e77 0x1cf23a3c0030e8d 0xc3a1473d8006)) (q (w 0x1eb600187ac8e87 0x1eba54bc003152d 0xc3d447af8006 0x1d0600187408f53) (w 0x271a3b2c0030ec9 0xc62149c78006 0x2af60018abc9843 0x1eea61bc00318fd))) (q (q (w 0xc61647bb8006 0x31060018c5a985b 0x2ed2126c0030499 0xc6574bb58006) (w 0x22be00188ae9887 0x1e2a629c0031929 0x150c4fe40038006 0x15344f1478b8ab2)) (q (w 0x318e3a187ac98b7 0x316a634c09b0305 0x253262dc6e70f16 0x1952635c9f503aa) (w 0x16ec49785cd094e 0xa646274c7f83aa 0x1d0c39e87ad0eea 0x1d5639b8754989f)))) (q (q (q (w 0x77e0ef87430f19 0x80e3d487950405 0x1f74610856719b5 0x4c4434c21950e) (w 0x32465038015001e 0x324e32e84e90d15 0x30da64ac7470911 0x10ac22e4c9d8746)) (q (w 0x1a742f54ca189aa 0x22443ed8b070622 0x195c34a4caf913a 0x75417c4cd989e2) (w 0x2dca677c2d919b7 0x1adc58a4c1d983a 0x2dcc3518718962b 0x151c2db4cf38df2))) (q (q (w 0xa040bb4cf58382 0x2d942fd42838506 0xb0c04280b29a0b 0x314c17f42c380d2) (w 0x2a8a684c42f0862 0x9541ce4aa38e76 0x2f406f4255849e 0x342e1b68d4c81bf)) (q (w 0x34c688c3fb1929 0x13ec5cc851701b2 0x148a68ac4310856 0x105e20b80f10aae) (w 0x1aee35986bb06b9 0x17f268dc69d1689 0xb3c4ab420b8416 0x1d4454388b09a43))))) (q (q (q (q (w 0x1a2a458c89d1126 0x34a6322864709e2 0x12442eb82fb0bb1 0x17f217dc6490c8a) (w 0x1ca45124d2d83e6 0x19143258d229a5f 0x34ce6938a3c9a47 0x8a269dc6150bed)) (q (w 0x201c21d4d4183aa 0x2d6c44e4d4b9036 0x1b3438d4b5b8be6 0x28926a6c6450c96) (w 0x7ec59b4d239a46 0x34863048d209aaf 0x31826adc6450e3d 0x189c3a985d90666))) (q (q (w 0x192432282530d86 0x192c38c8d2e8667 0x124424a8c910c8a 0x7345d34d2f8932) (w 0x1e8c5ae822908c6 0x19146a8889d1136 0x288402d84db0c92 0x34ba5d3c41513ba)) (q (w 0x263217dc2fb1a52 0x1e8c11381fb064a 0x277402d86e9113a 0x22344ab82fb0c52) (w 0xbee2488499092a 0x7344ee805b18dd 0xab42eb85df0c52 0xb4c44686490c8a)))) (q (q (q (w 0x28842488499092a 0x1fa408c87ea98df 0x10bc4c68c830a7a 0x89c22f81fb0852) (w 0x227444d87a316ba 0x126424a84910dd2 0x107c50389dd00b6 0x31bc1fc8ba7082a)) (q (w 0x22344ab82ad05f6 0x124424c849505a6 0x4661998a211a42 0x1a8c323864b0e4d) (w 0x46650883dd0232 0x25ca17dc6d50e4d 0xab45ad81d50662 0x1c9c36f898d03f6))) (q (q (w 0xbec51089570c0a 0x464325864707ba 0xcce0fd82268233 0x95c5128ba31a99) (w 0x46616781188fd3 0x300a3f5c6db0e4d 0x7544b94ba78e8e 0x192c36087189807)) (q (w 0x192c3f54c6f8c8a 0x46450c83dd0c8e 0x274402d8d408233 0x17fc30f861513ba) (w 0xf7624c84950922 0x12462ec8c610bad 0xfca690c1010a65 0x13d43454d2f81ca))))))) (q (q (q (q (q (q (w 0x19243238cd69a9b 0x19143238d4c9abb 0x95c12982d51a9b 0x1cbc5034d618232) (w 0x26946ae8a211ac2 0x1cbc4d24d5d8232 0x281a6b1c1191ac3 0x18745108d630b2a)) (q (w 0xc7c4b94d699aba 0xdbc6914d6d83aa 0x1a7c2984d2386be 0xc7c4b98d2305ea) (w 0x2d244f6831f1806 0x255c08c89a50852 0x2892601c9fb1422 0x35b41114d238e56))) (q (q (w 0x1c8c60185fd03e6 0x227444887a30ea2 0x191c3718d690dd2 0x17fc4ab82ad0c92) (w 0x187451086151422 0x166c5034c039aba 0x192c3f5872f0796 0x300c4d282590c8e)) (q (w 0x4646ae861d1442 0x35763108c0384ae 0x191432586cb0e31 0x35b63978a209ad3) (w 0x2ff26b7c22d0bed 0x1b6c2fb4bfd8a0e 0x191c0278d5d1ae7 0x35746b74d7b8c92)))) (q (q (q (w 0x1b8460186490c8e 0x35be24a8d7b089e 0x192432386e30415 0x191c6ae85fa8417) (w 0x35741188bdc9abb 0x8c660186490c8e 0x187c6b9822d1805 0x192432382311ade)) (q (w 0x99c13785cc845b 0x1ba40a689ec8463 0x10bc2ca89fb1ad2 0x2774303859513f6) (w 0x1cbc5128a071a52 0x286408c89a50e56 0x1cb44d2414d845a 0x28846378a250232))) (q (q (w 0xcac1e54c03829a 0x300c50387270b36 0x96412b86470c96 0x53451086d50232) (w 0xb6c16e8bfa8657 0x34a61ff892e9807 0x2ea26aec1d30451 0x1d5402e4ba9885e)) (q (w 0x10dc0848bbc8eab 0x168c5d489fa977b 0x95c4c683cb03f6 0x2864305811904b2) (w 0x35be5838723045a 0x2884637872d1449 0xb546a68a07029a 0x269412b82530656))))) (q (q (q (q (w 0xcdc4b9414d8232 0x7ec3cd822303aa 0xab4196898d1ade 0x1c9c2ff822d1432) (w 0x1b540a686271422 0x2ea2195c6470c96 0x1b7c4fd898d03f6 0x191c32587270dba)) (q (w 0x26941958d6c98df 0x2ebc6b6432b8232 0x53408c89a50656 0x358c31a8a208657) (w 0xcae0a6832b12ae 0x246a5d7c62b0299 0x1b7c2cd898d0752 0x191c32583a10e4e))) (q (q (w 0x246c083874c9a9b 0x1c9c36f859b131a 0x16544fd86470c96 0x30ce619830c9ac7) (w 0x227444887db160e 0x28644c681fb0dd2 0x4644d28d4d045a 0x1b3c18b86be9a9b)) (q (w 0x14c427c84fb13da 0x354218bc6490c96 0x1b7c18b87231122 0x27ec6b1842f1a9a) (w 0x27741168a190b2a 0x17fc5d789570c52 0xc5e1958a07029a 0x26943228a411a45)))) (q (q (q (w 0x3ec1354baf8232 0x9ae27d8a2d0a32 0x18ec6a6c1bf1565 0x8b412b825305aa) (w 0x2d226b1c6e70232 0x27b431b89dd085e 0x1ba44488723175e 0x27ec0a685ff1ac6)) (q (w 0x28641958a070b2a 0xf2a0a6c317045a 0x1b54393859b065a 0xcac503814d1442) (w 0x96412b86470c96 0xdbc5e341198232 0x536322864b06be 0x8b629d8ce70261))) (q (q (w 0x284212bcbfb0445 0x2e1218bc9dd0c52 0x2c1c5d4432b809e 0x182c0d64b858e46) (w 0x2d0443388329753 0x192c1d082fa975f 0x191c34642fb8c8e 0xbf25e3c1190c8a)) (q (w 0x13ec28b4d63839a 0x172c5b4845c9adf 0x1914325871896d3 0x35ee53f82f49ae7) (w 0x7540a682d91aae 0x361e0ea82f4829b 0xb646bdc1d51af5 0x25cc17d814c9b1b)))))) (q (q (q (q (q (w 0xcb419b89a5131a 0x255c50c8a110676 0x1bac31a861d0c4e 0xffc28d414d978e) (w 0x192c36f8b6e85f7 0xb6c17a46eb8c8e 0x36465fd85ec96df 0x8a26cac743186d)) (q (w 0x137a6cec1d1056a 0x101c2e744df9046 0x10dc369482383ae 0x7e439e4d9f83fa) (w 0x1b743934da18f52 0x169a6d1c6470c96 0x191c3258727078e 0xf1e36f8499092a))) (q (q (w 0xf74230842f1431 0x277446c82bb00b6 0x1a4426984f109ea 0x46432286470d1a) (w 0x348c3668d7287bb 0x12564d2814d1442 0x125224cc5b10d21 0x191c24c44958662)) (q (w 0x126650381190c8a 0xe841df8a3d1235 0x236603a89b48b63 0x82c50c842f13ba) (w 0x14c421483dd12ae 0x226c3d1872316ba 0x13ec374889d1122 0x5345108d6913da)))) (q (q (q (w 0x28844b989a51a46 0x166c48d420b829a 0x1ba444e87db1256 0x263416c814d1442) (w 0x25cc50389a50416 0xc42105c499092a 0x286448d81fb020e 0x192c2d887eb0b36)) (q (w 0x1bac4c682d90c8e 0xf760a68a211a4e 0x82c1ee833912ad 0x82e503849512e6) (w 0x281c105859513f5 0xf762ff8bc68417 0x1a5c2f5420b8416 0x14b42d483c68933))) (q (q (w 0x337c5cf43c78416 0x96412981f30616 0x28ec49542538c92 0x35841054259820e) (w 0x2862324c14d1442 0x28ec18781fb04a6 0x22743ed81071022 0x1fa2129c8910e46)) (q (w 0x28844b986490e52 0x1cf2375c20b029a 0x75418b47e98212 0xd7c50c82f518de) (w 0x6bc60d87eb0d1a 0x1914323864b0b62 0x1d443ed82d90232 0x22445838723113a))))) (q (q (q (q (w 0x1ba44ab82531236 0x26340a68a210dd6 0x5346b64253878e 0x1a8c38d43178416) (w 0x94e1298648878f 0x94c18b83391349 0xc5e1008bbc84a7 0x16c614782970bd5)) (q (w 0xbd411182d718f5 0xbd2325c7510f46 0x368a375cb370436 0x94e12989fb0742) (w 0x28640ea86151421 0x1f6c3a88d5705ea 0x26343468c4705b2 0x4643228647064a))) (q (q (w 0x12544b982530c92 0xce44ab814d1442 0x21d432a41198c92 0x172c24ac73d04a7) (w 0x1ca46ad8a248c8b 0x288408c835f0416 0x1f441124119829a 0x2a120a6c1d50b76)) (q (w 0x191e5af820b87fe 0x19261d081f3166d 0x4623e8c0dd0e79 0x104113411987ba) (w 0x37a1eec43b0072 0x13ec5e98531007e 0x26ec37488910e46 0x6c0eb82289237)))) (q (q (q (w 0x25ce49a851692af 0x145a1a6c34d0f71 0x22224c6c40518ba 0x92e321824b0f62) (w 0x20cc36984c10cd9 0x221461588a50436 0x2bc2369cc3b10f2 0x29723d8c8010816)) (q (w 0x159c44449a58732 0x30bc10e8832936b 0x120c2c549dd8c7e 0x202442383dd13db) (w 0x27ee2cd891e87bb 0x3252503c6410495 0x7ec4928b2f0c7e 0x28661c78c6c9423))) (q (q (w 0xd3634c834d05c5 0x2674510c59b1211 0xd261a482e2944b 0x8941148287040d) (w 0x2bc60208224950b 0x2ef64c3815111cd 0x7841138241040d 0xf625e3ca851676)) (q (w 0x9141208267076a 0x22221dacb3b03c2 0x1e345e34c47903a 0x317639d87430f26) (w 0x7ec1998b3b0449 0x31b63a18ba70f1a 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317776298909169624835092882556359134184931999748),(2,1491011),(3,127557242003632),(4,1805979735667294212),(6,37887561961829607508515083702670434452),(7,1053962173398220933),(8,75264118746180302954217619),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,7969840204543939494021),(21,8781695141207319584934),(24,1098997070630109317),(34,9150553451591300604024),(35,616564870247980526487073112232),(37,113260906135695),(40,64987179143083960426365063),(49,9003074085041039106244),(51,139103590383803),(53,70126147096801536703266948),(63,386605299826214757733571640212996665507844),(69,125908377215123),(72,515044718053547161499015979150),(74,47522050948155554692703369871835144196),(78,57430433512784046031290513),(90,936835043887792261),(92,1013406682913554568),(95,10404368998033204142103),(97,124824616379946375282081811),(98,136905574113496),(100,7563957791726800871560),(101,137455463948478),(111,19949194611138482535448580),(123,1139536064345972893),(124,76170185763930494244798588),(140,235),(143,963870386419851397),(157,9261373529272213880982),(160,9224480051018453057695),(166,589428548463732511108972005697780283940902),(167,1071986467646464175),(168,139103590326429),(169,139102919237789),(173,708129812284214559682131632150),(181,9187518998432538239112),(186,12581143384562709635110),(196,950370032092782724),(207,711647912471830561),(214,2109625644956638050465994297081897),(217,106115489849489),(226,222108194734179),(227,534854480019712092008292262036),(228,139101979811997),(229,7084401001952498221200),(238,10773132750418941878276),(239,247607956756593339174915981316),(240,10773348927599370608644),(244,9335097462319832539309),(247,139101979844796),(257,262460819745340580137078677510),(258,10847144907794660253702),(259,10847144912193109417990),(261,107598235323379625314820132),(278,40878426359450087458638502489129926804),(280,13134550210374361653293),(282,1035937876733272169),(284,4464575992129231691817),(289,123709353959584),(291,16712114407),(293,1022659368979730199605074624530),(294,32038895686789422668677150),(297,1783493629475127340),(298,864795044384989340),(299,3300654586388159899674493626128887334977028100),(300,12618969110134936494111),(309,846853753535581442066721988693),(313,130870204740245898366582796),(316,130857454665901),(321,1067448230181314708),(330,1396146124410445839),(333,130870278536229392593764366),(338,1035945575865442438),(339,609136625549358428175966994566),(353,579414275919322380636620177541),(369,14905230450026009223186),(371,9002857884217016221843),(381,12544240880419607224340),(383,224307217989731),(385,1044961020786090148),(394,215426352397781691466688806934),(395,108211478896886720403791879),(400,3210102794234831880214),(405,9076770979996205637767),(409,89464348038150891925479432),(417,1396149423549374502),(420,14905252968024146075666),(422,8377635449668534000235079178543122),(424,124826092160020613624643610),(427,1139541013557993655),(429,11363487112521276694548),(448,139104597156028),(449,1053948428361777309),(453,136904701436071),(454,869298644079050780),(459,1139539361270243502),(463,1135012671898681519),(474,435614272394344895560249314996095111380996),(475,128655814025388),(483,1139548161256030396),(487,213861857525859),(494,37271592431024742972193084475093835429611324121116),(495,139104932954300),(499,80273342496835),(503,14430150837),(504,108311694327940),(505,109411205955716),(506,116008275722372),(507,124804368744580),(516,59488956659663841706005026728650768388),(517,11953940561512800755716),(518,11953940565911115702276),(523,14295834757),(528,954875284611965060),(529,1026932878649892996),(530,1026937276696404100),(531,1026937276964839556),(540,12027664488512367419398),(541,12027736546106405347334),(542,12027736550504854511622),(551,963883583378350214),(552,1035941177416278150),(553,15436906723),(566,1139538264174731440),(574,25692699239116721896177684),(580,15053020595190753755202),(582,112709740839044),(583,1139531116745236680),(584,604186074354943536044875022504),(585,113809252466820),(586,307042075775561167789715668996),(587,120406322233476),(588,13208422760010325221414),(589,1022440824767094985),(598,126035128835749417312296977),(602,626473225010992263165352509525),(606,13208337187768711651407),(614,591805464962424588981524570308),(620,8412670170691841892436),(623,262472305868950137102397882384),(624,8634089656273023344775),(627,1139541563313414316),(642,217710752022574),(646,127008023060627),(654,15827720793143261036564),(657,118761551593620),(661,1139540462594072724),(674,1121530463204942039),(692,15385134047211947704346),(694,18740379571072435893780502),(695,9335065929974206136480),(708,7379517371482253041727),(728,13208337187768711503919),(734,127008694149255),(736,136904768676053),(744,139102516682909),(746,9335151505514488570013),(749,1062977070777794724),(752,9335115479464235212950),(760,26296424243129542303277076),(761,206716307021865),(765,1071984270166769830),(786,123709555335328),(791,20737630312),(796,4464580473187864035364),(802,3969701442674456415904330652360672586038820868),(803,881516070503235680685217357860),(804,1396220899052937269),(805,589409937122046760968407870430560546791460),(809,1639370194458083372),(810,1639378441399271468),(819,76171108339870595208839340),(821,201218077802574),(822,201218077605934),(828,76469022657594832114327593),(839,1098997070629601427),(848,1945622115810689074),(861,1022421581635739802),(862,9076770979995400429718),(867,1139538264443338948),(873,67797889194714520402310277521419411497),(885,6288309566936781686715703032684585),(891,1751968433023172666),(911,16980476092),(913,3383639),(923,1751936540138848260),(924,1121531005711491109),(925,1769950938648330244),(926,1787965337157812228),(927,886396201694690895436865437737),(928,1751958533056086060),(929,1823994134176776196),(930,3318039),(931,1842008532686258180),(932,15385147564608570695757),(933,75566940623001156505264311),(934,3800421132487614603286),(935,3514653),(936,3547445),(937,9187541525778134745284),(938,21763099804354644795244548),(940,3350793),(943,3318031),(944,3350799),(945,3547409),(946,1769972931565568044),(948,7969898756287098962068),(950,3252503),(952,139104663568468),(953,3186971),(955,2793757),(956,4295393320),(957,3547421),(959,2048738797228021539672907548172310),(960,3514655),(961,3547423),(965,119311306784854),(967,3350821),(968,3186983),(970,3252519),(972,3350823),(975,10957658747848140128288),(976,3481897),(977,3547433),(978,126034501461787381667758092),(979,128452353101016640017170444),(980,1783483730447679532),(981,126941269622481847775969294),(982,1819512527466643500),(983,1842030525603495980),(984,4549814825290597214354594864633513172867235844),(985,14352044320389790793794),(986,14499618272979467206722),(987,14942340130748496445506),(988,15237560094622271291418),(989,32038895664264827462058000),(992,16711999714),(993,13208413752811003355174),(994,881506399244266231986032812052),(996,2531625),(997,160950945671151468505186172948),(1000,119989023840511190087385094),(1001,8412616103304641421340),(1005,3547447),(1006,1878068121400131634),(1009,3350845),(1010,3187007),(1012,119989097627488584571437060),(1013,137454927274174),(1018,3547457),(1019,3187015),(1021,124836643967869845626306610),(1022,125909182521477),(1023,3318085),(1025,3187055),(1027,3252551),(1031,3449161),(1032,1860034478551121942),(1033,2941257),(1035,1801508028924248122),(1036,1837536825943212090),(1037,14610298737421724516418),(1038,1819522427433730106),(1039,3219805),(1040,16980435007),(1041,107598235323386772274356229),(1044,37782732284096247601995805),(1045,12581242475300793319484),(1047,3514709),(1049,13208364209916567396390),(1051,70126220906302428157116551),(1053,2109625640725028683870277619466262),(1055,80273342496875),(1056,756685010740740136),(1058,1026900988382969956),(1060,900800198816596040),(1064,3514721),(1065,954843394345042004),(1067,864771401797632064),(1068,1134987379439861884),(1069,963850593599782998),(1071,3514711),(1072,3481957),(1075,2941225),(1077,3449191),(1078,3481959),(1079,1108012515215138985),(1085,819735405523927094),(1087,11363649242107861958661),(1088,1035908187637710950),(1091,1008886589873487968),(1092,1860053722890649650),(1093,810728206269186100),(1094,981897982155816976),(1095,1139534415280119956),(1098,28253823080),(1099,1139539361538744494),(1100,3088743),(1103,26296534901074886576562205),(1104,107598382910851808959569961),(1105,126034354072493372836585513),(1106,544994935452770340),(1107,1134992872366907445),(1108,1026930674324283433),(1110,3416445),(1111,51177427936563469212387987540404125700),(1112,13909259409475521249300),(1114,8449581680390435315848),(1118,711654512695975969),(1120,16979435581),(1125,1135034664748851407),(1126,1117012568181407864),(1132,1013428676904665257),(1136,127007351972033),(1141,2072805),(1142,1139547610291798184),(1152,123709555335361),(1157,2048751176628746425861783922286597),(1158,711649014467035166),(1165,299612924788488310267100438532),(1168,9335178529859219923118),(1169,9335115479467456536733),(1170,13208364209366676987945),(1171,1035953266741813289),(1172,16980582601),(1173,11437373174605322534943),(1174,123314344747336099095494722),(1175,107598235332395619655786537),(1176,8634058124478226407589),(1177,36573843348953219870400532),(1178,247610980104290664207699984388),(1179,1013428676904353937),(1180,3791270980257251462960290220463081835398078470),(1181,257522057164172478927826354196),(1182,886458763716739078921877053478),(1187,1040457421293019305),(1195,89464348029139843910115333),(1201,1544768760739938326),(1209,462800636228615779887016488839898437042180),(1213,881489781753752353368714264644),(1214,76473007636265341965115548),(1222,881516070503235683983752314957),(1226,1071984270032773325),(1234,139104596959389),(1237,139102650753183),(1238,128657961615495),(1240,1139548161054711981),(1242,15237452008780970213426),(1244,108202919607636520111628361),(1245,67),(1246,8486403092793753395252),(1247,1139529467276443844),(1248,129757875667113),(1249,136903627808925),(1250,886434589627921210525738639456),(1251,119998505561551667107905540),(1252,9298185943824139755625),(1254,1116972980930379896),(1256,1026940575633997924),(1262,886472666474349641591039533065),(1270,105181121531399714988720156),(1277,138553565610014),(1283,124836348752399673659392018),(1288,32704555890997843541900107150508521062232009785348),(1292,1139514621720789020),(1296,123707943551006),(1298,105559559241758),(1300,1540287703248683081),(1301,1540287703248683087),(1302,188022327517206),(1303,3416421),(1304,12654934849062871531528),(1305,886458763716739087168616841238),(1306,3383607),(1307,7221141998022214130081459254108258),(1308,65892360838755939798630540),(1309,188022327238678),(1310,11437373172956055117855),(1311,16980582636),(1312,16980476117),(1313,12544348973408069525524),(1314,9150634525732254580777),(1315,12617964806318856790047),(1316,8053588008),(1317,1062948476428419124),(1318,1067452076055625780),(1319,139104798802156),(1320,12147228712),(1321,13208364209916567396422),(1322,119305065365576),(1323,136903761068104),(1324,119305065463880),(1325,977380080823631924),(1326,16980541628),(1327,118761551708341),(1328,824256599485046934),(1329,11400380605617169367072),(1330,16710631464),(1331,864759304887631936),(1332,869282149592907918),(1333,977373484559269928),(1334,16980082869),(1335,16980123829),(1336,810740302977540228),(1337,1139547611433074904),(1338,1121531562716569813),(1339,8053489704),(1340,16980025517),(1341,119303454769224),(1342,2941271),(1343,2548021),(1344,9335151503865019818162),(1345,8449581680390569533588),(1346,6004321182859828938078344638955526),(1347,3416405),(1348,29319845709414273399390228),(1349,1139544861445988452),(1350,977386677893398592),(1351,73753182891143743537709225),(1352,105557411676200),(1353,4295409704),(1354,138550612820022),(1355,389300641570124309040102810399240431517713),(1356,138546787041332),(1357,977386678698704960),(1358,139104597409980),(1359,8412724170455587283040),(1360,869283249371987996),(1361,19949268407121976427069444),(1362,26296534923593984560586772),(1363,7010478906672380297358),(1364,977380083239551028),(1365,85766202261532),(1366,954869236693827668),(1367,16980287693),(1368,972894631259349140),(1369,15101141152),(1370,1387138925356941332),(1371,136905640345652),(1372,16980418748),(1373,139104663273524),(1374,262470492037476332793191841836),(1375,16040542380),(1376,139104663568436),(1377,129757942775983),(1378,139104999874748),(1379,139104999710901),(1380,139105000128573),(1381,125908377215157),(1382,3088693),(1383,8523368650087532626056),(1384,1040457420756091049),(1385,139104999669941),(1386,139104999612573),(1387,1139529467276443796),(1388,3624304680),(1389,85765531172892),(1390,12618036865013211799574),(1391,3416373),(1392,7181090856),(1393,11342381110),(1394,16980222140),(1395,2793781),(1396,1535756613347213332),(1397,25692699239112873404039188),(1398,25692699239113973116993556),(1399,119305065381960),(1400,89464347894028006462652423),(1401,257522057164249056065618214932),(1402,16980025501),(1403,128655679742124),(1404,139104932921560),(1405,128150748948012475185659933),(1406,810736450055700532),(1407,963858837386477632),(1408,88521222914112),(1409,88521222914078),(1410,16980082797),(1411,3383655),(1412,2941285),(1413,1139541563179573456),(1414,13171443699621292458022),(1415,1531270607113969684),(1416,16980287676),(1417,1071984268623323333),(1418,16980476083),(1419,1139538263033618601),(1420,703187724824897537175839735820),(1421,136903425425460),(1422,16710549556),(1423,136903425425462),(1424,11400556238304780271652),(1425,16980541501),(1426,8560262140434176311432),(1427,1387154318989631508),(1428,9187586568371679437001),(1429,1121530463204991192),(1430,262468981064678267941168398340),(1431,1396163716931960851),(1432,89464347885020807342129157),(1433,1387141674270367780),(1434,2150183033198643116711202311913476),(1435,1396149973036736550),(1436,1139539361270186141),(1437,10773348927599706152964),(1438,2810167),(1439,981901280825409620),(1440,89464348029142593159110694),(1441,12544222866021097578525),(1442,107598124629397786098835497),(1443,8412616123095850721344),(1444,188022327517254),(1445,8781695134059420057773),(1446,139104194715838),(1447,170979897163798),(1448,76171108339870595209101516),(1449,118761550553109),(1450,16845750444),(1451,16980435134),(1452,1071984268556165296),(1453,36573843420999817516859428),(1454,3514697),(1455,12544240884268099321929),(1456,8412616116498780954676),(1457,8412616117598292582454),(1458,8634116660276118233255),(1459,851279296895164548),(1460,267426484283635819374929559620),(1461,13208332683068834390054),(1462,26297162157928486757777430),(1463,1387141674538803236),(1464,11437373174605322436639),(1465,139104731644094),(1466,1396146124611698710),(1467,1098997070630109205),(1468,89464237222577360865640456),(1469,62870636653085369849487502),(1470,1098995421160185877),(1471,8523260544995784310824),(1472,1396198901304148006),(1473,1121524414547656776),(1474,15237479035876024066086),(1475,1121531563521933513),(1476,9297807599670038765609),(1477,136905708339413),(1478,11437274089915827929119),(1479,9298023808193998979227),(1480,7084252354570109820981),(1481,9002984003701568995476),(1482,1098995421160833093),(1483,130857454641328),(1484,12544348967910376710164),(1485,12544348966810663952413),(1486,2150128559605231334346751075393563),(1487,8523413684433733386406),(1488,414379000178327572),(1489,869298644079460476),(1490,1697904891965784086),(1491,252563344724350999821138575364),(1492,255046176864326375480163336233),(1493,8560302678878136598664),(1494,1013428677173125280),(1495,272378244514577812723161440294),(1496,267426484283635822124312592404),(1497,1139548161053663293),(1498,3456759802610970310560007358970267057571020804),(1499,841868142126996347231526092820),(1500,123709555318944),(1501,7047444454062500708488),(1502,9334872255941728190492),(1503,207263780880406),(1504,75564874335441879278280861),(1505,36573732677488828767059990),(1506,139105000005820),(1507,3300910509964962717898521519793856967237222404),(1508,9076843046387410083975),(1509,135255903985854),(1510,1071983718196297894),(1511,1108012517295702182),(1512,127008962560166),(1513,544992735355641878),(1514,1071982620496699568),(1515,3166850113202627131669033295454382120826470417),(1516,99135754491495030840434705),(1517,134706147893431),(1518,1071984270166999238),(1519,1044962120431952038),(1520,1139540463466348708),(1521,1108016365921902769),(1522,8523409190730717511816),(1523,9076870068535266418886),(1524,9150233644883486449693),(1525,1040449725718405270),(1526,13873086560494963662889),(1527,9297978755151536250903),(1528,215421516141055859897210675204),(1529,8486322015906839584791),(1530,9298185943824139460677),(1531,125355601207437),(1532,15384967400829514850324),(1533,2150190453584585897409895756611588),(1534,1139534415213011140),(1535,1032535084037082625523725967380),(1536,1396149973036482579),(1537,2150190453584401461496005454520324),(1538,227054990278726),(1539,1531277205727518788),(1540,49187399129987718660769329979488239622),(1541,126035018155287723565793317),(1542,1117010918913966200),(1543,139104597016763),(1544,887303695062114436),(1545,108202698242201285109932073),(1546,127558852591782),(1547,981897982156210240),(1548,11437229051169969717255),(1549,869298093987987615),(1550,9335160515461180276925),(1551,11363757329598631878676),(1552,2556295359663828148460763930211256306554299800903129022468),(1553,139104127295679),(1554,869298093987979421),(1555,37480722203628425615786028),(1556,107598382910851807147368453),(1557,1639378441399271473),(1558,25390246441303524251942918),(1559,1603340298196131876),(1560,1139542110049312935),(1561,886458763716739087169086742566),(1562,11437229051170506792998),(1563,14905446628855839596585),(1564,13208337187768711176199),(1565,13208337187768912715823),(1566,9334921795542864658580),(1567,3088741),(1568,37480722140567033904218156),(1569,51177164312283063796289460847652298758),(1570,27918278760),(1571,1022660578532739117140299694130),(1572,138552894521374),(1573,127558852673712),(1574,13134568226422474448964),(1575,214020748107309767399000198071403884530558459881504772),(1576,76473191982101192137539732),(1577,15089819494550180372486),(1578,574474002033395896488501248134),(1579,13134550210374026240036),(1580,1139514071965794452),(1581,136903760986196),(1582,3300651863796856685990537217635618789364121604),(1583,127008761372873),(1584,887308094182588581),(1585,262463237744553761983627837444),(1586,881451090740431394915691765796),(1587,89464347758918367367462917),(1588,47525377293041114583293504812870664198),(1589,8412679160296561352741),(1590,221502997016559089918075834167429225614762821153767428),(1592,128655813984433),(1593,138551350992993),(1594,4464580466589988864008),(1595,1603340298196131908),(1596,24093073512),(1597,9076653868811560337447),(1598,869299194305028256),(1599,7383678546517717019819654160678953),(1600,9076843046387410460847),(1601,981902380337037398),(1602,1022575348081833135469223976981),(1603,1531274456948449348),(1604,31133566412661804285370376),(1605,126035128849273411609174061),(1606,99135754586070623149162501),(1607,16980082861),(1608,1008926177124515936),(1609,1139541563179376841),(1610,262470492037476332790507159556),(1611,1117012568382709880),(1612,12618969110134735167510),(1613,1135017063770292289),(1614,122105418783589787157012521),(1615,1135032457134612545),(1616,99135754568063921825587268),(1617,1135007168165584950),(1618,70730573144651400432124101),(1619,2941239),(1620,1139510222534189204),(1621,1121530462063993028),(1622,9335178535359999369390),(1623,113945317250806005604073494),(1624,9297978721614351212598),(1625,8560262142083443769477),(1626,13909236889828251287559),(1627,137455463809199),(1628,1135024760351801409),(1629,7674633752569565028492),(1630,137455463686303),(1631,136905574121688),(1632,9335178536459510915231),(1633,12027736547755672788998),(1634,1067478469435760772),(1635,170979897286678),(1636,1607835650211070020),(1637,11437445232199360462895),(1638,11437445226701466550279),(1639,215511728767022),(1640,3210116308882340356127),(1641,1108012517094400198),(1642,136905171460325),(1643,1121527164670107874),(1644,9335097462319765594288),(1645,11363649242107862130708),(1646,126458200121478),(1648,136903627808937),(1649,16980590821),(1650,128658364178609),(1651,1035941177416278153),(1652,1044961021591658672),(1653,126457260597382),(1654,609136020532996765652469596294),(1655,11363649243207575085076),(1656,1540278907021221919),(1657,139104194756798),(1658,123709488234689),(1659,31133566511758590756929609),(1660,9003074085041173471396),(1661,9076770979996407218326),(1662,1130537661184376980),(1663,37480722203628425615786021),(1664,15200585535083281694728),(1665,1062977070509400240),(1666,589330189420618157237992784041),(1667,12544240884268099248148),(1668,2028486098790218399601680219283477),(1669,11363577191111095369757),(1670,1387141674270367764),(1671,1121515068766961797),(1672,17614096571487847391846150224063021060),(1673,9076770979996205891767),(1674,462804790350073675779050220645598882185245),(1675,9335025395928628043977),(1676,107598235323386772274618404),(1677,107598124516805045628854313),(1678,1535760461839351828),(1679,29319587441475446460792861),(1680,1540278906819895315),(1682,123709354033333),(1683,20871848040),(1684,881444743842984925567394422825),(1685,972894630990553221),(1686,9076870067985174806567),(1687,959376132037197956),(1688,4464598511778850947140),(1689,36573843357957120254713887),(1690,9076843046387410657481),(1691,1044962122311262409),(1692,13135149190774271000612),(1693,9076870067985376362662),(1694,139102651064501),(1695,139103590424749),(1696,89464348029142593159110664),(1697,1396220891536703510),(1698,1932100870829916233),(1699,123709554950289),(1700,15101264017),(1701,2150187984958800258232302042628102),(1702,15101141137),(1703,76170960756910256521871532),(1704,206716306792489),(1705,206716307038249),(1706,8523368657784919343254),(1707,11437445230550093045801),(1708,139105000128717),(1710,89464347812967061796225029),(1711,1067452079008948356),(1713,1387199398966370324),(1714,9076838540037729075366),(1715,139104060186781),(1717,1139548160047718557),(1719,1531274456680013892),(1720,16980582588),(1722,139104731127967),(1723,2924853),(1724,9076770979996205965462),(1725,11474329710398611537961),(1726,136905573990601),(1727,36875853429412795251048468),(1728,1139547610493419735),(1729,136903627808916),(1730,1121531563521908952),(1731,11363649245956354228265),(1732,227054990303302),(1733,196268664725574),(1734,11474329710398745780265),(1735,16711999717),(1736,3991977687542609296293890848450006720660520964),(1737,73753182904656193364926645),(1738,2150098845719447346883892655210500),(1739,1139528917520589001),(1740,1139529467276443805),(1741,139102651064477),(1742,89464348029149190027550728),(1743,108203325431501441642864647),(1744,17613609726801645310645872814238875652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31be1128b3b044d 0x24d25decbbd1321 0x256a66fc01f08b2 0x195c5f04d238e52) (w 0x2e9c4ee84889ab7 0x22445838893145e 0x166c4b549dd87d6 0xdb417e4d61920a)) (q (w 0x166c47a4d6983aa 0x544454d6d91be 0x368e13786549ae7 0x50c6384da585fa) (w 0x369e1ca83e502e6 0x19526d4c4870b15 0x293438c4dab90f2 0x25b44bb86c90df2))) (q (q (w 0xdac0ec82fc949b 0x2fdc17388569b5b 0x9c098817700ca 0x6e407686cd1432) (w 0x265c47489a91536 0xc7c4bc4027933a 0x32a25fbc10105cf 0x3b647789e101da)) (q (w 0x62c4528ab3039a 0x9141a283d90caa 0x21dc1a482e30da6 0x222406087430e8e) (w 0x35b2171cb070b76 0x27ec1a2c6cd134a 0x26ec1718ba701fe 0x1c8c298803f094a)))) (q (q (q (w 0x23d457a8a0a85c7 0x3b2171c2e30693 0xf640c583491566 0x88c0e681d106fa) (w 0x222418382df186e 0x2e9c3f085bb03f6 0x9c17181010e86 0x14c401f80fb1376)) (q (w 0x35ca013c5c30e46 0x16dc5d684e1001e 0x23942ae81b90c4a 0x15cc013896b16c2) (w 0x120c2b285670aea 0x1fd44488bd309f6 0x170c374889d0f46 0x9e08c83ff080e))) (q (q (w 0xf62076c59b121d 0x20cc452818b0436 0x3b433686551566 0xb8c18f898485c7) (w 0x91412483630696 0x16ec51288891842 0x30407f843b0b16 0x210c439887d0202)) (q (w 0x1ecc3da8747100e 0x1fd44dd84891036 0x12944488b07113a 0xffc203803f0a32) (w 0x1ba44498a870a36 0x13c423742e389f6 0x15741bec61f0693 0xc7c5b1898909c3))))) (q (q (q (q (w 0x201e18f88e68fc3 0x1f8243bc6f915aa 0x1c8c298842907f2 0x170c27d86e91122) (w 0x11bc30f89188fc3 0x157455984f10362 0xffc1fc887d81da 0x27ee2cd8bee934b)) (q (w 0x10a43f08cf11349 0x146c01382e3086a 0x2f4c4498a870a32 0x1ba444887230a62) (w 0x32f41cb47e189f6 0x46436686f90e3a 0x33c46608914934b 0x1be436d831f130a))) (q (q (w 0x10d43f08a0b1406 0x1c8c2988bd305c6 0x146428d80271122 0x13ec3748893150e) (w 0xdf44b742e38232 0x35823f0c429086a 0x1f84244874701fe 0xb8c4b58b610aba)) (q (w 0xfc25283f91376 0x2f4c44887230a62 0x146c01384070b86 0x1ba44498a870a32) (w 0x1c1c44442e389f6 0x10d424487470182 0x23e2512c03f0b76 0x1574559837d0372)))) (q (q (q (w 0x32a418f897e9953 0x22444dd84fb144a 0x10a425283f90dd2 0x21f2654c3ff080e) (w 0x4043a38489086a 0xfe44dd8ca919e2 0x14c401f8429094a 0x13ec37488910e46)) (q (w 0x32a61ff840717a6 0x3fc660c59b1209 0x15743f084890e8e 0xfe44dd8ca916c2) (w 0x1c8c298803f094a 0x2f4c27d86e91122 0x1f8601384070b86 0x13a4239812f08dd))) (q (q (w 0x33c448a859f1922 0x12e430f831f130a 0x275c5128d4b1406 0xb8c5cc87e112d6) (w 0x12941fc89bb004e 0x14c401f84290a32 0x101c5e988910e46 0x224c543851b07fe)) (q (w 0x2aca013c4fb0dd2 0xcc44b58b6115fa 0x21ea171c3cd0b86 0xb8c01347e1864a) (w 0x1ba44498a870a36 0x28445d3402789f6 0x222406080090496 0x190c24284870c82)))))) (q (q (q (q (q (w 0x26ec20383ff004e 0x1294583889d0fb6 0x224c54385190a36 0x22443918531007e) (w 0x9e5e984fb0dd2 0x206c3c48795178d 0x4045e3424b8f66 0x12243c787990e8e)) (q (w 0x28965fb893485c7 0x2e66444830918dd 0x1d1c3a182ff0f1a 0x159c18f89790202) (w 0x10bc171895f09f6 0x257c512842b08b2 0x2f1a171c03f094a 0xf3c17f87890f32))) (q (q (w 0x29741cc8806879f 0x129421a8b350aea 0x92460448078d9a 0xaec0cc86f7076a) (w 0x120c02e888910ee 0x201c21d8bc7038a 0x35843ff80c109f6 0x24d408080ff1532)) (q (w 0x1e443f289bb007e 0x1d643c787f90fee 0xed6252840b1002 0xf3c44485670495) (w 0x2e62060cc5d0182 0x122417f878d0ace 0x30408087470e86 0xed42158459085e)))) (q (q (q (w 0x12944dd84fb05c6 0x41c17340c1807e 0x92e4af899d1442 0xb8e2ba831f1779) (w 0x63c5ce83a50305 0x1d842c5810b0136 0x122455e88430eda 0xed64dd87b31036)) (q (w 0x63c1d281370305 0x1d943a2858b0216 0x2a143c98797103e 0xb8c1da84c3086a) (w 0xaec1128287007e 0x3052085c229056a 0x275c50182e38c32 0xf3e43e83b59402))) (q (q (w 0x29340858cf103f6 0x9411281f30496 0x3040008401003e 0x1e0c3d187f517a6) (w 0x10a425283f9113a 0x1ba444887230a62 0xb9c4af40c189f6 0x24d2125c72b0217)) (q (w 0x337c21781fb1662 0x10042158c948c33 0x8940f983ce8def 0x186437b8935004a) (w 0x92c678810119be 0x1e8c4dd80c10ae6 0x146c25283f9113a 0x10a44498a870a32))))) (q (q (q (q (w 0x22443918531007e 0x9c5e984fb0dd2 0xcc4192895c8183 0xf3e1988d608497) (w 0x2244391824b19e2 0x288a060c0c10dd2 0x268a30cc8eb0e56 0x25c450786190662)) (q (w 0x2af2013c0270182 0x29b2060c43503ee 0x1d164d481f79432 0x1d123acc3471111) (w 0x1d162be857b0e5e 0x1d143b0c72f12bd 0x27841718a1c8e8b 0x1db63408b7285c7))) (q (q (w 0x33c448283bf184a 0x1c74351832512ba 0x239437c8d67072a 0x2244391833112ee) (w 0x1d142be857b0dd2 0x1e3e37c8d6a8e8b 0x2a1c28c8745004d 0x9e27d86e91126)) (q (w 0x3642ba85851929 0x1e5e00d8c668e8b 0x1ece00d80210451 0x26741738cf11441) (w 0x1f9637488910e46 0x118a3fbc72b1529 0x1fda26fc42b09be 0x2bc02e47f790ee)))) (q (q (q (w 0xe941038c37044e 0x10ac21a81830756 0x281c3a284bb0986 0x1d0c00487570f26) (w 0x5840ac8aa30e76 0x26ec3fb80d902ba 0x1d8c3c187a3017a 0x1c8c298803f113a)) (q (w 0x2f4c27d86e91122 0x5862cd88de80bb 0x1fde48f859b1415 0x190632186411111) (w 0x6e4321cab301d9 0x207e30f8c14900f 0x201c501884393ae 0x160c2b9864109be))) (q (q (w 0x7ec1a28d6d0fee 0x89415d81f30612 0x246c00d80210f66 0x1e8c5e985151376) (w 0x10a444d8b5d113a 0x17467884fb0a62 0xd1637488910e46 0x137e0d881bf117d)) (q (w 0x10ac3a28c77141d 0x137c28a88eb0c86 0x1ece01f80bd0576 0x1ea40e8843505fd) (w 0x190411188890e8a 0xe9c183830b103a 0x57427d83d90746 0x1d1c2c3857502c6))))))) (q (q (q (q (q (q (w 0x2f406c87430e7a 0x1b6c501415d807e 0x24543a28435134a 0x224c51787b3140a) (w 0x57401f80bd19e2 0x1e8c27d87230a62 0x1ba4448889d0fea 0x161c3fb89bb17a6)) (q (w 0x1f9402e8cf1068a 0x1ba44488723004e 0x50c2df8b9e80bb 0x30a40b98283133e) (w 0x24244d0864d034e 0x286467881fb0e42 0xb9c47486f90d9a 0x14c421480cf1352))) (q (q (w 0x9aa0b1c1f309f6 0x145c02984591536 0x1c8c2988893150e 0x1ea2135c4fb1122) (w 0x98417e42b18562 0xffc62e42e7839e 0x18a423747218046 0x1f123d9c55d09e2)) (q (w 0x262a403c1d51b4a 0x15745b1481d864a 0x21de0e08131064a 0x21f622c842f1509) (w 0x9b411480af0ea9 0x19e2136c9bb04c2 0xc944c2467987fe 0x26961928990917f)))) (q (q (q (w 0x2a12512c57506f5 0x8943d480c10f2a 0x28ac5148b348183 0x2a664758b628f2b) (w 0x23dc50683570bc1 0x2a646ad83578232 0x16fc5ee4a9987f2 0x287455ec6150cde)) (q (w 0x15cc54c8b31942a 0x115421786f70aea 0x12940e681d5126a 0x201c49a4b358852) (w 0x2cd417e887d0e26 0x1d1c39d88790f26 0x1d443d180fb1376 0x146c2528a2f113a))) (q (q (w 0xfc4498a870a32 0x1ba444887230a62 0x245a59acbd309f6 0x2ae45008b998b36) (w 0x7541af87130fee 0xb7407f82f905ee 0x3043ef8a24977b 0xb9c14383d50e82)) (q (w 0x89411482db0e26 0x74c00f82f905fa 0xfc25289bb166a 0x22443918531177a) (w 0x224c54385190a36 0x22743d1875109f6 0x268a389cbd30dd2 0x1f1450783250c32))))) (q (q (q (q (w 0x1d44389863d1316 0x1ba44498a2f113a 0x1c4e3d989e08c33 0x10ac21787b70389) (w 0x1f7c3db8c468fbf 0x18640134a258856 0x1d540c983d88c33 0x30dc3d482270756)) (q (w 0x2cd64dd87430e7a 0x338c1abc357130d 0x342444486ef1662 0x10a406d84fb085e) (w 0x2fec59a4b318e56 0x2acc4ec4b359376 0x280447b81b91402 0x6e45594bbd91d6))) (q (q (w 0x282c47f89e1178f 0x7541788b31177a 0x1ba407d889101b6 0xd5a598c72b1376) (w 0x2f4450e435791d6 0x88c0f98357142a 0xd5e39582db186e 0x22241b085671031)) (q (w 0x10bc684835705ea 0x1e8c44880db09f6 0x10a4374889d0ea2 0x35406e874318a6) (w 0x1b7c32543578e56 0xf641d08bbd1322 0x30dc11487550326 0x1e8c3fa82db05de)))) (q (q (q (w 0x2fde39589bb0e86 0x2fec5d3847b07b9 0xf541b583610446 0x36c1ab8bf705ea) (w 0x1d443d180d501ba 0x26ec62986e9113a 0x368c45143578e56 0xd5c62b85d307bb)) (q (w 0x224c51780fb1662 0x35406e8aa30dd2 0x26ec01f8c5310f2 0x36a21abc72b0a2a) (w 0x36c39583570902 0x26ec01f8c53108e 0x2224383873486af 0xbc445d84fb1a12))) (q (q (w 0x222421a81c49663 0x13ec2c187070f62 0x2fde36f831a8e0f 0x3026473839512f1) (w 0x2bda273c11909cd 0x1c1c39a4af78232 0x22441788b310e0f 0x1d0c3748893150e)) (q (w 0x314c45d80dd01aa 0x15cc40d4b319376 0x315e39a8c478b06 0x314c45d873d0856) (w 0x2fda62ec0d501ba 0xc944cf4c6795ee 0x2a6c5f24ca9930e 0xee41da89a1132e)))))) (q (q (q (q (q (w 0x1e8c111864b03e6 0xadc15843b58dbe 0x7cc5e889888563 0x32a41588223076a) (w 0x10d454280530eaa 0xbbc39a85830f62 0x224c54384fb05b6 0x314c45d873d0852)) (q (w 0x35406e873b0f26 0x22743d18b3118ba 0x317438389bb0dd2 0x1ba44498a871122) (w 0x22ec06e80d50e86 0x268a1dac9bb18a6 0x1cd23d8c98b064a 0x7542e988a30e2a))) (q (q (w 0x14541ab87b1076a 0x1ba44498a2f01f6 0x26ec01f8c531176 0x287436f8bce86af) (w 0xed63958991142a 0x177c2df8b3911f1 0x4643648657178a 0x7cc54c83b49663)) (q (w 0x222437a8c37044e 0x116468483fb1036 0x13ec22a842b085e 0x22743d1889101b6) (w 0xbc40e684290dd2 0x195c31485da876b 0x282c3898a149533 0x3ec06d83b5177a)))) (q (q (q (w 0x3543a1873d0852 0xfe44dd803f01ba 0x224c54383570a2e 0xed639584fb0dd2) (w 0xbbc61b87a51669 0x1c4e4dd874305b6 0xf541b5836104ad 0x12a45d3871305ea)) (q (w 0x21f449a847b094e 0x1d443d187f5076a 0x1cec3c98aa3113a 0x26ec06a80dd007e) (w 0x224c54383570a2e 0x288a12bc4fb0dd2 0x1cac12b8a0f11d6 0x27740bd856884af))) (q (q (w 0x81c0c9843507b2 0x8a411182410eaa 0xbbc2e68c370caa 0x1fd434c869d05b6) (w 0x1d0c551889d0f46 0xfc39d879310f2 0x28bc0ea8c2f1376 0xa4405742ef9126)) (q (w 0x2043d487551986 0xd84114822318fe 0xbd41ea83d706d6 0xffc2028c2f05de) (w 0x36c395825703aa 0x22743b187510f46 0x314c43c8809145e 0x35401f873d0eb6))))) (q (q (q (q (w 0xd5c28b89bb01ba 0x2f4c44887230a62 0x13ec3748893150e 0x2224378873484af) (w 0x10ac68483fb1036 0x267a177c2f109f6 0x265a1daca0110ee 0x22fa1ebc97f064a)) (q (w 0x14c4214826b0f66 0x145c1fc88910e46 0xf5c27d8893150e 0x89c0c58053076a) (w 0x17ac14b828d189e 0x1bcc34b87a917f6 0x1e8c07d87350e2e 0x2c1c456889d0f06))) (q (q (w 0x11fc3d8873d1546 0x24d423d8ba7094e 0xfc4498a870a2e 0x1c8c29889bb17a6) (w 0xa3627d86e91122 0x33c0e782f305de 0x22ec06e80d50e7a 0x145c4dd803f18a6)) (q (w 0x2244391853106ae 0x1ba44498a8717a6 0x36c12b87b109f6 0xa341b38bfa876b) (w 0x24d423d8ba70f62 0xfc4498a870a2e 0x1c8c29889bb17a6 0x1cd427d86e91122)))) (q (q (q (w 0xf5c1bb827287af 0x24d425484a70446 0x1e8c39d879310fa 0x1c8c298803f113a) (w 0x145c4dd8bd31122 0x13ec3748893150e 0xac43aa42738e6a 0xa341eb8367044a)) (q (w 0x1e4c43e87b10e7a 0x2a1c28b89bb0e76 0x14c45e9803f1126 0x1e8c27d88910e46) (w 0x9cc39a86e9113a 0xec40d28c68851b 0x91412082b7027a 0x2a8c3c18273051a))) (q (q (w 0x1e1c3ba875d0fce 0x24d423f847b0e7a 0x1e8c39d879310fa 0x1c8c298803f113a) (w 0x2a1c28b8bd31122 0x26ec27d86e91126 0x314c45d80cf076a 0x26ec06a80dd007e)) (q (w 0x2244391853106ae 0x95c27d86e917a6 0xee413541a581b6 0x21dc4bc427397ee) (w 0x2c04474428d930a 0x192c16b83b904e6 0x1d445e980fb05ea 0x1e8c11181f30452)))))))) (q (q (q (q (q (q (q (w 0xed636f86e9113a 0x96c13583b918f9 0x2bc0c5827305d2 0x2043d482850522) (w 0x7cc3ad889d0ec6 0x229466183770232 0xed41af871106ce 0x88c0298755051a)) (q (w 0x1cf444e87a30452 0x1ec440480dd01aa 0x10140ea85c301b6 0xd5c28b81a507fe) (w 0x33c07d8893150e 0x314c45d82570e6a 0x22443918531007e 0x26ec5e984fb0dd2))) (q (q (w 0x1d5411240818c32 0x1cf43d482b1050e 0xd9c5b7426b9376 0x204645826b04e7) (w 0x1e8c06a80dd0e6a 0x314c45d889d0ea2 0x95c3d889bb007e 0x145c0d283ff03aa)) (q (w 0x2244391853106ae 0x224c543861917a6 0x2a12040c4fb0dd2 0x17452641a58eaa) (w 0xf640bd816684af 0x2cec1b88269051b 0x2fea1abc18f03c2 0x5f41ec837106c6)))) (q (q (q (w 0x8a41118755015e 0x59a057c18f1376 0x2bc1ea8c37026e 0x11ec24f84a9174e) (w 0x281c1ab887d126a 0x240c787930f1a 0x37c551873b0e86 0x26ec12b85170046)) (q (w 0x2f439583cd0102 0x1dec3d187f50c32 0x224c543889d0ec6 0x22443918531007e) (w 0x2be5e984fb0dd2 0x10d40c1882112dd 0x5643a289770986 0x1e0c05e89bb00ba))) (q (q (w 0x1c8c298803f113a 0x2f4c27d86e91122 0xe941d587a882fb 0xa443aa822686af) (w 0x55c3d48183012e 0xd5c0c783d906c6 0x1fa04bc9bb0e7a 0xf5461b82bb026e)) (q (w 0x145c5af8405012e 0x63c3ad8a0702fa 0x2a8c39e87430012 0x26ec01081d101be) (w 0x2f439583cd0102 0x1e0c3d187f50c32 0x224c543889d0ef6 0x22443918531007e))))) (q (q (q (q (w 0x2bc5e984fb0dd2 0xaec05c88c480ff 0x8941118053055a 0x19bc2fe81f30096) (w 0x16e42dd859712de 0x25742e786df0b36 0x186402e851512d6 0x22743d183cd0102)) (q (w 0x14c42148893145e 0x13ec37488910e46 0xa32025c07f015e 0x25c3aa837100f6) (w 0x63c05e89bb0452 0xaec36981a480bb 0x1d1c39d879300ba 0x8c20280df1546))) (q (q (w 0x30bc025851716be 0x14c401f80af00fe 0x2a1c5178723160e 0x1fd43d187830ef6) (w 0x22744498891017a 0x13ec39586e917a6 0x12e04086191376 0x17621784590e41)) (q (w 0x257a03fc24b0215 0x22ec39a40978fca 0xda438b40af8e8e 0x2a6c1be40b98de6) (w 0x37e4ce89971342 0x25ac5b084e112dd 0x20403f410b87f2 0x11ec4f6404b8096)))) (q (q (q (w 0xa3c148818280ff 0xa2c14481828103 0x1e0c3d180810446 0x2fec13582228103) (w 0x6340c1417d9376 0x20cc3aa82970532 0x4e45d38bfb044e 0x26ec39e87a90906)) (q (w 0x12243cc82068497 0x26d2144c42b085e 0x75425286f7038a 0x190455a85190a36) (w 0xa2e21784fb05b2 0x128459b821d08c5 0x159c40c858b0746 0x13ec0ea8d091112))) (q (q (w 0xa3628a884705b2 0xa4611181f50f51 0xbd41ea836b06c2 0xa5414d429985b2) (w 0xc61b83a703ea 0x22241fd86f70dea 0xa2c1468d090a2e 0x1f6c215842f0cd6)) (q (w 0x226c5ae8893150e 0x1d0c27d88910c82 0x1d446858747110a 0x75416c86e9113a) (w 0x129449a428d839e 0x2ed21b4c5190a36 0x1fc4b9437d83f6 0xda41be8ba708f6)))))) (q (q (q (q (q (w 0xa640ea81cf051a 0x1e8c3ed872b1a16 0x224c543889d0ea2 0x1ba444882d90c82) (w 0x1d1c423873d09f6 0x159c1a38818851b 0x19044dd8c568533 0x13ec374889105b2)) (q (w 0x1ea21dac42b1176 0x22240fa8261068e 0x714112822905ea 0x145c5af845905de) (w 0x1e8c217828b076a 0x224c543889d0ea2 0x1ba444882d90c82 0x22ec3a1873d09f6))) (q (q (w 0xa2e4dd828d0e8e 0xbbe55a81d506d1 0x224416c86410e0d 0xa343a388bb0e86) (w 0x1ba44498a870516 0xed60ea84fb1376 0xa1eac9bb015d 0x1a5c37985eb052e)) (q (w 0x7ec6ab83d50e2e 0x24d423d84a7174e 0x73c17983b50a2e 0x2c1c45687db03aa) (w 0xa3444882d90c82 0x224c543828b05de 0x424374889d0ea2 0xed627d89bb0202)))) (q (q (q (w 0xddc444817d0389 0x1904057870906ce 0x2be4dd874305b2 0x1cd41b3826b0521) (w 0x2e9c66184c304da 0xed417a80af0812 0xa2c17780db0346 0x202445d8787051a)) (q (w 0x4044dd87470e7a 0x1d443d18109020e 0x224c543889d0ec6 0x224416c8641160e) (w 0x2ad2057c4fb0dd2 0x2bc0d1c0dd03a6 0x2be374889d0ea2 0x9b65cc88eb0fed))) (q (q (w 0x282c145c8eb1401 0x12c5e9810704da 0x22243788d1484db 0x116463783090c82) (w 0x71413685870a2e 0x224c543889d0f46 0x1e3405780271236 0x4244dd81010e86)) (q (w 0x1c8c298842f17a6 0x13ec02586e91122 0x2d7c63b874484db 0x26ec215826d07fe) (w 0x28bc54381090202 0x2bc013891b1126 0x1ba444887230a62 0x9b60258bd309f6))))) (q (q (q (q (w 0x24d428b815d0e69 0x88c0fd8ba708f6 0x1d1c45d84fb03c2 0x42408087430f1a) (w 0x1d540cc8166851b 0x11ec23f8c6d027e 0x13ec0ae8517126a 0x1e8c3fa81071122)) (q (w 0x224c543889d0ef6 0x40439e87750dd2 0x9a439a89bb0212 0x4243a388bb04ce) (w 0x246c14682450202 0x2a1c27d87230a62 0x22743fa87a31126 0x26ec5e986e91122))) (q (q (w 0x120c40c8888827f 0x7ec1848ba7038a 0xa34122813f0446 0x2a1c44e87a30fea) (w 0x224439185311126 0x1d1c48d84fb0dd2 0x4244dd81010e86 0xaec39a413f97a6)) (q (w 0x2bc1e6825684d3 0x1ba444887230a62 0x95e0258bd309f6 0x95c04bc3cf012d) (w 0x31b423d89350a2e 0x41c09f82690eaa 0x224c543889d0f46 0x1c8c29880af004e)))) (q (q (q (w 0x22ec27d86e91122 0x4244dd81010e8e 0x4fe136804b17a6 0x90438b866d0931) (w 0xac411181e104ce 0x31b405c81fb0eaa 0x11ec24084a7174e 0x4fc2c38517126a)) (q (w 0x22b4543889d0f46 0x9c48d8b071126 0x22443918531015e 0x221439e84fb0dd2) (w 0x4043a1878d0e8e 0x12c5e981091376 0x55c1ec40b984da 0x66434c83070f72))) (q (q (w 0x1d14244873506fa 0x18fc4c6875503a2 0x24942dd833316b6 0x22ec5838ba703f6) (w 0x1ea209fc9bb0e8e 0xb7c18383090536 0x78642189c482af 0xf640f9818b0c86)) (q (w 0x20641a58347061a 0x1d1c2148107060a 0x120c08089bb0212 0x95e27d85310982) (w 0x6643d4836307b1 0x88c3aa81f50616 0x95c44485c50452 0x121439e8b0702ae))))))) (q (q (q (q (q (q (w 0x2e409f84c30982 0x4243ed8a2f04da 0x1e8c0ae85170202 0x9c48d889d0fea) (w 0x22443918531015e 0x224c54389bb17a6 0x4fe27d804b0dd2 0x1d54185819907b1)) (q (w 0x7441b88d9d0446 0x42408089bb027e 0x246c44e87a30fea 0x1c8c29880af004e) (w 0x2f4c27d86e91122 0x1cd405c826d0096 0x26ec08487471176 0x4fe0258bd30202))) (q (q (w 0x22145d3866d1249 0x137c321415d8e8e 0xb7c18681f303c2 0x57424284c1186e) (w 0x41c18283d3055e 0x10a4583889d0fb6 0x1ba444887230a62 0x2e4136874309f6)) (q (w 0x1d1c45d813f04d2 0x2f4c08089bb0212 0xd2c444413f8096 0x86c2e28199861a) (w 0x4fc39a41e185be 0x26ec08487471176 0x4fe0258bd30202 0x1bc42e48c850e2d)))) (q (q (q (w 0x2e9c0fd8a1116b6 0x95e3918531160e 0x10d406f83310215 0x22743ed825701bf) (w 0x1c8c2988429115a 0x2f4c08481011122 0xfe43a485c31376 0x2a1c48d85870a2e)) (q (w 0x42e27d86e91126 0x37c5d38c3b02b9 0x161c28b83f90216 0x2e42e1813f0e56) (w 0x2c1c4498a8704da 0x2bc013891b0852 0x1ba444887230a62 0x2f4c084810109f6))) (q (q (w 0x1ea205cc9bb0096 0xd146b040df83a2 0x8c06c8517012e 0x14c405780270172) (w 0x22440838a870e46 0x12c3748bd31126 0x924512404b89f6 0x13ec37b828905ba)) (q (w 0x25e4dd87b107f6 0xb6408086410ded 0xfc4dd84fb012e 0x23ac4cf409787f6) (w 0x2cc44cf40af9352 0x2cc44c840b99352 0x2e605c8325130e 0x1bd43d4828503ea))))) (q (q (q (q (w 0xbc439e88890dde 0x15c428c80bd1a12 0x7340e78097090e 0x100422c82270452) (w 0x22743d189bb07f2 0xfc4498a871686 0x1c8c5148bd30a62 0x1cbc27d86e91122)) (q (w 0x283c3c78a22812f 0x24b4085c8fb1346 0x25c28b851b18a6 0x2a1c5a189bb0e5e) (w 0x10ac5e9803f1126 0x1ba444887230a62 0x1d6417b409789f6 0x1f7c37b82dd144a))) (q (q (w 0xb6440e413f89f6 0x146a12bc6411346 0x15e44968c53027e 0x4fe21584fb0ae2) (w 0xafc37782850171 0x73c17881951112 0x1e4c5428aa3039a 0x26ec05e873b0f7a)) (q (w 0x68437a82b08173 0x2e416c81071112 0x1cec39e85af0f0a 0x116422b83fb0dee) (w 0x2f406e8d0907f2 0x95c09f85190a2e 0x1e8c4dd80970e5e 0x226c428889d0ea2)))) (q (q (q (w 0xfc4498a871686 0x1c8c5148bd30a62 0x1ca427d86e91122 0x24d466f8d5c812f) (w 0x22243ca81c48173 0x1f8c1bd83470c82 0xbe440087ff039e 0x416e840b05ee)) (q (w 0xee45fb40018e46 0xa1c06089a31316 0x89416b82db03e6 0x74c0d182e705f2) (w 0x449a8cdf0172 0x3ec4dd85150e5e 0x2d0c44e87510f46 0x14c401f8893150e))) (q (q (w 0x13ec37488910e46 0x15e42b8809717a6 0x88c04082068003 0x1e8c16d82f1027a) (w 0xd3c1a581828103 0x1e0c04088891032 0x1cf43ba8aa30b5a 0x26ec05e873b0f26)) (q (w 0x276440f8a0c8103 0x2e467182e28173 0x20641a58b3703e6 0x20416c88890dde) (w 0x1f6c51584c3038a 0xfc05e87430852 0x2064dd87230a62 0xb6c17882b10349)))))) (q (q (q (q (q (w 0x26ec39d87930e7a 0x60c0ca82be8173 0xd3c1a582450492 0x2a8c05c88891032) (w 0x1d0c0e2873d0f7e 0x1baa05cc9bb017a 0x222440c82990696 0x2040e280b905b2)) (q (w 0x42c4968a2b0986 0x37462987430e5e 0x15c4000851b017a 0x1e0c3d187db1376) (w 0x2a1c5a1889d0ea2 0x1c8c298803f1126 0x2f4c27d86e91122 0x2a644cb4001812e))) (q (q (w 0x2f141ca88ee8103 0x32a404080b99532 0x31cc1928bee8183 0x222437780c10217) (w 0x8a42f381cd05e2 0x5e40ca8755044e 0x1e8c44889bb1546 0x224c5438b43113a)) (q (w 0x2f401f84fb0dd2 0x267a0d2c72f01ba 0x46447b89171b4e 0x20437c80b8838b) (w 0x4c42c4081838a 0x138c2cf800f002a 0x278450a862908e6 0xe840e6808117de)))) (q (q (q (w 0x7ec6ab80530446 0x69418281070666 0x2d0c44e87a30fb6 0x12741fc80cf0852) (w 0x62c397847b174e 0x37449a849f0b5e 0x22443918531007e 0x2f4c28c80bd012e)) (q (w 0x224c54385171376 0x1ba444d885109f6 0x2e608c804b0002 0xb5c6338c091789) (w 0xafc12e826105ea 0x73411281f3050e 0x42c65486f90182 0x2a8c0bc81950eaa))) (q (q (w 0x22743a887a301f6 0x1ba44498a871686 0x26ec39e87bf09f6 0x1a940a040c18e5e) (w 0x18a41c885dd0d46 0x278447f8a1507ca 0x7340408c7317de 0x17ac1a082250b72)) (q (w 0xe8433683b30156 0x7ec6ab893d0342 0xab40608305020e 0x16bc397818b0172) (w 0x1e1c23d849f174e 0x1cf449a88850fce 0x2f406e8c5307f2 0x428c8517019e))))) (q (q (q (q (w 0x22743d187db1376 0x2d0c44d8851160e 0x14c401f8893150e 0x13ec37488910e46) (w 0x464025809717a6 0x12a000c04b0e52 0xcc40b140818e5e 0x1c8c4498a2f149a)) (q (w 0x1e8c01082251122 0x246c00d86e9113a 0x15ec0408001004e 0x16ba040c04b0afa) (w 0x2a8c49a8191093e 0x8c05e89bb00ba 0x2b1c057405d807e 0xcc44bb4097949a))) (q (q (w 0x2224377809718e6 0x116417f8c6f0612 0x1e343a3872f1452 0xfc4dd80bd0e86) (w 0x14c4011891b00ba 0x2a1c28b88910e46 0x226c42884fb1126 0x2f4c374889d0f46)) (q (w 0x12c00080270102 0x16bc0cd8754812f 0x24d423d849f18da 0x1ca404b40ab9376) (w 0xfc48d805d0156 0x214428b85310046 0x2f43d18a870e46 0x227444988911136)))) (q (q (q (w 0x12c27d86e917a6 0x60408001004e 0xb743a38879100d 0xbe42bc857b080e) (w 0x7544dd85190a36 0x14541ee88a080bb 0x26ec62988790af2 0x14c45e9803f00ba)) (q (w 0x1d4454388910e46 0x224c51784fb113a 0x1b4c54240818dd2 0x2bdc32540978452) (w 0x32a055c9790dbe 0x23c351800f076e 0x6dc0b781c90e36 0x1be463388e71812))) (q (q (w 0x4cc63389910232 0xbd4055818305ae 0x90413781f30762 0x1594326825d048a) (w 0x12244528c7f1682 0x12ec66180ad014e 0x1d5405281950b5e 0x1e8c07d8aa3012e)) (q (w 0x75461787510f06 0x1cf43f388791012 0x26ec01f873b0f26 0x27c005808e812f) (w 0x96c0a18aa702de 0x30940e482cd058a 0x207c48c88f9077e 0xefc5ab408f8232))))))))) (q (q (q (q (q (q (q (q (w 0x2ae4ed890f014f 0x2b65ad83430561 0x2872047c08f0155 0x7cc0478bf5103e) (w 0x684052833f015a 0xd7c25c85af0316 0x102417a8ba71986 0x25c18282d9020e)) (q (w 0x3ec17685c30dce 0x226c4288b070fb6 0x202406784291686 0x26ec39e878718a6) (w 0x17406e80d50e5e 0x1c8c2988bd3007e 0x22743d187511122 0x2d7c0ea8a2f185e))) (q (q (w 0x12c0408517080a 0x13ec3748893150e 0x17602587290002 0x2fc1a8872f06fd) (w 0x1f8c10381070616 0x21cc43c87730f22 0xa1c01f8c2b1882 0x1a7434b85bb04ca)) (q (w 0x255c4118c29044a 0x15f448d801b0042 0x402585710af2 0x1e8c5e9805d004e) (w 0x14c44498a2f113a 0x13ec37488910e46 0x1ec11881668103 0x4e444486f50496)))) (q (q (q (w 0x13742dd86d3069a 0x16bc25d8cc30912 0x2c1c5518a070322 0x209440480090e86) (w 0x23e4dd803f0e8e 0x4644af8c511351 0x25bc0538904812f 0x306a055cc3d014f)) (q (w 0x2ac4bb810b1746 0x1ea41568285012e 0x41c16b82df02ae 0x2d1c40f89a08157) (w 0x29e19880a6815b 0x29c50e881f13c1 0x89c053c1f3015a 0x2ac444881903c2))) (q (q (w 0x13ec0e681d10b8a 0x1e8c3ed88910b86 0x2ae08386e9113a 0x1d5405580a70449) (w 0x130c2d7818b0336 0x330c24184850982 0x10a406785c30876 0xfc39e87471012)) (q (w 0x23c083872f1376 0x145c20384051236 0x14c40408a8716be 0x28bc44d88510e46) (w 0x1e8c3c1877b1126 0x224401380bd113a 0x12c000805d0dd2 0xe02053cbd309f6))))) (q (q (q (q (w 0x27c3518013112e 0xefc5348b7309a2 0xcc408c8977120a 0x1a6404b87b90266) (w 0xc340e680a505ae 0xa5c5ad82850eaa 0x57419985650cd2 0x1b4c508892503f6)) (q (w 0x23c08380a71456 0x1e8c3ed80fb019e 0x28bc44e877b0f06 0x2d7c44d8851160e) (w 0x246c202804b0e5e 0x20428b84070e8e 0xfc0008893150e 0x1ba444887230a62))) (q (q (w 0x2f4c05e89bb09f6 0x12c394805d004e 0xd7c6b18be08003 0x1bda013c6571572) (w 0x237a025c3fb0862 0xe4578405d8362 0xf401b82248103 0x29c201bc0810a6a)) (q (w 0xdd417e403d805a 0x19bc3f54081839e 0x16fc3378d3a811f 0x15c22f40978db6) (w 0x7ec2f740a78862 0x2b635985d68157 0x175a05cc0d30e89 0x40460040bd8c2a)))) (q (q (q (w 0x9400f8224817f 0x7b2060cb2f0e8e 0x16fc05e410b8cca 0x4e608c83b6817b) (w 0x17820a0c11904b5 0x46433341578232 0x58e08c8b3882bb 0x2d420b3c1190705)) (q (w 0x46444b41a18232 0x78608c8396834b 0x4a007c119001d 0x46400a40138232) (w 0x90608c89ac802b 0x2482124c11917c5 0x464652424b8232 0x96e08c8c7084af))) (q (q (w 0x32b2130c11919c9 0x46402342698232 0x9b608c8922808f 0x353a143c1191261) (w 0x46468242898232 0xa4608c82c2851b 0x307214dc11916c9 0x86400041198232)) (q (w 0xac616f88888003 0xac20ccc2df0331 0xab411142b18de6 0x70447a42bf839a) (w 0x3c44542c3836e 0xb9e1d387ac85c7 0x21ea05cc0b90a35 0x2162177c00f002a)))))) (q (q (q (q (q (w 0x4c44042ff802a 0x32d2183c00f002a 0xc2e629830985b2 0xcce03a86371755) (w 0xb8a1a1c65b0271 0xc0a1a2c0150026 0x21020f1c62b03c6 0x2a82181c00f002a)) (q (w 0x16ec2e64347835e 0xc2e27d830a8697 0xbfe007801305fd 0x1eb21a6c55d0ed1) (w 0x5021a8c36106d6 0x157446c43638786 0xdee33b81e086e3 0xdf631586570bb5))) (q (q (w 0xcca14dc29b17bd 0x16ec2e743338aba 0xe060008ad886ff 0x176581805d11e9) (w 0x340a1c1c1630e3d 0x6e456d43978c6e 0xece19a894e8763 0xeca1dac72b1339)) (q (w 0xb240a043b38002 0x18dc11f83b78582 0xd1c0d38908879f 0xf5619c899c868f) (w 0xf5e0e081b911d1 0x240a1eec0011525 0xffc09f440b8b36 0x115e3558bc08877)))) (q (q (q (w 0x11fe5b984cf0b4d 0x27a240c65f02ad 0x29a42b284d10026 0x96c20281431036) (w 0xf945e281c5058a 0x238c1ca81c90366 0x24fc4a98b431456 0x256c37c8a5116ae)) (q (w 0x33c011873d0e52 0x26ec27d85190a2e 0x240c0d783bf0e46 0x1a8c3b6409f9286) (w 0xe546b383e514ba 0x15ec2be895b11c6 0x240c1df81af013e 0x41c0808109150e))) (q (q (w 0x2f4c449889101f6 0xf7400089430dd2 0x171414c8888813f 0x10ec49c41c58e8e) (w 0x27a09fc13f0856 0xa840f0443b8672 0x13a4649871b0d2a 0x305a150c6cd0cba)) (q (w 0x3562242c59f0b4a 0xf0c1ae44878df2 0x11cc274848486bb 0xdf224cc0750c6e) (w 0x158c5a38131046e 0x23a421483470932 0x2d0c29880cf07f2 0x2a1c39185190a2e))))) (q (q (q (q (w 0x1de437488931122 0x2f4c07d81071212 0x13ec296851118e6 0xf742d480010dce) (w 0x4fa11bc43b013e 0x71209fc57b09f6 0x146c17c82f710fe 0x58c14d89a0838b)) (q (w 0x12d45158b170712 0x4c424c892d08d2 0x18dc0e280cf0616 0x4fc4cb8075015e) (w 0x14c448483470852 0x1c8c07d81070202 0x22445e98751150e 0xc2416c889d1126))) (q (q (w 0x1be40fb895f0dd2 0x15ec2be89a911d2 0xf7404f843b046e 0x5a04fc9bb09f6) (w 0x4fe00780150026 0x50441982e918f5 0x2d5c334867712a6 0x12044a88af709ce)) (q (w 0x2d5a0fbc6df11d6 0x27a11bc81f0c92 0x78438e409f8e5e 0x167c2d28c908537) (w 0x41c19a840a85d3 0x41d98bd30702 0x18dc3494309813e 0x12c05c430b89e2)))) (q (q (q (w 0x2e62ba84fb0856 0x2f4c1c081071981 0xc2604f830912d6 0x253a1a3c02506d1) (w 0x26121c0c00107aa 0xe26000894f0652 0x146417c81c5068d 0x27c1c443478a36)) (q (w 0x1f7437a87ac8713 0x10d42dd8ccb0912 0xdac0ec82f48767 0xecc11b8a0287ab) (w 0x224c27d840507aa 0x1ba444e87510fb6 0x1d0c62982d90852 0x324211bc9b701ba))) (q (q (w 0x11cc48a84e30b3e 0x280449a8631093a 0x253c4db83f9046e 0x37450584290002) (w 0x26341d9423788aa 0x1f6c27d83d50b76 0x28bc543889d0ea2 0xece16c86e91126)) (q (w 0x1f721eec3610f59 0xecc145442b8ace 0x8dc28b807f174e 0x253c27d845500ea) (w 0x282c4498a870002 0x22743a882d91a16 0x211c06e87430dd2 0x280a03fc9b718a6))))))) (q (q (q (q (q (q (w 0x10bc11e8233182a 0x1fc2b189d70262 0x1b9c2968511019e 0x1742148001129e) (w 0x22743a882d91a16 0x1d1c3fd407f8dd2 0x12c012842f0ace 0x146c55a81c5068e)) (q (w 0x41c080807f0a32 0xfc395838905b2 0x1d4454387230a62 0x2274449889101f6) (w 0x26dc1c086e917a6 0x1fe184809f09f6 0x8ce5fa89471439 0x41c20583391441))) (q (q (w 0x1fc0008a9317a6 0x7de0fb88e2846f 0x58a145c94112b6 0x16fc52e85f90412) (w 0xd1e36d86c90c36 0x21bc5ee86a704d1 0x1b6c5ab86210cde 0x25fc37c842f1312)) (q (w 0xd3419484291322 0x3ec000828b0762 0x1cac3748891160e 0x1a32145c0db019e) (w 0xe06310866f0592 0x2d5a1c4c30513f5 0x58c0a0817306b2 0x1eb41d18b3686b3)))) (q (q (q (w 0x323c1ac4205840a 0xf54102828502c6 0x166c48c8347122e 0xe24076842f05b2) (w 0x10a444e87510fb6 0x37439d87930e86 0xd3406a89bb007e 0x3ec000872b0816)) (q (w 0xa2c083805d019e 0x1ba444887230a62 0x8dc5e9807f09f6 0x58404f830901b6) (w 0x14c406d828b020e 0x13ec37488910e46 0xc2403f823717a6 0x1eb415980b080bb))) (q (q (w 0x36b402f84bb0986 0x1cf41b487571036 0xbf4012873b0e86 0xdb42ba80b905b6) (w 0x238c46180ff1a16 0x129401f89bb0816 0x17e27d851b0a32 0x23fc01383330fa5)) (q (w 0x146c1fc889d0ea2 0x1ba44498a8709f6 0xccc467409f8372 0x1eb41ab83d90566) (w 0x1d0c39e83691b5a 0xbf4621804b004a 0xdb42ba82dd05b6 0x6fc02f809f1a16))))) (q (q (q (q (w 0x26ec000818b0372 0x22743b187510fea 0xfe428c872b007e 0x224c54384fb0a36) (w 0x4c181409f8dd2 0x2c1c07d81f68163 0x2244395800112b6 0x58611b8bd30dd2)) (q (w 0x1cc279855d08e1 0x63c05c805f1292 0x102c07f816102aa 0x1d444dd80011282) (w 0xfc214889d0ec6 0x2a1c28d83f90a32 0x1c8c298805d1126 0x2f4c27d86e91122))) (q (q (w 0x17e184807f046e 0xca405cc01305dd 0x165c5d6858f02c3 0xca44bf41f78aba) (w 0x8cc4c841f783ee 0x2d8c1a38988840b 0x10bc102832911ce 0x146c21481f708aa)) (q (w 0x12c0fb420589f6 0x814685857505ba 0x1d444dd809f00be 0x1c8c298872b113a) (w 0x146403f8bd31122 0x2a1c27d805d0a36 0xc2411b86e91126 0x941b581de80bf)))) (q (q (q (w 0x40455a82f7038a 0x146428d805f05b2 0x14c401f872b00ba 0x22443a88a870e46) (w 0x1ba45e9889d1126 0x13ec18489bb046e 0x1004688405d8002 0x2a1c2dd898c80bf)) (q (w 0x28c4298407f945e 0x1b24056409f885e 0x2b6671862b0cae 0x25c4000833512a9) (w 0x190444841c580ba 0x20aa0fbc2d90dd2 0x8165cd858706f2 0x1740e281f715c1))) (q (q (w 0x2daa000c4fb0002 0x2b7202ecadd14fa 0xf1413441c594fa 0x25b40ba8bb683ef) (w 0x8ce33985f682eb 0x23f211bc59f1199 0x1762145c57d15aa 0x1d1a159c6570c56)) (q (w 0xbbe5158489062e 0x173a181c02117e1 0xffc2dd842f1b16 0xd1e66485ce8613) (w 0xbba1a6c4a30929 0x2472177c723160e 0x51446643598b36 0xe2632f83de828b)))))) (q (q (q (q (q (w 0x2d7a1d8cd7502c5 0x10442ed43b3905e 0x165c466440b8cb2 0x86453b443b8b1e) (w 0x8da24ac00108d3 0x1c3c2e544998b4a 0x146c17885ce8943 0x128e5438a2f0fba)) (q (w 0x1772254c1db15d9 0x33da25ac6a30d5e 0x2b9c68544b989f6 0x133e16c8b430983) (w 0x2e6a26fc3a919a1 0xd62260c2d90982 0x269c4c784e189be 0xca40008a09092a))) (q (q (w 0x159e3968a2689e7 0x44d384f30002 0x15a627588cc89e7 0x162e2db86250b22) (w 0xf342e2c2191491 0x1a52279c4f30002 0x163c46645c989d2 0x186616c892a8bc3)) (q (w 0x24aa279c33d09e5 0x325230dca47167a 0x146a320c437086a 0x2a1c17c8369004a) (w 0x331c495436995be 0xe9c0ff83148c87 0x1d1c3d784350202 0x14641b082991842)))) (q (q (q (w 0x1fc1ea82f710fe 0x13ec56f8a870fba 0x125416c84f30e06 0x41c32143158b76) (w 0x12a620384a88c93 0x2db2325c9631459 0x19b2332c201086e 0x190a333ca531996)) (q (w 0x2474194898f05b2 0x450484950b36 0x277c52c8bac8c87 0x190c524466b9412) (w 0x2b8a321c0010432 0x166c34bc91d020e 0x190e32180011412 0x1b4e2cc85911199))) (q (q (w 0x1bae38f865f0281 0x286a1acc10706b1 0x3743a1866516ae 0xb644e584fb01aa) (w 0x146c14c8c0a8de7 0x1bcc5d082f705f2 0x2a1c1ea87ad0f5e 0xe841d183a70ea2)) (q (w 0x28b4325883d106a 0x13ec194898f05b2 0x13cc38184950002 0xa6600082191492) (w 0x21741ea86550b95 0xb642dd82ef0f8e 0x1bce64984988c97 0x145432546f58cde))))) (q (q (q (q (w 0x1c0c27d85790ae2 0x125406e80d509e6 0xb9e1d182e68c97 0x1b6c33e83c916e5) (w 0x19bc5cb84988def 0x8f411d809f1436 0x158c1ff813100a6 0x144400084fb13be)) (q (w 0xd041e7423b8a5a 0x332c5da87ad03e6 0x20c40e681d90fb6 0x1d0c16c8517068e) (w 0x8f62dd80dd01aa 0x7cc1a081cd079d 0x19545da88170b9a 0x20d41ea87db0fba))) (q (q (w 0x28ac3e3885d107a 0x2416c848905de 0x199a2b1c5bb10f2 0x20f441c87db10da) (w 0x325c23984291692 0x10142b184830aca 0x286c325823d07f2 0x8ec03a86370dea)) (q (w 0x24746298879110a 0x2b8c16c81070212 0x44e5870309f6 0x33c27980fb0b52) (w 0x8ee24a80dd01aa 0x23f411d81a70d2d 0x69e000849501b6 0xd7c11dcae50931)))) (q (q (q (w 0x8f627d83ff08fa 0xf722b1c00115c5 0x20c43a882f71b5a 0x332c515892d0a32) (w 0x286c18a87d5106a 0x8f44ef86370dea 0x12a448e87430e8e 0xb6408381090202)) (q (w 0x13cc24a84fb0ac6 0x29240d380011396 0x410c86430532 0xa664758a12834f) (w 0x69e00084f3034e 0x28240d8866b0da5 0x56e0af815a862b 0xdac1b08ccb0f59))) (q (q (w 0xf76196898882bf 0x28bc25186ef12f5 0x167c2d280b8892b 0x13ce0b1871c8947) (w 0x2d222b1c3c904d1 0x16ec1ff8495106a 0x10bc36084fb092b 0x192e37b84f28c87)) (q (w 0x2992333ccbd09e5 0x2c1c20446978432 0x199608486648da7 0x1c1e0ea83ff15d5) (w 0x2d0a384cae90a31 0x2282387c7cf105e 0x1c4e28a871f0c9a 0x1c860fc843116d9)))))))) (q (q (q (q (w 0x188e36b8623170d 0x2f623a2c8ed133d 0xcb44bc474989b6 0x1b4a3acc33b0eaf) (w 0x1734432885d0f46 0x1b4e16c85bb03aa 0x29741edc3db0231 0x1d7634282488eb7)) (q (w 0x1c64203864d0da5 0x1d8e2dd81d515e6 0x24220ccca350331 0x1be4065476999a2) (w 0x24241d08cd08197 0x1be433e86f70e4e 0x1dce24289088edb 0x267c5b68663020e))) (q (q (w 0x2684217864303f6 0x25e438c82d90eda 0x1b5437c86c1065a 0x1a5c4a18929132e) (w 0x23a46b8816309f6 0x1d8c4cf478581b6 0x2684196862d12f2 0x1b042b086230dda)) (q (w 0x23a23b1c6d50df2 0xd7c0b182f70e1e 0x1bb42af899d1ae2 0x1db4383899f0c2e) (w 0x13ec196897905b2 0x1f1a3b6c6d50d82 0x1e1e16c82f7180a 0x29741af832d12f2)))) (q (q (w 0x265c3b689a1085e 0xcec4a187850ec6 0x1a5e34b86c109f6 0x11544b68b610359) (w 0xcec19b895e835b 0x2d0a34bc6970ec7 0x2bca3b6c0db15d2 0xffc38387858d3a)) (q (w 0xfa402f470783aa 0xe6c33b84e680bf 0x198c38c439b82c6 0x1e3e3a882fc8cc7) (w 0x1e4617e88c10f89 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,28317776298909169624835092882556359134184931999748),(2,1491011),(3,127557242003632),(4,1805979735667294212),(6,37887561961829607508515083702670434452),(7,119860593524869),(8,75264118746180302954217619),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(19,11364333886018043682836),(21,8781695141207319584934),(24,1098997070630109317),(27,846840451219166216171825692679),(30,98967322140813),(34,9150553451591300604024),(35,75264155684704446714396840),(37,2150158273491421285300415744196626),(40,64987179143083960426365063),(46,31133566489237843035340822),(47,262470492295739760873408970758),(49,9003074085041039106244),(51,139103590383803),(53,70126147096801536703266948),(63,126034354081518715711144013),(64,11363433064927097757716),(69,125908377215123),(71,16779108542),(72,515044718053547161499015979150),(74,47522050948155554692703369871835144196),(75,15504023718),(78,57430433512784046031290513),(79,31435871731117795167469576),(83,99135754523020228232028167),(85,108202919607636518030991401),(86,139103590449321),(87,105561438584896),(88,981897982156013608),(90,936835043887792261),(92,981897982156128310),(94,1099008066954502340),(95,1396163717401862163),(96,556753465871342752221904209435695251767302),(97,124824616379946375282081811),(98,136905574113496),(100,7563957791726800871560),(101,139104731390142),(111,119687567306487366009823269),(118,123708480487454),(123,1139536064345972893),(124,76170185763930494244798588),(133,76473302878739515617616004),(140,1139545958608519357),(143,963870386419851397),(156,12953575596),(157,9261373529272213880982),(159,981897982155915292),(160,12483674284),(162,74961001793487122862399608),(166,589428548463732511108972005697780283940902),(167,1071986467646464175),(168,139103590326429),(169,139102919237789),(171,1139540460379021462),(173,86441627476100410050322454),(174,9298230997419579277484),(175,8194861034739966328879498849067058),(176,981897982156021814),(177,139100905914525),(179,106115557081245),(181,9187518998432538239112),(186,4624835079179773564950567679475732),(190,3300654586388159914529773949965984495220867076),(196,950370032092782724),(204,15237452002731508555814),(207,711647912471830561),(208,9298230997419579539660),(209,11363577185613537157125),(210,139101174472878),(211,9150346227178059522133),(214,37886648971121421084241755067770109993),(217,106115489849489),(226,13245226163519336554518),(227,534854480019712092008292262036),(228,139101979811997),(229,7084401001952498221200),(238,10773132750418941878276),(239,247607956756593339174915981316),(240,139100905971886),(241,125907236135081),(244,9335097462319832539309),(247,139101979844796),(251,1139548161054335159),(257,262460819745340580137078677510),(258,37783433354946641343717405),(259,10847144912193109417990),(261,107598235323379625314820132),(278,40878426359450087458638502489129926804),(280,13134550210374361653293),(281,9076843046387410395302),(282,1035937876733272169),(283,1117005970977054840),(284,4464575992129231691817),(285,1139547057784348792),(286,344406964617059320535626270997723046363156),(288,15101165703),(289,123709353959584),(291,16712114407),(292,135255903707313),(293,1139548157161939118),(294,32038895686789422668677150),(297,1783493629475127340),(298,864795044384989340),(299,8412697195593711812805),(300,12618969110134936494111),(301,12953534641),(304,15503728817),(308,1139548161054335150),(309,3300654586387531125167019565098061517612433412),(310,1139540463600345245),(313,1387177408666705956),(316,130857454665901),(321,1067448230181314708),(323,981897982156251301),(324,9298203975272059240620),(325,626473226892528611492075642965),(326,71939646596761015184359593),(328,58337533764411983830040709),(330,1396146124410445839),(332,139104864895076),(333,1139548161054253230),(336,9335178528760983527605),(338,1035945575865442438),(339,609136625549358428175966994566),(344,15237573608719084118071),(345,9335151505515360886948),(351,10921269719486788083750),(353,106113677393948),(369,65894058146388948185825332),(371,14905446628856175190060),(372,123158993821792),(375,4605248180502201412884220997492001685247246340),(381,12544240880419607224340),(383,1135026966690889852),(385,215421516141055864845348560917),(387,1035947774888738918),(388,31435871794170939535073316),(389,1071980419862626473),(394,1116980126816141384),(395,108211478896886720403791879),(400,3210102794234831880214),(405,9076770979996205637767),(409,123708548612265),(417,130307497402559),(418,981897982156111924),(419,257522057164280582913217036324),(420,8560302678878136615108),(421,13134568226422474448932),(422,307042075960028608526811185156),(424,14905446628856040955950),(427,14610298723676822274079),(428,9150598436452632551447),(429,11363487112521276694548),(430,9224218816401005338778),(433,105015038804127),(436,567607605098280528745254893184366885879814),(440,123708548628649),(445,139104261480629),(446,1139536612960837796),(447,13134550211474074664996),(448,129757875642537),(449,139104060031133),(452,139104932561069),(453,136904701436071),(454,869298644079050780),(459,1062973220607885481),(461,139100905988253),(463,1135012671898681519),(472,1139545958339829917),(473,15827761329388399509577),(474,1008911878036856928),(475,12483698857),(483,1139548161256030396),(487,7416428880081804624008),(490,11363649248705133297709),(491,123705863176220),(493,139104731275453),(494,136904633532470),(495,139104932954300),(499,80273342496835),(503,14430150837),(504,108311694327940),(505,109411205955716),(506,116008275722372),(507,124804368744580),(516,59488956659663841706005026728650768388),(517,1044961021390299300),(518,11953940565911115702276),(523,14295834757),(528,954875284611965060),(529,1026932878649892996),(530,1026937276696404100),(531,1026937276964839556),(533,15385025961370646626354),(540,12027664488512367419398),(541,136354543009912),(542,12027736550504854511622),(551,963883583378350214),(552,1035941177416278150),(553,15436906723),(555,75566903486297736943493277),(564,11342381108),(566,1139538264174731440),(574,25692699239116721896177684),(575,76473634897635738060832926),(576,1139511322649796758),(578,112163072237632),(579,16980541645),(580,15053020595190753755202),(582,112709740839044),(583,1139531116745236680),(584,604186074354943536044875022504),(585,113809252466820),(586,344406298887486809915512242852696659902517),(587,120406322233476),(588,136353133355128),(589,1022440824767094985),(592,107599010100150317097918532),(593,112162401148982),(596,30528513261087326856183813),(598,126035128835749417312296977),(602,1112516666678870180),(604,3800484193329906098249),(606,13208337187768711651407),(608,37782068178780599597047837),(614,591805464962424588981524570308),(615,29319587441478195374104605),(620,8412670170691841892436),(623,3210116310531607797791),(624,614086265990512376832523165749),(627,139104194322604),(633,1139548161054195869),(642,217710752022574),(646,127008023060627),(654,15827720793143261036564),(657,118761551593620),(661,1139540462594072724),(674,1121530463204942039),(689,1139548161054335135),(691,1135043453593067585),(692,9150598490336890830968),(694,18740379571072435893780502),(695,9335065929974206136480),(708,7379517371482253041727),(709,9150598489234090483832),(728,13208337187768711503919),(734,127008694149255),(736,136904768676053),(738,11342381120),(740,1062977069167222960),(744,139102516682909),(746,9335151505514488570013),(749,1062977070777794724),(752,1117016416472105080),(760,26296424243129542303277076),(761,206716307021865),(765,1071984270166769830),(780,11437373174605322559519),(781,26297272838398426908868639),(785,136905574113481),(786,123709555335328),(791,20737630312),(796,4464580473187864035364),(800,2150190460839210870385628521054212),(801,5132066155299308530806493874298933),(802,3969701442674456415904330652360672586038820868),(803,881516070503235680685217357860),(804,3210116310531607773215),(805,9335178535359797780637),(809,1639370194458083372),(810,1639378441399271468),(817,1139548161054646477),(818,3800421137435417001991),(819,9335178536460181823645),(821,9150508386452532625480),(822,201218077605934),(828,76469022657601429519638569),(839,1098997070629601427),(843,9335173954784692183104),(848,1945622115810689074),(861,1022421581635739802),(862,9076770979995400429718),(867,1139538264443338948),(873,267426484357436292723412115460),(885,139100838903982),(889,76473708747670123390951544),(890,76473708720647975870914680),(891,139103724495007),(899,257522056684620194401478844436),(900,27808430166953311500271636),(903,11400524733451105378333),(905,59155777727555370786110820945139933205),(911,16980476092),(912,215426352508430627962171342855),(913,3383639),(923,1751936540138848260),(924,1121531005711491109),(925,1769950938648330244),(926,1787965337157812228),(927,886396201694690895436865437737),(928,1751958533056086060),(929,1823994134176776196),(930,76473745433964098433613888),(931,1842008532686258180),(932,99135754568056224505733137),(933,75566940623001156505264311),(934,3800421132487614603286),(935,3514653),(936,3547445),(937,9187541525778134745284),(938,21763099804354644795244548),(939,136902083084342),(940,16710631478),(941,139104731693249),(942,135255568162993),(943,3318031),(944,864790092622602292),(945,16710631476),(946,1769972931565568044),(948,475416730865577113395986358325),(950,29319587441471597968654365),(952,139104663568468),(953,112163071459358),(955,2793757),(956,4295393320),(957,3547421),(959,2048738797228021539672907548172310),(960,3514655),(961,3547423),(962,257522056684620191652565516308),(963,26297162157931235872514068),(965,119311306784854),(967,1950091627557322772),(968,7221300466432589933459888379559956),(971,10920940888539839766533),(975,10957658747848140128288),(976,3481897),(977,3547433),(978,126034501461787381667758092),(979,128452353101016640017170444),(980,1783483730447679532),(981,126941269622481847775969294),(982,1819512527466643500),(986,14499618272979467206722),(987,14942340130748496445506),(988,15237560094622271291418),(989,32038895664264827462058000),(992,16711999714),(993,13208413752811003355174),(994,881506399244266231986032812052),(996,2531625),(997,160950945671151468505186172948),(1000,119989023840511190087385094),(1005,3547447),(1006,1878068121400131634),(1008,869275001425002550),(1012,119989097627488584571437060),(1013,137454927274174),(1018,3547457),(1022,125909182521477),(1025,3187055),(1031,3449161),(1032,1860034478551121942),(1033,2941257),(1037,14610298737421724516418),(1039,127007083511974),(1041,107598235323386772274356229),(1044,37782732284096247601995805),(1047,3514709),(1051,70126220906302428157116551),(1053,2109625640725028683870277619466262),(1055,80273342496875),(1058,1026900988382969956),(1060,900800198816596040),(1064,3514721),(1065,954843394345042004),(1067,864771401797632064),(1068,1134987379439861884),(1069,963850593599782998),(1071,3514711),(1072,3481957),(1075,2941225),(1077,3449191),(1078,3481959),(1079,1108012515215138985),(1085,819735405523927094),(1087,11363649242107861958661),(1088,1035908187637710950),(1091,1008886589873487968),(1092,1860053722890649650),(1093,810728206269186100),(1094,981897982155816976),(1095,1139534415280119956),(1098,28253823080),(1100,3088743),(1103,26296534901074886576562205),(1104,107598382910851808959569961),(1105,126034354072493372836585513),(1106,544994935452770340),(1107,1134992872366907445),(1108,1026930674324283433),(1111,51177427936563469212387987540404125700),(1112,13909259409475521249300),(1114,8449581680390435315848),(1118,711654512695975969),(1119,123158255108150),(1125,1135034664748851407),(1126,1117012568181407864),(1136,127007351972033),(1141,2072805),(1142,1139547610291798184),(1152,123709555335361),(1157,2048751176628746425861783922286597),(1158,711649014467035166),(1170,13208364209366676987945),(1171,1035953266741813289),(1173,11437373174605322534943),(1174,123314344747336099095494722),(1175,107598235332395619655786537),(1177,36573843348953219870400532),(1178,247610980104290664207699984388),(1179,1013428676904353937),(1180,3791270980257251462960290220463081835398078470),(1181,257522057164172478927826354196),(1214,76473007636265341965115548),(1226,1071984270032773325),(1234,138551418126390),(1237,139102650753183),(1240,1139548161054711981),(1244,108202919607636520111628361),(1245,67),(1246,8486403092793753395252),(1247,1139529467276443844),(1248,129757875667113),(1249,136903627808925),(1251,119998505561551667107905540),(1252,9298185943824139755625),(1254,1116972980930379896),(1256,1026940575633997924),(1292,1139514621720789020),(1300,1540287703248683081),(1301,1540287703248683087),(1302,188022327517206),(1303,3416421),(1305,886458763716739087168616841238),(1306,3383607),(1307,7221141998022214130081459254108258),(1308,65892360838755939798630540),(1309,188022327238678),(1310,11437373172956055117855),(1311,16980582636),(1312,16980476117),(1313,12544348973408069525524),(1314,9150634525732254580777),(1316,8053588008),(1317,1062948476428419124),(1318,98964368818228),(1319,139104798802156),(1321,13208364209916567396422),(1322,119305065365576),(1323,136903761068104),(1324,119305065463880),(1325,977380080823631924),(1326,16980541628),(1327,118761551708341),(1328,824256599485046934),(1329,11400380605617169367072),(1330,16710631464),(1331,864759304887631936),(1333,977373484559269928),(1334,16980082869),(1335,16980123829),(1337,1139547611433074904),(1338,1121531562716569813),(1339,8053489704),(1340,16980025517),(1341,119303454769224),(1343,2548021),(1344,9335151503865019818162),(1345,8449581680390569533588),(1347,3416405),(1348,29319845709414273399390228),(1349,1139544861445988452),(1350,977386677893398592),(1351,73753182891143743537709225),(1352,105557411676200),(1353,4295409704),(1354,138550612820022),(1355,389300641570124309040102810399240431517713),(1358,139104597409980),(1359,8412724170455587283040),(1362,26296534923593984560586772),(1364,977380083239551028),(1365,85766202261532),(1366,954869236693827668),(1367,16980287693),(1368,972894631259349140),(1369,15101141152),(1370,1387138925356941332),(1371,136905640345652),(1372,16980418748),(1373,139104663273524),(1374,15504023750),(1375,16040542380),(1376,139104663568436),(1377,129757942775983),(1378,139104999874748),(1380,139105000128573),(1381,125908377215157),(1382,3088693),(1383,8523368650087532626056),(1384,1040457420756091049),(1385,139104999669941),(1386,139104999612573),(1387,1139529467276443796),(1388,3624304680),(1390,12618036865013211799574),(1391,3416373),(1393,11342381110),(1394,16980222140),(1397,25692699239112873404039188),(1398,25692699239113973116993556),(1399,119305065381960),(1401,257522057164249056065618214932),(1402,16980025501),(1403,12819292332),(1404,139104932921560),(1405,128150748948012475185659933),(1406,810736450055700532),(1407,963858837386477632),(1408,88521222914112),(1410,16980082797),(1411,3383655),(1412,2941285),(1413,1139541563179573456),(1414,13171443699621292458022),(1415,1531270607113969684),(1416,16980287676),(1417,1071984268623323333),(1418,16980476083),(1420,703187724824897537175839735820),(1421,136903425425460),(1422,16710549556),(1423,136903425425462),(1424,11400556238304780271652),(1425,16980541501),(1426,8560262140434176311432),(1427,1387154318989631508),(1428,9187586568371679437001),(1429,1121530463204991192),(1430,262468981064678267941168398340),(1431,1396163716931960851),(1433,1387141674270367780),(1435,1396149973036736550),(1439,981901280825409620),(1440,89464348029142593159110694),(1441,12544222866021097578525),(1442,107598124629397786098835497),(1443,8412616123095850721344),(1444,188022327517254),(1445,8781695134059420057773),(1446,139104194715838),(1447,170979897163798),(1449,118761550553109),(1450,16845750444),(1451,16980435134),(1452,1071984268556165296),(1454,3514697),(1455,12544240884268099321929),(1456,8412616116498780954676),(1459,851279296895164548),(1460,267426484283635819374929559620),(1461,13208332683068834390054),(1462,26297162157928486757777430),(1464,11437373174605322436639),(1465,139104731644094),(1466,1396146124611698710),(1467,1098997070630109205),(1468,89464237222577360865640456),(1469,62870636653085369849487502),(1470,1098995421160185877),(1471,8523260544995784310824),(1472,1396198901304148006),(1473,1121524414547656776),(1474,15237479035876024066086),(1475,1121531563521933513),(1476,9297807599670038765609),(1477,136905708339413),(1478,11437274089915827929119),(1479,9298023808193998979227),(1480,7084252354570109820981),(1481,9002984003701568995476),(1482,1098995421160833093),(1483,130857454641328),(1484,125359425880094),(1485,12544348966810663952413),(1486,2150128559605231334346751075393563),(1487,8523413684433733386406),(1488,414379000178327572),(1490,1697904891965784086),(1492,255046176864326375480163336233),(1494,1013428677173125280),(1495,272378244514577812723161440294),(1496,267426484283635822124312592404),(1497,1139548161053663293),(1498,3456759802610970310560007358970267057571020804),(1500,123709555318944),(1501,7047444454062500708488),(1503,207263780880406),(1505,36573732677488828767059990),(1506,139105000005820),(1507,15101141149),(1508,9076843046387410083975),(1509,135255903985854),(1510,1071983718196297894),(1514,1071982620496699568),(1515,3166850113202627131669033295454382120826470417),(1516,99135754491495030840434705),(1517,134706147893431),(1518,1071984270166999238),(1520,1139540463466348708),(1523,9076870068535266418886),(1524,9150233644883486449693),(1525,1040449725718405270),(1526,13873086560494963662889),(1527,9297978755151536250903),(1528,215421516141055859897210675204),(1529,8486322015906839584791),(1530,9298185943824139460677),(1531,855784546461073558),(1532,15384967400829514850324),(1533,2150190453584585897409895756611588),(1534,1139534415213011140),(1535,1032535084037082625523725967380),(1537,2150190453584401461496005454520324),(1538,227054990278726),(1539,1531277205727518788),(1540,9334903781686459678748),(1542,1117010918913966200),(1543,139104597016763),(1544,887303695062114436),(1545,108202698242201285109932073),(1546,127558852591782),(1547,981897982156210240),(1548,11437229051169969717255),(1549,869298093987987615),(1551,11363757329598631878676),(1553,139104127295679),(1554,869298093987979421),(1555,37480722203628425615786028),(1556,107598382910851807147368453),(1558,25390246441303524251942918),(1559,1603340298196131876),(1560,1139542110049312935),(1561,886458763716739087169086742566),(1562,11437229051170506792998),(1563,14905446628855839596585),(1564,13208337187768711176199),(1565,13208337187768912715823),(1567,3088741),(1568,37480722140567033904218156),(1570,27918278760),(1571,119688268305299409180672066),(1572,138552894521374),(1573,127558852673712),(1574,13134568226422474448964),(1577,15089819494550180372486),(1578,574474002033395896488501248134),(1580,1139514071965794452),(1581,136903760986196),(1583,127008761372873),(1584,887308094182588581),(1585,262463237744553761983627837444),(1586,881451090740431394915691765796),(1589,8412679160296561352741),(1593,138551350992993),(1594,4464580466589988864008),(1596,24093073512),(1599,7383678546517717019819654160678953),(1600,9076843046387410460847),(1601,981902380337037398),(1603,1531274456948449348),(1604,31133566412661804285370376),(1606,99135754586070623149162501),(1607,16980082861),(1608,1008926177124515936),(1609,1139541563179376841),(1611,1117012568382709880),(1612,12618969110134735167510),(1613,1135017063770292289),(1614,122105418783589787157012521),(1615,1135032457134612545),(1616,99135754568063921825587268),(1617,1135007168165584950),(1619,2941239),(1621,1121530462063993028),(1623,113945317250806005604073494),(1624,9297978721614351212598),(1625,8560262142083443769477),(1627,137455463809199),(1628,1135024760351801409),(1629,7674633752569565028492),(1631,136905574121688),(1634,1067478469435760772),(1637,11437445232199360462895),(1638,11437445226701466550279),(1639,215511728767022),(1640,3210116308882340356127),(1641,1108012517094400198),(1642,136905171460325),(1643,1121527164670107874),(1644,9335097462319765594288),(1645,11363649242107862130708),(1646,126458200121478),(1648,136903627808937),(1649,16980590821),(1651,1035941177416278153),(1652,1044961021591658672),(1653,126457260597382),(1654,609136020532996765652469596294),(1655,11363649243207575085076),(1656,1540278907021221919),(1657,139104194756798),(1658,123709488234689),(1660,9003074085041173471396),(1661,9076770979996407218326),(1662,1130537661184376980),(1663,37480722203628425615786021),(1664,15200585535083281694728),(1667,12544240884268099248148),(1669,11363577191111095369757),(1670,1387141674270367764),(1671,1121515068766961797),(1673,9076770979996205891767),(1675,9335025395928628043977),(1676,107598235323386772274618404),(1677,107598124516805045628854313),(1678,1535760461839351828),(1679,29319587441475446460792861),(1680,1540278906819895315),(1681,1134999473195065384),(1682,123709354033333),(1683,20871848040),(1684,881444743842984925567394422825),(1685,972894630990553221),(1686,9076870067985174806567),(1687,959376132037197956),(1688,4464598511778850947140),(1689,36573843357957120254713887),(1690,9076843046387410657481),(1691,1044962122311262409),(1692,13135149190774271000612),(1694,139102651064501),(1695,139103590424749),(1696,89464348029142593159110664),(1697,1396220891536703510),(1698,1932100870829916233),(1699,123709554950289),(1700,15101264017),(1702,15101141137),(1704,206716306792489),(1705,206716307038249),(1706,8523368657784919343254),(1707,11437445230550093045801),(1708,139105000128717),(1711,1067452079008948356),(1714,9076838540037729075366),(1716,93091014645392451370721300),(1719,1531274456680013892),(1720,16980582588),(1722,139104731127967),(1723,2924853),(1724,9076770979996205965462),(1725,11474329710398611537961),(1726,136905573990601),(1727,36875853429412795251048468),(1728,1139547610493419735),(1729,136903627808916),(1730,1121531563521908952),(1731,11363649245956354228265),(1732,227054990303302),(1734,11474329710398745780265),(1735,16711999717),(1736,3991977687542609296293890848450006720660520964),(1737,73753182904656193364926645),(1738,2150098845719447346883892655210500),(1739,1139528917520589001),(1740,1139529467276443805),(1741,139102651064477),(1743,108203325431501441642864647),(1744,17613609726801645310645872814238875652),(1749,1837536825003573292),(1750,11363649248705133256724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea3cac33b1345 0x1c3c17e47998ce2 0x1c646118b568e1f 0x18443a247af8df2) (w 0xcf45248561132e 0x17fc36086e70dda 0x1d1619d83370d2e 0x2bda3d8c5c70a35)) (q (w 0x25223d9cb570cbe 0x181452447bf8ac2 0x10645b347d38dce 0x195c5e287530bb2) (w 0xcf419b860b132e 0x17fc36086e71492 0x1f4c4cf86af0d5a 0xcec34b86d71342))) (q (q (w 0x19c434946978e8a 0x1f4e0e08ab28e8b 0x51648e85990289 0xe841df8cd11239) (w 0x263c198897516ae 0x286c34b8001064a 0x29722ccc6970002 0x4e45a6867d034a)) (q (w 0x7ba33ec6c91a7e 0xcc63084210726 0x195c30a85d70bb2 0xc82019c5bf0d92) (w 0x17ea3efc10903f2 0x42c2ee47e3853a 0x1a32085c6c90bae 0x9843378b571846)))) (q (q (q (w 0x16643f3c5ff0fcb 0x25d23fbc6971436 0x138c34a47fb8662 0x1bec12d8411050e) (w 0x2802143c5d90bae 0xa1a3ffc94f0c1e 0x1b245e280670d66 0x96c56142878cae)) (q (w 0x195c5e28385034a 0x200637c85ff124e 0x1f9c400833912a5 0x254a2ccc7f70b32) (w 0x126448e47e79002 0x1022400c1070fef 0x28bc3d0886d1046 0x7542dd87d50fae))) (q (q (w 0x724400480785b2 0x247418a876d11fa 0x7ec4038311020e 0x25d44c781d505b2) (w 0x256427d8331064a 0xa1c5098a1f034e 0x1a8c393476d93be 0x306c3448685153a)) (q (w 0xe84083891d035e 0x7ec37c8d570622 0x25d44c782d9100e 0x69c4ac8331064a) (w 0x1db43148a13143e 0xa1c509468593be 0x1a1452485ff0c0a 0x1a1634b89df0b32))))) (q (q (q (q (w 0xce44a4828712a1 0x182430080010bfe 0xa1e2cc86850002 0x1a1608383151239) (w 0x28d441783111686 0xb6417b87c70f9e 0x13ec192898f03f6 0xd7c2cc8a4901b6)) (q (w 0xe3c4ba839511fa 0x253a344c697050e 0xce44a4895119b2 0x2a4c55582d91a3e) (w 0xe541af84fb07c2 0x180430485ff050e 0xa1e2cc86890002 0x1f60b4807d17ad))) (q (q (w 0x430482870ef1 0x3222143c5990d12 0x6cc50988db00b6 0xf9415686f9178a) (w 0x41c48e81af077e 0x263c0fd82d916da 0x292421784fb064a 0x1fec34b82870b32)) (q (w 0x1e1c4c746898d2e 0x36c21784fb064a 0xe541c788fd12ea 0xa1c2cc868906be) (w 0x181c00046898d2e 0xa1e2cc82870d12 0x2b7c5178b050f89 0x1a2630f87e48b33)))) (q (q (q (w 0x5400780131091 0x1e1e3c7889c8edb 0x305a3c7c6110e0d 0x2f1434686fb0ce2) (w 0x175c13d827503de 0x195c2df85d90922 0x18244cf89a10d92 0x1f162ff82190c1e)) (q (w 0xbf23ccc43f0f31 0x20d43a88bf90b8e 0x9b44be47fb907a 0x175c0f38421095e) (w 0x195c36485bf0566 0x1834303899f1342 0x1f144a185ff08aa 0x24246688a9283cf))) (q (q (w 0x2d5c64983a1090a 0x1f144af85ff0cde 0x269c00081e7132e 0x79e14385110d2e) (w 0x79c4d08601015d 0x1a5c4d380010e06 0x197c1c041e7850e 0xace271874484db)) (q (w 0x305c274865d0d29 0x1bec37e83b70566 0x17fc4a18ad30703 0x6442d743b78002) (w 0x1a4c4ce84d30afa 0x78450c82c10616 0x33c4391884b076e 0x1214273890912f2)))))) (q (q (q (q (q (w 0xe041508a790cde 0x18044a189971342 0x42ff860f0c1a 0x79c34b8287134e) (w 0x19cc271868a8703 0x19c37d8141182e 0x1f8a033c657178a 0x19cc345868d08ca)) (q (w 0x175c208806703c2 0x265c4d085bf03d2 0x1b342ff86130c12 0x11ac1e740678cae) (w 0x265c34686951862 0x7841c386070582 0x1acc2df8bc51342 0x250c0f2837d0bb2))) (q (q (w 0xe044cf865700ce 0xa1c4d380010bfe 0x19e0f386cd0d2e 0x1baa0f2c65f09cd) (w 0x1c7435986fd1902 0x1bdc32f836283cf 0x277a0f4c3df16ae 0x1a32143c61d0c3e)) (q (w 0xdf632f836384ee 0xdf42738cd1131d 0x2d5c37a83a1123a 0x188c4ba83818cde) (w 0x243a1dbca5d050e 0x25fc1e482d90c92 0xdf41a984e70282 0xa1c033866f16ae)))) (q (q (q (w 0xede1db8a5d12ca 0xa8c10a81e50e3d 0xe045ee85f7088e 0x2b044ef866f16ae) (w 0xedc35186a70d82 0x201c6ab41e5850e 0xede52b86ec8703 0xd2a1e4ca7f1aad)) (q (w 0x111e430834b8c0a 0x276c232c561197d 0xec4487446b8d82 0x201c267892b11de) (w 0x1a5e4bf86d505b2 0x13ec3028af90ac2 0x11944ec46eb80ce 0x11ae360846b0dd6))) (q (q (w 0x18cc4ec869713b5 0x19c27d846b0bfe 0x1b0436a83b688d7 0x201c49580ec876f) (w 0x276c4bf89d705b2 0xedc2ff863313b2 0x794196806708d6 0x10dc2f640ed9ae2)) (q (w 0x1b045548cbe876f 0x3b4235c9650c66 0x2b9407f87f681db 0x287c1b5836102fa) (w 0x1a5e582834a82fb 0x5f417e87cd10c2 0x20d42038037145a 0x13ec2cc8af30f3a))))) (q (q (q (q (w 0x16ec30281d500ce 0x12242b28c9682fb 0xd1c1fc840508e6 0x28ac298892d0852) (w 0x16ec4e58a1f09f6 0x29433b82d48acb 0x12f426e868b0d2a 0x16bc326825d09a6)) (q (w 0x212c389834b18fe 0x1c8c517807f10da 0x75438188351072 0x21e441285bb0c0a) (w 0x11bc0a48c9680ff 0x109c4e6812f019a 0x1594214806d00ca 0x414629807f0a62))) (q (q (w 0xf3427d851101f6 0x18140ea89df1396 0x33c52e86ab0d52 0x2b9424c891d032e) (w 0x286c0be80db11fa 0xeda052c0671426 0x1fc4368c5303fa 0x13ec0528a2d1072)) (q (w 0x16ec30289cb079a 0x2b9424c891d032e 0x19c5098a1b02fa 0x120433f84e680ff) (w 0x36c47e80fb0e3e 0x20d45178696814b 0x5f403f80a5145a 0x79450d897503aa)))) (q (q (q (w 0x1c3a03fc0ed1426 0xd7c1cd88fd01b6 0x284c0ea84fb00fe 0x5f203fc0ed12ea) (w 0x277c5e388fd01b6 0x3fc32040a59412 0x14642ba8a2d0a62 0x1f1c3e78723105e)) (q (w 0x2bcc17e8407080a 0xd7c1cd88fd01b6 0x28242cd891d014a 0x272c50f84fb00fe) (w 0x16ec302897503aa 0x3b450981e51436 0x1f1c2b882ee80ff 0x2bb417c8709080a))) (q (q (w 0x29616c84fb0952 0x2ed415a8b2107a9 0x247418a80a501ba 0x201c3328b2f1256) (w 0x1fc4c782d903f6 0x284c50d81d50c0a 0x3b450f89cb12ea 0x1fe03384fb03ca)) (q (w 0x1762052c2750d29 0x1abc5e2849104f6 0x189c32b86c90d5a 0x124405285d881db) (w 0x124413a85d8814b 0x1fe475807e81ff 0x18cc36087bf197d 0x1fe03f89591292))))))) (q (q (q (q (q (q (w 0x1a7416e82db1b21 0x23dc33389168293 0x1be436a84cf09be 0x1b0427d878f130e) (w 0xb644c5417d80ce 0x328405382f51272 0x218c4068751105e 0xffc2e988a310ca)) (q (w 0x1427d861103aa 0x58c6ba891683cb 0x9d64c388f709be 0x1d441a3869d05e9) (w 0x24e43a38831125a 0x18f44068ca1014e 0x7541ff81e51146 0x37400284fb0c22))) (q (q (w 0x1b5413a41e581aa 0x36c033835f03ca 0x2da20becd7102fa 0x796269864d0852) (w 0xa8c349868d182a 0xdf41a98141053e 0x1f043378b570b72 0xc0c02e42758c3a)) (q (w 0x7ec184857d02ea 0x1427d896f035a 0x9d44b6861112ba 0x25b45b086111ae2) (w 0x1fc22a832d02fa 0x22ec381873082fb 0x228c40680a718a6 0x141ff8d7106be)))) (q (q (q (w 0x1844383817d065a 0x2a2a13ac4fb00fe 0x5f413a8a010d82 0x18742af8b2a84eb) (w 0x1614517864485df 0x2fc443481090202 0x75c0ba8b6b00ba 0xc242dd81fb03a2)) (q (w 0x2574177896f035a 0x2d844b58611065a 0x5f413a896112da 0x1fc22a870309f6) (w 0x240a02ec8ed0d82 0x250403384df03d2 0x238c36b83b1065a 0x137c48184fb099e))) (q (q (w 0x5d6196894100ce 0x254a0bec6030c85 0x12520bac17d02ea 0xbbc4a98603085e) (w 0x1b0427d8175129e 0x23b44a84175927e 0x17603f805d02ea 0x20bc65080a71271)) (q (w 0xffc30884fb16ba 0x184458285d2814f 0x2d1434e82f506be 0x29c3e783ff10c6) (w 0x29e0ea8a1f1396 0x233433884cb0be9 0x1a9c64081410296 0x1c7c0f381730cbe))))) (q (q (q (q (w 0x52e371839b15ca 0x504265820f0bf9 0x1acc37d86fd119a 0x1c7c38e865f0cfe) (w 0x23f20bac6e315ca 0x13ec3c780db0736 0x5041a08c3682fb 0x17f40f9820f1682)) (q (w 0x14c401b84290e86 0x219442e87a30e46 0x197c33f86a71142 0x5f438f81750c9a) (w 0x272c50f86e30296 0x33c1ff81d50c22 0x28240dc80d501ba 0x1e3c06d88fd014e))) (q (q (w 0x247201bc4fb00ce 0x228c3ea892b0dee 0xffc308835f02c6 0x19c3c780db11fa) (w 0x5120a5c2d909f6 0x228443287db1256 0x2b9438f81730c9a 0xdc4c782d90296)) (q (w 0x6e406783ff0c22 0x36c47e80a71412 0xde27d80670f1e 0x10bc6948c0510b9) (w 0x13ec30880371436 0x1744ba89590532 0x185467c403780fe 0x167c2d2876c80bb)))) (q (q (q (w 0x157c0dc85b680ff 0x5161a9839c814f 0x236a0a5c2d91a15 0x62c0c98a59126e) (w 0xbd20baca0913be 0x15c113417d839e 0x79e0848720835b 0x102a017c02f1821)) (q (w 0x187c3cc420f8c52 0xc0e302892e84eb 0x3202184c6d10ba9 0x187c69a43418dc6) (w 0xec63648662868f 0x31021dbc3ed1659 0xfa449a426584ca 0xfb63088d2887d3))) (q (q (w 0xba2205c9bb0ea9 0xfac02544818b36 0xfae1f586408097 0x1b4a24ac605175d) (w 0x75420444dd8c0a 0x15960c68a968813 0x26e207bc30901ed 0xffc5d443098c06)) (q (w 0xa460de82908aeb 0xda2c2c605100d 0xf0c1254599866e 0x175619e85988787) (w 0x2a1c1b487b105f1 0x176641e88350ea2 0x1a2a223c4470f99 0x1e84204463d899a)))))) (q (q (q (q (q (w 0x1fb41ec4641960e 0xfae1f585ec8c87 0x1bd2322c329006d 0x287c01b81a70bfe) (w 0x8f44ef46638baa 0x19144c782d90cc6 0x11f211ec5d512ea 0x20c42e387db02be)) (q (w 0x28ac49685190e12 0x12a43a387430bb2 0x13ec16c86650c06 0x14cc56487fa82bf) (w 0x175450f81a709f6 0x58c11d447d8df2 0x11f43518d750953 0x8f450d815f0202))) (q (q (w 0x287c01b81a71396 0x263c50484cf11fa 0x13ec4ba80670c8a 0x166c2ea82990baa) (w 0x137c571803682bf 0x19c4ba815f123a 0x19cc0f0415f8baa 0x108427581ef0d16)) (q (w 0x16fc02e85d703d6 0x7ae32b86cd0c2a 0x139a0f7cca70bd9 0x8f63668a5d06f6) (w 0xa8424c437b94f2 0x2e8223ec6f90bfe 0x263c08386f90516 0x133e2ea815f06f6)))) (q (q (q (w 0x23f40ad821f07b1 0x1e0c56a8ba10626 0x5d441e87f50fb6 0x1be427d8533099e) (w 0x247408380670752 0xdec4c789df08fa 0x8ea0adc5d502be 0x87e0ce88fd0732)) (q (w 0x92a11dc61f0de9 0xa1409981e106ba 0x2214244866d0f72 0xd7637c849f0182) (w 0x2ec441181d10699 0x18a4585434d95e6 0x19a41ae834d1426 0xb5c34c869d0bd6))) (q (q (w 0x56c4e58a1f0e06 0x263c084810103f6 0x20c43d187db06f6 0x28ac4168861160e) (w 0x286c27d88270e46 0x16bc26989df0476 0x1be41458a87109a 0x57c267891d043e)) (q (w 0x23f21a6c5d500ce 0x7440b48a1302a2 0x1cf420587a90152 0xf4c1118227003a) (w 0xc3466583d10746 0x1dec42685af069a 0x20c454387db0f46 0x272c50f84fb0a32))))) (q (q (q (q (w 0x7ec37c828b02b6 0x4044ef823b1436 0x87c1bd898f0212 0x19c0af84cf123a) (w 0x1be41458ba10baa 0x9aa00ec5d502be 0x7e416f82b50436 0x2dc449583d9017e)) (q (w 0x166c48e83a902ea 0x338c1af8a13080e 0x19c50f851b14da 0x1fd4504815b0df2) (w 0x2a1c41e87a30fb6 0x263c3428533106a 0x13ec2ea815f06f6 0xf0c5ab401d803a))) (q (q (w 0xa62054c6f90dee 0x28a441c886d16d6 0x13ec0548a1b03f6 0x17540af837b131e) (w 0x7ac17d8a1282a3 0x282441a8a1b150e 0x41c26785330e9a 0x13ec2888151123a)) (q (w 0x17540af837b131e 0x57a00ec01d08aa 0x175400e8959066a 0xacc14e8214803b) (w 0x236a0a8c61f04ea 0x17820adc2bb1a92 0x2824335815f8c4a 0x86e451879c82eb)))) (q (q (q (w 0xda10fc31f006d 0x1414492426b95ea 0x1e6c3918b071456 0xa2e30281fb0446) (w 0x6660cc83a30c85 0x322206fc0df0515 0x37c39e843700aa 0xab416388db0332)) (q (w 0x277c274865d0d22 0x7ec2dd85750932 0x19c27d80a91436 0x19dc14289cb143e) (w 0x101425f8b9c81bf 0x61428b85af056a 0x2a1c42583d90302 0x20d439187f50f06))) (q (q (w 0xea40838a3b107a 0xa1406f891d0c92 0x13ec536835f03c2 0x34c06c89cb143e) (w 0x15f4033819d003a 0x87c4c7826b11fa 0x16644ac80371426 0x2d5c151809681a7)) (q (w 0x37e034813081b3 0x2822069c8eb01a5 0x34e01b80d3066e 0x16fc30b867b19ad) (w 0x1bf413f800c8333 0xe640a9871f18b2 0x182c41d400d95aa 0x36c473415383f6)))))))) (q (q (q (q (q (q (q (w 0x25b406d88f6843f 0x74067800c84d7 0x34a006c03701a6 0xea43bf428b8b36) (w 0xa2c48e818f020e 0x263c03388fd1426 0x16640068037063e 0x1fb43918532801b)) (q (w 0x29b41d4835f07b2 0x56c0ba891d0316 0x3452c83150d0a 0x256406985a909f6) (w 0xdc18f898f00ce 0x21b4619400d8b32 0xde41e88390fb6 0xb8a006c8eb0019))) (q (q (w 0x34e2c78241002a 0x19dc379415b8b2e 0x287c0d385ff0952 0xb64324891d13be) (w 0x23f40068ae300ce 0x25d42ea801d01b6 0xcd400641758baa 0x1bdc254417582ea)) (q (w 0x23ac50986031436 0x19c57184df123a 0x5d450f800d034e 0x175400e80db11fa) (w 0x2522006c00d08d2 0x183c48b401d9152 0x18044a941759206 0x25420d3c92712a2)))) (q (q (q (w 0xa2e454801d0c1a 0xdf42fb86a70e35 0x19bc57b83190cbe 0xad637186f916ae) (w 0xb1e306861312a1 0x40d385ff0569 0x1cbc3ff42e3801a 0x3400080671516)) (q (w 0xc562c780b085f7 0x1cbc0f9894f04ea 0x33c441e87db16e2 0x5d417d860f15b2) (w 0x17fc37c80a90542 0x4163801d034e 0xb8c19f86cd05da 0x3403383cd0dce))) (q (q (w 0x9ec248401d91d6 0x2bda0bac5bf00ba 0x2452136cb5704da 0x261464984df05d2) (w 0x1834337826d13ae 0x42ff896b1402 0x34033801d0e5e 0x2434668888a84eb)) (q (w 0x2e4120800f002a 0x1a2a163c58f0b36 0x9b416384eb0cba 0x2d5c33785970742) (w 0x3400085ff04ea 0x18044b74275803a 0x2a7c50142c792da 0x19c000872f05c7))))) (q (q (q (q (w 0x72174c275001a 0x166c17442fb8652 0x2b7c68588f88633 0xb6451e87d5178e) (w 0x26244ed89190752 0x19c000860d0c02 0x137c4c3434d801a 0xc6417d834d122e)) (q (w 0x413a82c705d2 0x2702033c00d00ce 0x1b2402e80970456 0x23ac03342758cae) (w 0x2a6054891480cf 0x1b340f08c0f0281 0x183430089da85d3 0x27643038a0c85f7))) (q (q (w 0xcd400e42fb85f6 0x3c1fb401d80ce 0x27ba033c013002a 0x29d44eb4319865a) (w 0x2b7c5178790869b 0x2b7c5ff435d83aa 0xf0e1dc80ca8733 0x1b2c37c89b11481)) (q (w 0x10de1b08c368817 0x5021ccc60f0731 0x9a45ab447d853e 0x1bec68b88cc8923) (w 0xdd43d644a98d6a 0x12bc21144bf86ca 0x133e07389cc8847 0x42418880410a6d)))) (q (q (q (w 0x14163658ac889bf 0x8a2279c6cb09e5 0x541f845998576 0x175620f841b0026) (w 0x95c00a83f50a51 0x14ca12bc013001e 0x73c00145d989f2 0x190e1cd8ae48007)) (q (w 0x191637c86c10c95 0x26ec39b876701c1 0x1cf408289c68c93 0x192e2818d20820b) (w 0x23d2331c69f05e9 0x33c0778d0d06da 0x19ae0848c188ccf 0x2e233dc35f1145))) (q (q (w 0xfc44df40b989d6 0x4c007801507ea 0x16dc312848f09d6 0x284a33fc5531566) (w 0x228a342c9591b0e 0x1a5e365835d16fa 0xbf2354c0cf0a45 0x1b4e45186af96a6)) (q (w 0x1bae06880d70e85 0x12fa376c7c905f9 0xb646c344bf8dd6 0x1bce6bd8a3c8dd7) (w 0xd7c6c346f59426 0x1be4475871d1426 0x1b2c15a898f05b2 0x1bf610482688def)))))) (q (q (q (q (q (w 0xf640e682ad047e 0x2d5c1d086f905ea 0x1b2c15a898f05b2 0x1d45648689134e) (w 0x2b7c3f686f712b2 0xb6418787d5146a 0xad448e898f020e 0x2d5c143823b0742)) (q (w 0x8ee37c89df0d96 0x8fc026868f1399 0xf6408f81cd055a 0x2b7c3f6813105ea) (w 0x2a943ea8a35019e 0x14b40bc83a9147a 0xb6403a86370d96 0x197424c404d931e))) (q (q (w 0x13448e411f9482 0x1424292404d823e 0x290432e88cd024a 0x8fe31b86cb000e) (w 0xb04279811f0385 0x13437c823f05a2 0x13637c8505079a 0x19340ea84471b0d)) (q (w 0x70e4758a411426 0xb5c23f85091501 0x70c08f826908a6 0x1be450d86cb11d6) (w 0x1b7c1e141c38dbe 0x18a40318a82847f 0x18e3658657082a 0x30b215ac0d710fd)))) (q (q (q (w 0xbd41e1c2fd05ba 0x19342538a9d06be 0x8e40ea88a51b3e 0x2c1c44e8751003a) (w 0x111e30486e91122 0x129e36585090a41 0x1022347c1fb1021 0x1e844368cdb01ae)) (q (w 0xb643ea87d715be 0x1f343d080c08def 0x1cec06b887f1276 0x16ec37b866b165e) (w 0x7ec16c81d50c0a 0x263c2e289590532 0xf3450d89cb064a 0x462060c5d111fa))) (q (q (w 0x171636f8a5d0772 0x1ccc45c80c11175 0x1b2c3d78703079a 0x18c2048a128183) (w 0x134067802112b2 0x10bc4ef82f705ea 0x1e84436885f0a6e 0x1f543eb87d915be)) (q (w 0x16a40cb81071256 0xb6418286f90a0a 0x286c4d38aaf0fee 0x494292404d8182) (w 0x1b2c37c82688e0f 0xca40e189588e13 0x263c52e839b04aa 0x16a4365852d009a))))) (q (q (q (q (w 0x1be4060850505da 0x7543108958809b 0xbd42638a130d26 0x10a415688cd157a) (w 0x115429b83d9091e 0x8ec56f885f0fda 0x41c3ea87d9146a 0x19bc28282d9147a)) (q (w 0x24740cb8b570742 0x70e55786f90932 0x263c11dc3c50e11 0x1345ab81c30e13) (w 0x1ba2026c0c1134e 0x204444985370bca 0x70e3e38adf0e46 0x18240fd8ba50dd1))) (q (q (w 0x76403189508bcb 0x10bc4aa87ad1292 0x7ec0ff83ad0e86 0x204451e83170a6e) (w 0x22443ed8723160e 0xc1400286e9113a 0x18c0d3470f820e 0x34406b870f046a)) (q (w 0x2c8c68682f5019e 0x1b2c08381c30672 0x1cfc48b470f85b2 0xd7c1ba8365178a) (w 0x18c5c2890e8e27 0x361c6868917019e 0x22443a88b070e26 0x18240fd86e9113a)))) (q (q (q (w 0x1be438783391206 0x336c506470f85b2 0x285c1af84bf178a 0xbd406b80028e27) (w 0xeb43898d871a1a 0x28f4335864b03ea 0x1f6c3a887231022 0x1f9c374889d1122)) (q (w 0x2fcc48c833912a6 0xb6437c870f142e 0x238a001c305000a 0x237c08383390bca) (w 0xe2e8800311f2 0x1694557859f0161 0x1fc03189d08bcb 0xd7c68680cf0b3e))) (q (q (w 0x2abc36584471622 0x1ba444e87510b4a 0x1ba44488b850c12 0xc1a223c60903f6) (w 0xce42f284470b3e 0xe00185a5155e 0x172c2e7857f19fd 0x1054269899f0b5e)) (q (w 0x11d423b819107f2 0x366403a863711d2 0x179c27c8501132e 0x14cc2148435085e) (w 0x1c8c40888510a6e 0x224c448889b145e 0xc1400287030dd2 0x33c6864447820e))))))) (q (q (q (q (q (q (w 0x265c5e2806306be 0x18e3008607133e 0x111c448868f1285 0x41c0e180630dd2) (w 0x70e557848480c7 0xc4d080630ee5 0x3132001caaf0df2 0x14844c3864d07f2)) (q (w 0x224c51788eb1482 0x46435886cb0dd2 0x2292031c3930272 0x261c223c64d03aa) (w 0x18240318bc5153a 0x1b2c19283391282 0x17144c440638df2 0x18e00186cb00c6))) (q (q (w 0xefc08c86df0945 0x1be4134847e88ef 0x8e44a144a38dbe 0x129c1948a6707f2) (w 0xf1425144a78e06 0x7429684a708fe 0x1b7c4d085a90d96 0x70c001806312f2)) (q (w 0x132c227400380c6 0x17ec37e894280c7 0x1ba421485ff0f8a 0x28d442f88910a6e) (w 0xbb451e81070fb2 0x12144848b570742 0x19bc37c87af155e 0x25e21e2c0030d96)))) (q (q (q (w 0x2d5c3d783c50476 0x1b2c026872f0006 0x13e45bb85f08007 0x28f43ec885f0a66) (w 0xc944c7404d820e 0x195c30a81748477 0xf16083868e82eb 0x75445187510d5d)) (q (w 0x5fa253c89d1126 0x64408385af02b2 0x226c428889d0f06 0x240c11c891882b3) (w 0x564686417f922e 0x261a0acc89d0ea2 0x15fe4c48a930472 0x137c32581590c91))) (q (q (w 0x5fc2bf82d91a1a 0x331405980190126 0x4a429483f9005e 0x131c27b81bd025e) (w 0x23ac31d869309a6 0x19dc08c8cf30d62 0xe140d2813904b6 0x16a400e835f0726)) (q (w 0x1d443ed85d1079a 0x1ba44488723113a 0xc945578557046a 0xce43658a5d0d96) (w 0x2e12049c6cb0f5e 0x1fc18380b383f6 0x29742d284770b3e 0x1b2c11a86e91122))))) (q (q (q (q (w 0xce42ab85e5155e 0x1b2c06080930f5e 0x2efc37440938006 0x2ba0acc1070183) (w 0x1c0c514869f1b0e 0x5fe391894306be 0x1734082825d04a5 0xb741fe840315ee)) (q (w 0x75445189790d3a 0xe844cf8d331b0e 0x5fc4d08b5702ea 0x1b2c00e8703151a) (w 0x1d441af89091326 0x1c8c4498a2f113a 0x250c3e286e91122 0xd54540410585da))) (q (q (w 0x23ac2058453073a 0xe6c12a84a30a12 0x181c0ac897902eb 0x1b2c29689a1085e) (w 0x34ca0bfc90905da 0xe844cf89790c1a 0x5fc5ab827504da 0x740828a8d1212)) (q (w 0x1be4365871d0b52 0xc3978aaf090a 0x2d3c49541058126 0x263a0bfc2d9020e) (w 0x286c217817f02ea 0x269c17686cb0a5a 0x2b7c3424175923a 0x10a43ea80d910de)))) (q (q (q (w 0xb640bf8a3d0796 0x1b6c48e89a7060a 0xd4c3848b570742 0x5fe37c850516ae) (w 0x740bf817514a9 0x1be42d486cb0e3a 0xc0498105023e 0x41c21780c08007)) (q (w 0x23ac1638a5b0127 0x4e408c86df12ba 0xe3c1c9890512de 0x297436587af003a) (w 0xfe469840c18d96 0x148416385bb0c9a 0x1ac44758a4d1482 0xe4c4b781390232))) (q (q (w 0x1b2c3d78703071e 0xc36580c114ba 0x4165468a5e8183 0x745b980930d62) (w 0x78448486010cee 0x1f6c3918c988127 0x466374889d1122 0x4620bac4030e75)) (q (w 0x41c30080930742 0x1c0c057895f1212 0x2be30781188127 0x257c374860d0209) (w 0x1ae429b87231122 0x188414685f70852 0xa8c4cf80af1286 0x1b6c5ab80d90742)))))) (q (q (q (q (q (w 0x78433b80931342 0x257c53c801d070e 0x257c5368909020e 0x24c11e89788127) (w 0xc060895f14f2 0x167c1a240938e5e 0x2abc52e85a5071e 0x32bc37440c18d96)) (q (w 0x24c00180c081b3 0x24e39780930386 0xec04d875f186d 0x61429b81370986) (w 0x1e0442f82bb0302 0x2dc43f687d907b2 0xea408381fb078a 0x28d439182588077))) (q (q (w 0x4bc0178bba8137 0x14242478529025a 0x4b452f402f8d96 0x131c5cf80910d72) (w 0x155c52f40918996 0x2444668509005e 0xa7c53c8aaf01ee 0x3cc5ab82a90546)) (q (w 0x286c1ec82bb11b6 0xe1c0f082850076 0x23f40c88a1f06be 0x26c3f683a901ee) (w 0xdec4c789a712b2 0x11a44ba8b11123a 0x24c00189750662 0xc049811e8007)))) (q (q (q (w 0x1b54365875a8007 0xf6c1c48138805f 0xbc001403b8daa 0x240c26e8916805f) (w 0x27a026c04d1232 0x25044bf88c700b6 0x41c0a940919312 0x11ac482896f127e)) (q (w 0x6405a8091009a 0x13e432683f9198a 0x3bc6cc86910a46 0xd4c1e58255053e) (w 0x18d42ff86e706be 0x1b545c586270c66 0x1b2c2ac80c5065a 0x1344263871d0742))) (q (q (w 0x123c23f85a70cea 0x14b42ac8b8b0c66 0x1b5437c85a90d96 0x1361aa86be8033) (w 0x23ac2058453073a 0x1b2c5ab847f0a12 0x9dc34840918df2 0xdb447340938cbe)) (q (w 0x64001409f92f2 0x13cc0484019805e 0x1b2c5b986770e3a 0x9441e5402f8df2) (w 0xfd40264091849e 0x5400780130282 0x2d5c2d2859f08a6 0x9a436a8d750df2))))) (q (q (q (q (w 0x1b2c475840b0e3a 0x1b546ba8aaf0df2 0x158a00cc0190006 0x3314290404d8df2) (w 0x2d636587191a1e 0x1e8c3a8879719b5 0x75426e834b10ca 0x3060fd82d90c0a)) (q (w 0x361a07bc6331651 0x2ecc6c341058ea2 0x361a08fc2d90182 0x1f6c3a88d5707a2) (w 0x219c5bc412d85b2 0x1bec2ea415396d6 0x7ba056cce3015a 0x5fe5b683110d36))) (q (q (w 0xe00183370031 0x261200cc4b30a45 0x280c1ed80c10dbe 0x19fc4b5894f1402) (w 0x290452e864d07c6 0x60636587af0d96 0x6020c2c1c10cfd 0x22820c0c00311d6)) (q (w 0x1ad4326852907f2 0x70e1af871d0e3e 0x1ad434e8d390e31 0x28bc36586971b0e) (w 0xd7406781c303aa 0x224c3a88a2f0d96 0x35dc17e41c3913a 0x183c0e186e883df)))) (q (q (q (w 0x120457b802e8387 0x2452017caaf0dbe 0x2d5c51a804d1256 0x30417a8a030f8e) (w 0x1934017898505b2 0x1b2c296840b1482 0x8f64b581d5133a 0x8f2129c2d90c71)) (q (w 0x280438e800306be 0xc37c894f0d96 0x9666938b36847b 0x23ac11e42758742) (w 0x49456b41818302 0x123a11ec5530cfe 0x70c058428d8aa6 0x19742c7859713a2))) (q (q (w 0x56a0e1c1811482 0x70e0c081c3155e 0x6040e18aaf0875 0x338c35a823c8387) (w 0x280a0c0c1810386 0x1a742dd892b0152 0x224c3ed8a2f0b96 0x14a41fc86e9113a)) (q (w 0x261450486cb01e6 0x193453c867709ce 0x41c08c40a99482 0x35d41d089150387) (w 0x282405486b116e6 0x78433b84e7130a 0x7ec5b540a994f2 0x26740548a6c83c3))))))))) (q (q (q (q (q (q (q (q (w 0x282450087ff14de 0x2a647581810006 0x6040798553111d 0x100c2e740a98152) (w 0x2a20c0c61103ae 0x142451b423d8672 0x16945018c910b76 0x199c48a804d16ae)) (q (w 0x1f6c3a88a2f1256 0x1b2c374889d1126 0xb64520864d155e 0x7c415183ce809b) (w 0x1d420b826906a6 0x183417189d716ae 0x1be438e840b1402 0xbc4c2804d0d96))) (q (q (w 0x2674500852d12d6 0x2a411e83350816 0x1a2a017c0031412 0x18ac0568675098e) (w 0x2a4017804d8cae 0x14ac32e8256805f 0x1242056c48f0d96 0x224c37482fb0df2)) (q (w 0x2b40678d0d15be 0x6e4588835f04aa 0x7c636585530cfe 0x103c44782411a5d) (w 0x95e1b88333082e 0x34a0f8c1f10a9e 0x582069c1f1155e 0x95c2a9848f155e)))) (q (q (q (w 0x2b2069c0d30aa6 0x3492056c55301e6 0x19dc18541618a12 0x29e417482c1015a) (w 0x2332056c59701a6 0xbc0568aaf051a 0x1782069c23d0152 0x153c25487190cba)) (q (w 0x8f405686cb01a6 0xbc2cb80a9005e 0x2402017c0a9009a 0x1b543ad404d8aa6) (w 0x2b619d802e8153 0x34e096887103c1 0xcdc062896b1406 0x253c01786cb0ab2))) (q (q (w 0xc4ce8a010006 0x275c01780ad067a 0xcb44c240ad8006 0xc01780ad03e3) (w 0x23b43598d928007 0x189c32b8ce31572 0xbc00186cb015b 0x35f2001c02f067a)) (q (w 0xbc00185550d96 0x8f615d889e8007 0x154433f8125111d 0x2602001c02f0006) (w 0x1c6c08f83db0dbe 0x229444e864d0ea2 0x252c37c81d51aa2 0x78444c85f2805f))))) (q (q (q (q (w 0xbc4b3831d1302 0x744a587af13d2 0x2d5c4f4402f8006 0x193432f88a5155a) (w 0x26043348bda84af 0x2442134c1e10612 0xe841df8981147a 0x27a43378b5717b6)) (q (w 0x22443ed8b0704d2 0xbc55d8d51113a 0xce4001801d1296 0xc00e872f1332) (w 0x27a431087e4805f 0x27bc3b880a884d3 0xbc19d89ee8153 0x2794001801d13ce))) (q (q (w 0xa3600e800313a6 0x784438812d1635 0x279c01789ef1296 0x2602096c01d0006) (w 0xbc4f4812d0632 0xa344cc89d313ce 0x4b6001801d13ca 0x1f1c322809b1221)) (q (w 0xd7c1be8d87028a 0x26645ab866f0c3a 0xaa616c8003003a 0x24442e6809b10b9) (w 0xaa41ef81e90c9a 0x260419b8b1b03aa 0x4b43e0832d0b72 0x252c308828d1332)))) (q (q (q (w 0x279c4f2802f13de 0x26e00e800313a6 0xbc096c33d13dd 0xc4e989e713ca) (w 0x2442017c09b003a 0x2d5c2cd83a10386 0x252c0f0809b93d2 0x22445838003003a)) (q (w 0x2cfa0e1c60d0dd2 0x1c6432e81e98b1e 0x1c7a146c5970df2 0x19a432684e706c6) (w 0x27a431d83090696 0x22445838893145e 0x2aec0ea860d0dd2 0x274c0e18981051a))) (q (q (w 0x279c4a5802f13de 0x24a154c01d0006 0x197c59f871f09d6 0xaa433784e70b1e) (w 0x274c0e189810b2e 0x744f7802f13ce 0x5d422e40938006 0xa4c33684bd0c96)) (q (w 0x16ec1848b6b062e 0x2c1c5ae8269085e 0x200c448889b0e46 0x1cd445c88b70dd2) (w 0xc4d78703079a 0x2b720bac60d003a 0x2444083892b0d3e 0x26c001801d0b36)))))) (q (q (q (q (q (w 0x227444887db0e46 0x740ba89990dd2 0x26e30685a90006 0x1a440bac4eb167d) (w 0x139c32f82c90b1e 0x224458383090cd2 0x9b42cb89e90dd2 0x7404d89810c1a)) (q (w 0x274c4f780930006 0xbc00e800313ce 0x26e2cd89108127 0x27a20e1c2d90de5) (w 0x252c36080d305de 0x2c6c001801d1332 0x29e417442698676 0x279c13489d284db))) (q (q (w 0xbc001801d0126 0x740018093163e 0x2b2017c093067a 0xcc44b340938d92) (w 0xbe475802e815b 0x532019c1eb0065 0x2b40a6c7a303f6 0x17cc44e8891160e)) (q (w 0x252c4f3860f13d6 0x74017868913d2 0x95c38f40ad8006 0xc741ed896703aa) (w 0x252c05689810dbe 0x2a400e800313ce 0x2a6475801d0006 0x27bc5c18a5515f1)))) (q (q (q (w 0x1cbc056c02f08aa 0x74054899913ca 0x95e19c81eb8006 0x95c4cc872f0259) (w 0xc00e89e503d6 0x70e1d481c2825b 0x166c478891106da 0x2a44cc894b178e)) (q (w 0x4b40178003003a 0x416082889c83d7 0x183c0fd8d2716e1 0x165c15081e884af) (w 0x26a134c6f90c3e 0x259c13489e904ae 0x4b44a5802f03d6 0xc4f380a91332))) (q (q (w 0xf2408f41eb803a 0xc0f580ac84af 0x4845fb40ad803a 0x19a4392849503e6) (w 0x1c7c12a81cb0d22 0x234459f82bb0cba 0x2f1c55981bf0b1e 0x1aac27889991296)) (q (w 0x165c1468abb0d9a 0x2b44c080a9005e 0x7400189e7025a 0x19bc13c8af68153) (w 0x2a44f4861f16ae 0x2604096802f09e2 0x23ac001801d015a 0x11b400381e88153))))) (q (q (q (q (w 0x3a056c637059e 0x109c2cb81cb8b1e 0x227c48841e98666 0xab40b1859b11e2) (w 0x324c236871f0cee 0x266431b81e90cba 0xbc09680a9015a 0x2602017c003003a)) (q (w 0xc00e802f0652 0xcd44b3402f8152 0xc00e80a9005e 0x30bc0a6400391d6) (w 0x16c2cc402f83aa 0x2b630f82b28153 0x4b61df81af07c9 0x7a620a85570a41))) (q (q (w 0x7546c383c31145 0x9a608087e883d7 0xa3631f8309142d 0x2dac3da8293199d) (w 0x267a146c28d0612 0x265a150c9a10c02 0x1aa154c99f0c1a 0x124237406b81e2)) (q (w 0x46c18d404988f2 0x1d0c1348ccc8237 0xace1d182e70f52 0xb1e27184e9001d) (w 0x113a0e2c1c50bd9 0xba62fa85f7009e 0x361a08dc2130235 0x502184ccdb097e)))) (q (q (q (w 0x1c041a085f51696 0x9843f586b30dfe 0x31218bc3b90cde 0x1a7c5794319848e) (w 0x75430883ff1276 0x3de36280f68683 0xfc21aac67117cd 0x2c9c28c43639966)) (q (w 0x294c5848c2e86f7 0xdf631f860503aa 0x19221c2c1f51b41 0x1cf440d8c470aee) (w 0x1ac29043879376 0x1e1c374406b8a46 0x1a9422b438986da 0x17d40278214871f))) (q (q (w 0x184425043938bee 0x2e6a1cdc3ff16be 0x2baa1cec0db1a3a 0x24ca1e1c1d30802) (w 0x278a1e4c0db06da 0x338c4fa43cb8006 0x259c00e8968879f 0x27f4006877087a3)) (q (w 0xf7e1ff8c4c801b 0x9a1f1c8b10dd1 0x9e34f851b07f2 0x344a019c0330469) (w 0x7459f43fd8dca 0x5d467a44279906 0x7042a3858d0c4a 0x12bc5f0826a82eb))))))) (q (q (q (q (q (q (w 0x238c09f8d870962 0x343417a80db039a 0x4fe1af839505b2 0x195c5ec83ff13a1) (w 0x15bc3b680b1111a 0x1d445ae813f0e3e 0x1894374889d1136 0xcc145413f89a6)) (q (w 0x33d419d8569027e 0x7042a3858d0c4a 0x189419280b902ea 0x7042a3858d19ea) (w 0xcc27583448067 0x70467a86250b1a 0x33d41a284ed0a8e 0x7042a3858d0c4a))) (q (q (w 0x2e46a380328173 0xce28885470382 0x704019867f02e9 0x1a8c52740338662) (w 0x1f4c19c80328173 0x4ee356813a8067 0x25a09fc76312e9 0x1482027cabd009e)) (q (w 0xddc0be41758baa 0x9ae397885682fb 0x8a222bc6170bb9 0x8a615d805b0f3e) (w 0x11a62d0859d0689 0x152c237832b06c5 0xd8e22186e10a1a 0x1d4a235c00312d1)))) (q (q (q (w 0x189c36185dd1abe 0x1b0c3168cbe88ef 0x355c65381e088ff 0x124639588568903) (w 0x141c372811719d9 0x10b422e44958a86 0x1f42251c4bd0943 0x10cc2f744a981aa)) (q (w 0x13fc28c44338402 0x1f1c32087cc89a3 0x156429044dd85b2 0x154c29144df8d8a) (w 0x13ce0018a2689db 0x154c53d83ff13c5 0x36c58744f78b52 0x14165438adf1a16))) (q (q (w 0x16ec2d88c3b07b1 0x2244583889d0fea 0x17ac43587aa8a1b 0xe761bc839c8a57) (w 0x2a1c517820b0a2d 0x155651a8b708417 0x2dd21aac44906a9 0xb1c23c456383f6)) (q (w 0x7ec217817e8ad3 0x15de3178ab48adf 0x1a422bfc5430a49 0x16ec49d4599895e) (w 0x173e1b383848b8b 0x5c60b88b8f02ed 0x171224fc49f0819 0x16fc22b45c583aa))))) (q (q (q (q (w 0x7ec58644578d86 0x178630285bb0606 0x361c2f0840309b9 0x3bc27645e185b2) (w 0x1a6434f820489db 0x15243198d80840b 0x172633085c88a93 0x179632c862b0d29)) (q (w 0x148a2f3c1110a75 0x189c65f441b8836 0x17d62af85ef8d86 0x4c2177c24705dd) (w 0x322458e461781d6 0x25bc4de896500b6 0x17d44b6861d0c66 0x1fb2316c33d127e))) (q (q (w 0x25bc1ec81fb0aaa 0x2c741b987c10752 0x2be465f89770d4e 0x6fc46282bb0c5a) (w 0x16dc472818b15fa 0xcf4275893f014e 0xd144b4855f0b52 0x163c2ca8597120a)) (q (w 0xc4bb45558b36 0x18e631385c08c5b 0x366c04881450e39 0x1be455b832d0b46) (w 0xee4bb803b12ee 0x16741a28d970169 0x141c31c803b0196 0x25dc37c86d50a82)))) (q (q (q (w 0xec31689688077 0x24615581408077 0x1b9c234865d1495 0xee4bb803b07a2) (w 0x7cc21486bd0635 0x32ea05ac5eb0bd2 0x10a4529414589de 0x1b643618d848557)) (q (w 0x1a4c14080908637 0x32da048c3530d2a 0x2f2c66b4345877a 0xb7c1c243d18daa) (w 0x4fe1e6813e8bd3 0x5ca316cd4307c9 0xc5a0b9c14302ce 0x1bfc39343178dc6))) (q (q (w 0x13a4674463f877a 0xbae17580cc8c83 0x1494063856b0d7d 0x16fc37086cf0a0e) (w 0xd563708354818f 0x175405ec6590179 0x2af4027844e8ad7 0x197e39589768c8b)) (q (w 0x622333cc391999 0x18541aa418980da 0x1a162ca846a86ab 0x197438f83db0ec1) (w 0x25ac23586dd08d2 0x1c0c01d89750d0a 0x118c01c843c88d3 0x11346aa468588ba)))))) (q (q (q (q (q (w 0x99e13385d28d13 0x1d4406d8b271685 0x1a3e4268a8710aa 0x256a34bc78b0a49) (w 0x9dc23e4699867a 0x119c673435386a6 0xa32233cd790a76 0x12941f4428d8bc6)) (q (w 0x247223ec51b0a32 0x1c045cf44a594c2 0x46e371811a8a37 0x1aae4a5801d1299) (w 0x1ab646a81931229 0x27f2357c4fb0739 0x12da358c9ef003a 0x112c6b2403d807a))) (q (q (w 0x2b3a109c2130dc6 0x71a225c3f307e2 0x1b0400646bd836e 0x31636080c4801b) (w 0x7a2128c2510521 0x18a432041e98d9e 0x13de2a384f68523 0x2422f3c50f0bcd)) (q (w 0x1acc28d409186a6 0x102616c84088a37 0x1712105c3ff0415 0x1b3c03545c58c0a) (w 0x15be305856e80d7 0xba116cd790459 0x18140a6402f8c0a 0xf0e06e83c2829b)))) (q (q (q (w 0x7aa03ec18d00f9 0x1b9405a41eb95be 0x27843038a1c816b 0x28743008a148c83) (w 0x1b962788c4a8d83 0x112c21f858f0029 0x1d41b887fd0b7a 0x25a21fc20f0aba)) (q (w 0x17fc21f8c4b0456 0x83a115c00109e2 0x2f201ec659007a 0xfcc55e443f8822) (w 0x112e00a8013001e 0x8ac22585bd02a1 0x10fc368803c82a3 0x8ac27881510822))) (q (q (w 0x112c208803c82a3 0x54418f86e3068e 0xf611585bf09e2 0xf20a8c2050739) (w 0x1044120403d8b1e 0x14b41b8833319ba 0x7450e860912b6 0x18f2102c03d0002)) (q (w 0x2c2115c4110cb2 0x132c60b42418b2e 0x8ac12087d306e2 0x17fc29686090e56) (w 0x163c01e84f10002 0xc1a102c55d040a 0x1574102822b0b2e 0x17fc296803d0b1e))))) (q (q (q (q (w 0xa8201ec4f10002 0x436087d30e56 0x256a102c03d003a 0x267a115ca150c1e) (w 0x312c13089430c1e 0x9062ff822b0e56 0x19bc0d0cb130341 0x13c42ff82410666)) (q (w 0x81401e8001003a 0x2d5414e85f6807b 0x2742102c6db0d66 0x13ac3b6844b0c1a) (w 0x19bc2c7827909ca 0x72c21042418bfe 0x78c34a84e509d6 0x8d417d82c90cb6))) (q (q (w 0x26820e5c5ff0482 0x13ac2f282cf0e56 0x265a0f1ca1d060e 0x13ac2f282cf0e56) (w 0x430389e10eda 0xbec0f1803d003a 0xf400e8001046a 0x98439582a883c7)) (q (w 0x19bc32289c902ba 0x14b42cb858f03c6 0xf40e585ff003a 0x256a01ec5110002) (w 0x21ea0aec9e10c26 0x78e1f983f507fa 0x269c4cc803d1335 0x90661a8222846b)))) (q (q (q (w 0x27da14ec33712c9 0xcce2ca82a98006 0x117a1a3c00311fd 0xea1cec461093e) (w 0x351c46e43fd866e 0x3bc47f889f0576 0x14242c6852513fe 0x1b142af862505fe)) (q (w 0x25dc19d89a90d32 0x247c1968991066e 0x151221fc4eb0b6a 0x2e2444f444b8c66) (w 0x29c2db88ff037e 0xff466889f1087e 0x166c48f83a90abe 0x18446a043fd8d32))) (q (q (w 0x6660cc8644887f 0xcec4c883fd1351 0xff62ca89ff065a 0x1e9a230c69b0a39) (w 0x1b430b449f80f6 0x16f63c28aea8a3b 0x22443ed8b071465 0x18240fd8d53113a)) (q (w 0xff401e8a268bcb 0x282c19c8c728c2f 0x2b4231eca270c2e 0xd0e16789c10686) (w 0x238410a863f05fd 0x31cc33786db062e 0x16fc02780971a6e 0x8ac0ae8609143a)))))))) (q (q (q (q (q (q (w 0x42ff863d12b6 0x57630b8a0b144e 0x158418c422b9b1e 0x285430889e1062f) (w 0x8ae4ad815d0456 0x28544f086c308c9 0x8ac50e86050c16 0x8ae2ff895b02ba)) (q (w 0xa9a31ec33b1351 0xa9e210800b089e 0x11f2210c40709b9 0x20bc5978225003e) (w 0x1f343e78a350f42 0x7ec57582f90f8e 0x113e27d82d90cca 0x5742b7846513c1))) (q (q (w 0x355c66582b288cb 0xda419d87d51352 0x73c0e984fb0cca 0x288c4e784650202) (w 0x1ce40ea8a150c4e 0x18f2159c2d902ba 0x73c5118d5705ce 0xda64e781d30e86)) (q (w 0xacc1b48d450fb1 0xb6433284650202 0x2854313873909f6 0x2782159c15d03aa) (w 0x16e42f6842f170e 0x145c1fc85dd096a 0x21b442f8a2b125a 0x1f543eb87d9150e)))) (q (q (q (w 0xacc06a8c5306d2 0x1ce40ea8a150c4e 0x5744e78a23039a 0x19944ad81fb0456) (w 0x185c505897705b2 0x10dc4d442b389f6 0x3743a183698676 0x1e8417a82f90446)) (q (w 0x288c3ea87d715be 0x7ec115815d139e 0x25dc16c866512b6 0xb9a21bc2b309f6) (w 0x288c19d89a906d6 0xcec64e89a888cb 0x2ccc3e687a10446 0x288c06e874308ca))) (q (q (w 0x7c2044465939e 0x1e845c28225089e 0xbe43e387cd160e 0x10dc6ab846515d6) (w 0x256c0fd822b02ba 0x13ec4bb82d90cca 0x161422744378566 0x40459780d50ade)) (q (w 0x256c0fd82b3086e 0xace4bb82d90456 0x7cc21bc4291829 0x28d43918b2f0a6a) (w 0x40406a82f90f8e 0x57430e82d909f6 0x27843538622889f 0x2d24214804b0bf2))))) (q (q (q (q (w 0x1c8c41785190ae2 0x2bac17c87c70f9e 0x185c50584fb1446 0x57430e86d705b2) (w 0x2d22025ca1d089e 0x57430e8723086e 0xbd41a8863c886f 0x57451184370f8e)) (q (w 0x3743a181f305b2 0x7cc0fc81f50096 0x25dc50e844f139e 0xbd41b4822286a3) (w 0x1f543eb8adf0f42 0x3742328743061a 0xda616c89cf1446 0x11644f0856108e9))) (q (q (w 0x1e845a4822500a6 0x1f1c3e6838b0e46 0x2bac17c804b07f2 0x8ac227835106d2) (w 0x13ec3ef815d0c3a 0x25dc1598a1d05b2 0x188c153404b92b6 0x17422b86710966)) (q (w 0x75450a8cd50b7e 0x187402581cd0e72 0x25dc1598a1d0dae 0x256c0ae85110a5a) (w 0xcdc0ae404b860a 0xc9c4c8404b8096 0x1764d4815d0096 0x2642153c66f07a1)))) (q (q (q (w 0xcf40ae804b065a 0x12fc55a404b82ba 0x44442c415d9666 0xea408c42b3822a) (w 0x166c4d4891f17de 0x272418f8a950662 0x3cc291840f0836 0x289c1f789ff0aa6)) (q (w 0x165c17f411987fa 0x46650581610232 0x289a17cc2c708e1 0xcc419b89a90e5e) (w 0xd461988c72864f 0x17a08cc3270231 0x147c28c84fd09fe 0x16541a88a0a80bf))) (q (q (w 0x4644f8804b13fe 0x46419b8a268233 0x56e5dc815a8233 0x25d42ca846b0cbd) (w 0xc9e57e896b0aaa 0x8921a8c69b0301 0x6040eb85b91a5a 0x107429143698c22)) (q (w 0x25ac396803a8717 0x1b9c09f895f0aaa 0x4fe2bd8d6e8077 0xda21e8c0591919) (w 0x1661e880590852 0x56a06fc0eb01bd 0x11a44bb415b8aa6 0x25ac01d89750e52)))))) (q (q (q (q (w 0xb3c3108c4a86d3 0x56e0ad836887a3 0x259c01e859512d1 0xda401d897502b6) (w 0xee1b485a9064e 0x148a0adc4cd1329 0x1e8c1204327895e 0x320a0fac1f50fb6)) (q (w 0x1362db804d09d6 0x3432120c58f1905 0x23ac4fa436981b6 0x1be430083ce886f) (w 0x13f42158c86879f 0x128c0ec82f1184e 0xf7c68c846917f2 0x278c366835f07fe))) (q (q (w 0x197455787190e3e 0x1c0c4d98c83093a 0x27d42dd89d50df2 0x165c2c78a2f150e) (w 0x224458388931566 0xf3c374889b16ba 0x1c7c1a9869085e3 0x320c275842b8cba)) (q (w 0x2d5c2c7866f0b2e 0xbc647582f113ee 0x2284227c3310075 0xe6401d445787fe) (w 0x278c29480cf0602 0x31144ea8a2f08ae 0x1fac1f286a50d6a 0x193433084b30272)))) (w 0xf44348828b129a 0x27d4337826111c2 0x28b89d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,2072663),(2,1491011),(3,127557242003632),(4,1805979735667294212),(6,139104664338552),(7,119860593524869),(8,75264118746180302954217619),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1067471873238474900),(14,16979255381),(19,841892323337252785722359177236),(21,8781695141207319584934),(23,1072164286016540534145626316841),(24,1098997070630109317),(25,139103322169537),(27,103669226418631032005124134),(29,1474612),(30,123703179010133),(34,9150553451591300604024),(35,75264155684704446714396840),(36,8560262142083443753095),(37,138546787311701),(38,557138912105547448268352651350),(39,15504023687),(40,64987179143083960426365063),(44,484616594847445934642466480918327367901189),(46,9297915686062572347456),(47,841831266642862133021270769670),(49,117661167575174),(51,124809201172684),(53,70126147119328881762795688),(62,386578382959305066761281567924922548912145),(63,112163609108552),(64,11363433064927097757716),(69,125908377215123),(71,16779108542),(72,127557309030589),(73,139104932896936),(74,47522050948155554692703369871835144196),(75,15504023718),(77,123709285892126),(78,57430433512784046031290513),(79,7084369465202650300469),(82,604186074354943536046754136232),(83,136904298856605),(84,89464347903048400192700433),(85,108202919607636518030991401),(86,127007486189744),(87,36573732677492677997305878),(88,981897982156013608),(89,124825428261896389149515817),(90,59487334344221021694586083048166318178),(92,16980566252),(94,1099005318041018564),(95,1396163717401862163),(96,3984960646211910934569),(97,124824616379946375282081811),(98,139104932913368),(99,69823915677937673894011027),(100,7563957791726800871560),(101,139104731390142),(105,255046176679795873351960272937),(108,36574064795469738422878230),(111,7969714102104635875461),(118,9335174033409303806120),(123,136905708183753),(124,76170185763930494244798588),(127,604186074354943536044875063464),(130,13909299928128272351273),(133,626467786025566774630070681732),(140,16912916604),(141,8523251546600273862791),(143,6247608631151459093943436681060393),(150,106115489988767),(156,12953575596),(157,1130522268155822230),(159,12544348973408069525572),(160,12483674284),(162,7563953288127307718796),(164,487301963811353665401371977905545115148292),(165,11363577191111229612061),(166,1072164276793168497290850508841),(167,1071986467646464175),(168,4612172453921891459101),(169,255046176679795866753950859272),(171,1139540460379021462),(172,4464580488032411901983),(173,38552277399015948238422725936553730244),(174,6247244621162348395399592877989894),(175,9150598489237043282040),(176,123709756711093),(177,139100905914525),(179,106115557081245),(181,9187518998432538239112),(184,623979814880775734392358338700),(185,58337570662403731816161428),(186,73752924587181618950193358),(190,11363757328498919055401),(191,257522661221262924919569956886),(192,13134536697924534214661),(194,139103322153153),(196,116011966808201),(204,1121523316177944776),(207,711647912471830561),(208,9298230997419579539653),(209,11363577185613537157125),(210,139101174472878),(211,1035953269896061033),(214,89464347903039054343880711),(217,106115489849489),(225,250090184470570409514183761951),(226,2109625644049759195789689912344598),(227,534854480019712092008292262036),(228,139101979811997),(229,8301989706253074374761),(238,10773132750418941878276),(239,247607956756593339174915981316),(240,108202661339699891323461673),(241,7969961794035753451574),(242,586846752337617685906125824068),(243,26297162171439285639913479),(244,125908377288905),(245,69288118900976797830923147639467089926),(247,1607818055877165076),(248,136904230830134),(250,130870057143776410199203876),(251,1139548161054335159),(257,262460819745340580137078677510),(258,9261337509272361509036),(259,10847144912193109417990),(261,126034354072506568654004260),(263,125907840344228),(265,1040455772629557383),(269,89766579484054497595400233),(271,6715317451105015078933),(276,2109551357672841624852033526038545),(277,9297915686063780323413),(278,4990042280206309504225031604060308),(280,13134550210374361653293),(281,9076843046387410395302),(282,9150598488138068787264),(283,1117005970977054840),(284,4464575992129231691817),(285,136352394838070),(286,215421213909605466986906886161),(287,139102114029751),(288,1013427577728630870),(289,123709353959584),(291,16712114407),(292,135255903707313),(293,1139548157161939118),(294,32038895686789422668677150),(296,869289845570257029),(297,4464580473187998277668),(298,864795044384989340),(299,5132068673491790788065318878486569),(300,4464580474287509905446),(301,12953534641),(304,15503728817),(306,4575283464424686755886),(307,107598382910851808959635501),(308,14647106643980540108804),(309,7084207323526202335329),(310,16980025518),(313,1387177408666705956),(314,7047201228890256613414),(316,130857454665901),(321,1067448230181314708),(323,128108607766600),(324,9298203975272059240620),(325,4685801187111423484467645034471510),(326,7261357684284088551168453196193858),(328,125907840344240),(330,1396146124410445839),(332,139104864895076),(333,1139548161054253230),(334,136902620020788),(336,8486529200182671515712),(338,1035945575865442438),(339,136904768807102),(340,139103657705574),(341,13208765033582005379173),(344,15237573608719084118071),(345,1135025313731870844),(346,11363649242107862032389),(351,10921269719486788083750),(353,106113677393948),(355,119860794826885),(369,8486529217774857560160),(371,14905446628856175190060),(372,609138438975003871660595593416),(373,7748474768760792842387),(375,16711999713),(376,9335065928871674060886),(380,65894427067769522454855813),(381,1035953272043544681),(383,1135026966690889852),(385,13134545706772720951337),(387,1035947774888738918),(388,51177428023221085351112044226535464966),(389,1071980419862626473),(394,1013423179547607080),(395,16711999689),(396,16711999704),(397,136904567357655),(400,3210102794234831880214),(403,972894631527817364),(405,9076770979996205637767),(409,139103657795686),(416,30528992889953937791459348),(417,127008962519209),(418,137455463833775),(419,85770229178396),(420,8560302678878136615108),(421,13134568225872583925796),(422,75264709114047156185727048),(424,13134536689678197006341),(425,12819341489),(426,127008962699471),(427,14610298723676822274079),(428,9150598436452632551447),(429,11363487112521276694548),(430,126039851215756278637076500),(433,70126220901799928511668391),(436,11363577188362450542621),(440,123708548628649),(445,102770058275970783923052564),(446,3948067158065498464297),(447,13134550211474074664996),(448,257522661737839316826474324009),(449,139104060031133),(450,2150098843603716459575852614696964),(451,2535563671855190644012429787316228),(452,36573843258872979374972948),(453,972894631258914949),(454,869298644079050780),(455,9039760383413524357277),(457,609138438975003871658447847592),(459,1062973220607885481),(461,7221379655909367276171702131302441),(462,6653432566578965862610439078215684),(463,1135012671898681519),(472,139105000005837),(473,15827761329388399509577),(474,1008911878036856928),(475,32039670540121858879045636),(481,25692699261630871540932613),(482,15237474523478155927583),(483,1139548161256030396),(484,36573843348953220205944861),(485,139102583947348),(487,9335016338144791158870),(488,127007553233065),(490,11363649248705133297709),(491,123705863176220),(493,139104731275453),(494,136904633532470),(495,107598382910852910686052425),(497,36573843380487762640928788),(499,80273342496835),(500,30225949719762040749342724),(501,487301963811353673864738312059618219671556),(502,107598198429891477224464425),(503,14430150837),(504,108311694327940),(505,109411205955716),(506,116008275722372),(507,124804368744580),(510,138555177050236),(516,886454532439467932373360123908),(517,16980287661),(518,11953940565911115702276),(523,14295834757),(525,1031443076219510932),(528,765078077844845233383405953065),(529,1026935627428962436),(530,1026937276696404100),(531,9335034403677772824780),(533,1139541561568764095),(537,108202919607636518232317959),(539,139102583029846),(540,12027664488512367419398),(541,136354543009912),(542,12027736550504854511622),(543,89464237222577361335427080),(547,8744301683124866555945),(549,1121530462735098057),(551,1581108),(552,1035941177416278150),(553,15436906723),(560,15827752322189144653844),(563,609136927743874817037295599753),(566,1139538264174731440),(571,75264081897717705106325636),(575,136904567357641),(576,255046176679795871702692831273),(578,112163072237632),(579,16980541645),(580,15053020595190753755202),(582,112709740839044),(583,1139531116745236680),(584,7084207323526202368121),(585,113809252466820),(586,8486470664937690030214),(587,120406322233476),(588,136353133355128),(589,1022440824767094985),(591,1052281676603528315020660416529),(592,99135754595081671299113028),(593,886464203882927368394676707396),(594,74960153126169989732040734),(595,933472079474217322540253487145),(596,14647097636781151133702),(598,126035128835749417312296977),(604,3800484193329906098249),(606,13208337187768711651407),(608,37782068178780599597047837),(615,74961259836229473207877752),(616,1531274456545263635),(620,8412670170691841892436),(622,93393320049403090404974596),(623,136903493566660),(624,614086265990512376832523165749),(627,139104194322604),(630,123709353918621),(633,136347764326487),(635,1013429219948675141),(642,15384967400829850394653),(646,933438225492970886117168898080),(653,1130530513351966886),(654,7969898751339095310469),(657,118761551593620),(661,2231322579063310801896093310566414),(674,1121530463204942039),(676,139104932782281),(689,11437445226701668032534),(690,47522050972915565068371924547673440273),(691,1135043453593067585),(692,70125741290952663082532997),(693,73752998423698609201070285),(694,18740379571072435893780502),(695,31133049917338539434254358),(698,31133566511758590756855849),(699,4464580470439084851220),(703,1098996520874295444),(706,93997782959226897801060393),(708,7379517371482253041727),(709,9150598489234090483832),(716,1071986467445186736),(728,13208337187768711503919),(734,257522056684620191652699734036),(736,136904768676053),(738,31133566403653505653219348),(740,1044947826982125741),(743,170158797070203461017491916287379673071620),(744,139102516682909),(746,1031444175731146949),(748,188030649032726),(749,1062977070777794724),(752,255046176163273525740431646761),(754,4464575975085928947734),(755,1108004270018969747),(756,2150098842696874520912291057254404),(759,16711983320),(760,26296424243129542303277076),(761,206716307021865),(762,16711983329),(765,1071984270166769830),(780,11437373174605322559519),(781,26297272838398426908868639),(786,123709555335328),(790,767581161964500669508966826006),(791,20737630312),(796,136904567349461),(800,9298194951023394496617),(801,139101979730077),(802,1040457422366949576),(803,881516070503235680685217357860),(804,3099179116718851145732),(805,188022327271443),(809,1639370194458083372),(810,1639378441399271468),(817,1387154318989631524),(819,886458763716739102561779728391),(821,11437373169107428777991),(822,201218077605934),(828,76469022657601429519638569),(829,126037490032514844821200937),(830,139103724937409),(831,139103322153120),(834,6653437518339196800118881595760708),(836,8523368657784918950023),(839,13023838211936069525533),(843,9002970490149545115734),(844,138555176222760),(848,1945622115810689074),(852,118761551593493),(853,1139528367697362984),(854,8264852992934283845665),(855,4612077878327770497053),(856,1139547059529613432),(861,1022421581635739802),(862,534854480019712094758950379668),(864,9298194966416557285481),(867,1139538264443338948),(873,69292256797301140698157940413340917796),(882,1044962122244104368),(885,11363649245956488470569),(886,1337602078234935316),(890,337597993417555398603645537157751930953759),(891,93997782959210404992327709),(899,1098997070630109345),(911,16980476092),(913,3383639),(923,1751936540138848260),(925,1769950938648330244),(926,1787965337157812228),(927,886396201694690895436865437737),(928,1751958533056086060),(929,1823994134176776196),(931,1842008532686258180),(932,99135754568056224505733137),(933,75566940623001156505264311),(935,3514653),(936,3547445),(937,9187541525778134745284),(939,136902083084342),(940,16710631478),(942,135255568162993),(945,16710631476),(946,1769972931565568044),(948,475416730865577113395986358325),(950,981897982156275784),(952,139104663568468),(955,2793757),(956,4295393320),(960,3514655),(961,3547423),(965,119311306784854),(970,16710983744),(971,10920940888539839766533),(976,3481897),(977,3547433),(978,126034501461787381667758092),(980,1783483730447679532),(982,1819512527466643500),(985,139104127606967),(987,14942340130748496445506),(989,32038895664264827462058000),(992,16711999714),(993,13208413752811003355174),(997,160950945671151468505186172948),(1005,3547447),(1006,1878068121400131634),(1008,869275001425002550),(1010,139103792062657),(1013,137454927274174),(1018,3547457),(1031,3449161),(1032,1860034478551121942),(1033,2941257),(1037,14610298737421724516418),(1039,127007083511974),(1041,107598235323386772274356229),(1044,37782732284096247601995805),(1047,3514709),(1051,70126220906302428157116551),(1055,80273342496875),(1058,1026900988382969956),(1060,900800198816596040),(1064,3514721),(1065,954843394345042004),(1067,864771401797632064),(1068,1134987379439861884),(1069,963850593599782998),(1071,3514711),(1072,3481957),(1078,3481959),(1085,819735405523927094),(1088,1035908187637710950),(1091,1008886589873487968),(1092,1860053722890649650),(1095,1139534415280119956),(1098,28253823080),(1103,26296534901074886576562205),(1104,107598382910851808959569961),(1105,126034354072493372836585513),(1106,544994935452770340),(1107,1134992872366907445),(1111,51177427936563469212387987540404125700),(1112,13909259409475521249300),(1114,8449581680390435315848),(1118,711654512695975969),(1119,123158255108150),(1125,1135034664748851407),(1126,1117012568181407864),(1136,127007351972033),(1141,2072805),(1157,2048751176628746425861783922286597),(1171,1035953266741813289),(1173,11437373174605322534943),(1174,123314344747336099095494722),(1177,36573843348953219870400532),(1181,257522057164172478927826354196),(1226,1071984270032773325),(1234,138551418126390),(1237,139102650753183),(1245,67),(1247,1139529467276443844),(1248,129757875667113),(1249,136903627808925),(1252,9298185943824139755625),(1254,1116972980930379896),(1300,1540287703248683081),(1302,188022327517206),(1303,3416421),(1306,3383607),(1308,65892360838755939798630540),(1310,11437373172956055117855),(1311,16980582636),(1312,16980476117),(1313,12544348973408069525524),(1314,9150634525732254580777),(1316,8053588008),(1321,13208364209916567396422),(1322,119305065365576),(1324,119305065463880),(1327,118761551708341),(1329,11400380605617169367072),(1330,16710631464),(1333,977373484559269928),(1334,16980082869),(1335,16980123829),(1337,1139547611433074904),(1338,1121531562716569813),(1339,8053489704),(1340,16980025517),(1343,2548021),(1347,3416405),(1348,29319845709414273399390228),(1351,73753182891143743537709225),(1352,105557411676200),(1353,4295409704),(1362,26296534923593984560586772),(1367,16980287693),(1368,972894631259349140),(1369,15101141152),(1370,1387138925356941332),(1372,16980418748),(1374,15504023750),(1375,16040542380),(1378,139104999874748),(1381,125908377215157),(1382,3088693),(1391,3416373),(1394,16980222140),(1399,119305065381960),(1401,257522057164249056065618214932),(1403,12819292332),(1404,139104932921560),(1405,128150748948012475185659933),(1407,963858837386477632),(1408,88521222914112),(1411,3383655),(1416,16980287676),(1418,16980476083),(1420,703187724824897537175839735820),(1421,136903425425460),(1423,136903425425462),(1426,8560262140434176311432),(1431,1396163716931960851),(1433,1387141674270367780),(1435,1396149973036736550),(1439,981901280825409620),(1440,89464348029142593159110694),(1441,12544222866021097578525),(1442,107598124629397786098835497),(1443,8412616123095850721344),(1444,188022327517254),(1450,16845750444),(1451,16980435134),(1452,1071984268556165296),(1454,3514697),(1455,12544240884268099321929),(1460,267426484283635819374929559620),(1464,11437373174605322436639),(1465,139104731644094),(1466,1396146124611698710),(1468,89464237222577360865640456),(1469,62870636653085369849487502),(1471,8523260544995784310824),(1472,1396198901304148006),(1473,1121524414547656776),(1477,136905708339413),(1478,11437274089915827929119),(1480,7084252354570109820981),(1481,9002984003701568995476),(1482,1098995421160833093),(1483,130857454641328),(1484,125359425880094),(1488,414379000178327572),(1494,1013428677173125280),(1500,123709555318944),(1505,36573732677488828767059990),(1506,139105000005820),(1507,15101141149),(1508,9076843046387410083975),(1510,1071983718196297894),(1514,1071982620496699568),(1524,9150233644883486449693),(1525,1040449725718405270),(1526,13873086560494963662889),(1527,9297978755151536250903),(1530,9298185943824139460677),(1532,15384967400829514850324),(1533,2150190453584585897409895756611588),(1534,1139534415213011140),(1537,2150190453584401461496005454520324),(1539,1531277205727518788),(1540,9334903781686459678748),(1542,1117010918913966200),(1545,108202698242201285109932073),(1547,981897982156210240),(1549,869298093987987615),(1551,11363757329598631878676),(1554,869298093987979421),(1556,107598382910851807147368453),(1563,14905446628855839596585),(1565,13208337187768912715823),(1567,3088741),(1572,138552894521374),(1573,127558852673712),(1574,13134568226422474448964),(1577,15089819494550180372486),(1578,574474002033395896488501248134),(1581,136903760986196),(1583,127008761372873),(1585,262463237744553761983627837444),(1586,881451090740431394915691765796),(1589,8412679160296561352741),(1593,138551350992993),(1594,4464580466589988864008),(1596,24093073512),(1601,981902380337037398),(1607,16980082861),(1608,1008926177124515936),(1609,1139541563179376841),(1611,1117012568382709880),(1613,1135017063770292289),(1615,1135032457134612545),(1617,1135007168165584950),(1619,2941239),(1621,1121530462063993028),(1624,9297978721614351212598),(1628,1135024760351801409),(1631,136905574121688),(1637,11437445232199360462895),(1640,3210116308882340356127),(1641,1108012517094400198),(1642,136905171460325),(1645,11363649242107862130708),(1648,136903627808937),(1649,16980590821),(1653,126457260597382),(1655,11363649243207575085076),(1661,9076770979996407218326),(1662,1130537661184376980),(1663,37480722203628425615786021),(1664,15200585535083281694728),(1667,12544240884268099248148),(1669,11363577191111095369757),(1670,1387141674270367764),(1671,1121515068766961797),(1676,107598235323386772274618404),(1677,107598124516805045628854313),(1681,1134999473195065384),(1685,972894630990553221),(1689,36573843357957120254713887),(1694,139102651064501),(1700,15101264017),(1702,15101141137),(1704,206716306792489),(1705,206716307038249),(1707,11437445230550093045801),(1708,139105000128717),(1716,93091014645392451370721300),(1724,9076770979996205965462),(1726,136905573990601),(1727,36875853429412795251048468),(1728,1139547610493419735),(1729,136903627808916),(1731,11363649245956354228265),(1732,227054990303302),(1734,11474329710398745780265),(1735,16711999717),(1736,3991977687542609296293890848450006720660520964),(1738,2150098845719447346883892655210500),(1741,139102651064477),(1749,1837536825003573292),(1750,11363649248705133256724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e2180c02f089d 0x260c18e803b09ee 0x22445178b070602 0x25346a9889d1126) (w 0x16dc14589f713ea 0x27fc395899b09d6 0x1cac4cd833905e2 0x90211cc2f113fe)) (q (w 0x8e611c82418b2e 0xa42145c0db183d 0x1cf215fc20f057e 0x3f408187a90346) (w 0x166c48983ad075e 0x1d446ab831102fa 0x354c0fd889d0fb6 0xec16c89b313f2))) (q (q (w 0x2f5403141a38662 0x19bc1308abd009e 0xe4a031c1a313ee 0x1b6c33785bf0c2a) (w 0x18c19c894c8347 0xc06192898280c7 0x163c026406380c6 0x8e403189e30aa6)) (q (w 0xbc44ff872b1336 0x4e40d28c8e809b 0xbc21b4063877a 0x224c4488a2f160e) (w 0xcc401d86e9113a 0xc045ab89f70c12 0xbe19c8063129a 0x1cbc394899b13fe)))) (q (q (q (w 0xea026c04d13e6 0x1ec3d241a5865e 0x194411881d1056e 0x1ca457f4231945e) (w 0x1341e6802f13fe 0x320c2da842a8473 0x2d5c2c7866f0b2e 0x23ac6358388856f)) (q (w 0x13415b89f7079e 0x19dc0b188f301b6 0x1c7c1a980b916e6 0x1b3401d8aaf13c6) (w 0x27cc37c865d0e32 0x266c39589ff0e5e 0x1d4468642f18472 0x294c19488711306))) (q (q (w 0xf3c47589f50852 0x27fc02682b713ee 0x266c39789f30e56 0xffc1e443018472) (w 0xbc4180837113aa 0x19dc0b188f301b6 0x1b345b9803b0cd2 0x2e44f1835f06a6)) (q (w 0x1974557871f0e32 0xf3c47589f50df2 0x27fc02682b713ee 0x266c39789f30e56) (w 0x298c17b42f18472 0x36c180c2d906da 0x27cc1788240863b 0x90611c899b0e5e))))) (q (q (q (q (w 0xd7c1ec88950fe1 0x27dc1e7818b14da 0x244c1d4804d056e 0x27fc39789f30b36) (w 0xbc611c899b0e56 0x27543748c3f07bd 0x1c6433b864d0616 0x23ac4fa86f904da)) (q (w 0x13415b89f7079e 0x1b34120872f13e6 0x8e44cd872b13fe 0x199c07e87428617) (w 0x1e343a082df061e 0x97c01281dd0f12 0x28bc58385cd0b96 0x227444988910fb6))) (q (q (w 0x193414286e90b76 0xc2c4f18a4104da 0x27d44d989f90432 0xadc4fb83cf11d6) (w 0x166c48983a9009a 0x1cac4ff872f13e6 0xec17882391336 0xaec0df88d2804b)) (q (w 0x1341788025129a 0x266c39789f30076 0x19dc14d40258472 0x29e4012898309ce) (w 0x27fc37c803b0d9a 0x9611c899b0e56 0x1be42c78d591905 0xf3c49941dd8b2e)))) (q (q (q (w 0x27fc02682b713ee 0x266c39789f30e56 0x9b64f180250472 0xd7c0ee86cb07f2) (w 0x1cbc4f9865d0e3e 0x8e44cd872b13fe 0x21a415584708537 0x253431d835d0256)) (q (w 0x4ae33489f713ea 0x27d44ea83ff04d9 0x266c39589ff11d6 0x4aa136c9e30472) (w 0x9b434883970536 0xd7c0b188f301b6 0x320c32e846d0e3e 0x278c2c785b50b66))) (q (q (w 0x23ac2cb81dd0d96 0x13415b89f7079e 0x1cbc4f9872b13fe 0x90437382391336) (w 0x18bc685412b804a 0x13415b89f7079e 0x1cbc4f9872b13fe 0x9416c82391336)) (q (w 0x7740dc88f283bb 0x8e44cd872f13e6 0x6e412a41dd809a 0x260c0ee89e31622) (w 0x4ac127867709ce 0x27fc4f9802505da 0x8e44cd872b0e5e 0x3a407c4025809a)))))) (q (q (q (q (q (w 0x3660fd80d8809b 0x59a074c57d13e1 0x2760d4816d013a 0x303207cc3bb02cd) (w 0x15ac60b412b8b42 0x454344416d8d9e 0x77617085e88353 0x9064ff804b13e1)) (q (w 0xb6466d84210b89 0x9b6001824084ab 0x3fa14dc0031321 0xa0c34640ff8d02) (w 0xa1c33782610512 0x1c340fa86a08507 0x13740838d87049a 0xe0432880dd0622))) (q (q (w 0x181406082550b0a 0x13ec0ea81fb0b76 0x3cc55842ab85b2 0x110423742b78aba) (w 0xb3616685c885bf 0xb86479803d11e1 0xbc6641803d167d 0x27a2185c54f1561)) (q (w 0xea197c9f7007a 0x5cc12d424b8496 0x23c20b9c1ab058a 0xba0d5c57b0b02) (w 0xc4f9402f8006 0xd7600189f48663 0x282a1b8c4af0d29 0x2b7c369439387fa)))) (q (q (q (w 0xecc3e7439783aa 0x21842bd86468733 0xece3e7882f0f9a 0xd061a0869b0b79) (w 0x21843e784611689 0xde406d8afb05fa 0x1faa1ddc58703aa 0xf263e0866f0d66)) (q (w 0x260a1e7c2ef03e1 0x1cb41e743fd8a9a 0xa6c1e7c33b12f2 0xf3c4c880c507fa) (w 0x7541a0429b865a 0x27621a0c3ff0c22 0x11242fd43cf81ee 0x290c02543fd8ce2))) (q (q (w 0x7d43d44421803a 0xecc139883102fa 0xb6430881d516be 0xac40be87ac8857) (w 0x219442e875103ea 0x75430882d91a32 0x10de19b803a8563 0x110616c81d51275)) (q (w 0x4c406f806107e9 0x37e3628caa80c3 0x3432224c38b001d 0x10c429b445786de) (w 0x843a144318212 0xbdc1ea82e70212 0x2cdc1888b2f05ea 0xc1400287db0ea2))))) (q (q (q (q (w 0x774189402185b2 0x7761828005061e 0x2802189c3a10791 0xb644a78d870332) (w 0xac450041998536 0x1d0c3e08d8f0b72 0x6643e38a35017e 0x1416c83c303ce)) (q (w 0xa6c4a78a05060a 0x27cc00e839309f6 0x10da05fc43713ca 0x741c980bf06de) (w 0x29642ac89f313ca 0x1b9c18c854d0ac2 0xcf419d899d0626 0x19ac18440bf85de))) (q (q (w 0x143ed875103ea 0x6660ea82d9060a 0xc1400283770b9d 0x292177c2f50563) (w 0x1b0c2df8659066e 0x296277861d067a 0x10aa184c54d0631 0x141a081e70952)) (q (w 0x15ec27d82d9060a 0xcdc18b8996866f 0xc244cd801d00ba 0xcf44d18943017e) (w 0x2e2c4cc43c98536 0x267c30e86d70792 0x2e2a052c763014a 0x35f21e4c61d0dae)))) (q (q (q (w 0x17419b89970ac2 0x268c4a180bf003a 0x14ea02ec29b067a 0x110c0b586b90246) (w 0xa6c18286d7008e 0x82c40640478a9a 0x2d1c308816b8e92 0x26a42bd8047132e)) (q (w 0x1744cd854d018a 0xf244cc80a51192 0x250c0ea85c3017e 0xdc2023c247067a) (w 0x335432c80bd01fe 0x11c4cf86c30b7e 0x1d8c19e861d05da 0xe843b48762808f))) (q (q (w 0x187414d82a7090a 0x1741e4899880bb 0xcec184899b008e 0x35406e82b0808f) (w 0x11c39680be80bb 0x2f65e48836814b 0xc246c7835d1429 0xffc4a540bf814a)) (q (w 0xd044f140c59292 0x1e845a040ff93aa 0x15342ac826c848f 0xc32136c0a50632) (w 0x1bac1ea8361070a 0x346443287db0ea2 0x1418987c10b72 0xb643088047060a))))))) (q (q (q (q (q (q (w 0x37405f81d50536 0x1aac4fc80ff01aa 0xcf405285590482 0x9b44ea80bf18b6) (w 0xc5c21b83190a9a 0x29600783f4808f 0x2f3205fca3503b9 0x1cb44ad40ff8852)) (q (w 0x29600980a484db 0x1f6c3a882ef0621 0xcec4cb429b85b2 0x240c30d8a64854f) (w 0x11c4a9842f0b36 0xcb44a042ef85b2 0xbbe3738a7705de 0x24ea184c59d0161))) (q (q (w 0xc5e203831383b6 0x253436e83db1589 0x256469186f90006 0x1ca411543198676) (w 0xcec4ac8001003a 0xcec39489588457 0x12f433383b6866f 0x171c06288e112a6)) (q (w 0x2d0c28f85af0d36 0x2a1c583885103b6 0x224444d88b10fb6 0x15f44aa889d1126) (w 0x12744a580db05b2 0x17fc3f281a6818b 0x167405880c50dd2 0x16841ed8bc512a2)))) (q (q (q (w 0x240c0c88a6f0076 0xcdc4ad86f90b46 0x252c115894d0dba 0x2c619d89590632) (w 0x1684062c65d0611 0x174435583950e3e 0xcec4ac88e31a46 0x31438f40b18162)) (q (w 0x256c1ed823f005e 0x1b7c19d89590e52 0x96c612402f9282 0xbe058802e818b) (w 0x29aa058c6a519f9 0xc520d3c511005e 0x76e5dc85b709ca 0xbc4a781a70382))) (q (q (w 0x8ae2ca894c834f 0x25640d3894b007a 0xbe017894f0676 0x1aa015c61f0055) (w 0x1b92035c557082a 0x1e042b241a78c3e 0x1f543ec82b9095a 0x18641d48107113e)) (q (w 0x254448188c311c6 0x25240d881bf0372 0x29d407b81db0c4e 0x250c36a8955128a) (w 0x25043738a770676 0x2f1c47141db865a 0x166c4818aa501b6 0x76c4a582ef1292))))) (q (q (q (q (w 0xcb453b894106de 0x2534001895b0dce 0x16542af833b1286 0xbe017894283b7) (w 0xc115423f8e56 0x76c4ac823f12b6 0x253c397802e83b7 0x53c393402f83b6)) (q (w 0x197451f414f8cee 0xc22115c02f12b2 0x8ac001894d0b42 0x256419d894304da) (w 0xbe0ed894f005e 0xe2a0edc6cf0ad5 0x15ba115c55301e2 0x3cc01d423f820e))) (q (q (w 0x9b6366803a81e7 0xea15cc3350075 0xb9401d42ef863e 0xc26176833e85cb) (w 0xea0f6c2ed03d9 0x29b401d431594be 0xc7e1c6803a8633 0xea19acacb0075)) (q (w 0xbb41cf43379a7a 0xd761f7803a867f 0x3b2085c2ed0215 0xbb423b40ed85da) (w 0x5c6176817086e3 0xea0b0c1610075 0x13401d41198232 0xee15b803a809b)))) (q (q (q (w 0x27f2035c2ed00d5 0xebc3d642b7804a 0x1d0c3b7810d075a 0x2e5c03340098012) (w 0xb9435f410d8bee 0xde42f842e58e02 0x6b43a142ed81b6 0x34ac26741ad870a)) (q (w 0xe3600185668717 0x39e69580e70919 0x3b6076862714e5 0x279c060864d147d) (w 0xcf44a5855f01da 0x3b64f7843713de 0x12a1cfcacd0dd5 0x5b44cf404b803a))) (q (q (w 0xebe02389a70c1a 0xc4418686670011 0x23f21e4c69f09fe 0x184410542e185c2) (w 0x2b7c543837a87df 0x5ee0bd8b3686f7 0x10ae0fc81030621 0x5ee16c817b0621)) (q (w 0xffc5178c650415 0x196431485d688b3 0x45409844618822 0x1232232c0650a96) (w 0x15a2071c0eb01c6 0xcec4cd44698c52 0xeee1ff83ba88d7 0xd7c1b7871f13fd)))))) (q (q (q (q (q (w 0x11be196898288db 0x7e112801f0605 0x1f3426e87a110c2 0x304326846d0dd6) (w 0x31ac237860503f6 0x27d402389f7129a 0x27f421b89fd067a 0x27f2236c9fd08d6)) (q (w 0x17d423644718676 0xcf44fe446d93fa 0x27545778d7c88ef 0xd4c346447d93fa) (w 0x8c204448596e6 0x8e16c8cdb0606 0x24e4fe84770125 0x47c1e982470f99))) (q (q (w 0x27d423781fb04ae 0x27dc00686f90126 0x11dc4a689fd008e 0x2cdc1d1873e8127) (w 0x19443e38a35160e 0x47e0fd80c10dd6 0x11b44f980931971 0x27d4361847c8127)) (q (w 0x27dc049860b0c0a 0x11dc4a689fd008e 0x11ac4fe84370127 0xf4e012824793fa) (w 0xa4e149829704b1 0xa5e4cd802508e1 0x11ae1928d0d131d 0x22c0c485571169)))) (q (q (q (w 0x1ae314806a88df 0x11d425884c50149 0x10543678631151e 0x62428486b90aae) (w 0xcd4035846f0116 0x138c16f406b83d2 0x13a4024408b8026 0xc01240498116)) (q (w 0x142c28480a48117 0x1c124899c814b 0x1c9a0c4c6750e56 0x1be40fb41e995ee) (w 0xe601c874683ef 0x1172101c0410405 0x342a16fc3fb09ae 0x58a013c0db004e))) (q (q (w 0x13a432e8ae5029e 0x99e1378266866b 0x105632a84a910e9 0x74236801d0471) (w 0x740c283ca803b 0xce4017401d8066 0x233402383068067 0x8e633f86b0830b)) (q (w 0xba1e5c58d1199 0x6b43d641a5834a 0x11b20d6c305000a 0xe8c0d6446d8006) (w 0x22c23641ad874e 0xe8e30183de8117 0x118c22e801b0071 0xe665889808037))))) (q (q (q (q (w 0x3a60d580e911fd 0x26144c0803d1305 0xe9e26e8b328357 0x117a1efc6e7048d) (w 0xdec44940418082 0xb3e167802e88db 0x11be08881151399 0x5ae30883ff02d5)) (q (w 0x284a09fc13f0095 0x1ca4443447180d6 0x11de31a802e88eb 0x59223ec33d005d) (w 0x5aa256c74f02f6 0x1324051416b83aa 0x93c16582510176 0x42034c069037a))) (q (q (w 0x462a680470222 0x23da128cb070299 0x2112165c8e70bc2 0x10fa25ac87b0bc2) (w 0x12b225ec1d50dda 0x12b63e387cf146a 0x10a42178abd1405 0x14c425fc1d51402)) (q (w 0x13166a888910e46 0x7ec2b7879704d1 0x2d62264c305000a 0x2af4337864504c2) (w 0x34cc48a44cd8c2a 0x9841f28c250742 0x23d458084c91406 0x26740ae835f0f52)))) (q (q (q (w 0x2ad40fa8b3304e6 0x281418280050e56 0x1f6c33587a30c26 0x354444e875102fa) (w 0x13344ce44c985b2 0x8741108259035a 0x1fe4609839d1406 0x1a6c2818737097e)) (q (w 0x74c0ea84c51402 0x2d74335817d0992 0x1f6c3d18751160e 0x354444e88911136) (w 0xc14002852d0002 0x184c22a82d9140a 0x18545cb8c90835b 0x3f4316421d86aa))) (q (q (w 0x309407089150586 0xde43a088f50ece 0x754502827308b2 0x1bac1af82d919b6) (w 0x1b740318b7281c3 0x5f407040638cde 0x28bc5ae805903ea 0x226c3ed87a30ea2)) (q (w 0xb646a8889d1126 0x7540238a090c26 0x1984193869080b3 0x12c42d08c9081c3) (w 0x167413089c107a2 0x261402c844e8443 0x282c192802f0db6 0x98410e8a0100c6)))))))) (q (q (q (q (q (q (q (w 0x168464888e113ae 0x166337859d0442 0x41c1d080af0065 0xee44c289f3122a) (w 0x1641df80471412 0x28041a181a280c7 0x18e1de83b900c6 0x2e5c62584c71921)) (q (w 0x18c39386ff04c2 0x113a031c66f0db6 0xbc1928985035a 0x187c4eb83311416) (w 0x282402c89f300c6 0x18e0318621008e 0xf920d1c679005d 0xf4468421d8272))) (q (q (w 0x1ab2110c8d311b6 0x18ac363419f833e 0xb0e30f8c5484e7 0x216c2a581a31091) (w 0xf1a1a1c8450006 0xe9c29d813b06be 0x2dd432680dd01f6 0x7ec2c280c104aa)) (q (w 0x68c3b682c3060e 0xfdc1a181e3060a 0xfd41f9800310b6 0x75424684970926) (w 0x15da09dc02f108a 0x150c0f18527019e 0x75409d88530d96 0xfc41fa800310b6)))) (q (q (q (w 0x4ee01788450c1e 0x4ea0d1cce1005d 0x273442c813b8672 0x15da161c44f0676) (w 0x177c08581cd0bfe 0x33c16182730cae 0x216c2a181e31726 0x113c19d89cd0006)) (q (w 0x216436583f107ee 0x9ce39789cc8217 0x26fa161c00310b1 0x221c1fa82730a82) (w 0xfc4085885717fa 0x42e161885b10b2 0x4ea139c637005d 0x215c36e83db1572))) (q (q (w 0x125c08584270e5e 0x4ee249848d10b2 0x123424b8595084d 0x4ec443810b0926) (w 0x16145c0413b90b2 0x14ec0fd884505b2 0x1534017837103c6 0xfcc1f883f7067a)) (q (w 0x1b640c2885307ea 0x42c213813b119a 0x124c2468859092e 0xf7a0c2c4370277) (w 0x3d422442c38006 0x76e24581da81eb 0x11a2183c54f1759 0x1b7c0f443398832))))) (q (q (q (q (w 0x1a6005806883d3 0x2ca19ec8290095 0x3e404e40b38c16 0x3e606e8316813b) (w 0x182176c2ed0095 0xcec2354061836a 0x264dd8008862f 0xba164c2c9005d)) (q (w 0x188401743438c56 0xc8e191802e86e3 0xba168c2d1005d 0x8bc01742c18582) (w 0x1c6038802e845f 0xba03ac075005d 0x82401743298652 0x836106802e8413))) (q (q (w 0xba037c06f005d 0x86410b402f8572 0x85610c8214842f 0xb520f6c21903d9) (w 0x86418442b98432 0x92c1a2826a8433 0xfdc36e86f905ca 0x109c1fa813b04da)) (q (w 0x12340858493092e 0x4ee0c289cd10b2 0x109c09d8595110d 0x21642468493092e) (w 0x4ee394810b8216 0x17740c2c27f03d9 0x175a125c6c30ea6 0x12420c2c5dd030a)))) (q (q (q (w 0x1b6c669426b889e 0x1cac019885684ff 0x165442d42d58216 0x2122172c10b08ea) (w 0x183c309884500d6 0xe76248810a8613 0xbdc04081d30291 0x149c1bc80cf05fa)) (q (w 0x221c2768553002e 0x10bc3a88b070276 0x220444e889107ea 0x21240c286150dd2) (w 0x20fc1f3806b0d9e 0xc2408583f707e2 0x1f82040c2e505aa 0x20fc374889d0332))) (q (q (w 0x211417282d50612 0x13b400b839d0102 0xa8c10a401787e2 0x42c00b84748103) (w 0x52602b8d94802f 0x5e085801704d5 0x4ec443859505e1 0x5c24684970926)) (q (w 0x5c23e89cc802f 0x189c0c284368277 0x15ec2ba88450d86 0x216c443884910a6) (w 0x15342af85610ab2 0x22041fb83f10216 0x4ec00b89cd008e 0xdbc08f8844830b)))))) (q (q (q (q (q (w 0xcb421b887b0496 0x22041fb83f10216 0x273419d8857008e 0x273208fc13b002e) (w 0x12d2125c017086e 0x11c440842f065a 0x42c1b786331092 0x4ec125833b10ae)) (q (w 0x5c4e6811f0c4e 0x214c07c84dc84d7 0x78c26f82d90dd6 0x92c1b7826b0126) (w 0x17fc31388450b76 0xfd409d8185023e 0x11c19d888110ae 0x42c1f88017139a))) (q (q (w 0xa942a78348802f 0x15244cb40939196 0x42e19d89a91336 0x47e023833b1341) (w 0x4ee16482c10281 0x2d020c2c7b30e3d 0x5263088b790292 0xdbc513835f0309)) (q (w 0x2fec50d8385131e 0xd841b5879d0292 0xd0406e8a1f01aa 0x15c0208224830b) (w 0xbd2020c80d0f3a 0xb6c1db892d0732 0x117c61b84d70976 0x7541ff843f08c6)))) (q (q (q (w 0x3743a18c530c22 0x195202bc34101aa 0xfb4450843d08f6 0xbd43e683b310c2) (w 0x7541ff824505b6 0x19cc1c141e38c22 0x22842dc864d0bfa 0xecc4308a27168a)) (q (w 0x18440ea83ff0f9a 0xa3c0c384a4848b 0x43c10382d7022e 0x91437582f5131e) (w 0x130c09e8a1b0dc2 0x23f41238483085a 0x1dac3ba877d01b6 0x7cc214873b0f26))) (q (q (w 0x314c40481e30292 0x184402084a910ea 0x1e740c283ff03aa 0x287c1a080d501ba) (w 0x198c5af410f9376 0xc0c430882d0f9a 0x116c087892d0d0a 0x15c1a08c531012)) (q (w 0xffc0ea86110082 0x287c3ce880d030a 0x346c17a40579376 0x20c4416875110c2) (w 0x13541db892d0a2e 0x314c02b845d05be 0x26ec40681850082 0x18440ea83ff143e))))) (q (q (q (q (w 0xf2a02bc34101ba 0x10c05b410f8b26 0xb40f640438176 0x19642ef84b704fa) (w 0x18c4ce40b789d6 0x51c17541178e56 0x1e844368022827b 0x1f543eb8adf145e)) (q (w 0x5262f78a00828f 0x33ea0c2caaf1921 0x107c5c9418799d6 0x10443148b2483c7) (w 0x7540f783ec840f 0x92e2b085ee848b 0x2194362882313c9 0x1bac0108d7d09ba))) (q (q (w 0x16ec0fd8a0506de 0x9ae0238a030c0a 0x9ac505800d1af9 0x10dc4c2824b1402) (w 0x1b9c2968561065a 0x3623e833b133a 0x7c2135c4a3070d 0x275c19d899d01a6)) (q (w 0x11c501847d001a 0x15642f7427d886e 0x2d2213ec27d1402 0x7ec0be82e7006e) (w 0x1f1a01bc04b05b2 0x4043a180371b12 0xb641e1856f03ce 0x10bc3058a05136e)))) (q (q (q (w 0x10dc27d80471406 0xcec4ce827d13ca 0x7c423e800d13ae 0xde0428068801b) (w 0x280403581ad13ad 0x279419289850046 0x1d443d186090002 0x2c1c4498a2f113a)) (q (w 0x280c2278d531122 0x14b41988a0b00c6 0xed4019800d1412 0x3450483311416) (w 0x300c1f540018a5a 0x15cc3858d7f05ba 0x20bc1a585190ca2 0x1f343e78b0710c2))) (q (q (w 0xbf420284070f8e 0x16ec30281d515e6 0x280a006c04b09f6 0x612011c99d00b2) (w 0x121438f40598b3a 0x167464880698cba 0x2162d086db0cde 0x17fc08b8a0b0662)) (q (w 0x11e429c8472822f 0x6b62ce8c90830b 0x6244ce82cf0522 0x1b744758a0b0e56) (w 0x275c30482e30bfe 0x45e08b8a030c0e 0x45c0c4c00113e5 0x141c365857e822f))))))) (q (q (q (q (q (q (w 0x89402a87ba83cf 0x57406883851682 0x336c0fa837506ca 0xad43d186eb03aa) (w 0xca02ac2d90ea2 0x22443d18b070812 0xb6437480f9113a 0x27942dd8325130a)) (q (w 0x8c55c8b111402 0x113c19883cd022e 0x57636e83da8047 0x79e06781e713c9) (w 0x22743a88d0d06d2 0xd7c22783310dd2 0x8c45f839511ea 0x158c0194023822e))) (q (q (w 0x74c3cb857683e3 0x7ec6ab817d0012 0x1d443d187db05b2 0x3f408186e9113a) (w 0x28142d189150066 0x7c429680631406 0x280c374889d0fb6 0x282c45f844f00c6)) (q (w 0x8e01181170312 0x6b4031c26d090d 0x282c19885a103e3 0x9f62ce833084db) (w 0x1d4454380271401 0xe2444e889303aa 0x275a147c0db1aa6 0x185430f8a010682)))) (q (q (q (w 0x36c1478a03010a 0x9f46488aaf13ca 0x1ba2147c3310b42 0xd7c4c28a01073e) (w 0x23d457286430762 0x9b413e8c91051e 0xcc42d086f9133a 0xdc4042426d9416)) (q (w 0x168432181ac810b 0xe8c4eb427d91ea 0x12a443a84e90caa 0xd7c0b18d0d029e) (w 0x2abc32e8ae513ca 0xf542ce8c91093a 0x9f44c282d90cce 0x168437c89b711ea))) (q (q (w 0x22743a887db0dba 0x22445838893145e 0x280c2dd899d0dd2 0x282c198826d010a) (w 0x52c0f38d0c84fb 0x1620f3c36d0662 0x143410140598b42 0x1f0c52985a3033e)) (q (w 0x324c34a866905a2 0x2244583865d09d2 0x36b44eb81ad04e6 0x342c06d83ff05b6) (w 0x9f41b681e70a0a 0x27942d08a051402 0x224c44e875100b2 0x9b40428a030dd2))))) (q (q (q (q (w 0x2164ce8a0b0662 0x121447a867702c5 0x195c55c80270686 0x224c3a88a87010a) (w 0x1b744ce86e9113a 0xcc402c89e504da 0xcc42d081f11416 0x8c4ce872b1416)) (q (w 0x167460b4023822e 0x5742d08063004f 0x2162368d5280b3 0x179c228807508f1) (w 0x2d1c26d8a8880eb 0x22f403a854b132e 0x1a5416885a31192 0x23a406d85e30dba))) (q (q (w 0x1a460b40759332 0x1b7433783710b3a 0x2d44bc40698b42 0x2c1c088854b1a1a) (w 0x147c41888270ea2 0x1d404883f9084a 0x267c2dd8601002e 0x23a42be80db06be)) (q (w 0x66c54440759332 0x13a42778b471192 0x36c2be807509a6 0x19a433b816311d2) (w 0x19744d085a1090a 0x2abc4cc86dd00c6 0x5a43bb8d0680eb 0x1dc06d857d0322)))) (q (q (q (w 0x1a0c0b184b711d2 0x2abc4cc865d0cee 0x15f4544409186be 0x128c24440b581b6) (w 0x2d740818c0718a6 0x15b45438bf9160e 0x4cc44988911136 0x302406686e905b2)) (q (w 0x2d4474815701c6 0x134c27788c9032a 0x2dcc1d083530d22 0x168c08889090122) (w 0x9cc4cb8425168e 0x1c7c58a835f00ea 0x2abc32e80631332 0x5c28786dd093a))) (q (q (w 0x16ec30089a31326 0x9c4cf80691342 0xf8a013c8eb0b42 0x75430780db0afa) (w 0x1bac56685f280eb 0x2b94321835f1812 0x18c4cc807511d2 0x9c2ce8c17155e)) (q (w 0x9e47585a1133e 0x2b92048c7510dd5 0x9e01380b582ba 0x5c013859d0029) (w 0x1bc0c240278b42 0x57438f406f84e6 0x26841c08998819b 0x1c94348875d133e)))))) (q (q (q (q (q (w 0x1d447c40e38742 0x26844f48a0d0392 0x2dcc3348c790156 0x11e4493842901c6) (w 0xb1c209806f05f2 0x2abc36e806d0a96 0x16842ce800f0cba 0x73c07e800880df)) (q (w 0x2ac06c8223007e 0x1a2c34a8669055a 0x7ec4488b070f46 0x1ba444e87db1aae) (w 0xdfc2518cfe807f 0x2684055c5bb0746 0x26644cb8b47180e 0x2c1c5ae80b5133e))) (q (q (w 0x224444d8a87145e 0x1bc17d86e91126 0x1674007849d155e 0x9401388eb0b42) (w 0x8c39787290006 0x16740074005800a 0x144bc80b500df 0xc01280270b42)) (q (w 0x2a4a002c0230e5e 0x26644748075060a 0x3c3218aaf133e 0x3c05a85a10b3a) (w 0x23ac2d080050b3a 0x1cbc0018025004e 0x18c03740058046 0x9401385a1000a)))) (q (q (q (w 0x16011872f0006 0xdc45bf813b0219 0xf0432188e900ea 0x18c5ab866f060a) (w 0x17ca037caaf1332 0x2b94034835f020a 0x267c037897905b2 0x1b74031859d0b42)) (q (w 0x3c034c65d019a 0x168401380050b3a 0x1cbc001802511d6 0x1a400940058046) (w 0x4a013c5a10b3a 0x168405a80698b3a 0x1be0018025000a 0x2d644e82511121))) (q (q (w 0x23a2066c9a30dd2 0x29044cc807502ae 0x25e408e88a50c9a 0x3132066c1d5019a) (w 0x12742748655168e 0x16740b18013029e 0x76425488e910ea 0x28bc5998d0d06d2)) (q (w 0x1ba444e88930ea2 0x1be438f835f1522 0x3344c980350dba 0x267c01389a10542) (w 0x197403440278b42 0x14aa013c5a1004e 0xa4c61d81ff0b62 0xd9439e87a9052a))))) (q (q (q (q (w 0x2a1c1bd8b0709a2 0x224c44881d90fb6 0x1ba42bb80f9113a 0x33606d85bb05b2) (w 0x1a2013c8eb004d 0xc6206cc5a1155e 0x3644cc802700b2 0xc012800500de)) (q (w 0x1601187290e5e 0x9e10b806500a1 0x26441f281fb04e9 0x31cc19281b70066) (w 0x464028c729143a 0x1a442ff866f00b3 0x162032c7290d2a 0x17ca02cc7290c82))) (q (q (w 0xdc43a48b5d1136 0x1a3450a89c917ea 0x237402c866f009e 0x19427484ef13c2) (w 0x168400940658e52 0x144412080650b3a 0x1960118729000a 0xca037c8e100d1)) (q (w 0x287422780510c12 0x14441208c7300de 0x2d543f540518e52 0x167400986610272) (w 0x31cc02880590cde 0x36639485110482 0x38e108844d0a35 0x36402c824f068a)))) (q (q (q (w 0x1b7403285a100a2 0x1463985110482 0x2642028c0230e52 0x16c1928c7503f6) (w 0x9a02cca1d0c12 0x1644f08325022a 0xb4c33a88dd0142 0xb3c16282610492)) (q (w 0x168c36e8051055a 0x1ca463985110482 0x1a42013c0050046 0x9cc50e8a15088e) (w 0x2e5c037829109d2 0x177a028c59d0026 0x291402cc6590b32 0x38c0198b9703da))) (q (q (w 0x1acc2d0801300a2 0x19dc1a2859d0d4a 0x59c18f8391058a 0x31cc3738155004e) (w 0x144412086dd0016 0x2e0118729000a 0x13441ba840103bd 0x224c543837b0a3e)) (q (w 0x36c06686e90aee 0x273c50e8641034a 0x23fc07480351446 0x1444191899113c2) (w 0x16741fe810c804f 0x9c3378371041a 0x144412086dd059e 0x285403a8118804f))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c1c283c880a3 0xc945a184d11322 0x1f6c5438b0703a6 0x2244458837506ca) (w 0x3544042889d1126 0x13c50e844f01b6 0x2784013861300a2 0x3a40258a23139e)) (q (w 0x10e2013c8ff0a22 0xfa440285ed08f6 0x134439d869b17f6 0x2c1c0e98b430a3e) (w 0x224c44888b1150e 0x2146a9837506ca 0x287408c860901b6 0x273c02885c3009e))) (q (q (w 0x115402580351446 0x196148806880a3 0x288c4e780cd142a 0x1c2888241006a) (w 0x194360403584e6 0x1bc50e81a5006a 0x9cc19180071322 0x23fc0138051059e)) (q (w 0x1444120800b01d2 0x8c0028c730e52 0x9e0198c728017 0xee44c88bef015d) (w 0x7cc5e140358742 0x84c5e6899117de 0x1acc37f85a70996 0x19bc14b80350fd6)))) (q (q (q (w 0x1460bc804f142a 0x19628385430655 0x1a4425785430a41 0x4e42d080670cc2) (w 0x1942fe8bcd0d4e 0x144283844d0b3a 0x14613086db0cde 0x113c096835f0dd5)) (q (w 0x17cc44e875100cb 0x1fac35b811b1322 0x2854028891f077e 0x27c4337804f04c2) (w 0x17cc05a811880a3 0x2242033c9a51446 0xc944c886e90166 0x19c50a806b13c2))) (q (q (w 0x1cbc624829700d3 0x182439489f118e6 0x5644d2406f804e 0x1d614b842f0c12) (w 0x4542ce8d7902e9 0x1d436e85070a86 0x2854367806b13c2 0x1d60288a1d13e2)) (q (w 0xc944c880b51aa5 0x19c03a4085889e 0x9c0288a1d00de 0x31cc394872f0016) (w 0x1a2005c023000a 0x4b401a40278c12 0x1a3437f82810e4e 0x187c50a82ff0512))))) (q (q (q (q (w 0x19bc03580ad11c2 0xf92028c2610db6 0x23fc1af81b7006a 0xb640cc80651b0e) (w 0x26943a8844f1446 0x184c6a88a15113a 0x98402889e1099a 0xa5c4f88027143a)) (q (w 0x1ca40028c730e5e 0x167417f40278046 0x21450e403591c2 0x1ac2d08a15006a) (w 0xd64f88a2313c2 0x61c3ed80fb0ac5 0x12542a1889d1322 0x287422a844f1aa2))) (q (q (w 0x15450a40518dba 0x3c07a81db11fe 0x150c159889d0b42 0x288c4e7844f0dd2) (w 0x33c35e40658c26 0x1bac66d88ff06be 0xbfc0ed8a1500aa 0x150c44e8d790ea2)) (q (w 0x273c22786e905b2 0x264403285071446 0x184c028859d064a 0x1b744f8803508aa) (w 0x31cc394872f004e 0x9e0058023000a 0x228c133842b0829 0x28bc0ea83410ba6)))) (q (q (q (w 0x224c50a8bf50fb6 0x184c6a88615113a 0xbfc4f0849d172e 0x1fac35985a118be) (w 0x167413082d9139e 0xd628882410cde 0x1d1c2e984ab1b55 0x3540fc8a2f07de)) (q (w 0xd0412c889301ba 0x27244f081d50be6 0x25c0158a1517ea 0x4e41de825d042a) (w 0x19bc62480350742 0xc944c8844f139e 0x2372015c5110482 0x734277822500b6))) (q (q (w 0x196402c89e10d22 0x1acc2d082ff0522 0x9242ce87270d4a 0xf0c01f40358dba) (w 0xf944f0875d0d0e 0x59c15f8659123e 0x23fc17f85a3036e 0x17ac34d8b430b3a)) (q (w 0xd433486770cea 0x2a1c5838a150742 0x224405a82590f46 0x354c0fd889d1126) (w 0xb640158a1d0c12 0x288c22783251322 0x144412086dd0096 0x146398729004e)))))) (q (q (q (q (q (w 0x31cc019800b0046 0x2272002c023000a 0x2e30785f300aa 0x8e1b882090465) (w 0x94013c5950009 0x794349402b8006 0xb042fd85b90d1a 0xdc410486730046)) (q (w 0xd6100805e8047 0xfe0d480e5002d 0xd0c32d82c90d29 0x904395823480a3) (w 0xac00286e7004e 0x175427c852080ab 0x1b3c2cb858f0a62 0x10bc02a80050aa6))) (q (q (w 0x1ba44488723143a 0xac013872b004a 0xfe4354835a80b3 0xa340dc84a3068e) (w 0x1a7c280849d1772 0x165c2c7853105fe 0x2d7402c8a150b76 0x226c3a88723160e)) (q (w 0x10bc374889d1122 0x28744f086410232 0x9c012802b0e56 0x26ec02a80050aa6) (w 0x23405b805080b3 0x148425b80f30d72 0x1b3c2ea841b0cb2 0x6e4275822b1a92)))) (q (q (q (w 0x3542028c5531772 0xde40ac8a93094e 0x9c012842f1352 0x24244cb89a10c0e) (w 0x154c5dc83d70b36 0x163c60b8051133e 0x1401580550b2e 0x17943bc405f80b2)) (q (w 0x17c1778979020e 0x2684217859b1212 0x940028059132e 0x4941834059804e) (w 0x163c17f805f8616 0x164002872b0b2e 0x24a032c02b00aa 0x126035854f0092))) (q (q (w 0x22944498711072d 0x26a42a781d51aa6 0x1ac4cf82a11342 0x305c207804904e6) (w 0x9c2c7859700ca 0x14015805900aa 0x165c2c78c170076 0x1402a805900ca)) (q (w 0x1cac2ca82408077 0x1482024c02b000a 0x68435386b90aa6 0x1b6c337805985d2) (w 0x13ac02485950c8a 0x163c395859705fe 0x19601580050076 0x2372033c5531a91))))) (q (q (q (q (w 0x46403381d50152 0xdc45f6889d0f46 0x19144e48a1500ca 0x278402485950b2e) (w 0x1cac01580050076 0x13418088fe8093 0x2f406780e70316 0x153c185849b060e)) (q (w 0x165c4c8824105fe 0x23c0f483a10b2a 0x69c13c82ad040a 0x1cac02484f10c3e) (w 0x1b6c33780050b1e 0x2652024c02b0076 0x9e4102404d8c2a 0x1a63378c4b00cb))) (q (q (w 0x1b6c337837100b1 0x13ac2ca80550c8a 0x163c0248597182e 0x16601580050076) (w 0x2c08385d90629 0xbbc1bc83968017 0x2ee41eb800b12f2 0x24244d189930aa6)) (q (w 0x19144cf8c170b36 0x1ba444887231126 0x163c2cb83af00b2 0x944d480550076) (w 0x265c002802b0b2a 0x854117400b8092 0x126c05e84790bee 0x5b460b854f0342)))) (q (q (q (w 0xa7c2ca8597046a 0x9e4034808f03d2 0x2c278861f034e 0x163c33786db0092) (w 0xac00286e70076 0x5a01dc0330017 0x3e00780150026 0x6ac01e8d331221)) (q (w 0x4e00285a9004a 0x274c2b781070135 0xcbc0d5803d05b2 0x16a401d8027004a) (w 0x56005844f000a 0x2ee4013c58f001d 0xee2cb85530382 0x5600280150016))) (q (q (w 0x312c5cb84e5001d 0x19bc2c78371059e 0x30a432582b08093 0x15dc51787231022) (w 0x2244326810704a6 0x27ac48881d51126 0x13644f386e90d22 0x6ac12d84eb007a)) (q (w 0x3c01282410c8a 0x165c2cd85950e02 0x19bc2c785a9011e 0x1400580150092) (w 0x165400940158056 0xe8409c83bf0396 0x113c002800b002a 0x165c00740138016))))))) (q (q (q (q (q (q (w 0x1401d8012802b 0x4e00583250016 0x164c2c68bb9001d 0x2acc00940258a7a) (w 0x2c00281c1000a 0x35428a801a800b 0x4e60380aa8017 0x6e2ce865d001d)) (q (w 0x16842ce8335001d 0x3a015c6dd0df2 0xf62d0803b8b3a 0x169400740498c86) (w 0x3a02cc59f00ab 0x18c01d406989d6 0x12a4457403b8b42 0x1be378881a80c7))) (q (q (w 0xd5a03ac1f301fd 0x18e0fe83ab00c6 0x23c0d3861f00c9 0x202032c4f10cde) (w 0x5f2027c097009e 0x134007408185b2 0x78a026c66f0b1e 0x2abc00740858d9e)) (q (w 0x24e0da80c8811b 0x12cc352814f02cd 0x6dc2918525038e 0x25e077832701de) (w 0xdb45058d9b11e9 0xdbc5c8409b86de 0x2b60ea820a8143 0x6e2d0801b147d)))) (q (q (q (w 0x2be23b854d1b01 0x203443488610155 0xffc17b8bf90f9a 0x2c40984328157) (w 0x1edc441866d18a6 0x2e2bc8571125a 0xf640c1834f04c9 0x20343fa87830fba)) (q (w 0x26422e8b69102a 0x2ac289800b085a 0x13bc2dd83a911b6 0x26ac0a78a1b123a) (w 0xd7c0b182850046 0xb641ff865d15ca 0x263c50988cd13be 0x23ac2d0802b0b3a))) (q (q (w 0x272c36e86f90092 0x16b42d580af143e 0x2e2bc85710e06 0x58c24286731435) (w 0x8e32e8ae50c06 0x167450988cd13be 0x1b7447585a10056 0x8c46640498bfe)) (q (w 0x23ac2d0859d1426 0x2a011c5ff0dba 0x4aa005c0af0092 0x2ae4f78099955e) (w 0xfa005c01b0016 0x15f4055403f8a0e 0x2e23e800b11fa 0x159a057c4771b01))))) (q (q (q (q (w 0x2ac446640b58016 0x1142d0859d0716 0x1cb434c40458a7e 0x2332005c00b016a) (w 0xc0a05ac35503b6 0x289a05bc1d503de 0x289a05ec72d0132 0x2b92055c72d0156)) (q (w 0x277c1ff80570cf6 0x23ac0158a130256 0x289c005852d0092 0x2ac2be88fd0e5a) (w 0x1cb400d8a1c8093 0x33602480c9808e 0x1244e1801b13e1 0x18e450a40d98e5a))) (q (q (w 0x2da071c01b13e2 0xfe40678441013e 0x16ec30280df1b06 0xfe406780b6813f) (w 0x27c445380df1b06 0x2c06c80e30036 0x36606680490e5a 0xc6a048c09110c9)) (q (w 0x2e3448f40e38a9a 0xe42d181fb0b0a 0x6c0718a15065a 0x12406680d90a22) (w 0x280a005c00b0e5a 0x3b44c040398666 0xe44e1832d13ca 0x52201cc00b008e)))) (q (q (q (w 0x3362a080498b2a 0x17fc0dd80a911ad 0x151401287a113b6 0xbf450187cd0896) (w 0x33c06681d5016e 0x37c6c186c507f2 0x2792066c36f008e 0x33606680d98b2a)) (q (w 0xe4c06681a301b1 0x52201cc00b0072 0x26140fd8b8d0b0a 0x280c2d18915065a) (w 0x2c23e854d008e 0x280201cc5950072 0x11c50180b70c72 0x33c23e83f90136))) (q (q (w 0x16544f280df1b06 0x189c1a08a008137 0x15342a48d8113ae 0xe4c057839301b6) (w 0x16542a688f50b0e 0xe600580390136 0x6e42db84eb021d 0xab418e409b8a8e)) (q (w 0x336194898e815f 0xe406cc5951411 0x15ec4d4400b8016 0x4aa01cc999133a) (w 0x9845cb40e78392 0x35e201ec66f007a 0xc429085d508de 0x23f42be89ef0f16)))))) (q (q (q (q (q (w 0xe5405c86b50df6 0x1b2455c865719c6 0x263a05cc9a70a5a 0xc942dd86050882) (w 0x33c01f83f91436 0x1e2c34b80310a42 0x14b44f787710a0e 0x23f2074c00b134e)) (q (w 0x284c074857d01ce 0x269c51380330172 0x292205cca090016 0x1c5404840e98016) (w 0x2faa048c0c10606 0x59a07ac41708de 0x286c07a81c7068a 0xfe450980e90122))) (q (q (w 0x263c35186a50d9e 0x6dc19286970a46 0x23f4283878b01de 0x2e42bd858113de) (w 0x2c4d3852d1412 0x123c2ea40918b2a 0x1114196809f133e 0x5c08a8cfb1af2)) (q (w 0x37c6c18d0f01ca 0x16044cc89a90a0e 0x153436c88e90afa 0xcec005899d023e) (w 0xe204fc0e90122 0xcec04f89c30036 0x2e2ca800b0122 0xe61b383770f51)))) (q (q (q (w 0xfa048c0c7002d 0x212018c5250062 0xd4186403f81e2 0x1f3c3ea84d5105e) (w 0x1a3c1b4837b0b5e 0xeda01ac0db05b2 0x1a6c33385ed085a 0x147c5a1840107f6)) (q (w 0x1f5443487cf105e 0x36c16c837b06d2 0x33c2568316810b 0x141c00586cf0a4a) (w 0x289c1bc852d0f16 0x168c48e81910132 0x33ea04fc8fd1412 0x1bdc214856301f6))) (q (q (w 0x7ec04f8a130bc2 0x26451383791492 0x277c47e852d0f16 0x1b744c78a1b134e) (w 0xde455c8a26813f 0x182c509808506be 0x36c524825503f6 0x2c50d809f13de)) (q (w 0x28244ef88fd143e 0x141c0184085931e 0x27bc3b8852d0f16 0x27e1a08a128063) (w 0x23f401880db0cfa 0x242018c9a713be 0x1e2c0d480b5007e 0xe1201fc5070a5a))))) (q (q (q (q (w 0x62048c07b00f2 0x13bc05d8691024e 0x2445bc4019837a 0x6446d40b580b6) (w 0x1dc09a8137016a 0x272c50f8b1902ca 0x1f3c3a787cd0f42 0x660c883790dd6)) (q (w 0x1a9404780e10271 0x3c00c80cf0a4a 0x168c2d0859d123a 0xfc509866f04c2) (w 0x2c29685070f16 0x3e5138a0911fa 0xeec50986150079 0xc4513800f13de))) (q (q (w 0x23f44c780851492 0x269c19289a713be 0x134509400f8b2a 0x24741d480348033) (w 0xdb40ce8a1f0b46 0x2f44f7800b13be 0x286c06c88fd001e 0x282405e800e8063)) (q (w 0xfe26a84a0806b 0xa62018c0310199 0x277c0188a1b048a 0x27bc06d800f06da) (w 0x28242b388fd006a 0x2bc5cb4031801e 0x2d5c4f7812b0742 0x67401880990cde)))) (q (q (q (w 0x159c00788fd1412 0xdc40668a09001e 0x36c04f40318062 0x23f404c89ef11d6) (w 0x28242b3803113be 0x1cfa007c595001e 0x10ac0f583ad10d2 0xde432786511aae)) (q (w 0x289c06086f70c0a 0x168c04c8a13123a 0x115447e851100d6 0x7b2018c2d9001e) (w 0xb3410782070052 0x18a42d0859d119a 0x27bc06d82551426 0x2924192898f0062))) (q (q (w 0x3c2a588fd134e 0x1e415e40299436 0x1d943d487bd0e7a 0x4d410083d904c6) (w 0xdb40bd83a9026e 0x5940b482d91996 0x2b7c51a874f0fde 0x36c0a587c70f9e)) (q (w 0x272c00580bd13de 0x23f40ce836d143e 0x286c2d1891d019a 0xae2018ca090052) (w 0x2ae4148807304f6 0x2d0201ac207041e 0x21cc5fd8741055e 0x9c432a8137026a)))))))) (q (q (q (q (q (w 0x1d3c1a5816502d2 0x1f3c20387a110c2 0x18146b480b70f9a 0x53c01a8a1303aa) (w 0x272c38186f90cba 0x12741b683cd143e 0x2f44f7856701b6 0x167448e8c97119a)) (q (w 0x1b7401885a30b42 0x2c50d8029033a 0x2824007854b11fa 0x1ae464b83628053) (w 0x110c13f881f0b3a 0x3c01480318c3e 0x24c095400f8b2a 0xd609782d30053))) (q (q (w 0x136c3ec88510b5d 0x74c0044073832a 0x1e8c3a882250102 0x10ac07e85af10aa) (w 0x6540398d570ac6 0x7ec305805b09b6 0xd446d407385b2 0x287c005852d00e6)) (q (w 0xc944c785a3123a 0x1de00780e7144e 0x18203cc0970255 0xa2030c22d0a1e) (w 0x48c0144085824e 0x236c169808500c2 0x39c513807700e6 0x168c48e8325131e)))) (q (q (q (w 0x269c0db8a490dba 0x3c50f800b0a5a 0x4a014c9df1436 0x2a1c5178b07101e) (w 0x16bc426884b109e 0xffc0b1814f09a6 0x284c24e8ae50cba 0x167401188eb119a)) (q (w 0x272c51386f90b42 0xa2009c72d0dba 0x24740cb80130156 0x286c007800b0b46) (w 0x4e504802913be 0x49c12a82071425 0x152c192898f019e 0x2e5c1668abe8047))) (q (q (w 0x143c09e846704b6 0x8c2328131139a 0x16842ce851d119a 0x6dc2a58a491436) (w 0x1144f789a70dba 0xce2011c013001e 0x1b42c28a130b3a 0x8c07d846f0ac6)) (q (w 0xc944c7804513de 0x286c00789a71492 0x159a011c0130a96 0x4c504800f0056) (w 0x26c00740138046 0x3c04d80128047 0x2b941a98b968027 0x159c3378b570256))))) (q (q (q (q (w 0x4c5048a4906e2 0x184405680568053 0x277c014800b0a5a 0x39c007402b9412) (w 0x150c3708078808b 0x269c00780130a0e 0x14c237813080af 0xd410e8b79006e)) (q (w 0x33c46d835f00ba 0x5ac1d98b330f3a 0x284c0ea80ad0682 0x98401e85ff0c2a) (w 0x2c02b89ef0476 0x3c0db8013143e 0x168c4d38045144e 0xa64ef8a090052))) (q (q (w 0x28240078d9b0acd 0x23ac513400f8052 0xac50980358e5a 0xa4504800f13de) (w 0x3e00980310046 0xc4a009c32d130d 0x168404640238806 0x8e01184dc8053)) (q (w 0x92015c72d1439 0x1b14283854d0e0e 0x33c01182f4804b 0xb644e185250142) (w 0x25e44d481d50b76 0xcec4cb89a1133e 0x1b1428380470a9a 0x51c5c64023865a)))) (q (w 0x1cb40fd891f142a 0xae0158ca30063 0xa42ff84770046 0x17bc2d1832d0b82) (w 0x8e023854d0b3a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033172055),(1,2072663),(2,121),(3,127557242003632),(4,2150148362716445149295238034014212),(5,118205553811509),(6,17614360282429496646496306924706144276),(7,136353871233077),(8,136903627702419),(9,136904499298358),(10,15101280460),(11,9798992004),(12,9150625515782743720036),(13,16980582615),(14,16980385985),(15,59156649663194098976360092661241380869),(16,8782545832198088765692615363829798),(17,9187446939738652287029),(18,136904298914005),(19,15101182156),(20,139102852407509),(21,5111736741453779266259925957255209),(23,426024),(24,5111731768534505421181999567511593),(25,1581096),(26,1117018609723121729),(28,14610384314609596538926),(29,16980303924),(31,99135754595091017147949124),(32,125732122491488924701327367),(33,7674638256168252833927),(35,2040039),(36,1121515068900278368),(37,8322211925),(38,127008962781390),(39,1040457420823248937),(40,8449622215536196305101),(42,14631403679),(44,1671327),(46,2535563669436711720926666868187157),(47,123709353992393),(48,40878426359450087089496431791908749457),(49,230482645797485468517411071507084853689736210579447812),(50,127008694149310),(51,15101239441),(52,123709689569486),(53,15369674953),(55,119688268381867749201772610),(56,9731907624),(58,1071983717658452007),(62,386578382959305066761281567924922548912145),(63,112163609108552),(64,11363757329598632009769),(69,16980386006),(71,16779108542),(72,17613609726801645126155907480527446029),(73,923334691171475592),(74,47522050948155554692703369871835144196),(78,58337644381824382372290701),(82,117112150016204),(83,136904298856605),(84,89464347903048400192700433),(86,1032473428561973810413603037225),(88,138003005079700),(89,15237474523479364001833),(95,1022570511271587882051303555076),(96,3984960646211910934569),(97,124824616379946375282081811),(98,869298094659068061),(100,1121514511561138241),(101,139104731390142),(105,255046176679795873351960272937),(113,16711983319),(118,76472860080287563211505719),(121,14295408692),(123,136905708183753),(124,31435797993682744155455493),(127,1071983717659230279),(133,1121464482708127808),(140,16912449588),(143,16710942784),(159,1531277205459083332),(160,12483674284),(162,7563953288127307718796),(164,1121519467013898336),(166,1072164276793168497290850508841),(168,4612172453921891459101),(169,255046176679795866753950859272),(173,38552277399015948238422725936553730244),(175,9150598489237043282040),(176,123709756710964),(179,106115557081245),(181,250093207781356225953725227025),(184,623979814585573784367605579829),(185,869292045533159572),(191,257522661221262924919569956886),(192,13134536697924534214661),(196,15034138720),(217,106115489849489),(225,250090184470570409514183761951),(226,2109625644049759195789689912344598),(238,767554863178799545422083964932),(240,108202661339699891323461673),(246,774709854475821097),(250,130870057143776410199203876),(251,139104597041335),(263,125907840344228),(268,1116998272918396969),(269,89766579484054497595400233),(271,6715317451105015078933),(272,9150598488138068394000),(276,2109551357672841624852033526038545),(280,8458074321168365905515481684746257),(282,9150598488138068787264),(283,1117005970977054840),(284,9335169517714041733240),(285,136352394838070),(286,215421213909605466986906886161),(287,31133049917338539434254367),(288,138552828133500),(289,123709353959584),(291,14362280022),(293,16711983305),(294,32038895686789422668677150),(298,31133566480215799031472148),(299,5132068673491790788065318878486569),(301,12953534641),(304,15503728817),(308,14647106643980540108804),(309,2194779064678083270399406005850651511393993870391449272324),(321,5111739217334263674430287539798088),(323,128108607766600),(325,11363757346091440709661),(328,125907840344240),(333,71947000835518941093781409164471451652),(334,136902620020788),(339,136902620020800),(340,139103657705574),(341,20771337624603474271036839723249606697),(347,16644751446),(353,16980582614),(357,37886689664686391772209301811915726876),(358,1044947826982265005),(368,9150598488138068492316),(374,26297272802364132197392413),(375,1499188),(389,1013427027905683604),(395,11364063610107890933780),(400,3210102794234831880214),(404,1499176),(411,139102651064372),(414,3800421139085892427805),(415,1135012671898640437),(416,3726625148993387438100),(422,75264709114047156185727048),(424,13134536689678197006341),(428,9150598436452632551447),(430,14430150708),(446,3948067158065498464297),(448,257522661737839316826474324009),(454,1116958684795822145),(455,9039760383413524357277),(457,138555176222816),(459,1032507282617047744532183425065),(461,7221379655909367276171702131302441),(473,765084727047605651275338293284),(477,37782658488106155097006109),(481,25692699261630871540932613),(482,15237474523478155927583),(487,9187586559574310420552),(489,1753174),(491,123705863176220),(494,136904633532470),(495,16711860310),(502,107598198429891477224464425),(517,16980287661),(518,11953940565911115702276),(525,1031443076219510932),(528,1531277205459083284),(529,1026935627428962436),(533,11437229051169969790983),(536,1540278906215915527),(539,2039860),(541,136354543009912),(543,89464237222577361335427080),(551,1581108),(553,15436906723),(555,11363757335096324431892),(560,1099004218328064201),(568,1117009819066105956),(571,16712015912),(574,2039848),(575,136904567357641),(576,255046176679795871702692831273),(583,1139531116745236680),(588,136353133355128),(591,1052281676603528315020660416529),(604,3800484193329906098249),(606,250085953045702788528489005064),(608,37782068178780599597047837),(614,1040457422366900417),(622,93393320049403090404974596),(624,614086265990512376832523165749),(630,123709353918621),(633,136347764326487),(676,139104932782281),(689,11437445226701668032534),(695,31133049917338539434254358),(698,31133566511758590756855849),(706,93997782959226897801060393),(708,7379517371482253041727),(709,9150598489234090483832),(736,136904768676053),(749,1062977070777794724),(752,255046176163273525740431646761),(759,16711983320),(762,16711983329),(780,11437373174605322559519),(786,123709555335328),(802,1040457422366949576),(804,3099179116718851145732),(805,188022327271443),(809,1639370194458083372),(855,4612077878327770497053),(856,1139547059529613432),(861,1022421581635739802),(885,11363649245956488470569),(890,337597993417555398603645537157751930953759),(913,3383639),(923,1751936540138848260),(926,1787965337157812228),(927,886396201694690895436865437737),(933,75566940623001156505264311),(935,3514653),(936,3547445),(939,136902083084342),(940,16710631478),(952,139104663568468),(960,3514655),(970,16710983744),(971,10920940888539839766533),(976,3481897),(977,3547433),(997,160950945671151468505186172948),(1005,3547447),(1018,3547457),(1032,1860034478551121942),(1064,3514721),(1071,3514711),(1072,3481957),(1092,1860053722890649650),(1095,1139534415280119956),(1103,26296534901074886576562205),(1105,126034354072493372836585513),(1126,1117012568181407864),(1136,127007351972033),(1141,2072805),(1157,2048751176628746425861783922286597),(1173,11437373174605322534943),(1245,67),(1300,1540287703248683081),(1302,188022327517206),(1303,3416421),(1306,3383607),(1308,65892360838755939798630540),(1310,11437373172956055117855),(1314,9150634525732254580777),(1316,8053588008),(1322,119305065365576),(1343,2548021),(1347,3416405),(1367,16980287693),(1369,15101141152),(1391,3416373),(1404,139104932921560),(1411,3383655),(1421,136903425425460),(1423,136903425425462),(1433,1387141674270367780),(1451,16980435134),(1464,11437373174605322436639),(1465,139104731644094),(1469,62870636653085369849487502),(1473,1121524414547656776),(1478,11437274089915827929119),(1482,1098995421160833093),(1483,130857454641328),(1484,125359425880094),(1488,414379000178327572),(1500,123709555318944),(1507,15101141149),(1524,9150233644883486449693),(1545,108202698242201285109932073),(1549,869298093987987615),(1585,262463237744553761983627837444),(1613,1135017063770292289),(1615,1135032457134612545),(1619,2941239),(1631,136905574121688),(1640,3210116308882340356127),(1655,11363649243207575085076),(1664,15200585535083281694728),(1700,15101264017),(1702,15101141137),(1707,11437445230550093045801),(1716,93091014645392451370721300),(1726,136905573990601),(1731,11363649245956354228265),(1734,11474329710398745780265),(1736,3991977687542609296293890848450006720660520964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2194434814d0ead 0x267c30183ed015a 0x265c4d089a31332 0x32401bc33b008e) (w 0x153423e85ef0046 0x6c2d18030807b 0x11f42f78023006e 0x28e2018c03d0a9a)) (q (w 0x44c08a80170106 0x87c46381b500c2 0x261c1a0816b019e 0x167400886d912fe) (w 0x153423e85ef008e 0x460118031163e 0xea41b78d8d1aad 0x280c0a4899d130a))) (q (q (w 0xa401289150726 0x11c2ce833b0b46 0x5e196854d08fa 0x280a011c5951339) (w 0x122012c0470b2a 0x6044e940298a9a 0x1f3426e886101f2 0x18142dd82d90dd6)) (q (w 0xc42ca89848063 0x6c1c9836f0052 0x4400b8023004a 0x4619d847d065a) (w 0x19442b180d50011 0xb64215838101f2 0x16ec060858504aa 0x26644bc89090c0a)))) (q (q (q (w 0x42c4d089a3133e 0x16145c64009808e 0x24544c2801783f6 0x1654501814913ca) (w 0xcb42d180090056 0x18cc2f7847d0b82 0xcec00884550a92 0x2c00780470a9a)) (q (w 0x154c20d40098a5a 0x2427989fc8017 0xb640fd817e801f 0x12cc21186908023) (w 0x167c46680b1083a 0x1d429b401b81de 0x361c3e387231022 0x133433783bf1426))) (q (q (w 0x263c16c856f1436 0x244fe89df064a 0x7cc1d080fe8047 0x1c8c4088a3d0a6e) (w 0x284c6c387c7146a 0x15bc50d84cd0cde 0x277c00489fd05b2 0xc944c78023123a)) (q (w 0x182c008823a8047 0x244fe89df085e 0x9623889ee8023 0x284c0e6820f046d) (w 0x1f5456f86eb1666 0x1694192898f0ac6 0xae47084988053 0xc8437584fb0049))))) (q (q (q (q (w 0x27f41e281fb0f8e 0x8a012c2d90012 0x8c0158a1b0052 0xe8402786f48053) (w 0x1c46686ff011e 0x286c143826111c2 0xc944c782d9004a 0x247422a800913fa)) (q (w 0x269c52480230052 0x182c0598d00800f 0x8e26d805b085e 0x1694266801b011d) (w 0x306c0b38677077e 0x4bc049401b835e 0x2914011841b11b6 0x19dc5cb801b1436))) (q (q (w 0x5cc4668c1b02ce 0x27bc47e80ef0b3e 0xc944c7857b0b02 0x16944fe89df035e) (w 0x13bc5f485ae804b 0x193447e869109a6 0x22cc4f787170036 0x1f3c3a883b310a2)) (q (w 0x12640ea86110dd6 0x13340478a130dde 0x244ef866f04c2 0x1bc38b401b877e) (w 0xa62068653007e 0x135c0528b9508b9 0x14443678029093a 0xa65098a1f1396)))) (q (q (q (w 0x59c02c809d0289 0xa44f780db11fa 0x1cdc39e87f910e6 0x2040d980cf0f2e) (w 0x1f1c40588db062e 0x8c2f088ab0f36 0x10bc30581fb0166 0x1694012801b1436)) (q (w 0x292407d89cb13be 0x24740d781090202 0x1c192898f020e 0x3c4d3800913fa) (w 0x22242978c128037 0x18143e38705160e 0xb6437580c10b76 0x50c075816e804b))) (q (q (w 0x96c1f081ed005a 0x2334148820f059a 0x27bc35788fd0b3e 0x94509806b0c52) (w 0x6c01585a51436 0x41c48e81af001e 0x27f4192898f05b2 0x292400389a70012)) (q (w 0x236c0118a1a800f 0x6e60d81b304c2 0x10c429983510c91 0x28bc42f8cef0c96) (w 0x33443ea87d915be 0xf9450983a1061e 0x4450d8261099a 0xb6400d891d020e)))))) (q (q (q (q (q (w 0x6dc0198325131e 0x277c007837911fa 0xd7c4d3800913fa 0x1741904011800e) (w 0x329c2b1401b9742 0x5cc60d40238e7e 0x8c1418a1a804b 0x284c012891d020e)) (q (w 0x11544fe806b01de 0x6dc192898f0066 0x118450940238012 0x1aec50d82ab0932) (w 0xefc0158143071e 0x244fe8a1f018a 0x269c192898f0066 0x2474083801a804b))) (q (q (w 0x27bc27d857b004a 0xc944c782d90046 0xd9c1bb88fd0066 0x44007870306f2) (w 0x287c4d3800706be 0x502003c00913fa 0x23ac20584530e96 0x32c5b980a50cee)) (q (w 0x2abc37c86df16ae 0x3e288877103ee 0x244fe838d000d 0x16dc257843a800f) (w 0x6c42a9858a8023 0x236a00dc0071412 0x4c40df8023812a 0x1c5048a1f1396)))) (q (q (q (w 0x1f643c081070752 0x97c22b80d7019e 0x18643ea8adf1666 0x227c1b68003144e) (w 0x244fe898f1492 0x272c0388022804b 0x1e0408383a9143e 0x97c22b80d70fb2)) (q (w 0x18643ea8adf1666 0x227c1b68003144e 0x263c524801b123a 0x57a011c00913fa) (w 0x9409080299772 0x154c00d891d0046 0x13b200dc0071412 0x4647e81b90022))) (q (q (w 0x1c50485530036 0x263c2708a488037 0x1c504801b13de 0x6e194800913fa) (w 0x6fc48e823d11b5 0x282400489fd0362 0xa2011c01b000e 0xa2012c5530382)) (q (w 0x944d385530046 0x154c00880071412 0x464c780071412 0x35414d883d0a65) (w 0x133450981d50682 0x12c50f856f1436 0x263c16c89df0786 0x27f400889ef09f6))))) (q (q (q (q (w 0x263c1ac801b0012 0x1c504800913fa 0x28a008c01b0432 0x9dc0438b7b0086) (w 0x8e0bb8171067e 0x27ba012c3250021 0x27f42a9802b867a 0x23f40038a090012)) (q (w 0xe5c3ce402d93be 0x163c0284031887e 0xdb40188a130876 0xaec4ef805b11fa) (w 0x165c01289a70036 0xac012c0071412 0x23f400489fd005a 0x286c00d89df0c16))) (q (q (w 0x3e00786b0805b 0xa60df85530051 0x286c01688db0056 0x277c0038a0913fa) (w 0x62015c00911fa 0x6c01285970c22 0x28242a9802b13be 0x165c5044019800e)) (q (w 0x644f74025800e 0x940268a130776 0x277c0038a090036 0x440078a2711fa) (w 0x1a2a00cc02b0012 0x544509864d0c2a 0xa44f784fb0776 0x19bc00c88db09ea)))) (q (q (q (w 0x23f40078a270056 0x282400d800913fa 0x6600889df000e 0x184421f83ff0435) (w 0x73c0e98062804b 0x1d441ec80a9044e 0x28a441e87f50f46 0x284c3228a1b0c16)) (q (w 0x154c4f784fb004a 0x64c21d84eb0b6e 0x287c4e5805b0576 0xdbc4ef801b13fa) (w 0x269c0048239144e 0x442cd891d064a 0x282400c81b90b2e 0x4a40114025800e))) (q (q (w 0x163c6a488cd0112 0x165c01288db09ea 0x240dc8239064a 0x282400880190b36) (w 0x2440b44011800e 0x28d4061874f0622 0xbb43e387cf075a 0x13ec06d85870516)) (q (w 0x289c121837913de 0x227c4d381c1003a 0x272c4c782d9020e 0x6c00489fd143e) (w 0x63400880071412 0x16ec3028d908033 0x286c03d8435026a 0x1940b4807d02ca))))))) (q (q (q (q (q (q (w 0xe941d58b070e9e 0x1f2c3e387cf0742 0x36c2c3890b1ad2 0x49418589ef09f6) (w 0x27f450f89cb03aa 0x3c513836d031a 0xaec00c80090876 0x247400d81c1134e)) (q (w 0x1c50480110b36 0x1340ad400f91fa 0x3c50986290822 0x1574004843b0b2e) (w 0x1c504801109e2 0x1c50480111566 0x3c6a688da801f 0x2f1c0038a090022))) (q (q (w 0x1e0038a090022 0x2662007c33b133d 0xb6411f40118676 0x6419d89088033) (w 0x156c23f89e68037 0x241548a1c803b 0x2642011c007008e 0x1fc2c440258586)) (q (w 0x8e39680228053 0xd32015c0f713b5 0xb61e7806b0c4e 0xae023802b13d1) (w 0x1a018c72d0481 0x7d4126403388fa 0x784240826f10e2 0x640ea85e10182)))) (q (q (q (w 0x17bc4bc800f05b2 0x10bc19d8559065a 0x443ca811f0c16 0xcc0038009048e) (w 0x152011c023006f 0x245c64f8aaf091e 0x91c22a89870032 0x15642f7832d0012)) (q (w 0x1c01980370046 0x34c3968024807b 0x24123832d007a 0x8c0198037000e) (w 0x8c16180308047 0x8e0048007006e 0x1be4557802904ad 0x27641968c9b12fe))) (q (q (w 0x17bc6be802b132e 0x1c19d86c50daa 0x96019802314aa 0x137443287a1003d) (w 0xdbc59980210f9a 0x279c12081d50c0a 0x2c7c0fd85ef15f2 0x26644f489eb1706)) (q (w 0xcec52a8033004a 0x91c00380470046 0x166c00d401f8012 0x1c0048247023e) (w 0x8e53f86188043 0x11c50681c31231 0x960048247000e 0x9400c80d3122d))))) (q (q (q (q (w 0x841c9836f0b36 0x62412380070116 0x9a010c0330012 0x318a014caaf0b2e) (w 0x7f406880d70462 0x12f43ce83ab074a 0xaec054822902a6 0x6fc16588c700b6)) (q (w 0xdbc4dd818b0372 0x24123842f1316 0x26244c385bb03aa 0x9a015c007008e) (w 0xac013cbb90c4a 0xe4c196859b120e 0x8419d87570052 0xcc2f78cbf0bfe))) (q (q (w 0x7c0c485510d8a 0x243a010c0070012 0xdbc2cd8b330046 0x11dc4cb839303aa) (w 0x32fc6be8029005a 0x154436282470daa 0xcec004801f0312 0x25fa014c0070042)) (q (w 0x84014832d1afa 0x7c0c486c50aa2 0x279a010c0070012 0x2c7c00880d30bde) (w 0x24123804713d2 0xa6003847d0abe 0x166c37580231221 0xdbc01489d3003a)))) (q (q (q (w 0x2c7c23e80ed0726 0x62401089e90022 0x91c0038047003e 0x12e400740118012) (w 0x76025857b023e 0xfe42ed865900b1 0x2a1c599813f039a 0x74313801b15be)) (q (w 0x440198007023e 0x28a200ec009048e 0x28a200fc4fb106a 0xe417981f5107a) (w 0x7c543801d0842 0x47c305856f04d2 0x12c4dd80070f2a 0x2412384fb0786))) (q (q (w 0x1cb4008803305b2 0x4400482470096 0x743ac8006803b 0x91c008804b0e5a) (w 0x1894034401d8012 0x164400fc55f014e 0x1abc19d83d711d2 0x4402582d90036)) (q (w 0x740c48033048e 0x1d64003811f0012 0x17bc506401b800e 0x1a010c007008e) (w 0x2400e81890bea 0x91c01080191732 0x62400380330abe 0x9200cc009003a)))))) (q (q (q (q (q (w 0x642e180d30b36 0xdbc00e81890066 0x91c008804b0036 0x11c1ee40198012) (w 0x7a010c0070032 0x4a00fc1b90b1e 0x1c2af80190bde 0x4e004801d0312)) (q (w 0x160c406886904d5 0x35406e88a30082 0x7542dd857506fa 0x182c009834107fe) (w 0x6c1b78021085e 0x91c008804b0066 0x1cb40c440138012 0xa9c125800e8033))) (q (q (w 0x261a007c0070026 0x6e196897f0496 0x12c000872d001d 0x3e0088009048e) (w 0x47c01982ab0ead 0xcec008804b0f2a 0x3c0048247000e 0x4402580010e5a)) (q (w 0x23a2000c009048e 0x25e416c86af178e 0x4402582a7065a 0x4c19d8009048e) (w 0x2622007c001000e 0x11c2cd832d004a 0x12c007836f08fa 0x17bc00482470022)))) (q (q (q (w 0x7600380010abe 0x130446f801711ed 0x87c4c5800c802f 0x166c19680170036) (w 0xdbc2f7801d003e 0x42af847d001e 0x4402584fb0026 0x2412389bb000e)) (q (w 0x165c0264001800a 0x260008436800f 0x408c8001066d 0x46400183d2801b) (w 0x269a001c001001a 0x4017400d800a 0x41ae8246801f 0x4e29680188023))) (q (q (w 0xc009800b0875 0x422789a701e6 0x712005c0050022 0x7ec2b7869d0d3e) (w 0x10dc0054011885e 0x401d400b8002 0x1422789a68027 0x5c0028034802f)) (q (w 0x458d40178002 0x40058b1a8033 0x5e00480168037 0x27ba00ec04b07bd) (w 0x2c00d801f800a 0x8600082ee8037 0x462011c0010539 0x40b040258002))))) (q (q (q (q (w 0xae00080f28053 0x2822000c001089d 0x4c1e9402d800a 0x6e00d80250096) (w 0x62400280e31411 0xa4421d402f802e 0xdcc0c783d9055a 0x28d43f68bc705c2)) (q (w 0x166c48e83a916e2 0x42018c00b0012 0x244ef860b06b2 0x1412381fb0062) (w 0x6c007802f0b2a 0x4400482348023 0x2c000802f0b2a 0x280c023802c8017))) (q (q (w 0x286a008c00b002e 0x44004800b000e 0x244c74007800a 0x277a003c007000a) (w 0x74358400b8046 0x8400340118482 0x400489a6800f 0x1cb40164017800a)) (q (w 0x6600c801e8037 0x64001801b0019 0x52001c0090002 0x14005802900be) (w 0x91a005c0190006 0x2fa006c0050b2a 0x8a43f681d103ae 0xea447e837307b2)))) (q (q (q (w 0x6e430882bb020e 0x289c46d891d0316 0x9c50f8a13131e 0x24033859b111e) (w 0x1c007802b0aa6 0x2c00c800d000a 0xe00b80210006 0x4c012400b8a22)) (q (w 0x28244d389fd0e5a 0x28244d3838d000a 0x4e2ca800d800a 0x77432881d1093d) (w 0xf643f687f3146a 0x161c1b982bb1216 0x88200ac003001e 0x41c0c780151a9a))) (q (q (w 0x2f1c48e82e10752 0x445098a1f0b36 0x277c4c782b709f6 0x1c001800b000a) (w 0x24ac34e839a802b 0x20d43ed8a87145e 0x24740838a2d107a 0x13ec0028a130b36)) (q (w 0x54003800f0006 0xadc00689a7131e 0xc00280130022 0x400480210016) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h28 h44 h58 h59 h64 h76 h81 h92 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,Z4133,Z956,Z956⟩,Z1727,Z2649⟩,⟨⟨(R Z272 u5 5),Z3823,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),(R u37 Z1876 37),(R u120 Z2889 120)⟩,⟨⟨Z528,Z3961,Z528,Z528⟩,(R u92 Z1326 92),(R u57 Z2076 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z747 u47 47),Z4054,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1527,Z2345,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,Z4157,Z1001,Z1001⟩,Z1760,(R u120 Z2680 120)⟩,⟨⟨(R Z350 u69 69),Z3866,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1159 85),(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z3981,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u92 Z1424 92),(R Z2164 u110 110),(R Z3209 u110 110)⟩,⟨⟨(R Z798 u12 12),Z4072,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1553,(R u127 (R u111 Z2425 111) 127),Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),Z1798,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z420 1),Z3898,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1215 120),(R u37 Z1970 37),(R u121 Z2973 121)⟩,⟨⟨Z645,Z4018,Z645,Z645⟩,Z1447,Z2252,Z3323⟩,⟨⟨(R u76 Z822 76),Z4090,(R u76 Z822 76),(R u76 Z822 76)⟩,(R u127 Z1592 127),(R Z2537 u81 81),Z3548⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3780,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1078 21),(R Z1843 u44 44),(R u120 Z2795 120)⟩,⟨⟨(R Z481 u12 12),Z3941,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u57 Z1251 57),Z2042,(R u121 Z3039 121)⟩,⟨⟨Z689,Z4036,Z689,Z689⟩,Z1501,(R u76 Z2269 76),Z3390⟩,⟨⟨Z908,Z4112,Z908,Z908⟩,(R u92 Z1643 92),Z2593,Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z969,Z4138,Z969,Z969⟩,Z1734,Z2656⟩,⟨⟨Z288,Z3833,Z288,Z288⟩,(R u21 Z1131 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2898 120)⟩,⟨⟨Z532,Z3966,Z532,Z532⟩,Z1355,(R u121 Z2096 121),(R u64 Z3162 64)⟩,⟨⟨Z771,Z4058,Z771,Z771⟩,Z1536,Z2349,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1015 u28 28),Z1765,(R u120 Z2685 120)⟩,⟨⟨Z366,Z3872,Z366,Z366⟩,(R u85 Z1169 85),(R u37 Z1912 37),(R u121 Z2933 121)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z3989,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u92 (R u76 Z1428 76) 92),(R Z2168 u110 110),(R u64 Z3276 64)⟩,⟨⟨Z805,Z4077,Z805,Z805⟩,Z1559,Z2435,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),Z1808,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3903,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1221 120),(R u101 Z1988 101),(R u121 Z2977 121)⟩,⟨⟨Z651,Z4022,Z651,Z651⟩,(R u21 Z1458 21),Z2257,Z3328⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4094,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u127 Z1599 127),Z2560,Z3564⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3786,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1082 21),Z1855,Z2806⟩,⟨⟨Z495,Z3946,Z495,Z495⟩,(R u121 Z1274 121),(R u120 Z2049 120),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z697,Z4040,Z697,Z697⟩,Z1510,(R Z2299 u47 47),Z3417⟩,⟨⟨Z927,Z4117,Z927,Z927⟩,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,Z4143,Z981,Z981⟩,Z1750,Z2663⟩,⟨⟨(R Z298 u69 69),Z3858,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),(R u101 Z1892 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u76 Z542 76),Z3970,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1365 u28 28) u59 59),Z2117,(R u64 Z3173 64)⟩,⟨⟨Z781,Z4063,Z781,Z781⟩,Z1540,(R u111 Z2412 111),Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,Z1774,Z2689⟩,⟨⟨Z378,Z3876,Z378,Z378⟩,Z1188,(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z613 76),Z3997,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u92 (R u76 Z1432 76) 92),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨(R u76 Z810 76),Z4082,(R u76 Z810 76),(R u76 Z810 76)⟩,(R Z1575 u63 63),(R u111 Z2466 111),Z3528⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,(R u85 Z1062 85),Z1814,Z2771⟩,⟨⟨Z465,Z3907,Z465,Z465⟩,(R u120 Z1227 120),(R u111 (R u101 Z1999 101) 111),(R u121 Z2981 121)⟩,⟨⟨(R Z669 u69 69),Z4026,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1470,Z2261,Z3339⟩,⟨⟨Z896,Z4100,Z896,Z896⟩,(R u64 Z1610 64),(R Z2566 u58 58),Z3570⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3792,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1086 21),Z1866,(R u120 Z2838 120)⟩,⟨⟨(R u76 Z500 76),Z3950,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1296,(R u120 Z2054 120),(R u57 Z3111 57)⟩,⟨⟨(R Z719 u110 110),Z4044,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1514,Z2330,Z3428⟩,⟨⟨(R Z934 u81 81),Z4122,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u101 (R u65 Z1692 65) 101),Z2630,Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨Z989,Z4149,Z989,Z989⟩,Z1754,Z2676⟩,⟨⟨Z309,Z3862,Z309,Z309⟩,(R u21 Z1145 21),(R u101 Z1901 101),(R u57 Z2925 57)⟩,⟨⟨Z554,Z3974,Z554,Z554⟩,(R u92 Z1372 92),(R (R Z2140 u44 44) u58 58),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z791,Z4068,Z791,Z791⟩,Z1545,(R u111 Z2417 111),Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1030 92),Z1787,Z2693⟩,⟨⟨Z404,Z3888,Z404,Z404⟩,Z1196,Z1958,(R u121 Z2942 121)⟩,⟨⟨Z622,Z4006,Z622,Z622⟩,(R u92 (R u76 Z1437 76) 92),(R u111 Z2201 111),Z3318⟩,⟨⟨(R u76 Z816 76),Z4086,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u127 Z1586 127),Z2488,Z3543⟩⟩,⟨⟨⟨Z157,Z3773,Z157,Z157⟩,(R u85 Z1073 85),Z1822,(R u120 Z2791 120)⟩,⟨⟨Z477,Z3913,Z477,Z477⟩,(R u57 Z1239 57),Z2024,(R u121 Z3028 121)⟩,⟨⟨Z678,Z4031,Z678,Z678⟩,(R u85 Z1487 85),(R u76 Z2265 76),Z3359⟩,⟨⟨Z901,Z4106,Z901,Z901⟩,(R Z1627 u28 28),Z2589,Z3578⟩⟩,⟨⟨⟨Z258,Z3817,Z258,Z258⟩,(R u85 Z1106 85),Z1870,(R u120 Z2842 120)⟩,⟨⟨Z505,Z3954,Z505,Z505⟩,(R (R Z1312 u28 28) u58 58),Z2064,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z724,Z4050,Z724,Z724⟩,Z1519,Z2340,Z3456⟩,⟨⟨Z944,Z4127,Z944,Z944⟩,Z1712,Z2644,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z957,Z4134,Z957,Z957⟩,Z1728,Z2650⟩,⟨⟨Z284,Z3824,Z284,Z284⟩,(R u85 Z1112 85),(R u37 Z1879 37),(R u120 Z2891 120)⟩,⟨⟨Z529,Z3963,Z529,Z529⟩,Z1339,(R u57 Z2080 57),Z3158⟩,⟨⟨(R Z748 u47 47),Z4055,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1529,Z2346,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u28 28),Z4158,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1761,Z2681⟩,⟨⟨(R Z352 u69 69),Z3868,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),(R u37 Z1908 37),(R u121 Z2930 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z3983,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u92 Z1425 92),(R Z2165 u110 110),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z800 u12 12),Z4073,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1554,(R u127 (R u111 Z2427 111) 127),Z3515⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1045 21),Z1799,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z429,Z3900,Z429,Z429⟩,Z1216,(R u37 Z1971 37),(R u121 Z2974 121)⟩,⟨⟨Z647,Z4019,Z647,Z647⟩,(R u21 Z1449 21),(R u76 Z2253 76),Z3325⟩,⟨⟨Z827,Z4091,Z827,Z827⟩,(R u127 Z1595 127),Z2541,Z3559⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3782,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1079 21),(R Z1844 u44 44),Z2796⟩,⟨⟨(R u76 Z486 76),Z3943,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1256,(R u120 Z2043 120),(R u121 Z3040 121)⟩,⟨⟨Z690,Z4037,Z690,Z690⟩,Z1503,Z2270,Z3399⟩,⟨⟨Z922,Z4114,Z922,Z922⟩,(R u92 Z1644 92),Z2594,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z4139,Z971,Z971⟩,Z1735,Z2657⟩,⟨⟨Z291,Z3835,Z291,Z291⟩,(R u21 Z1132 21),(R u101 Z1889 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z533 u12 12),Z3967,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1358,(R u121 Z2100 121),Z3166⟩,⟨⟨Z777,Z4059,Z777,Z777⟩,Z1537,Z2353,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,Z1770,(R u120 Z2686 120)⟩,⟨⟨Z370,Z3873,Z370,Z370⟩,(R u85 Z1170 85),(R u37 Z1913 37),(R u121 Z2934 121)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z3990,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u92 Z1429 92),(R Z2169 u110 110),(R u64 Z3277 64)⟩,⟨⟨Z806,Z4079,Z806,Z806⟩,Z1561,(R u64 Z2449 64),Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1057 21),Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3904,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R u111 (R u101 Z1995 101) 111),(R u121 Z2978 121)⟩,⟨⟨Z654,Z4023,Z654,Z654⟩,(R u21 Z1462 21),(R u76 Z2258 76),Z3331⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4097,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1600,(R Z2562 u58 58),Z3566⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3787,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1083 21),Z1857,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨(R u76 Z496 76),Z3947,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1280 121),(R u120 Z2051 120),(R u92 Z3093 92)⟩,⟨⟨Z700,Z4041,Z700,Z700⟩,Z1511,(R u111 (R u101 Z2316 101) 111),Z3424⟩,⟨⟨Z929,Z4118,Z929,Z929⟩,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3658,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z4145,Z982,Z982⟩,Z1751,Z2667⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,(R u21 Z1142 21),(R u101 Z1894 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u76 Z545 76),Z3971,(R u76 Z545 76),(R u76 Z545 76)⟩,(R (R Z1366 u28 28) u59 59),Z2124,(R u64 Z3174 64)⟩,⟨⟨Z785,Z4065,Z785,Z785⟩,Z1541,(R u111 Z2413 111),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1023 92),Z1775,(R u120 Z2690 120)⟩,⟨⟨Z400,Z3879,Z400,Z400⟩,Z1190,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z618,Z3999,Z618,Z618⟩,(R u92 Z1433 92),(R (R (R Z2193 u44 44) u47 47) u59 59),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z811,Z4083,Z811,Z811⟩,(R Z1577 u63 63),(R u111 Z2468 111),Z3531⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,(R u85 Z1064 85),Z1817,(R Z2776 u56 56)⟩,⟨⟨Z466,Z3908,Z466,Z466⟩,(R u120 Z1228 120),Z2011,(R u121 Z2982 121)⟩,⟨⟨(R Z670 u69 69),Z4027,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1475 85),(R u76 Z2262 76),Z3341⟩,⟨⟨Z897,Z4103,Z897,Z897⟩,(R u64 Z1615 64),(R Z2567 u58 58),Z3572⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3810,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1102,Z1867,(R u120 Z2839 120)⟩,⟨⟨(R u76 Z501 76),Z3951,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1305,Z2055,(R u57 Z3112 57)⟩,⟨⟨(R Z720 u110 110),Z4045,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1516,Z2335,Z3441⟩,⟨⟨Z936,Z4124,Z936,Z936⟩,(R u101 (R u65 Z1698 65) 101),Z2639,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,Z4151,Z990,Z990⟩,Z1755,Z2677⟩,⟨⟨(R Z323 u5 5),Z3863,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1154,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨⟨Z555,Z3976,Z555,Z555⟩,Z1393,(R (R Z2141 u44 44) u58 58),(R Z3206 u128 128)⟩,⟨⟨Z792,Z4069,Z792,Z792⟩,Z1546,(R u127 (R u111 Z2418 111) 127),Z3508⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u92 Z1032 92),Z1788,Z2697⟩,⟨⟨Z405,Z3892,Z405,Z405⟩,Z1199,(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨(R Z640 u5 5),Z4011,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u92 (R u76 Z1439 76) 92),Z2220,Z3319⟩,⟨⟨Z818,Z4087,Z818,Z818⟩,Z1587,(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨Z160,Z3774,Z160,Z160⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1825,(R u120 Z2792 120)⟩,⟨⟨Z478,Z3915,Z478,Z478⟩,(R u57 Z1242 57),Z2029,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z681,Z4032,Z681,Z681⟩,(R u85 Z1493 85),Z2266,Z3375⟩,⟨⟨Z903,Z4107,Z903,Z903⟩,(R u92 Z1633 92),Z2590,Z3579⟩⟩,⟨⟨⟨Z261,Z3818,Z261,Z261⟩,(R u85 Z1107 85),(R u37 Z1873 37),(R u127 Z2849 127)⟩,⟨⟨Z512,Z3955,Z512,Z512⟩,(R Z1313 u58 58),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨⟨Z736,Z4051,Z736,Z736⟩,Z1524,Z2341,Z3458⟩,⟨⟨Z945,Z4128,Z945,Z945⟩,Z1723,Z2645,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z959,Z4135,Z959,Z959⟩,Z1729,Z2651⟩,⟨⟨Z285,Z3825,Z285,Z285⟩,Z1129,(R u37 Z1880 37),(R u120 Z2892 120)⟩,⟨⟨Z530,Z3964,Z530,Z530⟩,Z1341,(R u57 Z2083 57),(R u64 Z3160 64)⟩,⟨⟨(R Z749 u47 47),Z4056,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1530,Z2347,Z3470⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1013 u28 28),Z4159,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1762,Z2682⟩,⟨⟨Z353,Z3870,Z353,Z353⟩,(R u85 Z1167 85),(R u37 Z1910 37),(R u121 Z2931 121)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z3985,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u92 (R u76 Z1426 76) 92),(R Z2166 u110 110),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R Z803 u12 12),Z4074,(R Z803 u12 12),(R Z803 u12 12)⟩,Z1556,(R u127 (R u111 Z2428 111) 127),Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3743,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),Z1800,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3901,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1217 120),(R u101 Z1985 101),(R u121 Z2975 121)⟩,⟨⟨Z648,Z4020,Z648,Z648⟩,(R u21 Z1452 21),Z2255,Z3326⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4092,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u127 Z1597 127),Z2551,Z3560⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3783,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1080 21),Z1845,Z2797⟩,⟨⟨(R u76 Z489 76),Z3944,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u121 Z1268 121),(R u120 Z2045 120),(R u121 Z3041 121)⟩,⟨⟨Z694,Z4038,Z694,Z694⟩,Z1506,Z2276,Z3401⟩,⟨⟨Z924,Z4115,Z924,Z924⟩,(R Z1656 u128 128),Z2604,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z4141,Z972,Z972⟩,Z1737,Z2661⟩,⟨⟨(R Z294 u69 69),Z3841,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1890 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z534 u12 12),Z3968,(R Z534 u12 12),(R Z534 u12 12)⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2102 121),Z3167⟩,⟨⟨Z779,Z4060,Z779,Z779⟩,Z1538,(R u111 Z2409 111),Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1020 92),Z1771,Z2687⟩,⟨⟨Z372,Z3874,Z372,Z372⟩,Z1182,Z1931,(R u121 Z2935 121)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z3993,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,(R u92 (R u76 Z1430 76) 92),Z2170,(R u64 Z3280 64)⟩,⟨⟨Z807,Z4080,Z807,Z807⟩,Z1565,(R u64 Z2451 64),Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1811,Z2753⟩,⟨⟨Z455,Z3905,Z455,Z455⟩,(R u120 Z1223 120),(R u101 Z1996 101),(R u121 Z2979 121)⟩,⟨⟨(R Z666 u69 69),Z4024,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1464 21),(R u76 Z2259 76),Z3335⟩,⟨⟨Z883,Z4098,Z883,Z883⟩,Z1606,(R Z2563 u58 58),Z3568⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3789,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1084 21),Z1860,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u76 Z497 76),Z3948,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1288,Z2052,(R Z3099 u128 128)⟩,⟨⟨Z705,Z4042,Z705,Z705⟩,Z1512,(R u111 (R u101 Z2317 101) 111),Z3425⟩,⟨⟨(R Z930 u81 81),Z4119,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3660,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u81 81),Z4146,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1752,(R u120 Z2674 120)⟩,⟨⟨Z305,Z3860,Z305,Z305⟩,(R u21 Z1143 21),(R u101 Z1896 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u76 Z547 76),Z3972,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1367 u59 59),Z2135,Z3178⟩,⟨⟨Z786,Z4066,Z786,Z786⟩,Z1542,(R u127 (R u111 Z2414 111) 127),Z3501⟩⟩,⟨⟨⟨Z88,Z3718,Z88,Z88⟩,(R u92 Z1026 92),Z1782,(R u120 Z2691 120)⟩,⟨⟨Z401,Z3881,Z401,Z401⟩,Z1193,(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z619,Z4001,Z619,Z619⟩,(R u92 (R u76 Z1434 76) 92),(R (R Z2194 u44 44) u59 59),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R u76 Z814 76),Z4084,(R u76 Z814 76),(R u76 Z814 76)⟩,(R Z1579 u63 63),(R u111 Z2470 111),Z3534⟩⟩,⟨⟨⟨Z147,Z3764,Z147,Z147⟩,(R u85 Z1066 85),Z1818,(R Z2777 u56 56)⟩,⟨⟨Z469,Z3909,Z469,Z469⟩,Z1229,Z2016,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,(R u85 Z1478 85),Z2263,Z3351⟩,⟨⟨Z898,Z4104,Z898,Z898⟩,(R u64 Z1621 64),Z2586,Z3574⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3813,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1103 85),Z1868,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z503,Z3952,Z503,Z503⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2057 120),(R u57 Z3124 57)⟩,⟨⟨(R Z722 u110 110),Z4047,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1517,Z2336,Z3445⟩,⟨⟨Z941,Z4125,Z941,Z941⟩,(R u101 (R u65 Z1703 65) 101),Z2641,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z4152,Z992,Z992⟩,Z1756,(R u120 Z2678 120)⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,(R u85 Z1156 85),Z1905,(R u57 Z2927 57)⟩,⟨⟨Z558,Z3978,Z558,Z558⟩,(R u92 Z1421 92),(R Z2142 u58 58),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z793,Z4070,Z793,Z793⟩,Z1547,(R u127 (R u111 Z2420 111) 127),Z3509⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1035 92),Z1791,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3896,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1205 u56 56),(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨⟨(R Z643 u5 5),Z4013,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 (R u76 Z1440 76) 92),Z2250,Z3321⟩,⟨⟨(R u76 Z820 76),Z4088,(R u76 Z820 76),(R u76 Z820 76)⟩,(R u127 Z1588 127),Z2511,Z3546⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3775,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1076,(R Z1839 u44 44),(R u120 Z2793 120)⟩,⟨⟨Z479,Z3916,Z479,Z479⟩,(R u57 Z1245 57),(R Z2034 u56 56),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z684,Z4034,Z684,Z684⟩,Z1496,(R u76 Z2267 76),Z3385⟩,⟨⟨Z904,Z4109,Z904,Z904⟩,(R u92 Z1637 92),Z2591,Z3589⟩⟩,⟨⟨⟨Z262,Z3820,Z262,Z262⟩,(R u85 Z1108 85),(R u37 Z1874 37),(R u127 Z2850 127)⟩,⟨⟨Z524,Z3958,Z524,Z524⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨⟨Z741,Z4052,Z741,Z741⟩,Z1525,Z2342,Z3462⟩,⟨⟨Z946,Z4130,Z946,Z946⟩,Z1724,Z2646,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z962,Z4136,Z962,Z962⟩,Z1732,Z2655⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,(R u21 Z1130 21),(R u37 Z1885 37),(R u120 Z2895 120)⟩,⟨⟨Z531,Z3965,Z531,Z531⟩,Z1353,(R u121 Z2093 121),(R u64 Z3161 64)⟩,⟨⟨(R Z750 u47 47),Z4057,(R Z750 u47 47),(R Z750 u47 47)⟩,Z1533,Z2348,Z3471⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u28 28),Z4165,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1763,(R u120 Z2684 120)⟩,⟨⟨Z360,Z3871,Z360,Z360⟩,(R u85 Z1168 85),(R u37 Z1911 37),(R u121 Z2932 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z3987,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u92 Z1427 92),Z2167,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R u76 Z804 76),Z4076,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1558,(R u111 Z2430 111),Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1049 21),Z1801,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z440 65),Z3902,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1218 120),(R u111 (R u101 Z1986 101) 111),(R u121 Z2976 121)⟩,⟨⟨Z650,Z4021,Z650,Z650⟩,(R u21 Z1456 21),(R u76 Z2256 76),Z3327⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4093,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u127 Z1598 127),Z2557,Z3563⟩⟩,⟨⟨⟨Z177,Z3784,Z177,Z177⟩,(R u21 Z1081 21),Z1854,Z2804⟩,⟨⟨Z492,Z3945,Z492,Z492⟩,(R u121 Z1271 121),Z2048,Z3052⟩,⟨⟨Z695,Z4039,Z695,Z695⟩,Z1507,(R u37 Z2284 37),Z3412⟩,⟨⟨Z925,Z4116,Z925,Z925⟩,Z1659,Z2610,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z4142,Z980,Z980⟩,Z1749,Z2662⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1891 101),(R u120 Z2908 120)⟩,⟨⟨(R Z536 u12 12),Z3969,(R Z536 u12 12),(R Z536 u12 12)⟩,(R (R Z1364 u28 28) u59 59),(R u121 Z2106 121),(R u64 Z3172 64)⟩,⟨⟨Z780,Z4062,Z780,Z780⟩,Z1539,(R u127 (R u111 Z2411 111) 127),Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,Z1773,Z2688⟩,⟨⟨Z377,Z3875,Z377,Z377⟩,Z1187,(R u101 Z1932 101),(R u121 Z2936 121)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z3995,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u92 Z1431 92),Z2185,(R u64 Z3283 64)⟩,⟨⟨(R u76 Z809 76),Z4081,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1570,(R (R Z2457 u44 44) u47 47),Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),Z1813,Z2770⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,(R u120 Z1226 120),(R u111 (R u101 Z1998 101) 111),(R u121 Z2980 121)⟩,⟨⟨(R Z668 u69 69),Z4025,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1467 21),Z2260,Z3337⟩,⟨⟨Z894,Z4099,Z894,Z894⟩,Z1608,(R Z2565 u58 58),Z3569⟩⟩,⟨⟨⟨Z183,Z3791,Z183,Z183⟩,(R u21 Z1085 21),Z1865,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u76 Z498 76),Z3949,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1294,(R u120 Z2053 120),Z3105⟩,⟨⟨Z718,Z4043,Z718,Z718⟩,Z1513,(R u101 Z2322 101),Z3427⟩,⟨⟨(R Z932 u81 81),Z4121,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59),Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3661,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z984 u81 81),Z4148,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1753,Z2675⟩,⟨⟨Z308,Z3861,Z308,Z308⟩,(R u21 Z1144 21),(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z548 76),Z3973,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 Z1368 92),(R (R Z2138 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z787,Z4067,Z787,Z787⟩,Z1544,(R u127 (R u111 Z2416 111) 127),Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u92 Z1029 92),Z1785,(R u120 Z2692 120)⟩,⟨⟨Z403,Z3887,Z403,Z403⟩,Z1194,(R Z1957 u110 110),(R u121 Z2941 121)⟩,⟨⟨Z621,Z4003,Z621,Z621⟩,(R u92 (R u76 Z1436 76) 92),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3317⟩,⟨⟨(R u76 Z815 76),Z4085,(R u76 Z815 76),(R u76 Z815 76)⟩,(R u127 Z1583 127),(R (R Z2487 u110 110) u128 128),Z3539⟩⟩,⟨⟨⟨Z151,Z3765,Z151,Z151⟩,(R u85 Z1068 85),Z1819,(R u120 Z2790 120)⟩,⟨⟨Z476,Z3911,Z476,Z476⟩,Z1235,Z2022,(R u121 Z3027 121)⟩,⟨⟨Z677,Z4029,Z677,Z677⟩,(R u85 Z1481 85),(R u76 Z2264 76),Z3352⟩,⟨⟨Z899,Z4105,Z899,Z899⟩,(R u64 Z1622 64),Z2588,Z3577⟩⟩,⟨⟨⟨Z247,Z3816,Z247,Z247⟩,(R u85 Z1104 85),Z1869,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z504,Z3953,Z504,Z504⟩,(R (R Z1311 u28 28) u58 58),Z2059,(R Z3129 u63 63)⟩,⟨⟨(R Z723 u110 110),Z4048,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1518,Z2339,Z3454⟩,⟨⟨Z943,Z4126,Z943,Z943⟩,(R u101 (R u65 Z1704 65) 101),Z2642,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z996,Z4156,Z996,Z996⟩,Z1758,(R u120 Z2679 120)⟩,⟨⟨(R Z349 u69 69),Z3865,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨⟨Z564,Z3979,Z564,Z564⟩,(R u92 (R u76 Z1423 76) 92),(R (R Z2143 u44 44) u58 58),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z797,Z4071,Z797,Z797⟩,Z1548,(R u127 (R u111 Z2424 111) 127),Z3510⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,Z1797,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z417 1),Z3897,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1206 u56 56),(R u37 Z1962 37),(R u121 Z2945 121)⟩,⟨⟨(R Z644 u5 5),Z4017,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1442 92),Z2251,Z3322⟩,⟨⟨(R u76 Z821 76),Z4089,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u127 Z1589 127),(R u121 Z2516 121),Z3547⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3776,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u21 Z1077 21),(R Z1842 u44 44),(R u120 Z2794 120)⟩,⟨⟨(R Z480 u12 12),Z3940,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u57 Z1248 57),(R Z2035 u56 56),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z687,Z4035,Z687,Z687⟩,Z1500,(R u76 Z2268 76),Z3388⟩,⟨⟨Z906,Z4111,Z906,Z906⟩,(R u92 Z1638 92),Z2592,Z3598⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3821,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),(R u37 Z1875 37),(R u120 Z2886 120)⟩,⟨⟨Z525,Z3959,Z525,Z525⟩,(R u92 Z1325 92),(R u57 Z2074 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z746 u47 47),Z4053,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1526,Z2344,Z3463⟩,⟨⟨Z954,Z4131,Z954,Z954⟩,Z1726,Z2647,Z3639⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
