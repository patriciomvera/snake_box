import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11476983951) (lf 53332555702301) (lf 15369109520)) (node (lf 10805715087) (lf 66524279136309) (lf 136905372803273) (lf 1876131)) (node (lf 87421711769739) (lf 12953526433) (lf 136905573990584) (lf 827478)) (node (lf 7084274890716363292816) (lf 63228026216531) (lf 3211577) (lf 7084274890716363292816))) (node (node (lf 4764852231) (lf 1080969475229286544) (lf 139103053652125) (lf 10201374744)) (node (lf 14161436819) (lf 106115288604825) (lf 1135037413527748780) (lf 12214640694)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 1139548161054703836) (lf 15369764960)) (node (lf 1417379) (lf 14832836821) (lf 3408215) (lf 1417379))) (node (node (lf 1812062219) (lf 6863008549520194945170) (lf 1859683) (lf 126454307012636)) (node (lf 100615985504407) (lf 138001394393259) (lf 134706483716275) (lf 133053390143546)) (node (lf 999887088878010510) (lf 13490512009) (lf 3383707) (lf 15435907174)) (node (lf 127005875298439) (lf 123709622493337) (lf 3309929) (lf 127005875298439))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 6912794663) (lf 10604068894)) (node (lf 119309428072601) (lf 103916399665309) (lf 139104933028021) (lf 704579)) (node (lf 123705863954589) (lf 14832738507) (lf 3522847) (lf 123705863954589)) (node (lf 837764100167843978) (lf 121510733439179) (lf 3187075) (lf 837764100167843978)))) (node (node (node (lf 1597575) (lf 1974445) (lf 139103322218715) (lf 136349106503696)) (node (lf 3422724115) (lf 11511308765289616048152) (lf 9150666052578913616040) (lf 16107462768)) (node (lf 120407060603027) (lf 680003) (lf 16980599003) (lf 16107044950)) (node (lf 8265006124671490523280) (lf 981901281160872082) (lf 3522875) (lf 8265006124671490523280))) (node (node (lf 11208351879) (lf 92487031301390908245950482) (lf 1843423) (lf 131951596797976)) (node (lf 86321931657363) (lf 7084382990303170461848) (lf 876647) (lf 136351656640566)) (node (lf 8117414157133615939732) (lf 1630279) (lf 1139544861982818492) (lf 133055940280416)) (node (lf 1876137) (lf 1540279456911474758) (lf 3359067) (lf 1876137))) (node (node (lf 11476770955) (lf 3557187605) (lf 1089996469384528034) (lf 136349911810076)) (node (lf 711652314142883974) (lf 1126003273486450842) (lf 1126034063570387122) (lf 1597632)) (node (lf 18144022470673) (lf 1044953874296258696) (lf 3375385) (lf 16107044970)) (node (lf 12416524455) (lf 136904298930329) (lf 3391859) (lf 12416524455))) (node (node (lf 9731956875) (lf 1396146674501828630) (lf 127558852821190) (lf 138549069316126)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 9298276040563618513076) (lf 1876163)) (node (lf 106113677910161) (lf 15906480269) (lf 3326245) (lf 106113677910161)) (node (lf 7315365933) (lf 8191345281055680184474) (lf 3416479) (lf 7315365933)))) (node (node (node (lf 1335443) (lf 1581201) (lf 139103053766861) (lf 10939990040)) (node (lf 10134659219) (lf 106115288719529) (lf 59930564976683) (lf 16912449571)) (node (lf 120407194820755) (lf 1728707) (lf 16846119099) (lf 123159932829786)) (node (lf 811043) (lf 5704933397) (lf 3260741) (lf 811043))) (node (node (lf 13356032135) (lf 133602945179827) (lf 1826975) (lf 10940022812)) (node (lf 17044108140563) (lf 1531963) (lf 16175177961) (lf 12482953274)) (node (lf 1288047087694594070) (lf 1035937878814244998) (lf 3187075) (lf 1876074)) (node (lf 1368103) (lf 1777753) (lf 3318163) (lf 1368103))) (node (node (lf 13624270987) (lf 7852236853) (lf 958565) (lf 102265185058846)) (node (lf 1253401) (lf 68723570860085) (lf 66528306159701) (lf 1572965)) (node (lf 53328528793617) (lf 13758980235) (lf 3244315) (lf 133057014022256)) (node (lf 15637881001) (lf 1117012018828214424) (lf 3342709) (lf 15637881001))) (node (node (lf 10671480971) (lf 101717107957911) (lf 127008761233574) (lf 1572899)) (node (lf 50029859676187) (lf 139101174472877) (lf 66528305946681) (lf 16107044931)) (node (lf 106113677893785) (lf 14899822734) (lf 3162419) (lf 106113677893785)) (node (lf 1548461) (lf 1810525) (lf 86871082516496) (lf 1548461)))) (node (node (node (lf 2617319431) (lf 16174817453) (lf 123709890928797) (lf 13087473688)) (node (lf 12013723795) (lf 136901614297241) (lf 139104396091597) (lf 13087719478)) (node (lf 120409073868947) (lf 1679555) (lf 1711436585662906428) (lf 14630600794)) (node (lf 1859747) (lf 14564368595) (lf 3342663) (lf 1859747))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 1013431976714764448) (lf 13087506460)) (node (lf 47832447049751) (lf 1414162721943142426) (lf 1666395641519816786) (lf 15369453626)) (node (lf 122606352326807) (lf 598025) (lf 3350935) (lf 16643981413)) (node (lf 127005875314855) (lf 53332287348761) (lf 3490145) (lf 127005875314855))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 2007269) (lf 119857371365406)) (node (lf 101715631349911) (lf 106115557187765) (lf 136905641320629) (lf 16107700336)) (node (lf 53328528744465) (lf 6241755211) (lf 3359007) (lf 138554706460786)) (node (lf 12550774955) (lf 1558296054712647706) (lf 3424633) (lf 12550774955))) (node (node (lf 10671480967) (lf 101167352135830) (lf 132506789404873) (lf 1335382)) (node (lf 50029859659787) (lf 9298010295745849426076) (lf 136905641238713) (lf 16644595832)) (node (lf 106113677861009) (lf 7584096273) (lf 3408183) (lf 106113677861009)) (node (lf 15906218125) (lf 53332555816989) (lf 12886081552) (lf 15906218125))))) (node (node (node (node (lf 1138823) (lf 11409866894) (lf 68725987057693) (lf 126453501706256)) (node (lf 720655664502898824) (lf 66524279136297) (lf 136905372803241) (lf 15436374118)) (node (lf 102815008792731) (lf 106115490054304) (lf 136904768684216) (lf 1876054)) (node (lf 8264866511433774596240) (lf 63227757748243) (lf 3359035) (lf 8264866511433774596240))) (node (node (lf 4765048839) (lf 1466419) (lf 9298167940976811344076) (lf 15369175064)) (node (lf 7748434236364146507923) (lf 136902151184553) (lf 9298240007367613317292) (lf 15369420854)) (node (lf 85837127663781805736280076) (lf 1876173) (lf 1139548161054703804) (lf 126458870415456)) (node (lf 1482915) (lf 16443449557) (lf 3424599) (lf 1482915))) (node (node (lf 5033287691) (lf 8929061901273753084066) (lf 63229100089443) (lf 10469851164)) (node (lf 100615582834823) (lf 138001260044443) (lf 138005018599603) (lf 136351925076026)) (node (lf 999886538786652302) (lf 15638143177) (lf 3244303) (lf 131956831289446)) (node (lf 8486322021408760414342) (lf 136903762026649) (lf 3309933) (lf 8486322021408760414342))) (node (node (lf 1171471) (lf 9002857885867424759956) (lf 128108608643271) (lf 131951999451166)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 136905641074869) (lf 1597526)) (node (lf 88521357598865) (lf 15906480331) (lf 3178789) (lf 88521357598865)) (node (lf 4094009387) (lf 138003542139091) (lf 3219847) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 1581225) (lf 123709890977949) (lf 138548129792016)) (node (lf 3422773267) (lf 106115288719541) (lf 7315742795) (lf 16241680498)) (node (lf 102814874558603) (lf 811075) (lf 16980598971) (lf 16241279062)) (node (lf 319523) (lf 5973385299) (lf 3350935) (lf 319523))) (node (node (lf 13355835527) (lf 92487031319405306755432466) (lf 15101321375) (lf 136349643374616)) (node (lf 99516339626131) (lf 9150449853405433594008) (lf 1974385) (lf 138550679928886)) (node (lf 8117414155484147122316) (lf 12027736542807803314182) (lf 2056415) (lf 136354475212896)) (node (lf 1482925) (lf 1540279456911474710) (lf 3391835) (lf 1482925))) (node (node (lf 13624254603) (lf 7852171315) (lf 827491) (lf 138548935098396)) (node (lf 819742003801809042) (lf 1126003273486385306) (lf 1126033512673722546) (lf 1572950)) (node (lf 53328528793629) (lf 1663051) (lf 3424537) (lf 16241279082)) (node (lf 15637749927) (lf 136903761928345) (lf 3506547) (lf 15637749927))) (node (node (lf 10671497359) (lf 1396146674501730326) (lf 127558852821158) (lf 12215148598)) (node (lf 7969822190145161576584) (lf 106115557138589) (lf 9150688575524852891828) (lf 15436636262)) (node (lf 123705863954577) (lf 14966907023) (lf 3309863) (lf 123705863954577)) (node (lf 1417387) (lf 9224371956933029675162) (lf 3383707) (lf 1417387)))) (node (node (node (lf 1597587) (lf 1974465) (lf 121510733389981) (lf 100065759117336)) (node (lf 12013707411) (lf 106115288719513) (lf 7181459499) (lf 16912769148)) (node (lf 102815008776331) (lf 1859779) (lf 1135045111048782010) (lf 14630559834)) (node (lf 1368227) (lf 7852466261) (lf 3293509) (lf 1368227))) (node (node (lf 40133852274697) (lf 102816485367955) (lf 1843297) (lf 100066027552796)) (node (lf 30238650343447) (lf 1414163272303001642) (lf 16175169768) (lf 119859250413626)) (node (lf 1288047087694594062) (lf 598087) (lf 3227907) (lf 16107044965)) (node (lf 10847144904496058220550) (lf 53332287348821) (lf 3375457) (lf 10847144904496058220550))) (node (node (lf 11476885643) (lf 7852171285) (lf 1876195) (lf 12886196254)) (node (lf 48929945346069) (lf 33539064438813) (lf 112434528969722038816768052) (lf 1876160)) (node (lf 18143888220177) (lf 14698504331) (lf 3391773) (lf 136355548954736)) (node (lf 15637749897) (lf 1794139) (lf 3252619) (lf 15637749897))) (node (node (lf 10671480971) (lf 101717107859607) (lf 1908841) (lf 1573027)) (node (lf 50031738724379) (lf 139101174472861) (lf 1693419988130267224) (lf 16107724912)) (node (lf 123705863938201) (lf 14899789966) (lf 3309875) (lf 123705863938201)) (node (lf 1417357) (lf 53332555817045) (lf 10939924496) (lf 1417357)))) (node (node (node (lf 4764803079) (lf 12953395345) (lf 139103322218701) (lf 10201251864)) (node (lf 14161207443) (lf 106115288703129) (lf 139104396091565) (lf 12214517814)) (node (lf 120409073868939) (lf 1679561) (lf 1711436585126035516) (lf 131956025983066)) (node (lf 434221) (lf 14832804051) (lf 3162443) (lf 434221))) (node (node (lf 1138699) (lf 133603213631667) (lf 123709958095008) (lf 10469687324)) (node (lf 87421443301523) (lf 103916399648939) (lf 1666395641519816754) (lf 126456320278586)) (node (lf 87421577519247) (lf 7047028745) (lf 3449251) (lf 16644874360)) (node (lf 12282290311) (lf 66526426882073) (lf 3514795) (lf 12282290311))) (node (node (lf 42333143965709) (lf 12685090997) (lf 1892455) (lf 123155906297886)) (node (lf 119307817394327) (lf 106115557187757) (lf 139104664576181) (lf 16241918066)) (node (lf 88521357631641) (lf 761933) (lf 3408159) (lf 138555109113976)) (node (lf 11611234443) (lf 1558296054712582170) (lf 3449251) (lf 11611234443))) (node (node (lf 1171591) (lf 101167352037526) (lf 132506789404841) (lf 14630469667)) (node (lf 50031738740763) (lf 9298023808193998979228) (lf 136904835801273) (lf 16913031292)) (node (lf 123705863905425) (lf 1728595) (lf 3424567) (lf 123705863905425)) (node (lf 1400999) (lf 68725718605853) (lf 13087408144) (lf 1400999))))) (node (node (node (node (lf 1204359) (lf 1581229) (lf 123709890978005) (lf 9664544784)) (node (lf 1543675923) (lf 66524279136281) (lf 8855486620552901755048) (lf 1335402)) (node (lf 120407194837147) (lf 581699) (lf 1121530463204868280) (lf 15435874390)) (node (lf 8265006124671624773776) (lf 120410819158163) (lf 3391803) (lf 8265006124671624773776))) (node (node (lf 9597689991) (lf 63225878470707) (lf 8265136760400524181660) (lf 126454038577176)) (node (lf 1220629) (lf 136902151184537) (lf 925803) (lf 12214681654)) (node (lf 121508719763613) (lf 1876181) (lf 1139548161054572732) (lf 15033253984)) (node (lf 1417385) (lf 14564368533) (lf 3490135) (lf 1417385))) (node (node (lf 5033517067) (lf 8929043885775664726162) (lf 106993846205060452603936802) (lf 131951865233436)) (node (lf 100615985488019) (lf 846779546229620890) (lf 1126034063570518226) (lf 138550948364346)) (node (lf 1318945) (lf 14564270217) (lf 3178773) (lf 136354877866086)) (node (lf 3825541159) (lf 136904298930377) (lf 3285391) (lf 3825541159))) (node (node (lf 17043571204103) (lf 1499191) (lf 128108608643239) (lf 133051511095326)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 139104664330421) (lf 14631329882)) (node (lf 106113677910169) (lf 13758980237) (lf 3195173) (lf 106113677910169)) (node (lf 3020251149) (lf 122610245066907) (lf 3375485) (lf 3020251149)))) (node (node (node (lf 1335435) (lf 1384593) (lf 139103053766869) (lf 85772107743256)) (node (lf 5570256915) (lf 101717107974297) (lf 7315742763) (lf 16643981347)) (node (lf 120409073885339) (lf 1630403) (lf 16846315739) (lf 16643981398)) (node (lf 352291) (lf 6241820755) (lf 3547567) (lf 352291))) (node (node (lf 11208417415) (lf 102816619602099) (lf 1827035) (lf 138548666662936)) (node (lf 99516339658901) (lf 9150449853405433495704) (lf 925805) (lf 12886425658)) (node (lf 8117414157133615890572) (lf 15503794375) (lf 2048222) (lf 138553498501216)) (node (lf 1876149) (lf 1540279456911376406) (lf 3490139) (lf 1876149))) (node (node (lf 10403045515) (lf 4094107701) (lf 860261) (lf 10940039198)) (node (lf 819738705199775878) (lf 1126002723126591642) (lf 2007157) (lf 14631305306)) (node (lf 18144022437905) (lf 12175328511995280900106) (lf 3490073) (lf 16643981418)) (node (lf 1515689) (lf 1117015867454554312) (lf 3539315) (lf 1515689))) (node (node (lf 10671497359) (lf 1396146124410372118) (lf 1044962122311188646) (lf 12482723875)) (node (lf 1269787) (lf 139101174472885) (lf 9298262528114529304756) (lf 868419)) (node (lf 123708011454623) (lf 14899822790) (lf 3244331) (lf 123708011454623)) (node (lf 12684992683) (lf 9224371956933029609626) (lf 83572547584016) (lf 12684992683)))) (node (node (node (lf 873787397950750854) (lf 1974417) (lf 139103053766813) (lf 102264782405656)) (node (lf 14161191059) (lf 136902151184567) (lf 68727060930667) (lf 102266795671606)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 1711436585663037532) (lf 15369715802)) (node (lf 1400995) (lf 6241820693) (lf 3342661) (lf 1400995))) (node (node (lf 110511187435657) (lf 133603213615283) (lf 1585320401323098144) (lf 102265050841116)) (node (lf 47830836387863) (lf 1414163272303001626) (lf 1990771) (lf 123157785346106)) (node (lf 1288047087694561294) (lf 729161) (lf 3293443) (lf 16108003440)) (node (lf 12282306727) (lf 53332287348809) (lf 3408225) (lf 12282306727))) (node (node (lf 13624369291) (lf 12416622771) (lf 1908965) (lf 13087522846)) (node (lf 84628054252200188107210772) (lf 68723570860077) (lf 112434676543674628493180980) (lf 15436611686)) (node (lf 53328528777241) (lf 981896882577490058) (lf 3490077) (lf 138554572243056)) (node (lf 1400875) (lf 51133398212635) (lf 3375481) (lf 1400875))) (node (node (lf 1171595) (lf 100617327796375) (lf 108807456308923179341512744) (lf 1597603)) (node (lf 32437673615379) (lf 139100905971869) (lf 1693419988130136120) (lf 16241942642)) (node (lf 106113677893777) (lf 122059348295822) (lf 3326259) (lf 106113677893777)) (node (lf 1941677) (lf 53332555817037) (lf 100065222246416) (lf 1941677)))) (node (node (node (lf 1543626759) (lf 16174817449) (lf 123709890863261) (lf 119856968712216)) (node (lf 12013756563) (lf 136902151184565) (lf 139104127393965) (lf 119858981978166)) (node (lf 8043492070650799079562) (lf 1745097) (lf 139104664527069) (lf 136354072559706)) (node (lf 10773348927599370633250) (lf 16443416787) (lf 3342667) (lf 10773348927599370633250))) (node (node (lf 1006739467) (lf 133602945163411) (lf 123709958062240) (lf 119857237147676)) (node (lf 100615582834835) (lf 103916399648923) (lf 1666395641519685682) (lf 12483117114)) (node (lf 999887088878043286) (lf 14564270279) (lf 3514795) (lf 16912449637)) (node (lf 15503646887) (lf 66526963769369) (lf 3539297) (lf 15503646887))) (node (node (lf 86321394720907) (lf 12416622741) (lf 7047274567) (lf 15369224222)) (node (lf 119307817394325) (lf 106115557187741) (lf 134706483601589) (lf 16644571256)) (node (lf 88521357631633) (lf 893005) (lf 3440927) (lf 88521357631633)) (node (lf 102815948431499) (lf 1558295504352788506) (lf 3506553) (lf 102815948431499))) (node (node (lf 1302671) (lf 100617260679318) (lf 136904835915977) (lf 14631067738)) (node (lf 85232590957988797898440714) (lf 12953559225) (lf 136905574121688) (lf 14630469718)) (node (lf 123708011454617) (lf 50033618231379) (lf 3506487) (lf 123708011454617)) (node (lf 1400975) (lf 53332555767837) (lf 119856431841296) (lf 1400975))))) (node (node (node (node (lf 1335431) (lf 1417361) (lf 123709890977997) (lf 131951059927056)) (node (lf 1812111379) (lf 66524279021593) (lf 9150634525732254580904) (lf 16107044899)) (node (lf 102814874558611) (lf 614467) (lf 16980599027) (lf 868438)) (node (lf 8265006124671624741008) (lf 1089990970819895490) (lf 3506491) (lf 8265006124671624741008))) (node (node (lf 10134610055) (lf 63225610002451) (lf 15101321435) (lf 10201415704)) (node (lf 10182981059645553156114) (lf 136901614182553) (lf 925799) (lf 131953610063926)) (node (lf 6936696433977169445004) (lf 1026937276964864194) (lf 1139548160517701820) (lf 131956428636256)) (node (lf 1482921) (lf 16443482325) (lf 3539287) (lf 1482921))) (node (node (lf 10403029131) (lf 8929061900174174208146) (lf 1035953273856082082) (lf 133051376877596)) (node (lf 100615985488007) (lf 1126003273486450858) (lf 1126034063570518194) (lf 1572931)) (node (lf 18144022470681) (lf 15638012041) (lf 3277077) (lf 138553901154406)) (node (lf 1384615) (lf 123709622395033) (lf 3359091) (lf 1384615))) (node (node (lf 1215980696489771014) (lf 1396146674501828646) (lf 128108608413863) (lf 136350046027806)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 9298276040563618513108) (lf 15033983072)) (node (lf 123705863954585) (lf 15906611405) (lf 3227941) (lf 123705863954585)) (node (lf 7315234859) (lf 120410684874907) (lf 3391869) (lf 7315234859)))) (node (node (node (lf 1597579) (lf 1974441) (lf 121510733455517) (lf 86871619387416)) (node (lf 5570453523) (lf 136901614297269) (lf 59930565173323) (lf 16644333688)) (node (lf 102815008776339) (lf 1663171) (lf 16846315707) (lf 16912449622)) (node (lf 417827) (lf 7852433491) (lf 3178821) (lf 417827))) (node (node (lf 13355901063) (lf 100617462112403) (lf 14967070879) (lf 86871887822876)) (node (lf 1237015) (lf 9150449853405299277976) (lf 925801) (lf 13087752250)) (node (lf 1302559) (lf 15503777927) (lf 3162371) (lf 15436914790)) (node (lf 1026919682631073954) (lf 1540278906820018198) (lf 3539291) (lf 1026919682631073954))) (node (node (lf 11476787339) (lf 7852204085) (lf 893029) (lf 100066161770526)) (node (lf 819742003801809030) (lf 1548349) (lf 68727597867123) (lf 15033958496)) (node (lf 53328528793625) (lf 14698520779) (lf 3522841) (lf 16912449642)) (node (lf 1908905) (lf 1008925627771322520) (lf 3309941) (lf 1908905))) (node (node (lf 1187983) (lf 101717107957927) (lf 127558852591782) (lf 12483584058)) (node (lf 32437673631771) (lf 106115557073053) (lf 2039929) (lf 1597546)) (node (lf 88521223381137) (lf 13557612686) (lf 3326251) (lf 88521223381137)) (node (lf 15906218155) (lf 9224371956382669815962) (lf 85771570872336) (lf 15906218155)))) (node (node (node (lf 1006706695) (lf 12953428113) (lf 139103322218709) (lf 12886147096)) (node (lf 10403111059) (lf 136901614297257) (lf 110016382146554406048989228) (lf 12886392886)) (node (lf 120409073901723) (lf 1646787) (lf 1711436585663037500) (lf 126458467762266)) (node (lf 1466531) (lf 7852433429) (lf 3162439) (lf 1466531))) (node (node (lf 756688309946753158) (lf 133602810945683) (lf 123709958095064) (lf 12886179868)) (node (lf 47832447000599) (lf 1414163272302936090) (lf 64329148424243) (lf 12483076154)) (node (lf 1288046537603203086) (lf 860233) (lf 3326211) (lf 16242221170)) (node (lf 15503532199) (lf 66526963769431) (lf 3440993) (lf 15503532199))) (node (node (lf 13624500363) (lf 12685058227) (lf 1941733) (lf 10603905054)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 139104933028083) (lf 1572970)) (node (lf 53328528777233) (lf 630859) (lf 3522845) (lf 136355683172466)) (node (lf 10994736873683535806474) (lf 1558296054712647754) (lf 3408249) (lf 10994736873683535806474))) (node (node (lf 10671480967) (lf 101167352135846) (lf 136905372803303) (lf 704547)) (node (lf 32437673615371) (lf 139100905906333) (lf 1693419987324829752) (lf 16643981379)) (node (lf 123708011454621) (lf 6510190609) (lf 3359031) (lf 123708011454621)) (node (lf 15906349229) (lf 68725987057755) (lf 102264245534736) (lf 15906349229)))) (node (node (node (lf 2617368583) (lf 16174817425) (lf 139103053717661) (lf 123155503644696)) (node (lf 14161240211) (lf 136901614280857) (lf 1080994217999302828) (lf 123157516910646)) (node (lf 1286173) (lf 1876169) (lf 139104127525053) (lf 138553095848026)) (node (lf 1384611) (lf 14295916693) (lf 3359063) (lf 1384611))) (node (node (lf 2885787659) (lf 133603213598867) (lf 123709823844512) (lf 123155772080156)) (node (lf 87421443301511) (lf 138001394393267) (lf 1666395090623021106) (lf 131953878499386)) (node (lf 999887088878043278) (lf 15638012103) (lf 3547567) (lf 16913309820)) (node (lf 15503515783) (lf 136904298930389) (lf 3162467) (lf 15503515783))) (node (node (lf 112710479126669) (lf 16443187381) (lf 6913024071) (lf 126454441230366)) (node (lf 101715631349897) (lf 139101174472891) (lf 139104933028053) (lf 16913006716)) (node (lf 106113677910173) (lf 630797) (lf 3490079) (lf 106113677910173)) (node (lf 12550758539) (lf 122610379350227) (lf 3539321) (lf 12550758539))) (node (node (lf 88520417992841) (lf 1515577) (lf 136904835915945) (lf 15033720928)) (node (lf 87421711769747) (lf 12953559201) (lf 136905574121656) (lf 15033172054)) (node (lf 123708011454609) (lf 63227757764691) (lf 3522871) (lf 123708011454609)) (node (lf 1368207) (lf 68725987057741) (lf 123154966773776) (lf 1368207))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdc22acc5eb0ab1 0x3ec098475d809e 0x1d8603783708ebf 0x16da3b1c5db0bb1) (w 0x17662ec87658bb6 0x17523b3c5590b65 0x17ac2c147698bd6 0x1d0c1bc86028b07)) (q (w 0x1db61bc85f08ed7 0x1da42bb476f8cc6 0x1dc6194836c8ed3 0x17723b9c1cb0911) (w 0x1341b847758a7a 0x158629f85608eef 0x9ea3bcc3790c11 0x19123bdc0c30376))) (q (q (w 0x1d7a3bec71b07f2 0xca41b9477f8172 0x1d0a3c1c0630f03 0x523c2c4a50952) (w 0x5023c3c197047e 0x17842b8478982d6 0xcfc23384868ae3 0x53c0598134890f)) (q (w 0x10ac0b681408f17 0x1e3e2ae81348f1b 0x1b3436784090dbd 0x1e4e213843a8f23) (w 0x11dc3cac1bd08d5 0x1b7436c86970daa 0x1e6626b84c88f2f 0x1e6e2f385e90b69)))) (q (q (q (w 0x1e76174850b0591 0x523cfc07d027d 0x1792371c6e30cf2 0x16ec2dc45418a82) (w 0xa941e485048b73 0x141622a84590e76 0x16a229dc53b0af5 0x1e862d985a98bd6)) (q (w 0x156c2c2c5e90b09 0x1b9433e80148f47 0x1a4c37d80148cfb 0x1b2433980148df7) (w 0x19fc37380148ce7 0x1abc33780148cff 0xc0c0f882f88cdf 0xc9c20d843a85f3))) (q (q (w 0x10a421e83c70782 0x106c20b83268f4b 0x10441a783ec882f 0x1a0400a47a78a12) (w 0x17ac2bb4681864e 0x1dd63ba84f48aef 0x15f23d4c2230569 0x116429047ab8a7a)) (q (w 0x176c2d147ad88ae 0xeb43d8c55d0f5f 0x167e2f5859e8f67 0x14ec2ae47b58baa) (w 0x1a6433580148f6f 0x1dd63ba85a48cd7 0xc9a3dcc1bd04f9 0xedc35447bb8822))))) (q (q (q (q (w 0x16ca3dec69f0d36 0x17a42f347bf8b3e 0x14f629e855e8bcf 0x6742c085e30ac9) (w 0x1596039813e8abf 0x6ba2c0c205035d 0xc522f1c7030cf2 0x116429146798b1e)) (q (w 0x1a4c0d7470388ae 0x14e42b446938e7e 0x1d41014539833a 0x134101456983be) (w 0x1f0e26b85008f83 0x16023e2c50b0a59 0x7ac16345818416 0x116426347c785b6))) (q (q (w 0xb2402982c68f93 0x1f3603986728f97 0x44c038c0710285 0x1f421881428f9f) (w 0x1f4e26b84c68fa3 0x14b23eac5090a59 0x17a42d547d78852 0xf643edc5a10fb3)) (q (w 0x1f7e1c083d88fbb 0x13f23f0c2130ea9 0x11ec23747e389ae 0x176c3c747e5836e) (w 0x73c0d7457b8af6 0x7c4280850304c2 0x64c0cb82768f1f 0xf24282878f0fcf)))) (q (q (q (w 0xa4c0be830309de 0x1e3e18683308a0b 0xdb41878361064d 0x95c13b47e98876) (w 0x1fb63d981348fd7 0x1f9c0de87eb0b01 0x198c25286608b03 0x1fae0de846e8fcf)) (q (w 0x80a3f7c1bd0405 0xe0436d47f183be 0x1fce288850f0d9a 0x1fd6186831308e1) (w 0x1f060ef87c10595 0x129c3a447f78a56 0x116427f47f98952 0xfec38847fb88aa))) (q (q (w 0xdca3fec63f0e5a 0x69c15547ff865e 0x17ac2e342ab855a 0x1c6c1bc85fc855b) (w 0xc34187836c8bd7 0x200e2f485789003 0x12822a0c5410b8d 0xbc1b945c788ae)) (q (w 0x95412d82c8900b 0x20262f0852e900f 0x13d2268c4d109e9 0x133c333480b877a) (w 0x17262f485c8901b 0x19a2407c3450071 0x14bc000480d901a 0xd4c1b8452f8a62)))))) (q (q (q (q (q (w 0x204601883728a63 0x13da409c4cf0979 0x78240ac26b0ed2 0x80a40bc20303d6) (w 0x205e40b8193032a 0x146229fc53f0b11 0xa144054589899e 0x206603e83709017)) (q (w 0x198a40dc0790281 0x10343dd481d86f2 0x1eee08c83ea881b 0x14e40b80530405) (w 0xdca40fc2250569 0xe9c2934821865a 0x166e2f0859a9047 0x1b72412c16d0279))) (q (q (w 0xcb42344827850a 0xf9e1f381429053 0xc9a415c407064d 0x1e43e6482d8742) (w 0x20be0d582208f9b 0xd161d18345064d 0x16aa418c3c5064d 0x69415748039006)) (q (w 0x20ae202882a855f 0x13d2419c5110a59 0x20de26788358776 0x5241cc07d06e9) (w 0x163a308c6190c22 0x163e18a80011012 0x10f20cfc19f0029 0x186618d832107a2)))) (q (q (q (w 0x1e3609f80970f19 0xc0a404c23b0599 0x14fc15a483b83e2 0x1bf4079863a907b) (w 0x111e2298446907f 0x1312420c23b04f9 0x7442804843874e 0x1d9c21a484589fa)) (q (w 0xfaa424c131108f 0x4c2425c3ef06c2 0x8ec265484d816a 0x8bc13c484f8a1e) (w 0x214e2f4855a90a3 0x9a20bfc17f0875 0xe0411283d91006 0x15ee2bd82689007))) (q (q (w 0xdb2250c3670941 0x5c418148558852 0x16ae42985aa90af 0x214e07d83db0ebe) (w 0xf061e383c1064d 0x12821dfc3bf1061 0xb1a418c4b303ea 0x4c242cc25904c2)) (q (w 0xee43d9485b81de 0x14b242ec84d016a 0x524306485f8a1e 0x141c29048618bda) (w 0x21961fb83da90c7 0x1dda433c1c70405 0x1e8421a405580aa 0x16923d0c3d90eef))))) (q (q (q (q (w 0x88c13447ab8f56 0x1ede3db826890d3 0x1d9421a486b8262 0x1a41b745a38b46) (w 0xeac3d881348ecb 0x21be198836e90db 0x2e43d9c7b30261 0x21ce16e885690e3)) (q (w 0x16922cac5950629 0x5ec21e45a58b76 0x15fe2c6857e90eb 0x21de1b8802b06d9) (w 0xc0a43cc2d70569 0x15fc136487b82fa 0xdb443b833090fb 0x21fe05c81308663))) (q (q (w 0x13542c985b10b9d 0x73413d4881862a 0x22163d783aa9107 0x26c13c48878b6e) (w 0x11ac0e485029113 0x6e4235488b88fe 0x223e1978470911b 0x1dce234877308e1)) (q (w 0x13f2448c2610591 0x135c431489388ee 0x22560e5848490c7 0x225e26c82310991) (w 0xc5244cc0fb07b5 0x10b429645938b26 0x16b62dd85ac9137 0x10f244ec0b904d1)))) (q (q (q (w 0xb2244fc43b0742 0x10a421b48a185ba 0x229623b84b29147 0x229e13c802d04ed) (w 0x111a454c4310a59 0x65c12344478332 0x139e22c84e6848f 0x13aa1c4c3110711)) (q (w 0x116427644eb88b2 0x11260cc844889db 0x782122c1970489 0xc441c341e1832a) (w 0x70e0c981c2870f 0x13a2243c455090d 0x65c12144e988b2 0x9060cb82408487))) (q (q (w 0x127a1aac30f06a9 0x1154242449f88ae 0x122622a8488890b 0x1e9a251c4570945) (w 0x10c440c47a7885a 0xd1622c83449033 0x75a41cc4311071 0x113423a41d7831a)) (q (w 0x135622884d488eb 0x134a1a6c3070699 0x63c11544d388a2 0x8a60c782288457) (w 0x6ca24bc44f092d 0xc14195418b8316 0x6460c884448367 0x10f2182c42910ed))))))) (q (q (q (q (q (q (w 0xbf42c0432b8852 0x160618d87e8888b 0x229ac5350001 0x14cc00045378a6e) (w 0x14ce2b1819c8003 0xc520cec5670339 0x17a42a943158b22 0x152e2ed854a8aa7)) (q (w 0x15522a6c5bb0a99 0x16342a745558b76 0x155e2c685568a9f 0x165a2b1c5e10b7d) (w 0x174c00045678bc2 0x6762e9819c8003 0x14d218ac5c50629 0x16c42c945358b62))) (q (q (w 0x15be2c5856e8b1b 0x14da2bac58b0ae9 0x64c00a45378b16 0x68e0d180148327) (w 0x520ccc1990029 0x65c00a4195832a 0x6860d08014832f 0x522c5c64d0029)) (q (w 0x1a2c00a45918d06 0x165e34480148b27 0x522d8c6310029 0x1a1400a45bb8d1e) (w 0x562f980148b7f 0x6ba003c007035d 0x440d7400d801a 0x6be33a81ae8023)))) (q (q (q (w 0x646225830b0321 0x1122185c313088d 0x72c243444788a6 0x66618981988397) (w 0x162a0d7c6e9035d 0x1bac2c844498caa 0x162e37a8592890f 0x16c22c8c6f30b2d)) (q (w 0x1be42dd45938c72 0x16c637785be8b2f 0x217200ac5fb0029 0xc8c2c045bb829e) (w 0x16fe0fa85c68b03 0x14b22e2c0f310f1 0x1c0cb45d38a0e 0x3ec42645db801a))) (q (q (w 0x17a620e843a8bc3 0xeaa29ac5350ae5 0x21fa2b9c4f50f6a 0xe6c42145f381e2) (w 0x131c1ce84ca8bf7 0xdb40288354873b 0x16fc259405186e6 0x18c61a583708b7f)) (q (w 0xe2231cc09b0711 0xdec264464d8142 0x19d623b88308cab 0x1a0e2ae83bb1109) (w 0x109c342c50d0a59 0x15ce05b85728d13 0x1452345c5ab07b1 0x179c1eb84b9091e))))) (q (q (q (q (w 0x1a3e1748524891f 0xeaa341c0b50d05 0xa142b946e9816e 0x2d40a6886c8ae7) (w 0x10a421d46f58776 0x125c2c685c28fd3 0x3c41fd83d89063 0x149c13084ea9087)) (q (w 0x108419345218a42 0x7a424b441f883e 0x11a242ec5150a32 0x964164487788f2) (w 0x221619f84b290f3 0x13cc27b824f09a9 0x14643cd8434849f 0x16342e1885c89ab))) (q (q (w 0x62e2b5818a90bb 0x15ae238833f08d5 0x912443c8870869 0x22ae16682cb04ae) (w 0x16fa456c10b0595 0x9da457c31b08f2 0x103c19348b18476 0x15b40eb48b38826)) (q (w 0x954123419d833a 0x11a22b6c27d04f6 0xf0c19348b588fa 0xa3c27f43cb8796) (w 0xb8c29248b789c2 0x27412248b989c2 0x9f245dc2c70596 0xa3c28048bd8472)))) (q (q (q (w 0x230613084ec917f 0x4c245fc4d9117d 0x8ec16448c38166 0x136411a84c8918b) (w 0x131432684c6918f 0x1b40ae813e8c9b 0x2326036813e82bb 0x166e33c859b0699)) (q (w 0xb22374c3b90dd1 0x96444848cb8132 0x14541ae885c9123 0x17662ec843486bb) (w 0xc0a42ec0b90269 0x173c26948cd852a 0xd8441648cf8b1a 0x9441c988ce905b))) (q (q (w 0x12ca128c51b0a2a 0xc841e6439386c6 0xe4c2df43cd8636 0x20a623c88288727) (w 0x223a468c58d0b9d 0x71c23741c18382 0x23562d285ca91a7 0x148619084990a41)) (q (w 0x235e23f82a70a05 0x226a45ac32d1169 0xc8424f48d98a12 0x23761c083aa91b7) (w 0x1421d4c3810751 0x1e1c16448df867a 0x2d41c0886c91c3 0x2396062813c91c7)))))) (q (q (q (q (q (w 0xf5e1eb87db075d 0x15ea3edc4e10a01 0x136c29248e78166 0x23ae26d852291d3) (w 0x140a401c0b71005 0x102445148ed8546 0xc0c1d388c091df 0xe8c27643a78a02)) (q (w 0xf62478c4ff1183 0x26c0c948f381e6 0xde42fa48f5805a 0x3dc29b45f58d4e) (w 0x1064193453781ea 0x23de21b8419883a 0x23e616582570599 0x1a8c008800d0cd5))) (q (q (w 0x1a9c25286a48cd7 0x1a9c109869691f7 0xdca47ec6a5094a 0xfe43d048ff83fe) (w 0x19ae003866a9203 0x240e1d183990989 0x241608880bb0285 0x1d4483c42d06e1)) (q (w 0x242e1cc83889213 0x70e43381c30405 0x145a486c2570a49 0x243e15b848d891a) (w 0x1fb23ddc5110f75 0x6dc23547ed816a 0x40c0b0813e9223 0x1f41b949138856)))) (q (q (q (w 0x18e61cc8638922b 0x19aa127c8d1049d 0xa6c181466b8d46 0xb22468c2eb0d47) (w 0xbac1814917847e 0x8d426c84c69233 0xb2c04e82c69237 0x247e1968326923b)) (q (w 0x55c31747a78f4e 0x142420683ea9243 0x17c440e865a9247 0x249612c8244903b) (w 0x11c423981b11029 0x2640cb481588d2 0x131412c8240924f 0x77c45542418996))) (q (q (w 0x24ae0de827a9253 0x24b60ca81930405 0x20e6186830f1071 0x1cea25ec2250979) (w 0x894133492f8ff6 0x24c6259873484cf 0xa6014802b08e1 0xae088809b0285)) (q (w 0x336001800b0199 0x1ffa499c47708d5 0xec4451407980f2 0x127624e8526926b) (w 0xd5249bc32d082d 0xcfc3c7493986c2 0x24ee19e878e867f 0xeaa49ec101027d))))) (q (q (q (q (w 0x5442fc493f8172 0x10d24a0c6cf0ca6 0x2e42bd49438806 0x34003858a928b) (w 0x814003458b8e6e 0x8142ed49478416 0x1c33749498416 0xb32337c6b9001a)) (q (w 0x206a4a5c1170a22 0xe043d0494d817e 0x19be008866e929f 0xb2c162850f0489) (w 0x206e218881a92a3 0x1974003800d0891 0x19ca32ec65d0022 0x77c00389538022))) (q (q (w 0x1b3a4aac6d303b2 0x344a9495786f2 0x9f24a9c6d3000e 0x50a061c1bb0186) (w 0x13d24acc0bb021e 0x44c33945d98bb2 0x7b4164495b821e 0x255c2fc495d859a)) (q (w 0x257e1bc86d892af 0x11c24b0c25b058d 0xb9c45d49638652 0x208e41184ea92cb) (w 0x259e0ec81f10595 0x13a24b0c25512c1 0xfe432544e99046 0xde42fb482387ee)))) (q (q (q (w 0x50a4b5c6bf12d3 0xde43a4496d80ee 0x245e287891692df 0x208c31e84030e3d) (w 0x1de63bc87529047 0x25c6162809912a1 0xc0a2d1c5a311b9 0xd9c24f497385b2)) (q (w 0x25de292852312eb 0x19524bcc20b035d 0x208c3fe4655899a 0x143c04f84c88ffb) (w 0x25d42924823922e 0x143c223846a92eb 0x14041a1889492f7 0x2254281497d89fe))) (q (q (w 0x25f427683a3063a 0x197c25486608747 0x19860e685028cbf 0x2256086851107d5) (w 0x12224bfc2f50a49 0x13ee27d81d10686 0x11aa4c0c3f70cb1 0xeec2b9498388fe)) (q (w 0x26160be843a8ae7 0x10f23b0c4290ec1 0xd84028498782fa 0x262629583310f1e) (w 0x9da3e9c5070fa5 0xe041eb498b852a 0x1aa41dd861287af 0x263e14a8502931b)))))))) (q (q (q (q (q (q (q (w 0x26461db83bb0c3d 0x264431583b90e55 0x1bfc1de861a9327 0x44408a8192932b) (w 0x264c4ca870c932f 0x266612c82769327 0x189a28bc5410a2d 0x1db22a0c7250772)) (q (w 0x91a3b6c6630422 0x91e13d82770132 0x266e17782eb0cb9 0x11c4cec36900c1) (w 0x267e094812d0a4e 0x19724d0c3c10879 0x12fa4d1c2a3053a 0x23561c088dd11aa))) (q (q (w 0x245219fc33f06e5 0xd541b849158862 0x51c46149a58636 0x269e4b786049187) (w 0xc9422a83cf09f9 0x64a18fc31f08b2 0x77c49349a99072 0x16724d5c2c90596)) (q (w 0xb74181456f8ade 0x102c3c9459d854a 0x268620e89a08f27 0x29411184cd04c5) (w 0x179c09082b50a32 0x29616b85530b0a 0xf3a272c4e5064d 0x111a4d6c31b0642)))) (q (q (q (w 0xc4447a44478626 0x128622b84a091eb 0x234245cc50b1171 0x10c403c48d182e2) (w 0x26464c8899480f3 0x1672416c30f1059 0x10bc482459d82e2 0x576218815c920b)) (q (w 0x246a2edc0110bb5 0x10bc015491b8a1e 0x160619085808057 0x166a467c451119d) (w 0xc343d34307860e 0x1e9e3fd897c8b37 0x32e0658005019d 0x208a067c1af0bb5))) (q (q (w 0x10a42c0423f847e 0x176e00589288b03 0x19e000854300cd 0x1dd22a1c6b90cdd) (w 0x502337c3a9099e 0x10ac3c646b9805a 0xfe4079894e8eeb 0x3c00986728f1b)) (q (w 0x24a606288509047 0x1e9a4a7c25704f1 0x8f413e497d837a 0x76c0d04995818a) (w 0x208c118823d12a6 0x24544d2878e83b7 0x11ac2b584888f1f 0x11cc19487ea934b))))) (q (q (q (q (w 0x2096215882488e7 0x24624d7c42f0d09 0x98427f49b182be 0x1e2603587889367) (w 0x24b2402c07b1009 0x251c00689b58022 0x251e102820b035e 0x1c00680110b2d)) (q (w 0x237437f49b78e76 0x1ca639486ff8e22 0x26e625983690b7d 0x149a4ddc0970239) (w 0x133c39f49bd8936 0x162a39dc73b0e6e 0x442cb86fb099e 0x165e39d8007001a))) (q (q (w 0x1c00680110331 0x6f44d246fb88a6 0x1cfe11680ce8e77 0x344dfc0110325) (w 0x133c3a849c1835e 0xefc21b49c38eaa 0x133c35449c5869e 0x271618789c4938f)) (q (w 0x1a6a4e4c0b511b9 0x7f41b8498d931a 0x2736017827a9397 0x8ec458802d04f1) (w 0x27462858522939f 0xeec46e49d389d2 0x142c4ba89d093ab 0x274c46d84ea92eb)))) (q (q (q (w 0x13b2275c9750a16 0x80a276c23b045a 0x7c416348db8376 0xb1404b827893a7) (w 0x73c4d249d78472 0x276e0de827693b3 0x9e413d81b90e7d 0xf6432a851893bb)) (q (w 0x10d43cd85888cab 0x1e6e478898e8b13 0x23c632e821d0fcd 0x230627f88c10a05) (w 0x9a24efc2a308fe 0x145c25d49e1844a 0x25840e686fa8a2f 0x142c17182c893c7))) (q (q (w 0x34008861093cb 0x184631180070c46 0x16c2311c5090a49 0x1cc4008800d000e) (w 0x27a60ec891c93cf 0x27ae00880070329 0x18f24f6c22f04ed 0x12a435d49ef81de)) (q (w 0x142c16346bb8d7a 0x115422b84b293e3 0x27be07d89ee93e7 0x4c37784a9090d) (w 0x27c24fac009001e 0x2cc30d49f185be 0x1c33f49f78172 0x524fcc00d0022)))))) (q (q (q (q (q (w 0x17b22c9c59302ae 0x1824fdc15702aa 0x11e0968129008e 0x4b607980fb0c5d) (w 0x1a6a4fec0f10c69 0x1a6e4fb8613016a 0x27fe0a6814f0bfd 0x27e2500c00d0029)) (q (w 0x1c24349f98e42 0x280e397800d0022 0x230a2c5c0110b15 0xda42514a0581de) (w 0x23b623f88ec86d3 0x281e39284a50e4d 0x4a4093805f0845 0x12f61c084bc8847))) (q (q (w 0x8a426985750ba1 0x115427e42298496 0x8ec264457588b2 0xabe0d582ae8ba3) (w 0x223a504c4b5048d 0x8cc164488f837e 0x27664ec846a9417 0x14e614182810a71)) (q (w 0x205a081c10302b9 0x3dc2974a0d80f6 0x284623b84fe941f 0x1c124c1c1b71305) (w 0x7ec2354a138952 0xec41f888a2942b 0x132c1ce8388942f 0x286e0d8826c9433)))) (q (q (q (w 0xf6a509ca130e0d 0x1c22248c51b0922 0x1f6432a4a1d8426 0x129450e46558bce) (w 0xcd42c74a1d8e0e 0xf41cb8085003a 0x4c421a851906be 0x179409181210266)) (q (w 0x160c2aa853d0b72 0x3bc20182b50b0e 0x7cc093401d85ae 0x2161fc88f2807b) (w 0x206a099c4310f3d 0x135c292435f817e 0xa6c43d45198a0e 0x160e50e86ca8aab))) (q (q (w 0x283a2f2c8af064d 0xa74181481b81ea 0x10741df843c90f7 0x642479c43b083b) (w 0x1a6c32b41918ac6 0xfdc07d86548ac7 0xada3d4c0fb0f52 0x9641d144918922)) (q (w 0x96c2914a0f8f4e 0x7444464a1d84be 0x95c12d8276911b 0x28860bd843a943f) (w 0x1d063c287f90e81 0x1c7229ac5350455 0x1c723fcc75b07ee 0xfdc4234a23885a))))) (q (q (q (q (w 0x26764ce812a944b 0x121c513c4a90b61 0x22b60ef88ac9453 0x83c4af4a2b8a56) (w 0x340c9827c92bf 0x1cfc0d78011000e 0x28be03d8202945b 0x28c632184a50c89)) (q (w 0xb2416681ed05f5 0x42a880fc85f7 0x3f621687108003 0x22e0c7808b0a69) (w 0x63e05c87b710fd 0x1d3a29ac07510cd 0x10c43344551894a 0x28ce25286d88f6f))) (q (q (w 0x1c6a50dc53b1435 0x84c3f34a35894a 0x28e61c08756946f 0xe251dc3b70869) (w 0x3c44244347868e 0x37606e82629093 0xf3a3e5c52b0f95 0x140427f83a10686)) (q (w 0x28f61fb85a28743 0x183a413c8270c2d 0x220a51fc69b016e 0x344f54883836a) (w 0x115c4e849eb835e 0xa7c28049d188b2 0xfe44234a4189c2 0x3408e45f38be6)))) (q (q (q (w 0xfe442448478022 0x162e39b858a9093 0x3439bc19304ed 0x10943d64a43800e) (w 0xc8e2958323064a 0xc9630583f70bf9 0x1c6a212c9810cd1 0x21e2305c64501e2)) (q (w 0xb323d6c52b05c2 0x211e29589eb108e 0xff620083fd0b29 0x91a200c2f71379) (w 0x113427945958372 0x11dc281445188a2 0x1bf405c869c90f3 0xc4c18684688dfb))) (q (q (w 0x21f643e85a69303 0x27924dec1dd0595 0x211a522c00d0e7e 0xb944de4847819e) (w 0x4450049bd8a56 0x9640674a01800e 0x29262418502948f 0xbdc29584210939)) (q (w 0x10860678a4285ef 0x19fa24ec1970e6d 0x140239bc10b020e 0x10c432844ed89da) (w 0x29261538a489487 0x292e14f84d90a01 0x121e0078013090d 0x3400380110b21))))))) (q (q (q (q (q (q (w 0x1d3c1fb8718949b 0x294626c8a10949f 0xa22529c4991149 0x136427f42898abe) (w 0x295619981b28abf 0x163a4b1c1b112c5 0x52c31b4a5786fe 0x296e085867294b3)) (q (w 0x27aa52ec1eb13d5 0x14ac16482cd05b6 0x33c0088a1894bf 0x52c0a885ee94c3) (w 0x6ac176897694c7 0x299e0678a1894cb 0x2986217852b14c1 0x14ac12b8261098d))) (q (q (w 0x298637d8a60898f 0x1082351c2d90d45 0x17c2210c1af0022 0x216a490ca631242) (w 0x52431f4a698296 0x229c05e819294d7 0x17ca536c27904ee 0x136c4bb45f38296)) (q (w 0x29be29581ab12ef 0x1f2e16487cb0239 0x14924cdc99b0605 0x29c627083a18742) (w 0x299a539c14f0c2d 0x19f2533c0110df6 0x19f6008800d000e 0x29d60a7814b0c19)))) (q (q (q (w 0x29d430781550c5d 0x293639a8a4c94eb 0x1f6a33ec7150cf9 0x27ac4f84715851e) (w 0x29de3008a0093e3 0x27ec30681590bdd 0x18b41de875a93f7 0x18b41dc870e94f3)) (q (w 0x85c10f8a4c94f7 0x73c458879a843f 0x1e6e14881a7038e 0x29f60a881590c1d) (w 0x29f42f8814f0bd9 0x29f61dc86248bdb 0x55631481550c89 0x33a53fca1f048d))) (q (q (w 0x5d441d4a81925e 0x2a0e3c083ac9077 0x1f4a192c3790649 0x1ec43af47d3819e) (w 0x12943a64a8591ba 0x1d6c00e8648950f 0x1b0c37b868d0e72 0x1d3425287528def)) (q (w 0x16560d385948e9b 0x340d78007137d 0x71e0e3873e937f 0xb7c4e8827904f6) (w 0x440c9898a9513 0x18044688a009517 0x1802500c15114c6 0x2f4428460186f2))))) (q (q (q (q (w 0x1fec1d1824690a3 0x19240a586f68747 0x216c3af863c94c7 0x2a360e7846a8c7b) (w 0xee438441b98372 0x15043834a8f8c52 0x1c1e08085648a83 0x2a4630a83b90d61)) (q (w 0xda2549c47d079d 0x143c2e841f983f2 0x17461328a3e86d3 0x87a4dec10b1379) (w 0x143c463421f8436 0x5fe214817e918f 0x20c24efc1a713bd 0x52c00e444f889e))) (q (q (w 0x1076214841c803b 0x1e3a418c7fb141d 0x1144127478f8862 0x1dd60b68774849f) (w 0x21223c4c42b0f11 0x3140ca48498296 0x180452640c7818e 0x27c606789f0941f)) (q (w 0x1c8a480c0f31201 0x17242474a3f894e 0x434450448f8fb2 0x228605a885a821b) (w 0x227e21e889f07a1 0x19642fe814d0c39 0x17be0a685ee952b 0x1912430c8610c1d)))) (q (q (q (w 0x17ba54bc663028e 0x2a2a2f7c861028e 0x6bc5408007001a 0x1fec27782d90f36) (w 0x227a3cdc1f1052a 0x186630c843d11be 0x1d0244fca3f0e4d 0x237e10584470e76)) (q (w 0x2a2e35883b70d69 0x1d1a46fc21311bd 0xc0a3a3c74f0952 0x114c37d84450516) (w 0x1d3e102820b0e76 0x24842ff8a6b0cb5 0x1d3e3a787408bff 0x9da535c4470e75))) (q (q (w 0x14b439d81bd0986 0x237c180820b0e82 0x1cb41db870e8603 0x237e1fb84348987) (w 0x190a180c3010e9d 0x1c62320c6410952 0xc023a7c7170952 0x2a5c31443018426)) (q (w 0x2a660a3863e952f 0x145e26784430a2d 0x280a37bc6f70e55 0x3bc15a4a03894e) (w 0xa2c48c4a9b85ae 0x101420385e49233 0x18bc0a985f0880b 0x27e2203c5ef10c2)))))) (q (q (q (q (q (w 0xedc39345e58c02 0x1b0a2f7c7530e12 0x27bc32c45f19516 0x84c3a04601825a) (w 0x9dc0fd82c690c3 0x2a760ec89ea93df 0x4fa4f7c73f13dd 0x29cc3294997932e)) (q (w 0x2a860ac85f8953f 0x2a8e36a84a70db1 0x2a963a184a90e91 0x142c16582e71489) (w 0x2a9e1fc85a285cf 0x50a554c8391259 0x774522406d80da 0x41c52d41dd85ce))) (q (q (w 0x256c329814b0c6e 0xdec1f8888685cf 0x185a1f7c3ef07da 0x5bc07148879542) (w 0x2964329495b8152 0x29661db8582948b 0xfaa52dc16f024d 0x203c0714415882a)) (q (w 0x3143e840e381ce 0xd601a8082901f 0x214a041c50f1011 0x12a436b46318c62) (w 0x61407246d58daa 0x1d7602b875c9013 0x2432444c0a11111 0xd04074490d84b2)))) (q (q (q (w 0x61c0234341867a 0x61e2848414808f 0x105631b81570bf1 0x295a550c2151281) (w 0x6ec50643838706 0x80c0e68a9c94af 0x14862848520953b 0x14c2554c07d1551)) (q (w 0x22342ca453180e6 0x158e2e885628b2b 0x64e0c9819f1349 0x6b40d482a90ff5) (w 0x10e60b68438833f 0x174608781130b21 0x902555c1df0385 0x90618983110026))) (q (q (w 0x1a5a38cca350e31 0x3ec1ec4827904e 0x2ab63af85ab146b 0x17b430f89ff0cb5) (w 0x21ee175887a8bdb 0x18dc30b81470ca5 0x2abe26c889293ff 0x1b62558c87b13f1)) (q (w 0x16143d44ab392ae 0x23ce0bb88f28f53 0x16f2522ca450d9d 0x221c367483d907a) (w 0x2ad610885ec910f 0x1af635e84a50d7d 0x33a461c0f11185 0x238255bc23503b2))))) (q (q (q (q (w 0x2adc16448e1915a 0x27cc33a4ab78596 0x2ae608381988ceb 0x1e1c0838195058d) (w 0x2ae2456c8ad11c2 0x26f400648e18216 0x2ae60ef8194937b 0x199a3e9c6fb0fa5)) (q (w 0x9c10146f78dee 0x2aee11c8275032e 0x1fda46dc02711b5 0x16941d647f783e2) (w 0x1a6c2b1864e957b 0x2afe1188a808ac7 0x1fb2018c0311399 0xc49c49cd829a))) (q (q (w 0xeba198c9890662 0x1d7c4fe47b18f62 0x27141b849898262 0x25962858964938b) (w 0x14024fec25f0551 0x11c2560c28f1332 0x26645084ac3888e 0x2c0644999851e)) (q (w 0x2342c74ac58006 0x21c2c7408d871a 0x137c449438d872a 0x163e0fa88a4872b) (w 0x2c406a80870261 0x2c64c78300810f 0x2b0a4c7c9a10875 0x97c54e49a183f6)))) (q (q (q (w 0x2b2646e86cc958f 0x28bc565c075032d 0x8e404b82cc959b 0x2b460a68616959f) (w 0x20d2569c8db0191 0x27564ea84cf0f6a 0x9e256ac1bd08e1 0x258c1d74ad7851a)) (q (w 0x258e29d87af04da 0x63a56cc4a90e45 0xeb256dc22501de 0x16941d44add8f56) (w 0x138450e850095bf 0x16ac1ee4ae18a56 0x3400389b48b57 0x2b8e3ae81e0936b))) (q (q (w 0x24de400893700a1 0xa9e153829f13d5 0x14a24b0c9611175 0x12c427c85230662) (w 0xcc6400848108ee 0x162294c1a70441 0xd4c02a875d00ea 0x200611182b880b3)) (q (w 0x1a5a572c4771301 0xada573c617016e 0x9b20f3c1e903ce 0x111c44541e9844a) (w 0x1a02445c4830fc6 0x340038499116a 0x163c45286fb0022 0x2604445845909c2))))))))) (q (q (q (q (q (q (q (q (w 0xe56449839508ee 0x4400680071451 0x126c0e684e10d03 0x27cc259850309fa) (w 0x120c4f986808937 0x188a259c2090936 0x96c198840d881a 0x120425984e10a02)) (q (w 0x2b82198c9f30936 0x126c25983310962 0xcc61ca89f5072a 0xe5631e89890d65) (w 0x75e1a6856f03ad 0xf740f1804506b2 0x16b415c82b5146a 0x12fc2e685cb0a7e))) (q (q (w 0x14ac4ae404581f6 0x98412b84c8869b 0x82c4f743598a56 0xb64240c2050a56) (w 0x143c462449b835a 0x15be15088728967 0x26ca01ac035064d 0xa742af45cb84b6)) (q (w 0x13f44fe85028abf 0x27c1f2838889fb 0x131c16484cb073a 0x2a321cec50f046a) (w 0x59c3d243e5836e 0xdcc1a7891e898f 0xf1c43a44cb86e2 0x105e5108417078f)))) (q (q (q (w 0x28ba2e6c0ed100d 0x5cc4c74623837e 0x18f647f846c82e7 0x1a0628d848b07b5) (w 0x1e9618181cd14b9 0x20b243ac8050fa1 0x23161b88373067a 0x1fc01280df006d)) (q (w 0xd2423783730392 0x11f4196843d0a06 0x1b62012c429078a 0x1c9c0a886070422) (w 0x1fe0de8740806f 0x37e083810b0b21 0x96c0e681f11499 0xf1603f85688693))) (q (q (w 0x2a722b4c92b0e81 0x1644116873500f6 0x1fc2b483c50472 0xa601487ee878b) (w 0xf161e287b90e81 0x1b6247fc1cd1499 0x26ea47fc8ff0516 0xb1409d80df009a)) (q (w 0x144454e834911b6 0xf1413882730e6a 0x4ee47f81d90356 0x76409d8349058d) (w 0x4ee1e2827111fe 0x80c46d804d0b21 0xb6436c4273878a 0x1cd437981f1136a))))) (q (q (q (q (w 0x6d40dd8591009a 0xf1456782cd04e6 0x8b44a486d884e7 0x2b3c39a86f304e6) (w 0x13455d4273878a 0xb1c16582750406 0x1361e286f304e6 0x164403a87ef0e81)) (q (w 0xf1446d813b13ae 0xd2603f827684e7 0x4ec0268273057e 0x23d4185884e809b) (w 0x9ce0ef88b1037a 0x9dc39f81b90e81 0x9cc22381d90e6a 0x1fc02683c50276))) (q (q (w 0x1fe462832a809b 0x10a421d842900de 0xeb437e86588277 0x3c432142738752) (w 0xf161eb86cc8753 0x1bf638d80fb0d7d 0x1282462ca730d9d 0x1c92250c1f70a3e)) (q (w 0x1234159451f95b2 0x2332159c5850bce 0x1e8c54d448d8f36 0x1e8e1128a050f37) (w 0x278224dc28b0935 0x23fe1d688f58f56 0x25761dd891f816e 0x12124c4c43100a9)))) (q (q (q (w 0xe8c27f81a70686 0x232e04b88ca8747 0x2172374c59f0dd1 0x13b24c7c0b90f62) (w 0x2304242831d0686 0x33a276c22d0476 0x8b44d9c20f0412 0x289c3fa84869377)) (q (w 0x121e11c819704ea 0x6e44f7c20f0e81 0x8ec46d844714ba 0x9c43fd8487045a) (w 0x2a7c462865a890f 0x27ce56486ca918b 0x26ee13887fb1375 0x1c9a039c0730fe1))) (q (q (w 0x73c27649f5951e 0x8ec46080750fde 0x77c4dd8271045a 0x109432d44ed890e) (w 0x3c3fd89489377 0x8e41168271090e 0x9d43e08486801f 0x14d40ee42398a16)) (q (w 0x8e415d82bd0ff6 0x7762768271090e 0x8e614b84831181 0x8e413d89dd1061) (w 0x8b411d80cf052e 0xa6418f423983ba 0x3c27542718ff6 0x33c148821d1512)))))) (q (q (q (q (q (w 0x8b411d82df13a2 0xde453b400f840a 0x82c2f2804c84eb 0x81411684810422) (w 0x125428b42bb8426 0x2a0439d872f13ce 0x33c349858b0df6 0x8ec026820b0446)) (q (w 0xaec1678213045a 0x1cc215dc00f040a 0x175415684bb0886 0x11ac1de872f09ea) (w 0x26dc2cb861108aa 0x33c2c586fb13f2 0x9fc13782930522 0x8b411d82230576))) (q (q (w 0x8e2137c00f040a 0x9bc2778295125e 0x1082007c205001e 0x14ac3e3849b036a) (w 0x283a137c00f04ee 0x1f1c0d682130422 0x9bc39081a90a56 0x129c39a41a9801e)) (q (w 0x11543ca872f0426 0xbf4163426f88a6 0xa2c295820513d6 0x3c0d4826f0522) (w 0x9644ed8860801f 0x6a62958523143a 0x1762137c2050841 0xa46137827f099a)))) (q (q (q (w 0xa4455a820514c1 0x13a413782931326 0x148c29383f10352 0x6a629587030416) (w 0x17ec26283df0c99 0xbf4210426f8a56 0xa4421683228523 0xbc417982ed0416)) (q (w 0x9d452641a98352 0x299213ac2130422 0xa2c13b821304b2 0x168c38d42918a56) (w 0xaee18c849e855b 0x244131851d1339 0x214413c8183012e 0x8be24e822f1252))) (q (q (w 0x6ec18d836310dd 0xa4415d81ff037a 0x6a410582750426 0x7d40d48213093e) (w 0x178438e41a98352 0x1584218842d0cce 0x1de20fac4350b7a 0x6a60d482130422)) (q (w 0x24641058205136d 0x1c344c981f484eb 0x9d40a281710c56 0x3c3618a2307ee) (w 0xc1a0fac1a90eb6 0x12a419a837706fa 0x1d144298aad1092 0x276c01d870d015e))))) (q (q (q (q (w 0x88c1498a6d04f2 0x1ce40978a630306 0x7d432483f70df2 0x1b0c0d4875b1446) (w 0x9d63048145001e 0x9d613a84310ccd 0x23c1c784b70451 0xb5c1fb890109aa)) (q (w 0x5e437b89930453 0x9940a2827502d2 0x1d6c51181f50c92 0x5a600786c30352) (w 0x48414980d30c55 0x16bc057855704f2 0x2160798085155a 0xbe41ac8a390e19))) (q (q (w 0x264c1bd82930606 0x199c37b8223010a 0x19243ad82d707ee 0xbe2042c00f0d86) (w 0xa4c0608303129e 0x21600780851326 0x2144a182291079 0x3cc3ad82d704ca)) (q (w 0x21600786c30c92 0x2140ab82110c11 0x288c0fa864902d2 0x30449040858352) (w 0xbe4108825715ae 0x34e0a282930606 0x34e069821113f5 0x1bec526873b1405)))) (q (q (q (w 0x48648c82050426 0x34e0a2820b01a6 0x178a090c20b0241 0x158432e80fb109a) (w 0x18441de84350b7a 0x1e5450141698862 0x108422a82130e6a 0x1bec1fb81690526)) (q (w 0x5a610585430d26 0xcd41ab838b060d 0x214c55688490952 0x9e44ed80af0e0a) (w 0x18ec01d801d0446 0x195c38086e10cee 0x2b5a01dc28b0dc6 0x594060830304ae))) (q (q (w 0x171432341f58516 0x1952114c2230462 0x4c4317866505ae 0x14fc1148279015e) (w 0x16f42da83810ac2 0xec1db84350f42 0xee096828b0a56 0x2bc3ac823115ad)) (q (w 0x1c3c3d088490702 0xec26186690c96 0x1dec42881f5025a 0xa2c0d4808511a2) (w 0x4b645087b68077 0x192c4d885e10cd1 0x16f42b0828b025a 0x18b453c870f086a))))))) (q (q (q (q (q (q (w 0x7d64958860825b 0x1584145875f015e 0x195c114c4350b7a 0x9d601d80851322) (w 0x162405283590e15 0x1e8416b85b506f6 0x264441f863b086a 0xf4c04282751362)) (q (w 0x28da052c03b0516 0x2941db82290862 0x34c0b4803b025a 0xee00781a9010a) (w 0x4840ba83250fc1 0xf4c01d83f70ffa 0x84c4b5403b8352 0x3c01d812102ea))) (q (q (w 0x9e40578394814b 0x486145800f0462 0x48436083810d61 0xf4c05286351086) (w 0x16a42de856102d2 0x1b141fb84350b66 0x6a404280d30076 0x3c01d8a43001e)) (q (w 0x814007803b0be2 0x95c4ed851e8077 0x81410589f90516 0x2963af80fc810b) (w 0x3ec15c81d515a5 0x18fc468842d0e22 0x2942ad85851536 0x4e4291865b0e5a)))) (q (q (q (w 0x27b41118259015e 0x227c0de89db1256 0x2141098303028a 0x14ac10589f90516) (w 0x21600786b5040a 0x276c560823114d5 0x28fc069c28b037a 0x81410589f901b6)) (q (w 0xd9c09540fd8e4e 0x2ac04b84a303f2 0x2b140c180c9045e 0x75440041218272) (w 0x4b60dd8a2f114e 0x21417f80fd0241 0x161438880fb025a 0x196c05780a50ab6))) (q (q (w 0x27e414581450272 0x1ad410286e70416 0x8442168213001e 0x1c9c2228a3e810b) (w 0xa2c39082130606 0x296102820b13f2 0x2144958213113d 0x82c4fc828b014a)) (q (w 0xa2c0fa4085840a 0x129c216871a814b 0x3f4216871681fb 0x3f610980850076) (w 0x1c241c083f71559 0x1f8438d86630ea2 0x22fa090c96b094e 0x14ac09088970c72))))) (q (q (q (q (w 0x4e40578085001e 0x51405282110426 0xe82090c0fd085a 0x14ac38a84e101b6) (w 0x4b4090876a825b 0xbfc109821101fa 0x486052828b010a 0x2940d380db01a5)) (q (w 0x2682069c1210426 0x27b40648ad3005e 0x4e406989db0462 0xa2c09081bd014a) (w 0x11143d380fc814b 0x84c1818a1f04c2 0x2960d6828b014a 0x81414a82710841))) (q (q (w 0x10b433e40d3814a 0x214102803b0416 0x82c069403b814a 0x201c4f5403b8076) (w 0xa3c52840858392 0x34e57286f2814b 0xeb207ec9f507dd 0x4b61dc8121816e)) (q (w 0x10c43cf80970281 0xb7c246413980fa 0x7c41624169919a 0x2c449d837282eb) (w 0x9e410281c68163 0xa542b4418384f6 0xcfc05841a98602 0x2c601681bd03fe)))) (q (q (q (w 0xdcc017875d0329 0x9c56541c78406 0x9641d187f5038e 0x262c12380991582) (w 0x9e18082950162 0x71c017807d0191 0xd0c24287f508e2 0x233456088b701b6)) (q (w 0x262c53f82470132 0x2c62238301052a 0x25f40ff84e1128d 0xa543fd80270162) (w 0x251a013c20b0602 0x262c4be81ff09b2 0x82c1028027157e 0xa543fd84ef0352))) (q (q (w 0xc3c1ba40278602 0x5b433140b1861a 0x191439386bf10b6 0x1e6c42d41a9828a) (w 0x7d618d8354838f 0xea013c213004d 0x1f12013c0270852 0xd2201dc027001e)) (q (w 0xa543fd82050472 0x9c007803b0602 0x7ec4eb80c8801f 0x6d40dd89c105b2) (w 0x60c0b681dd04ee 0x1fec0b48505040a 0x10a40138301052a 0x77413d400f801e)))))) (q (q (q (q (q (w 0x3e109800e804f 0xee56781ed1195 0x7b404286fb0f91 0x72411d850f0106) (w 0xc44427408384b6 0x12ca042c1950332 0x8ec13c827d0106 0x5a60d589648107)) (q (w 0x50a013c02704ed 0x5242fc41839196 0x21420e4c6370ca6 0x104429041dd851a) (w 0x7e6216853083db 0x2ada114c50f1159 0x5ec09d422f8a1e 0x5ee20484048277))) (q (q (w 0x26d211cc42f132d 0x6340ce41af835e 0x676142895c831b 0x232123c07d0f1d) (w 0xc241c1408d8612 0x166216805884b3 0x1762130c0bf12d9 0x5c43d24271876e)) (q (w 0xbb4474427591a2 0xb7c4e889f084f7 0x29d454c861e84fb 0xa4617482288517) (w 0x1f2a01bc0370cc5 0x7dc43142938a56 0x8fc14941f78a32 0xa4e11a82d9047f)))) (q (q (q (w 0x8d412f825b047d 0xa5626d897e847f 0x17fa15dcacd0405 0x19ca15ec5ed11a2) (w 0x19ca08ac1150222 0x1b6a130c261120a 0x205c28681b103d2 0x103c44a83eb0d5a)) (q (w 0x1efc4a14105820a 0xca436583b9025a 0x1b2449186df122a 0xba60a284310da6) (w 0x454176c811102d 0xbc603e8431022e 0xca42d2812d0d95 0x18dc08289150afa))) (q (q (w 0xbc43e882e9015e 0x1b3c30b807d0862 0x1e436a4105863a 0x41608283850ce6) (w 0x10c41b8880507cd 0x10c443a42e980fa 0x1f421882ec85e3 0x1b5208bc2f1022e)) (q (w 0x1b4c36481050996 0x1f4407869704c2 0x45409986730862 0x221429442ed822e) (w 0x10240b5882b05f6 0x494250891505da 0x14440c187bb03b2 0x1b4c3648203102e))))) (q (q (q (q (w 0x264218807d0266 0x45c08a87d10ce6 0x60e2188832824b 0x133c0bd89c50db9) (w 0x1b5425282b30db2 0x89416b826d0af2 0x143428486db0dbe 0x1b240b086371152)) (q (w 0x4cc03e84310da6 0x45436b87d1015e 0x2af20b0c6ad0d2e 0x9b448a857d0652) (w 0x2bc28686db044a 0x208436a417b8fa2 0xee40bd884b064e 0x1ab40b086cf020a))) (q (q (w 0x1b2c09281b10306 0x98440786170d2e 0x45c08a86730266 0x1f421886d30d92) (w 0xac1748672820b 0xae0fc810500fa 0x41613687ab075d 0xa340ee877b0939)) (q (w 0x1f4406d8132822b 0x45e20a86ce81b7 0x20b2092c2150fcd 0x1d841958a21078e) (w 0x6fc10141618852 0x60e16b849082f7 0xcaa0fcc3810ae5 0x84c36a4261828a)))) (q (q (q (w 0x97407242e98e82 0x52432140e581d6 0x1a2c09840eb8c0a 0xbb626b884484bb) (w 0x29c0d985670a89 0x35c1c882490066 0x1574047854b01aa 0xce1dd81350dea)) (q (w 0x157400d854b01ad 0x2cc47381350066 0x25ca00dc2850776 0x96c3e94033853a) (w 0x14643e182ed0aea 0x6ce19c838c811f 0x20aa124c28d12a5 0x7dc047425b878e))) (q (q (w 0x4f407f8672811f 0x74e0e9834685db 0x1b242fc817315a1 0xbc60e489410da6) (w 0x1b6417cc4a50dad 0x3c17ec21505f7 0xe0407d83dc85ff 0x3c52b86728603)) (q (w 0x111c0e086d4860f 0x11a184c00f0383 0xe7c11f8a1f0642 0x10c454e83890736) (w 0x143c1b480c30fae 0x3c42f89cf0476 0x6ec51781d900f6 0x6ec03d89cf158e)))))))) (q (q (q (q (q (q (q (w 0x11e00786d30612 0x11c216885f0381 0x3c33982ff060e 0x30e0028003008f) (w 0x1c7431589c90ccd 0x1a120ddc70d0eae 0xec454241c1885a 0x27c04d8082847f)) (q (w 0x20e11d884f1432 0xc1e00180751555 0x27fc522813b0391 0x10a420b413b8da6) (w 0xc460d3882e8613 0x269218cc1bf13b1 0x24ca0e8c46b03a2 0x198218dc9bf0df6))) (q (q (w 0xbbc008431d8906 0x29f4391431f85d6 0xc960b588c88647 0x4f219fc2311431) (w 0x1444086413d8862 0xd0e03d87fe821b 0x12943a882130db5 0xa1413543478e96)) (q (w 0xfc02d81d68693 0x48c15b83db03ca 0xfe2a985850fb2 0x98a02dc3bb0241) (w 0x10a44c24121853e 0x1fe214807e8247 0x14ac16584471429 0x79612a87b883af)))) (q (q (q (w 0x2a0a15bc1bd1179 0x234a1acc55d0f5e 0x7c44f14367839e 0x1b321bbc9db058e) (w 0x12943cb43838cde 0x116c132838989de 0xe2e00784470dae 0x250407d83b70f65)) (q (w 0x10a436686530d9e 0xdc402c88190d96 0x1b744d2821500b3 0x15c2b680af0716) (w 0x7f440b800b0092 0xca40de86ad0b2a 0xe3e007844715aa 0xe3c0ec81b90e7d))) (q (q (w 0x6e600784470da6 0x14441dd83830dbd 0x26ac36e861713ca 0xa3c14686cb012e) (w 0x77c4aa81a3143e 0x77e13f800f0d92 0x7840d080bd055d 0x13c02c42af801e)) (q (w 0xabc0248057042a 0x2bc36486dd03a2 0xbc44681df0d5a 0xca40dc87b913b6) (w 0x6f41a3844715aa 0x1fba017c38b001e 0x2732024c02f00ea 0x1b2c30b86530776))))) (q (q (q (q (w 0x1240d180bd018a 0x85410485f912a6 0xca436486dd134a 0xa41f281bd15aa) (w 0xbc3f78063088e 0x116c1328389001e 0xa600784470dae 0x1ee412a89b31465)) (q (w 0x1b5c36980291256 0x3c17c4029801e 0xa5c2c7831a805f 0x11cc1d64049814a) (w 0x12436e83bb09ee 0x1d8c3d7802f0db2 0x185c0a681350aba 0x1b2c05780bd04fe))) (q (q (w 0x19cc11e87b913b6 0x1f403d80750ca6 0x17e4014800f0da6 0x8c44d9402f801e) (w 0x3c4ab404993b6 0x13c214875c809f 0x1fac4ed8031124e 0x88444181cf039a)) (q (w 0x1fbc0f586c90db2 0x322018c00f005e 0x15c00580031032 0x1b4c024828d009f) (w 0x83c4a982310f72 0xbc3f781eb0062 0x1bd202bc00f0052 0xda432986cb06f6)))) (q (q (q (w 0x185c02b8817018e 0x97c14687b90dba 0x83c4a98231014a 0x1fbc0f580310092) (w 0x6f436986c9005e 0xbe00785f90052 0x2a744038097008d 0x205c458850f1082)) (q (w 0xc6031800f0da6 0x11e00781cd0491 0x32402380491465 0xc0f586d70da6) (w 0x6f401480310016 0x3c01780630fde 0x11c060804e808f 0x1fbc0de80290062))) (q (q (w 0x76a023c02f00c6 0x1fbc01487b91106 0xc40018047001e 0x6f401780630052) (w 0x20640c0400385fe 0xb84465402f8426 0xfd433c40318a56 0x21ec308404787e6)) (q (w 0xd1a024c21b042e 0x25dc13e404f8f52 0x142c109820b040a 0xb7c4ba405785be) (w 0x26943a040598426 0x2164270844703f6 0x84c105827d00b2 0x5a202cc0570a16)))))) (q (q (q (q (q (w 0x3c02b805903b2 0x13d43b4889c80af 0x29614e826280b3 0x30631480b70d4d) (w 0x24da062c50b1151 0x1c720c0c4090852 0xebc1c0861d0776 0x2dc39441b9875a)) (q (w 0x1df415641d18c3e 0xd1a0edc7270182 0x217c1a341df8a1e 0x9f622c8a468493) (w 0xd1a156c50711d5 0x260437542af8ba6 0xbfe3cc834685bf 0xda61d888dd0b05))) (q (q (w 0x1d321c1c4a513cd 0x6021c4c6dd0426 0x2abc18d41818836 0x185c524838b8b1e) (w 0xec41db83b90dba 0xc36686970be6 0x129436a842d0db2 0x1b4c31b86530dae)) (q (w 0xe3e21486cf0d96 0xe463ec85e70d01 0x23121cfc4a50b21 0x268c4cd43a18862) (w 0x81410d8049029e 0x10cc0a28a750bda 0xeaa1d1c4310093 0x81c0d743af8762)))) (q (q (q (w 0xb8437d43c7841a 0xf76286834687b7 0xd1a118c231068d 0x8dc1a34235846a) (w 0xf7e26c8346846f 0xd1a1f3c4dd068d 0x13141a343eb89b6 0x1016264834687df)) (q (w 0xd1a204c4b509cd 0x12d4223440f8f0e 0x105626083468823 0xd1a122c4b50489) (w 0x135c1a344178a0e 0xe1e25a83868837 0xd1a217c4b50a25 0x12d4121423b8476))) (q (q (w 0x8f611e83468487 0xd1a221c841068d 0x19341a34445912e 0x114e45f8346888f) (w 0xe9a22cc903068d 0x246c1a343a7896a 0x120625a85da88e7 0xd1a241c917068d)) (q (w 0x12d44e14485935e 0x12364588346890f 0xd1a248c4b513bd 0x14641a34495918e) (w 0x12763e183468937 0x7b224fca6f068d 0x8a41a341ed896a 0x8be11783468453))))) (q (q (q (q (w 0xd1a120c241068d 0x12d44b044a194ce 0x12ce25a88ba8947 0x249225dc7e3068d) (w 0xe741a344c1896a 0x130e2af8346873b 0xd1a262c689068d 0x2141a3426f84de)) (q (w 0x132625a88aa810b 0xd1a0b4c4b502d1 0xa441a341f783ee 0x9ee13d83468523) (w 0xd1a14ac295068d 0xcfc1a342938526 0x6ee25a81ba867f 0xd1a047c08f068d))) (q (q (w 0x26541a340838106 0x75e25a81d689ab 0xd1a014c4b50051 0x12d456141c18382) (w 0x74625a81d089af 0xd1a156c2ad068d 0x292c1a3438b8716 0xd1e1c78346896b)) (q (w 0x9da12dc25b1441 0x6ac0d3825f04fa 0x1bec22a846a871f 0x2ae416544d9819e) (w 0x60a165c1df0906 0x1c20c1c0f307f6 0x243416440718202 0x4060d581e10a16)))) (q (q (q (w 0x149c292849909c9 0xedc38e41ad835a 0x2ac09544838e22 0x171c1b189ca89b7) (w 0x2b8a1b1c1ef0a56 0x7bc29583630a16 0xec421b89f483df 0x1376284871886c7)) (q (w 0x139642683810d05 0x2bc412817d0ac5 0x13a602b86aa89cf 0x21da275c42911e5) (w 0x17cc32844ed910a 0x18d435986b51516 0xaf44a045058b06 0x19fc0a88014857b))) (q (q (w 0x12ee23e84ba802b 0x2932283ca750cb5 0x1f7446e43838706 0x73c0d745098702) (w 0x143e1cc83868a1b 0x76a12bc2570485 0x133c2b94513951e 0x1ad405b89e08a2f)) (q (w 0xe6c1c345198d3e 0xc5c24482de8737 0x1476208846885bf 0x148635f89010c89) (w 0x21f2292c20f0a85 0xec447e88dd044a 0x1de03b817a8a4f 0xc6a0bdc57f0a31))))))) (q (q (q (q (q (q (w 0x82443c889304be 0x10d40e84519841e 0x13f20e8c5a50b72 0x1fe439544fd9116) (w 0x1b7c1c085168a53 0x27d2298c6cd0c2e 0xf1229ac541094a 0x20641a5802b0ffa)) (q (w 0x576110816b02ba 0x2bc0ae84770db9 0xca408781390286 0x11ac238892d039e) (w 0x1f441c843100e6 0x26fa0aec411111e 0x7ec16285cb033e 0x43c4ac8143124e))) (q (q (w 0x1f441c84310016 0x119c0db8411111e 0x36c06c850282d7 0x1f3c08980cd0aca) (w 0x119c1c4816b1552 0x574208888f0862 0xadc55c40d9922a 0x30c3f78073018e)) (q (w 0x31e03e8839037a 0xd5413183210811 0x206429685110582 0x10c423584550a1a) (w 0xaac0fd841100fa 0x1449384ef12b2 0x50c04888390016 0x24603e8431021e)))) (q (q (q (w 0x1a74355898d0cdd 0x252c1b983290a62 0x50c41389270122 0x14005810f12b2) (w 0x13bc03e88390862 0x246063858301b2 0x16fa06cc411111d 0xdc41b9835108ce)) (q (w 0x3342b281630442 0x1cc3e7811310ce 0x24406c8aa91572 0x31c03e88390862) (w 0x3340b2856480e7 0x1c92048c7cf0226 0x76c38c84a50b46 0x25642c182130a6a))) (q (q (w 0x43c0a180af028a 0x57c29685110ffa 0x1e455487750272 0x1cc21880c70122) (w 0x1f7a039c0c500fa 0x1294398407987f6 0x24622b84551262 0x13da028c32900a1)) (q (w 0x16aa062c3ab0f6a 0x1122063c75f01f6 0x31c34a4015802a 0x12c01a40c78d3a) (w 0x244034876506a2 0x12e0ad8706806b 0xc9a034c09111ed 0x2443b940db8122))))) (q (q (q (q (w 0x50e04883be8227 0x420aec0910781 0x24400640118122 0x1e0488006801b) (w 0xf2a0b1c0911165 0x24420f416b8122 0x33e04880ce833f 0x1072110c0910b35)) (q (w 0x24451642ab8122 0xc9e0488846856f 0x10821a8c09113d5 0x24452f43bf8122) (w 0x8be048822e8783 0x20aa1e2c0911379 0x24420c43cb8122 0xa9e04882a68833))) (q (q (w 0x6ba206c0910819 0x24425041af8122 0x5ce0488172883b 0xc2220fc091098d) (w 0x24452e43098122 0x112604889be8843 0x26ca13ac09104e9 0x24426544558122)) (q (w 0x586048816088af 0xc6a03fc09100fd 0x24418f431b8122 0x96e048825a863f) (w 0xe2a1e3c091078d 0x2440c0438b8122 0x128604884ea8303 0xd22048c0910a31)))) (q (q (q (w 0x84c5034349816e 0x3540d980d6898f 0x234447841b386b6 0xb5c01f44cb840a) (w 0xfe1fd81830c02 0x13ae32d82130edd 0x84c36345038422 0x58c08481288a1b)) (q (w 0x1bc425286ec8a33 0x60421b450d8a1a 0x116422341818852 0x11662188706888f) (w 0x14c639680570d9d 0x27a22a5c2e11415 0x154e2a5895305ca 0x14b22abc41103bd))) (q (q (w 0x28ca2afc46f06d6 0x154c0db855f08f6 0x1ec03a819911c2 0x1b7a23dc6d70aae) (w 0xab41db887f144a 0xaf436786cb0dba 0x11bc21484770962 0x8a4076832f06e6)) (q (w 0x255411a82e10592 0x1a5c3648203042a 0x83c09786cd0006 0xb2c4b383da846b) (w 0x8d40df82ad91c2 0x11ec2ab86c9041e 0xab62ab82ac846b 0x8d636b82351465)))))) (q (q (q (q (q (w 0xdcc197895f0559 0x40c48985f90d9e 0x8d4329843100fa 0x53432941038d92) (w 0x2aca11ac6170bf2 0x10a4107820b041a 0xab62958446841b 0x1452165c5510ea9)) (q (w 0x73c23743db8bce 0x16cc2cf83ad0652 0x1b7a223c0b9036e 0x1f9c223847b91be) (w 0x160c1db88fb0862 0xfd41f98880888f 0x134c1ae43f38a1a 0x16cc46f83350766))) (q (q (w 0xfdc2ad85590bce 0xc2c137435d8a1a 0x134e20d81f704df 0x15042c184a90645) (w 0x30407e43238866 0x23643aa40fd8e4e 0x191433187a30a2b 0x21fc38445518d7e)) (q (w 0x14f412d86070292 0x2a6c3938587084e 0x4c46c8755003a 0x191433187330d0e) (w 0x154431486bf044a 0x3b408881190212 0x96a00ec6a70a1a 0x1c9c303825b884e)))) (q (q (q (w 0x198c54b814b0292 0xb5c48744278c8a 0x16142f387d50eaa 0x1334353887f0ab6) (w 0x1d2420287b90e12 0x27404b80ed07ba 0x1afc0888663013e 0x1d0408486450232)) (q (w 0x25c3dc801c813f 0x27a00ec741013a 0x424213801d085a 0x28ea00ec0130222) (w 0x17c52d409d8ece 0x191421381c680bf 0x2954096409f8cc6 0x15f429b85a50b32))) (q (q (w 0x213442e826d00ca 0x80c1ac845b0362 0x143405c800f0386 0x1d0419484d680cb) (w 0x19403181ff0fda 0x5dc314872713ea 0x181c05c809f10ae 0x143e882110cc6)) (q (w 0x70400e86870026 0xf4c26e87550e12 0xc0c0a2800f0d4e 0x90c0d5825503c2) (w 0x226c36c800f04ae 0x249c11181c10d7e 0x10b4002800b0026 0x27e288889a80cb))))) (q (q (q (q (w 0xec445a84370bdd 0xe141f0893f01b6 0x1c24216801306f6 0xd041b64111869e) (w 0x5444a280fd04fe 0x241c393806f0c0e 0xf8c1f081630816 0x9943e88663085a)) (q (w 0x6c4236874281fb 0x9b40e9844108be 0x172429d80e9097e 0x156c2ae83290762) (w 0x2e442e898f10da 0x544091872681d3 0x1407481638db2 0x1c2404a837b0382))) (q (q (w 0x26c00e87d10cc6 0xd8c43640e98c0e 0x70e3848629029a 0x3a413f81631289) (w 0xdec21686070386 0x743e886630172 0x1d02074c7090136 0x58e216806f08ae)) (q (w 0x3f42138771131d 0xdec21680e907c2 0x1f443318709012a 0x741c281630136) (w 0xf8448340958026 0x205c0d8810481d3 0xfb41ba85110652 0x208406d40fd885a)))) (q (q (q (w 0x1d0407480fd069e 0x2c009809500c6 0x2e41c2837b085a 0x26c00e87d10cc6) (w 0x20843a140958e12 0x10b41a780db0952 0x4c0318749070a 0x3a6216806306e2)) (q (w 0x26c05087b91549 0x1afc112809481fb 0x25607e86a70382 0x41636c810d084d) (w 0xca43d7811106d9 0x41442e898f0aba 0x1a9c04a87410822 0x1f4433180e901fa))) (q (q (w 0x10b40e0801d0026 0x1c24050809b06f6 0x6a43c0812c812b 0x26e38480af0db2) (w 0x26c050c15f0db1 0x9b42be853d0b4a 0x2ec40b86290362 0x4cc3e8807d015e)) (q (w 0x89400e842d0016 0x293204dc1c10d7e 0x28c05582050416 0x1b640328095003a) (w 0x26c13280ca80cb 0x82c18f40e980ca 0x9fc07480fd90ae 0x102c09140e98db2)))))))))) (q (q (q (q (q (q (w 0x17bc24384f4820b 0xa9407e410d8ea6 0x61c0e08105021a 0x32c216801d012a) (w 0x3a44f085770baa 0x70436c8065015e 0x7604d82650d7e 0x1c2405c81c70a29)) (q (w 0x109c32286bf044a 0x4c04d8663003a 0x3c36c401d8382 0x7404ac6a700cb) (w 0xa6c526401d813e 0x59409c409b8542 0x6f426a40e98db2 0x237c157875481fb))) (q (q (w 0x2a3c096859f0b66 0x24540a283290e12 0x7438d84310272 0x3f435380e90c52) (w 0x4e40b686d881fb 0x3f63a080fd0e4e 0x4163be81550869 0x28607f80a10265)) (q (w 0x1e22086c42b0649 0x1b2086c10d012e 0x168c29080af021e 0x27d43be81550862) (w 0xe04074810d0e4e 0x7438d80fd0e12 0x624472406d8142 0x14840ed810f001e)))) (q (q (q (w 0xe0439389f50862 0x54c00e871b0e12 0x191407486290c0e 0x16941d7843e821b) (w 0x2784401857d07e2 0xfc421c41118702 0x16942d6836907b2 0xc0c167881f0b0e)) (q (w 0x1b640b6811104fe 0xe04353842b01e6 0x1cc0ec81748223 0x1afc3e88099048e) (w 0x1440780c10222 0x1c2407486290016 0x434322801d0e36 0x30607e80a100da))) (q (q (w 0x25413280b70221 0x43406085d10d7e 0x1c24050864500da 0x18a400e871b000a) (w 0x1d22036c0fd01d2 0x28615787550306 0x30639389f50209 0x10ea074c5e902b9)) (q (w 0x118400d40fd80fe 0x1d4c384805b0692 0x10ec0a6811f0556 0x4d42ae853b0f5e) (w 0x3a431489f7029a 0x18c0378607087a 0x1b4331801301fa 0x5dc36c401b812a))))) (q (q (q (q (w 0x12f200dc4290036 0x285c46e40e98b92 0x156c3ec871b0fbe 0x182c098855d0f5e) (w 0x1b4331801d0036 0x142438441058e12 0x1d541fd832b0762 0x2a5c0a486070612)) (q (w 0x1c6c0098105028a 0x198c00d860b0c8a 0x1c22082c01d00da 0x1b433181050172) (w 0x436217852c820b 0x1b6204ac1050129 0xca42c04111930e 0x584303413590e2))) (q (q (w 0xec40ae81350292 0x3c0be86a70222 0x191400987090db2 0x1b4331801b0c16) (w 0x1afa088c429003a 0x10a43eb80a103be 0x156c2f387d90b0a 0x1c6c00786a71186)) (q (w 0x191408886d90c52 0x7403686630036 0x105c17f401b812a 0xad449f822306f6) (w 0x1a3c16783b10d7e 0x105c20d849b011e 0xfc43be83f70eaa 0x1ebc2ad85850e36)))) (q (q (q (w 0xa9436c408f8aba 0x66c1ae4095893a 0x122c2e185cf092e 0x21941ab82510b1a) (w 0xed41d980950eaa 0x23c21a83b113ea 0x15643ec85e70b66 0x1c6c399887f0ab6)) (q (w 0x143427787090e4e 0x8dc1ef80a4811f 0x2a410d831f149a 0x181c32282a51076) (w 0x5440a586d90c52 0x1c9c00e808f029e 0x198c03286a70036 0x69c10f409580da))) (q (q (w 0x105c179899e8143 0x10d446f83f10eaa 0x54443f85590b66 0x2962f986450c0e) (w 0x256c07383cd0689 0xfac1f38423012e 0xc7c526823704c6 0x2a400980a50142)) (q (w 0x17bc2f9864502e2 0x1c6c00d8727012a 0x1c2403286a7003a 0xf2009c06d0cc6) (w 0x20ec17780e3012e 0x2a40028013034a 0x17bc2f9864502e2 0x1c6c00d8727012a)))))) (q (q (w 0x1c2403286a7003a 0xfca002c06d0cc6 0x13d421a88df0496 0x156419987630b66) (w 0x21fc438818f0aba 0x54410b86068027 0x1413f809b0026 0x2542f787530e66)) (q (w 0x7438d801b0e4e 0x198c38480650d4e 0xa14009400580da 0x1b640028629029e) (w 0x1c2404a87530bde 0x198c00e871b0e66 0x1a9c00d872700da 0x580ca)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(1,1892535),(2,1080944732324888602),(3,98967590600839),(6,98967590600843),(7,1581239),(8,98967590600851),(10,67705675727151245697269793),(13,131956496031856),(14,131956093378672),(18,136904701649097),(19,1121499123901980838),(20,15503646835),(21,14698414239),(23,8892240459173888983184),(24,8228090129521117946003),(25,1121502422638174368),(26,64080374224014834150809739),(27,1080987066475348001),(29,9224214310602019102867),(31,38094624035527350563450348921659253937490022866961),(34,284758249185828961997027688479),(35,117269494288334069109948482),(36,9187347830307059146785),(37,999886538988003467),(38,131953946189936),(39,8458383812525527414428616496734239),(40,122060422086727),(41,102265722724494),(42,14899437707),(43,16980123835),(44,299616551602849651702133833759),(45,12618117929805699014681),(47,61964384938171274156474513),(51,19948530483311984024567814),(52,8302034751047253639325),(54,131952066846832),(56,999886538987978891),(57,1040434329803808883),(59,127005002817671),(60,104576695600647841765367834),(63,123709890494606),(65,9224389970229879824498),(66,56524034345510701504708722),(67,708186330525489717430808944659),(69,282270278373146871828672757766),(70,2028471242300489109506482273075206),(71,41377089701773411208414184739124273178),(72,136905372786904),(78,10588976087196683132960),(79,1794235),(88,14899765390),(96,106394327572168921727565936),(97,1499271),(98,36573843362474465589395478),(99,4422025862299828705672540457263126),(101,100066162573463),(102,100065759912075),(103,98968060395688),(105,136904701403248),(108,15503253619),(109,116561924391106),(110,604180330333784201347477020825),(111,8855279414832968810608),(114,7969808679346279465096),(116,126034796857414182844719159),(117,702640713820807199),(126,123709957603470),(128,76472675504793974727721098),(129,69823841886444583409393778),(130,8855450546118566215735),(134,1135029166519304307),(137,9150666051479267770566),(138,873798945171775626),(139,1008911880117420065),(144,75264635128894884081246356),(145,123709823656089),(146,10604388382),(150,12618009843414642122777),(153,10738720922),(156,10738720915),(157,105563720744993),(158,87971601793174),(161,1121520016837673154),(174,1013429226861772953),(180,9334894774494520754291),(181,1121515617918664857),(185,1013431974969450649),(189,8782838011740538888822141059792921),(191,123709823656081),(192,139103724904664),(193,940939013525403961419945697309),(195,9335052420824926757018),(197,1819510327235371014),(198,32040223802813787805122570),(199,26296202859679909463449626),(200,213862125977699),(201,614090803558139176332473483398),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(206,36574249186331140179812377),(207,1139532215182966941),(208,873793445264703622),(209,873797843311214726),(214,626473226634449878832584818869),(215,98967590600846),(217,25577393817150390941041997243886271631642970898438),(220,846825948315481241548315213846),(221,846825948315508283489259511896),(224,1794162),(227,37781108803955435071840278),(228,864778000343892001),(229,136355079839911),(232,71284395073505132211378290059744043040),(235,70126220937816629493055603),(238,100617461899411),(239,16845856882),(242,1040433231030558870),(243,1414190210337841178),(244,11437499272096353927190),(246,9335169526510470668403),(247,16846266539),(250,119860392173706),(251,1139547609687761010),(252,36574286205931623916429337),(262,1826985),(272,9335092953221707653274),(276,7158183480144126066802),(277,11289920815357093109778),(279,846779545558401138),(280,100617462112370),(282,864778000075456545),(283,99517816004722),(284,66195846712790655993757830),(285,102816619585650),(286,100617327632498),(287,537300737024868226915453100054),(288,1126007121710071922),(290,819754100241612915),(292,14899699826),(295,62476231120297846563851675032787419202),(296,517249969341432039186687935647780430217282),(300,2332724718724998253256490438705158),(301,1013430325701976209),(302,27808651527870649867649046),(304,15101263905),(307,11437499272096421175334),(311,1099004767882682482),(312,36574286124867380379582496),(313,846816880043695580120248672326),(314,869298093652418713),(317,9335178522163108290674),(318,134702188298408),(324,297135834677144667480610062360),(325,8264852999535111446559),(328,9334926302439617380466),(329,4949460130442107317528122956677234),(330,9335178522162302787698),(339,1121498023584948377),(341,9187491980132570366109),(342,9003029044096224927858),(343,16980361330),(345,126035128903319903525101618),(347,6899906541266771706006),(349,873796745410429074),(350,1008905832937685025),(357,16913399932),(367,1117024662070820966),(371,7084391982655930638369),(372,230),(374,549703411785724606505135718534),(376,8191219146726578593823),(379,1139533315029967005),(380,1572977),(381,1966272),(382,1573009),(384,104576326557677776622018591),(386,15101149319),(387,126456388042891),(389,1884387),(392,131954281717904),(394,14794739153262386675778),(396,1117024664487215239),(397,9187564043223227007144),(398,136905372663977),(401,126454038536281),(403,552187150878341625964605456540),(405,15101264032),(408,139104932995288),(415,75566202636120976365076594),(417,15503966343),(419,1004408280624365682),(420,11437526309087280939033),(422,1004405533187612826),(424,98967590625448),(426,119860459298954),(428,10589430975497790742550),(431,87971601784967),(435,15503769769),(443,75566387144096309264662698),(449,131953476337832),(451,119860996235379),(452,2031736),(453,9187564043225642893426),(454,16617236399593237087901235419493253126),(455,134702456807590),(456,126035128862779262621941786),(457,138554640236747),(458,86446239720617418101612566),(461,121510666330227),(462,1017936123883069554),(463,1080944184179867755),(464,1008928924963635233),(465,9187482957537333747745),(467,623997043586536433429639331955),(468,702619822093230107),(479,828762948831117480),(480,67404735729000126688329882),(482,8228090128972100378763),(483,12080783502),(485,1013431426891710658),(486,136354476007629),(491,34760011924705551143452694),(493,1878069771875745884),(495,136905640812658),(498,15503999145),(501,139104664068210),(503,1126034062429536370),(505,2515308503280075556285756197109812),(510,123314123386407213708361757),(512,9335178533709792256157),(514,1126034061355532402),(515,711654513233231905),(516,1135043461982617715),(518,9335151500016058122428),(519,7158178972145177116786),(520,1859699),(522,134705409581170),(523,16980598898),(524,1013431425616593053),(526,9224353920541133176946),(527,1139534413803282585),(528,12080996520),(529,41875225666782005104206695762565955729),(530,9298140884736309698590),(535,1135045109437907059),(545,842273746773524594),(546,9224493548622994382962),(547,343044507381968316383480583557345476042784),(548,98967590600871),(551,277331515939597768003812868140),(552,206716307021912),(553,1121515066753458290),(554,16174710963),(556,87971601817739),(569,1121520564580032626),(570,13282160193960348811304),(573,106394770149844977864867872),(576,9224214310050988122227),(577,9150593986729276547159),(578,14698143858),(580,1117024664621220008),(582,842274297670320242),(583,1032479775976032704315389599826),(584,9298280536463375671411),(586,1121511768487010418),(589,1139547609687883890),(591,9335133487815766483058),(592,1121520015294079133),(593,75564800543960885569601651),(601,75564800543959236167942259),(602,1121515066619011186),(605,9335174024612338540658),(608,1103481976277581939),(609,1121523863517569138),(610,15101288562),(611,15033966688),(612,75564763627946491797192819),(613,869281600038445086),(616,13872496542212319518776),(617,9335174024063052259442),(619,127006881923187),(620,8523206508404574322854),(621,66497856869814173953056908),(626,299616249482075199291347124249),(627,8301904127963744649239),(628,869297544634531894),(629,1008912430007451678),(630,1085497268072366281),(637,131957033476281),(638,5132066196709777698117437411999896),(641,123158255616030),(642,554663030919919810375934492727),(643,8264852999535111446558),(646,67),(647,119861331779699),(649,326708295049998853493360253717231220482080),(651,37783396492984790827851801),(652,542278190656160757165270925459),(654,127558852591731),(655,15436873824),(658,1085469776858677306),(659,537320987417808517285672173590),(660,9298276029017134923869),(663,14351864145614343323654),(664,123157852684384),(665,14315123789751604543522),(666,131956428963929),(668,123617129618052973334986786),(669,3449143),(670,3514655),(671,3547451),(672,123155503726681),(673,837768498281513018),(677,9224214309501433757843),(678,3514649),(679,3547417),(682,1013416031648391321),(683,16846184635),(684,3383583),(688,3547423),(689,100066162573335),(693,127008761258150),(695,869297543762387097),(696,3186995),(699,3383607),(701,16926990841650492131688462),(703,3547447),(705,86),(706,3416379),(708,309521584070576447957808676896),(710,14942313105852063088706),(711,136905372786861),(712,1080944184179867760),(713,47153494062834282639663137),(718,1121502422637977753),(719,3383639),(721,284755528881373903497283764246),(722,3514711),(724,3383643),(728,80273610948714),(732,3514721),(733,3579060201952221806617),(735,138554640236748),(740,3416435),(741,136904768463029),(742,1126002723596443675),(748,36574286124867380446691360),(755,3416445),(757,1080983767000817754),(758,1008893188151312417),(759,1117024664016519257),(760,1117015865373171770),(761,29319808829440772280672285),(762,1080963975791517750),(776,810742502202212376),(780,9150598492536517689496),(785,15503540359),(792,549688297703915930957302194198),(798,1044962122311385286),(800,15436316700),(815,15436333086),(821,819754099772031030),(825,105562915291270),(826,1135044011470151901),(828,14315123807345938333762),(830,981883686357368922),(845,100065758928919),(849,869297544567718041),(860,8191106557836413485191),(861,15436562490),(862,16107651130),(874,1884352),(884,15237447501882203758617),(893,124806650757288),(894,8855419042361449373723),(895,103371422700243763445039126),(908,16107913306),(923,8264983604474263158880),(928,1966310),(931,16913318012),(934,16644964472),(935,15436824666),(942,14899568779),(943,10551947470165694996502),(944,15101149329),(945,3449209),(947,2892063),(950,1080970024044994590),(955,1562802403186245664),(958,8855419025868775497821),(959,86441553801713007995387935),(961,14898749455),(962,16108011627),(965,10551974489564368805902),(966,284755528844466903999347687453),(968,995401079087431770),(969,123709756276893),(970,127558852821175),(974,1139513522008596634),(976,29319845736440270149648410),(981,2810167),(982,9039909001651069100186),(983,3449175),(984,1292580927314640918),(985,26599578080260235488083990),(988,127005875388566),(990,1117015865104736310),(994,16980361403),(998,105563787772047),(1000,10671571094),(1002,16980361435),(1003,2048225),(1004,3416411),(1005,1139547609419415733),(1010,132506654916777),(1011,16107421726),(1012,15101296800),(1015,127005875323022),(1016,102815478431883),(1017,1130509072136331347),(1018,15503745190),(1019,1004405532852011147),(1022,1135030266030686301),(1027,1126002723596443802),(1028,37222765357868766613652257921465188488),(1029,13872496542762679066649),(1030,9298275992726473170974),(1033,13651153631026661179442),(1034,571996609764109550677930729494),(1035,102265722617994),(1036,1654943),(1037,117570471193471488694116358),(1038,1080987066475610142),(1039,11585073225236054728730),(1041,13087801478),(1043,1116998272919207993),(1044,132506655146185),(1050,13872496542762007986201),(1051,113643639274792352479641625),(1058,136905573990569),(1060,3579078226246335963158),(1062,10551929440923711389721),(1065,27808651491856696322809878),(1066,15101149382),(1067,869298094524833945),(1069,10551803340134145040406),(1070,10551929453568162258958),(1072,1884353),(1074,12765709902292852490266),(1075,11409891470),(1076,1396214294534086678),(1077,16926990841650492131721238),(1078,26599578134303431016497166),(1080,26599578080272879938953242),(1081,869297544769020057),(1084,1121528813870317752),(1086,1544764912113598486),(1087,10551929453568162258970),(1091,1008911879848984609),(1092,116010826260627),(1095,15503999111),(1096,1126034609567867034),(1097,1121530463808970968),(1100,12765561280205473407007),(1102,11437373169657520209951),(1103,131956832206944),(1105,15101296856),(1106,136905372827879),(1111,138554640228553),(1114,136904701657289),(1116,1139547609687875765),(1122,1008911880251703329),(1127,297140974714950986839901093940),(1128,106115020071065),(1130,34760233285634986286137366),(1131,1121523315305160857),(1133,100616723685511),(1134,12618090910408166268950),(1135,12987070831177367224352),(1136,1022419930287661190),(1137,284753715345052483775252078606),(1139,16926990841650492131713038),(1142,1121523315305357481),(1143,139103322202328),(1146,12654984380961251581974),(1148,1126002723327918234),(1149,16107618358),(1150,1490998),(1151,284752808613717738307371589654),(1152,29319808829438023770046493),(1156,14698496139),(1157,119861331779730),(1160,127558852821161),(1162,1622175),(1166,1126003273486385299),(1167,284752808613717738307371589657),(1168,711654512695975969),(1173,127005942538390),(1174,873778601589293190),(1177,1121528813870399654),(1178,15101296729),(1180,121510666264714),(1182,8191075032089131860107),(1183,12617969311018801094687),(1184,1008911880251637793),(1186,26296202859679909463449614),(1190,999887088878035079),(1192,56826413423925238221193362),(1193,105565197271208),(1201,1042415336882693115867868577814),(1203,137451504246938),(1204,837748703112208442),(1207,131948509667345),(1208,56826413423925238221193367),(1212,107215337193644),(1213,9261310487122358526118),(1216,15571148995),(1217,136904701657257),(1220,10671579275),(1223,26297162157928485549760526),(1224,123155503849561),(1225,136354475475033),(1228,9187564043223428407462),(1234,9150666051479267508390),(1235,131951059877985),(1236,752188558744305798),(1238,123159866613912),(1244,138554640236685),(1245,9298167939323516395550),(1251,9150404784419448447030),(1257,1126002723126616234),(1258,309521584070549423609117614102),(1260,1117024664487215270),(1261,127005942538418),(1264,11437499272096421175318),(1266,1139513522210095258),(1267,98967590600810),(1268,1126003273486409875),(1271,1884329),(1273,12618554836696934580246),(1274,1080987066072694873),(1275,83566574952471),(1276,1008905284121591904),(1277,702645114417979425),(1279,864778000343957537),(1280,477896845173195353846318374943),(1283,16107962464),(1284,6863017558368784269427),(1286,102265722585223),(1288,1121530463808970936),(1289,1884246),(1293,1896107256035295254),(1295,103916131229862),(1298,10588994101595125514272),(1300,126453636219014),(1301,1004406083547275403),(1304,16107405340),(1305,16107700331),(1307,12953305118),(1309,12987052816778924843040),(1310,309519770017737215563647942678),(1312,1139547609419391129),(1314,1008911880251736097),(1318,1080962878159519856),(1319,1135026959979126877),(1321,1139547611097522381),(1324,8120967257),(1332,10551974491763392094230),(1336,626473226929615791812706214040),(1339,810742502202146832),(1341,1134990677303369817),(1345,12618572823605841420310),(1346,284753715345052498618726211606),(1347,16643981425),(1352,837753100084912186),(1353,75264229494203688565768344),(1354,8043492068451037167649),(1360,1085490668384796705),(1361,16108011712),(1363,284755528844466903997535723542),(1364,87420973432966),(1366,27808651527885493341773846),(1368,616561846531235720091057496160),(1370,1008912430007517217),(1372,873801143523885190),(1376,1121515066753458342),(1386,127008761233591),(1389,284752505349182113926925770781),(1390,1400667868462891030),(1391,15827824379233628250182),(1394,136905372786883),(1395,864791194214522903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237c125833707e5 0x16cc27a84f7086a 0x21ac2ae85590ec6 0xbcc36c40138262) (w 0x237c1f887550936 0x156432285b3086a 0x53c05981311092 0x1962868314807b)) (q (w 0x19e204ac50d0b19 0x1434297409b8a1a 0x29628682508143 0x93a071c50d119d) (w 0x143422740e78a1a 0x4d6286881a8223 0x20a9c50d07f9 0x143404540018a1a))) (q (q (w 0x556286838c8117 0x11a033c50d00cd 0x14340d940478a1a 0x1d5402b86d882c3) (w 0x1b6416e822e82c7 0x17cc43f864501da 0x924218820d0fce 0x237c2de85610e12)) (q (w 0x13602686a702c6 0xa2a0b1c0750b21 0x9ea0b8c507025e 0x105c14a4175882e) (w 0x20e0ef80828313 0x139a0cdc44909b1 0xd4c48441a5801e 0x2e43d8887e8353)))) (q (q (q (w 0x1f9c05c88fa8367 0x74e1bd898e8387 0x134411380a10135 0x2224485409b84d2) (w 0x76e2298445051e 0x3f20efc1bd1331 0x79c28d40fd8852 0x5c00041e185aa)) (q (w 0x602080d7010e 0xce400b83f502a9 0x16e406b80d5086a 0x21ac020857d0a9a) (w 0x2cc0a788e704d2 0x5c07c8160810f 0x35c098878b086a 0x53c2a6853d0b72))) (q (q (w 0x12dc3d040178166 0x19411580f907ea 0x15142a385710142 0x640448397014e) (w 0x53c06b80d50676 0x26c04540198496 0x3e400f83f5066e 0x16f4098878b086a)) (q (w 0x642a4854f0ab2 0x202c27b826b0496 0x21c00b85dd0afa 0x5e1de814f0166) (w 0x6630181590c49 0xbf2032c6b91551 0xd0c00c40898422 0x84c5548607094e))))) (q (q (q (q (w 0x51409c84590862 0x2244fd888702b2 0x231200cc0d10866 0x3442198019156a) (w 0x129c1a186248033 0x2aa405f82130c52 0x116403e81390282 0x22600c81450862)) (q (w 0x2344102820b14ed 0x22421985ed02a2 0x10cc04485ed0996 0xbbc1758a768113) (w 0x4cc4c485928117 0x27ec0a2835f0272 0x2aa2044c0891242 0x26e22c835f0272))) (q (q (w 0xdba050c94d05d9 0xc340cc84710402 0x16c2053c195061e 0x29c51440b3873e) (w 0x2fe2958966814f 0x6b2068c1e51255 0x250207cc2f5033e 0x132a0a7c207040a)) (q (w 0x8440a789211402 0xf7c202414f8416 0x9542024151846e 0x954067415584be) (w 0x22e105808a82c3 0x520cac4a50b61 0x1082003c007001a 0x1642006c203039a)))) (q (q (q (w 0x7141444015820a 0x2b41708126820b 0x49e10886d6815b 0x18140ac88570c4d) (w 0x25ba0d6c6d7024e 0xbac17789e7043a 0x49c30286d7035a 0x279c10c896e835b)) (q (w 0x189c0d682a10536 0x1b5c093860502b2 0x55c1088604824f 0x49e36b81270c86) (w 0x55e1098211134d 0x1dfc2ad84ad07b5 0x28ec168810482b3 0x16cc40f81e104da))) (q (q (w 0x15642c285e70a76 0x21fc0c7855b0aba 0x232082c2250172 0x23fc49f83330042) (w 0x63c4a280410172 0x89444e857d0b4a 0x217400f826c811b 0x6b605c85590aee)) (q (w 0x10120e6c1bf1419 0x16f4266857f10d2 0x15020f2c43504e2 0xcc44c941e7894a) (w 0x29ec0f389f50762 0x3c30b41e78c3e 0x184410282a88403 0x14ac2808845100e)))))) (q (q (q (q (q (w 0x184210cc9930762 0x3b410c87ad017e 0x3c43068aad1522 0xfdc30d838104ba) (w 0x8042b181e70c3e 0x806218860f0c3a 0x806100820b0c2d 0x10c410080490c2d)) (q (w 0xc8a100c61f1326 0x87630f82198006 0x78424584ad0221 0xd5c2c285e7014a) (w 0x3ec3bf88530ab6 0xecc310860f0ac6 0x184c1fb861b076a 0x187c4c8821d0862))) (q (q (w 0x29610081e70c3a 0xdec28085cd04b9 0x446295849507be 0x44420e82090a69) (w 0x2a4430782190ac6 0x79c30f83f7014a 0x83429583b10c3a 0x29621882011326)) (q (w 0x264c05283a30c2d 0x160a052c42d0c3e 0x1b3a052c0a50772 0x2960528111898e) (w 0x14020f0c2050839 0x79e29588071122 0x1b52052c4290149 0x21a100c00f0006)))) (q (q (q (w 0x1e7402b8223104e 0x21fc3af80ed0d86 0x168c2b086490a52 0x199c05b85a70be6) (w 0x1a3435484310376 0x160c052871d0e72 0x13a434a40878402 0x13942d180fb07ee)) (q (w 0xa14413864f0d3a 0x5a0ddc5630b06 0x3ec22680c70cda 0x2a9c27280c507aa) (w 0x232062c3810b46 0x27842be81d106b6 0x19ec389869d0d66 0x23d446e408d818a))) (q (q (w 0x193c32c8651018b 0x2a9c00b408d811a 0x1b3433886970da2 0x1cf400b40c78ca6) (w 0x275435581d18d22 0x442e4219954e 0x15842a7840310fe 0x20dc26785df0bb2)) (q (w 0x86433d869d0e3e 0x196440681f88003 0x31c02b80010c9e 0x158c0dd808d0562) (w 0x21c1008583014a 0x14c435a40018862 0xe04272851701f6 0x10c432d872b0d3e))))) (q (q (q (q (w 0x8042c180010e22 0x14c40bd4001885a 0x1c4437f89d50b4e 0x3c47e8285085a) (w 0x196c39588c5016a 0x42c180190862 0x47c00b4001814a 0x1adc2828651002f)) (q (w 0x1ba2043c6950cda 0x10d40f285b306f6 0x117423a408d8a56 0x25407385c1095e) (w 0x10d446f837d07ea 0x1ebc2d983330756 0x15742ac85bb0ec6 0x1a54327875f01f6))) (q (q (w 0xa1414386a10d3a 0x4c3b18450818f 0x4e3af80fb0aba 0x20d4129833907e5) (w 0x35c21a88df08a2 0x153c2d985d501aa 0x2dc09685a70b3e 0x5d420086fa81ab)) (q (w 0x26ec31788150fca 0xca432987e70cbe 0x21c06a801307f2 0x160c06388fd0a56) (w 0x84c38c401387e2 0x4c06ac6cd010f 0xe2406388fd011a 0x160c00080a50ac6)))) (q (q (q (w 0x19a2009c4310402 0x5c32940c783a2 0xa1433886d1068e 0x10c406340178862) (w 0xfdc1fc801700ae 0x2dc1c48285011a 0x160c00080a511fa 0x35400982b10402)) (q (w 0x64000c42d0222 0x10c426388c48027 0x23f2000c0010026 0x10a40004013801e) (w 0x237c24785b48003 0x430b401787ee 0x129410986288033 0x400c808d8c4e))) (q (q (w 0x6629581da8003 0x236a063c58f0001 0x276c04c80c903d6 0x28f436240d59256) (w 0x2a1435d40d78d66 0x2d405280030e9e 0x13e420240e78b06 0x684237837b047a)) (q (w 0x18c03a836b10da 0x3540de87f5001a 0x30c09780a50a56 0x6420e85830002) (w 0x356000820d0a56 0x10d41f881f70e8d 0x1d9c00080a511be 0x147c3a780b50ebe))))))) (q (q (q (q (q (q (w 0x14ac00c841d0d76 0x2d406a8001041a 0x35607384290b06 0x1b3405a8a850d59) (w 0xae40ea82ba81cf 0x101427f822308ca 0xdec0aa815107de 0x15742c287af0756)) (q (w 0x1ab407d875f0ab6 0x9042c180b5014a 0x1b3400083df0a56 0x2942c180d501ce) (w 0xbe404741118daa 0x438c88fb01f6 0x14ac20e858f0d7a 0x1d1a0a8c001041a))) (q (q (w 0x15642d9851f11be 0x1aec052874f0ebe 0x107405a815109a6 0x39c10681110a56) (w 0x4052858301aa 0x32415b40d58852 0xec06440e78022 0x1d3c553851e8077)) (q (w 0x9e406480310c82 0x30c052828f045a 0x6d41df40318002 0xa5c07340c9804e) (w 0x284c06180310192 0x4bc50980b50002 0x8243a040318006 0x3540018031016b)))) (q (q (q (w 0x8cc05140318852 0x29c28783cf074a 0x14ac47c81e70902 0x237438c40c98002) (w 0x157428e87af08ee 0x3b43d9884d0652 0x29420888b50192 0x32c34d85830002)) (q (w 0x4bc06a80d90062 0x6bc03188e281b3 0x36420889830cfa 0x3662c18001014a) (w 0xfc41fb88b90e8d 0x2943a7851f0b46 0x1a6c2c180d50002 0x83c0d740e78062))) (q (q (w 0x1d3c3a088e300c6 0x3642c180a501ce 0x7640f884b281b3 0x35406c81ab0a56) (w 0x1072018c4290062 0x6406187b90076 0x4106852b0476 0xe6454984fe8033)) (q (w 0x213407681e7100e 0xdec1d585a70ac2 0x29429583df092a 0xee34d85830002) (w 0x14ac3fb840f13a5 0x23841a340d983b2 0x119427f8415069a 0x366097831301b2))))) (q (q (q (q (w 0xca42ae8a1b08e1 0x3b411187b3109a 0x39e295822f058e 0x36407382e5068d) (w 0x8240ec88fb0c46 0x1a6c01d841d0552 0x29429580190b06 0x4018820d01aa)) (q (w 0xc2c0414019825e 0x39e185847281b3 0x39c20e82091545 0xc410680d50a56) (w 0x10b421480190002 0x6421886528033 0x29c200cc4290742 0xe542a182f3053a))) (q (q (w 0x15c000852b150a 0x29446e85a70ac2 0x1db432d40318b06 0x84c00785630062) (w 0xf3c22088b48063 0x13fc26684df0972 0xc447682a308fe 0xe0446e85a10b92)) (q (w 0x158c2c18001014a 0x85c4b44031801e 0x160c54286b50d7e 0x158c05280310fce) (w 0x1c6402b8213001e 0x35c35a40318426 0x11c419780c881ab 0x13fc22081b108fa)))) (q (q (q (w 0x88c13e88d504da 0xa7447e82d90592 0x15fc06580010a56 0x158c05288dd0b4e) (w 0xf02064c00f0b06 0x3b406a80c90336 0xc42488a85109a 0x23742d385610002)) (q (w 0x3c2c18563014a 0x10942d140c98032 0x3b44b340d78cb6 0x2a1442680c901aa) (w 0x23742d3856101ae 0x158c2c180a50a56 0x21c00c8031001e 0x1bf401e40318032))) (q (q (w 0x131c0ab803b094a 0x130c47e84770fce 0x640078001014a 0x1294047403b8062) (w 0x3ec47d84c702ae 0x3c00080c70d7a 0x21e0ab8724807b 0x131c0ab84a50099)) (q (w 0x1f9a026c0a50412 0x107402680c7007a 0x83400c852b0076 0x11dc38c403b8062) (w 0x31c38c403d8986 0x83401d803d083a 0x64000852b0062 0x62018c42d0862)))))) (q (q (q (q (q (w 0xc6214803110c2 0x17b4102821b1561 0x64000804902e2 0x10a42188031028a) (w 0x404686170003 0x664b381ae8003 0x352018c52b03ce 0x1fc429185830be2)) (q (w 0x4541c78a1f015e 0x1fbc258842101a2 0x2b540e7836b134a 0x6f43fa84110f2a) (w 0xee21680010a56 0xe22024c0f104b9 0x1a5a026c583076e 0x271c00b408d8076))) (q (q (w 0x120408088f8802f 0x4c421a80ed07e2 0xb8c295855d0b6e 0x2963d789f2811f) (w 0x1ff447c854b014d 0x12042db8435011e 0x14ac2ae813101da 0x18c00cc019011f)) (q (w 0x1574098885d01da 0x13404680b9014a 0x223c2c1852b041e 0x10b401d86ad0822) (w 0x17bc1db8a86811b 0x6dc4b38448814f 0x23c09889d901da 0x70c05380a50aba)))) (q (q (q (w 0x104444786ad011a 0x10c4295803b0b06 0x11c12e403b885a 0x2e41c080fb0e72) (w 0x1ef424183b7076a 0x258c2ae40478b06 0x23611283810efe 0x160c3de84830172)) (q (w 0x18cc07c86aa814b 0x1a941c08901002e 0x1b3200bc69d0d32 0x14ac00b80b9150a) (w 0x82433540178b06 0x2a14104867c818f 0x20a400b80c70172 0x10b4208820f014a))) (q (q (w 0x5e01d80030b06 0x29c0e18a850e31 0xec2c18003002e 0x5e367842d0862) (w 0x2b0438c823f0d79 0x2824057858303be 0xa640de892b004e 0x972013c42d0002)) (q (w 0x79c52080ed149e 0xea412e403b8002 0x5a42598a4f05ca 0x14ac01d89e703b2) (w 0x97201dc5830702 0x29607680df0efa 0xb9404c80931011 0x1bc4f4834d0072))))) (q (q (q (q (w 0x79c0188591149a 0xec25280a50902 0x10c429580910d7a 0x260c44788b5085a) (w 0xe0447e80b90822 0x400b80270b06 0x126404786c48063 0x163c452816b0636)) (q (w 0x4208898315ca 0x6435e403b8762 0x158409880ed0076 0x169c3d783f700c6) (w 0xec446e85a310da 0x10b429583810062 0x2e42088983111e 0x5c013858311fa))) (q (q (w 0xca43d782728033 0xc6c23483b1011e 0x1c6410484770122 0x10b421880190d66) (w 0x2e42088983111e 0x5c013858311fa 0x21c407681d68033 0xec44fc83290b96)) (q (w 0x11dc048820908d2 0x1ad439284a50e4e 0x9c2c188fd0032 0x6600b84111306) (w 0x23ec0e1808d0e31 0xc620885830862 0x2e4112887d04e5 0x6c41d888fd0652)))) (q (q (q (w 0x11dc499809108d2 0x160c20880190062 0x10b42188017004e 0x66083854a802f) (w 0x5e21880170ca5 0x1b5c2528215006d 0x10c400b80279282 0xde05c81e8802f)) (q (w 0x19a01dc01d0b21 0x2e4542406786f2 0x10a400b86d4811b 0x8140088006802f) (w 0x5a003c20b057a 0xc435e408f8426 0xc60478017001e 0x28c402685f311f5))) (q (q (w 0x13600b800f0b06 0x79a048c00f0be9 0x9742d180ed0762 0xe0402680910172) (w 0x435181790b06 0x1a8c0bc85eb002e 0x5c02b87fd0002 0x15e1028016809b)) (q (w 0x136097804d064d 0x21cc16e83510945 0x4295804d11a2 0x15c1058017001e) (w 0x5c263808f0062 0x4263814f085a 0x1d04214812f002e 0x8440034031811e)))))))) (q (q (q (q (q (q (q (w 0x5c0188502800f 0x9da00bc4290862 0x40de828d0462 0xf7c5084031802e) (w 0x13600b8001053e 0xd1a02bc2090839 0xc2c19f408f802e 0x5c000852b03ba)) (q (w 0x14ac10780568123 0x2d420e4099802e 0xf7c18582ac814b 0x2643a040b5896a) (w 0xdba048c0030122 0x2264237834b03fe 0x3e41f8832d08f2 0x31e00b852b0312))) (q (q (w 0x62406383f10eed 0x16cc23d40c7802e 0x1dfc1db8559018e 0x9042c186970dba) (w 0x127a063c52b002e 0x1dfa064c01705ea 0x1b7404ec3f7013a 0x324068c6df0d2e)) (q (w 0x31e3678583018e 0xbea064c0d10b05 0x24435680c70132 0x9ba063c6cd011e) (w 0x34600b818907d6 0x32406880991545 0x24435680c7011e 0x26636680c70a3e)))) (q (q (q (w 0x1af4026858f0a49 0x5c05a8000818f 0x31e06386ba816b 0x14ac026858f0839) (w 0x205a026c017041a 0xc440b7806f006a 0xab427f846308ca 0x12d41ef829f0786)) (q (w 0xd60008017009a 0xbdc0cf816b0975 0x32600b800103ee 0xb4407181590db1) (w 0x13c19a83b306ae 0xb2c1fb88df10ca 0x156c2ac87d90b66 0x5c29588fb0efe))) (q (q (w 0x1c64027c0fb09de 0xd420e80c9140e 0x14ac1208583009a 0x24404c80c7041a) (w 0x134a01ac017011e 0x13c3a740c9802e 0x107410480c9113e 0x8340638035016a)) (q (w 0x160c29580910132 0x9e3298027002e 0x1c6426380a70be5 0x23441098a3111f6) (w 0x9c00785830002 0x13e1098026806b 0x28c405385f30e31 0x82c20e409191f6))))) (q (q (q (q (w 0x5c2958035040a 0xd60138a37004e 0x23f426385f31461 0x5c25a803d0762) (w 0x14ac0f0800f0002 0x5c106804d0b06 0x78201ac027006a 0x5c000852b11a2)) (q (w 0xd40278740807b 0x13ac013820d007a 0x9e21880270422 0xddc05e80750109) (w 0x30c2468443001a 0x6f401880830476 0x3600b80010a56 0x342c180910fcd))) (q (q (w 0x1bc1e34031804e 0x9c081839c806b 0x83c02b8017011e 0xdba027c0170a56) (w 0x6fc237848903ea 0x28ac114832f00f6 0x116c0d382e105be 0x188c1144057802e)) (q (w 0xb7c20e81d905ca 0x15c22d80170a56 0x21619783668107 0xa443a684470d99) (w 0x1fd401a8941010a 0x13c02b8083036e 0x9c00b800d011e 0x10c4047400d8862)))) (q (q (q (w 0x6448584b4806b 0x5c000852b092a 0x188c0ca80de8033 0x8bc0ec83c5009a) (w 0x6420e82e513d2 0x8342958027006a 0xe72006c017001a 0x36200cc0170616)) (q (w 0x27a408e4035802e 0xd418380bf03e2 0x6400b852b083a 0x14ac0524035804e) (w 0x5c013800d0032 0x36367800d13de 0xa4c10983df0061 0x660068027002e))) (q (q (w 0x14ac00c820d0839 0x660068017040a 0xc6000856f0079 0x340188019098d) (w 0x82c01a4019804e 0x9c00680310032 0x82c351841c8033 0x34102801902ca)) (q (w 0x400b852b004e 0x3619488148003 0x6214842d0001 0xaba00bc4510e71) (w 0xedc04640198002 0x1b7434b86cf004f 0xec404688fc8063 0x1ab42c180310302)))))) (q (q (q (q (q (w 0xabc000810d0052 0x27436740318002 0xd634b86df0dba 0xf4402d832100a1) (w 0x18dc0b980690c2e 0x1f642f387af0306 0x1dfc2ad855d0b0a 0x1a5c36f86dd0dae)) (q (w 0x160c0188035115e 0x1b2400086ad0006 0x85417840318d9a 0xc60008031025e) (w 0x11a01ac0010a59 0xe0404680450322 0x1aa4112872b0b06 0x156c27880e8807b))) (q (q (w 0x160c046877f031e 0x11e03d8162808b 0x18da018c03105f5 0xf4c2058791038e) (w 0x11e431e404d8866 0x61c1c280db0442 0xea027c0010212 0x14e40a9403b894a)) (q (w 0x16cc40f8a3b05a6 0x156c2ac83330b0a 0x3bc56d8a6910e2 0x13a028c0b9076e) (w 0x6b409a404f83da 0x89421a81050b66 0x5bc104806080af 0x15c1f8812b0252)))) (q (q (q (w 0x6a416782d50a66 0xa041418109076e 0x14431b80a9050a 0x96202bc6710da2) (w 0xeb407b8021066e 0x13cc43f885d127e 0x175c2ad85a107fe 0xedc11282b30b12)) (q (w 0x74a02dc4cf0172 0xdc41f4832900c6 0x41a7841306da 0x18402b882680c3) (w 0x1b7402886370212 0x16434b86710da2 0x13c36f84cf00b6 0x160c1db80510c6e))) (q (q (w 0x1a5c11281cd0ce6 0xc40d484110052 0x1ab436886710d92 0x2a8436786d70dba) (w 0xa636b8a33025e 0xa601481c10061 0x4bc027c7930275 0x1460a280290062)) (q (w 0x27dc47f87831289 0xec40ae8583104e 0x89436481ed11de 0xa400186970d5a) (w 0x1b5c51980010062 0x209c00688fe80af 0x104445181730762 0x71c31b80010172))))) (q (q (q (q (w 0x1b7c2c180b9009a 0xc4014822500ae 0x1a5c36e86ad0d92 0x14401881c10006) (w 0xa60a287e8801b 0x1d82018c00106e5 0x5cc31a404d8696 0x41fb863080a3)) (q (w 0x3600686d480af 0x13fa02cc31d0715 0x19a02dc3df053e 0x4aa020c04101ea) (w 0x5f4195406186ca 0xd6c04a818a80cf 0x10d41bf83330046 0x5e4368017075a))) (q (q (w 0x160c00b8213014d 0x16cc01b81c50866 0x15643b1853b0f5e 0x116c42e89450aba) (w 0x4c11285830172 0x24b4109801c8047 0x6a40ab84a5039a 0x8c03180010162)) (q (w 0xeb41e589348047 0x135c194830d065a 0x14ec3d780370362 0x4c05c885d0aba) (w 0x1a601184c70b06 0xdc2be85a51505 0x2e40d488170362 0x160c00080630026)))) (q (q (q (w 0xeec306407b80d2 0x15f429e885b0c92 0x5dc40b81b1006e 0x1ec1d880670656) (w 0x6a4263806900c6 0x160c01180130172 0x84c35e40238382 0x71400b40238046)) (q (w 0x14ec3d785b3006e 0x15ec2ae85590ec6 0x5e11280b910ba 0x7c0108add04d9) (w 0x8600788fa803f 0x9e38d80270ea5 0x19ec1ac804110fd 0x5c0468063003e))) (q (q (w 0x5e00082250172 0x5c24183b70079 0x160c0108027094a 0x8c22d8433001e) (w 0x28943bf40178d7a 0x10cc38c82cb014e 0x8c2c18021055e 0x11a00bc001002e)) (q (w 0x5c35e4005800a 0x5dc30c40178426 0x894022401f82e6 0x1c6435e874d01f6) (w 0x4e10980230026 0x7a00bc017098d 0x181200fc0010046 0xfec0c18853009a))))))) (q (q (q (q (q (q (w 0x1c640978a31007e 0x862f387d90b0a 0xc4c18b830d0225 0x7c010855a804f) (w 0x2e438c82cb0efe 0x23ec1578583002e 0x4c013800f0046 0x4e10986bd0002)) (q (w 0x6a404381cd0075 0x48c4fb81c6802f 0x1bbc25083cb1462 0x7341128015094a) (w 0x1f5435e88fb0596 0x3c0d48017004a 0x11c200bc0010026 0x81419487db0892))) (q (q (w 0x63c0d983b104fe 0x260c07d8381011a 0x104447d842f044a 0x14b400b800f0e32) (w 0x1af400080130b06 0x1402b40178426 0x3ec04384c7094a 0x2c40ff87f4800b)) (q (w 0x156c00280210942 0x1c6409781c30efe 0x3c47d86bd0382 0x5c00982af0596) (w 0x1610985830002 0x1294058801d1259 0x734044812700de 0x1400081a9098e)))) (q (q (q (w 0x51c12d86268027 0x1bbc3c98a3101d6 0x5140e68015094a 0x4c0d4800f11fa) (w 0x8440444013800a 0x140978006802b 0x1bc03f817e802f 0x5cc0a48a30803f)) (q (w 0x4bc3728a950bfa 0x23444bc40218002 0x8e000820502e6 0x9340f184930319) (w 0xae41808043038a 0x1f6409b89e1103e 0x112c2b0857f0a7e 0x237446a85a70b42))) (q (q (w 0x160c05c83b10a4e 0x98407d88fd044a 0x14430a4025801e 0x1abc2fb814d0292) (w 0x9401040278002 0x51400f80270026 0x4e1098005002e 0x181a00ac015098d)) (q (w 0x3ac0a48021894a 0x53430840259462 0x9e10282eb0116 0x13ec4c084a10c31) (w 0x98410580270606 0x51400f80250046 0x4c00b84c5000a 0xd22002c2130002))))) (q (q (q (q (w 0x143a040138362 0x19402940058426 0x4099807d0272 0x400bc13300aa) (w 0x5c0028a368047 0x143f340178002 0x9e0e68590804b 0x9c0d485130b05)) (q (w 0x3c3c284a500da 0x940af8165010e 0x302007c4c7002e 0xb2c16b83910b6a) (w 0x1df420b8a3101e6 0x14b40b2815f0e32 0x12943f386bd090a 0x21c0078017000a))) (q (q (w 0x1610984c70002 0xdc2007c00106d9 0x40a040178002 0xde000813e804f) (w 0x15201dc0010491 0x43e2403d8002 0x1060008618807f 0x24f2021c0010eb9)) (q (w 0x40b940458002 0x1360008342808f 0x1c2025c0010095 0x405040518002) (w 0x1560cc81928003 0x1202bc0bb0279 0x119c0184005802a 0x140b68022802b)))) (q (q (q (w 0x26a002c213004a 0x3fc02b402382b6 0x2ec3394025822e 0x3f2000c35f0002) (w 0x11c11a405780fa 0x514155802880cb 0xac32940298276 0x14606680508057)) (q (w 0x6025815b0001 0x263a025c7ab04d5 0xa7c18d40678702 0x2b940b5887911ae) (w 0xa4004882280d3 0xa600282fa8013 0x221a028c02300a1 0x1ac0a287cd004a))) (q (q (w 0x1f402987d0804b 0x18dc3c6858280d7 0x2b9c06240018002 0x1b3400088270b06) (w 0x1ab41328a590056 0x1400686530dba 0x9b43d589f28003 0x14c0d8802d0472)) (q (w 0x9c01b83b7015e 0x40a28583004a 0x1b7436486ad044a 0x14367800d0ca6) (w 0x1b2420f40018032 0x160c194819c805b 0x1ab40168617122a 0x1400686530dba)))))) (q (q (q (q (q (w 0x45a000c0190002 0x9fc508402d842a 0xc6c0d884e104ce 0x824208898308d6) (w 0x1436a406d88ee 0x2dc025812c80e3 0x1872025c6b50c2a 0x1b448f857d15be)) (q (w 0xa7c20685830096 0x28441d8833d04fe 0xc6c27085cb1126 0x11a448881b10652) (w 0x34c104841108d6 0xa400084770956 0x13f200cc0710032 0x11dc529814300d2))) (q (q (w 0x1400c807101a6 0xa410484ab04ca 0x4c40b40018002 0x18dc01180510c2e) (w 0x14fc2d485e70306 0x16f42d985b50afe 0x1f4366858311be 0x194c3678a590056)) (q (w 0x1ab436b86df0dba 0x14006800104ca 0x1ac06688168027 0x26a4022802c8033) (w 0x9c0298097037e 0x5145508025006e 0x1401480710026 0x1400686528027)))) (q (q (q (w 0xe4c0e58018801b 0x15c00b803102ce 0x4c000826500fa 0x5a006c00d0052) (w 0x4e23b839303fe 0x3400084111266 0x26b200cc0710052 0x83c2df831b00b6)) (q (w 0x6423b858f00b2 0x1c4014800d0002 0x3b443886528033 0xc6c0cc85cb09b6) (w 0x83c017881900ea 0x26e42c1858f000a 0xf241d88305028a 0x1fa400b80811146))) (q (q (w 0xe4c42a83290cea 0x64009893308ee 0x3403880290002 0x400286968003) (w 0xfc000c0710006 0x24840a58124800b 0x661198000801b 0x2011c2d90001)) (q (w 0xb84000402585c6 0xa608d8000804f 0x2015c1190001 0xb0c000402d8216) (w 0xde0878000805f 0x201fc2dd0001 0xb1c0004045820e 0x14628580008097))))) (q (q (q (q (w 0x2029c2cd0001 0x14440004057858a 0x16e160800080b3 0x2034c1d90001) (w 0xafc000406b85b6 0x1c6172800080db 0x203dc7f30001 0x2474000403b8076)) (q (w 0x2064b8800080ff 0x2041c9510001 0x1674000408592f6 0x22e4f280008113) (w 0x2046c7370001 0x27c000408f85ce 0x25606f80008123 0x204bc4c90001))) (q (q (w 0xcc000409982d2 0x26e47c80008067 0x204ecab90001 0x155c000407380e6) (w 0x60568000813f 0x32050c867035d 0x84c4a940a5823e 0x1c4a040a9841e)) (q (w 0xa6c1508350815b 0xb402281a28163 0x160c2b181b8816b 0xbe0178034816f) (w 0xd42032c0650391 0x11c02040bb8416 0x8540324041828a 0x1a401980ba808f)))) (q (q (q (w 0x129404382fa80cb 0x29c51e401d803a 0x131c0e187190596 0x21e17d8583000a) (w 0x28c401f82751569 0x21c17d84c7014a 0x1643eb401d803a 0x8c1a84087803a)) (q (w 0x5f4058820b0606 0xb2c1c085170c4e 0x23ec3a68719094a 0x160c0348005010e) (w 0x6e17d801d0036 0x4ea00ec145009d 0x13404e40418082 0xec174801b009f))) (q (q (w 0x8c03584488037 0x27c1f289a505f6 0xba400d805300ae 0x13e02782e88037) (w 0x6c02780190175 0x19c47d404f80d2 0x13c17d40678e32 0x7600e8040809f)) (q (w 0x25c020c2050021 0x1c62035c20b0136 0xedc0e182cb147a 0x15fc13688fa810f) (w 0x69419480b70b4e 0x21c26385550062 0x91403a82550606 0x1b402c822300aa))))))))) (q (q (q (q (q (q (w 0x26940d883190036 0x10442c1838900d6 0x13c17480050416 0x21c00c8040810f) (w 0x582020c01b0416 0x1040a28303040a 0x6c105806b00da 0x33a00dc2fb009e)) (q (w 0x10602880990136 0x84c00dc01b0075 0x2bc0728562809f 0x6143fe86cd07ae) (w 0x372035c583079a 0x3f445183d101c2 0xd8420484db00d6 0xd2c1aa83650642))) (q (q (w 0x7f40188329002e 0x7bc02d84ed0072 0x10c045803500b2 0x83c1a88215009e) (w 0x1044026809d00d2 0x27400c82e90036 0xba41078351009a 0x14a018c0690036)) (q (w 0x254a01cc0510082 0x122020c071004e 0x18dc366807b07f6 0x1a5c05c80590dbe) (w 0x160c02086530093 0xe402980570426 0x136018801b041e 0x172436f807b1025)))) (q (q (q (w 0x1a5c05c826d0af2 0x115400c82bb0362 0x194c1c485830446 0xe4026804f006a) (w 0xc6018801b041e 0xe610980471541 0x6e01d801b0062 0xb2c38c87d900f1)) (q (w 0x23ec018c87f0ab6 0x14023ca310fce 0x13e017801a809b 0xa4029c6230165) (w 0x13c00d82e90056 0x11401680528053 0x3b41748583009a 0xa6014804f0036))) (q (q (w 0xba4022802d00a9 0x1fc01e81968057 0x26405480250096 0x96174862300a2) (w 0xd432980490b05 0x84c10480a9016a 0xa400d8623004a 0x3aa012c2e9009e)) (q (w 0x131c0a4801f0042 0xac518800d0fce 0x13c1748623028a 0x232006c01b004a) (w 0x3409d808f003a 0x13c00d82e90c46 0xec0128039004a 0xe1a006c2e90006))))) (q (q (q (q (w 0x6413180a309c6 0x36c02f83108037 0x98c06584e30112 0x6e05580190036) (w 0x5c1cd806106a9 0x6c15380cb0146 0x16c02c80190156 0x7607880308037)) (q (w 0x160c47d87191462 0x7e3f3803500b2 0x1c64518801d0fcd 0x6c00f401d91f6) (w 0x640458043006a 0x1a44c18351013a 0x3420881fb0ad6 0xba200dc2e903fa))) (q (q (w 0x48200fc411111e 0x9c28c842309c6 0x291446289410156 0x340028009116a) (w 0x860a2801905d2 0x27400d814500ca 0x10444c18351003e 0xbc03482e9001a)) (q (w 0x7e01f80408037 0xf9404181f10705 0xba400d8097013e 0x5600a84fe804b) (w 0x7c02b84c104aa 0x80c04b809f07ca 0x130400a402980ea 0x80c011829d00ae)))) (q (q (q (w 0x160c02487e6802b 0x68c03a8029002a 0x340028097004a 0x19a00ac01b05d2) (w 0x18c0ff84710652 0x7cc0958939002e 0xf9400f8207103a 0x4aa00bc5830822)) (q (w 0x24c00b841903e6 0x22d4008801f00ae 0xba4006841107ca 0x5400580910036) (w 0x4600e85828017 0x2e048800b000a 0x6402b80270021 0x6c00280150016))) (q (q (w 0x65404a400b8122 0x460058045005a 0x24400880470b05 0x2e00580ed000a) (w 0x46103806f0141 0xa9409183c9074d 0x2b400484a1080e 0x51400680050022)) (q (w 0x1e0038a448023 0x6c31180110015 0x174000401185d2 0x4ec33988c51282) (w 0x51401980210012 0x188c0058011001a 0x620882e90036 0x1c4ff83c90655)))))) (q (q (q (w 0x440198001016a 0x6c311800b028a 0x601d82e9001a 0x11dc01a80130109) (w 0xba400680050002 0x202000c2e90006 0x682001c7d103e2 0x2624174806900ee)) (q (w 0x1a40018001006e 0xba400080730356 0x1f43f740038076 0xc000807300d2) (w 0xc34000c03b05d2 0x3c18780008007 0x6 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h61 h87 h88 h95 h103 h107 h117 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u87 Z1167 87),Z2344,Z3911⟩,⟨(R u88 Z387 88),Z1398,Z2690,Z4004⟩,⟨Z646,(R u88 Z1649 88),(R (R Z3120 u123 123) u128 128),(R Z4116 u107 107)⟩,⟨Z824,Z2076,Z3582,Z824⟩⟩,⟨⟨(R u1 Z101 1),(R u88 Z1234 88),Z2375,Z3932⟩,⟨(R u65 Z452 65),Z1437,(R Z2804 u117 117),Z4042⟩,⟨Z694,(R u98 Z1739 98),(R Z3224 u128 128),Z4134⟩,⟨(R u82 Z902 82),(R u98 Z2154 98),Z3718,(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1282,Z2488,Z3955⟩,⟨Z544,Z1482,Z2947,Z4062⟩,⟨(R Z775 u95 95),(R u98 Z1829 98),Z3341,(R Z4153 u117 117)⟩,⟨Z963,Z2262,Z3799,Z963⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),(R u55 Z2613 55),(R Z3976 u117 117)⟩,⟨Z610,Z1532,Z3004,(R Z4081 u107 107)⟩,⟨Z807,(R u98 Z1936 98),Z3467,Z807⟩,⟨(R Z1074 u117 117),Z2307,Z3866,(R Z1074 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u88 (R u87 Z1212 87) 88),Z2358,Z3916⟩,⟨(R u1 Z414 1),(R Z1420 u32 32),Z2699,Z4010⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),(R u127 Z3153 127),(R Z4120 u107 107)⟩,⟨Z829,(R Z2112 u107 107),Z3596,Z829⟩⟩,⟨⟨(R u65 Z126 65),Z1259,(R u127 (R u103 Z2416 103) 127),Z3936⟩,⟨Z486,Z1441,(R u63 (R u55 Z2817 55) 63),Z4048⟩,⟨Z720,Z1746,(R Z3229 u128 128),Z4138⟩,⟨(R u82 Z909 82),(R (R Z2191 u47 47) u59 59),Z3733,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1296 18),(R Z2539 u117 117),Z3959⟩,⟨(R Z560 u107 107),(R Z1496 u95 95),(R Z2961 u123 123),(R Z4066 u32 32)⟩,⟨Z779,(R Z1850 u104 104),Z3432,(R Z4158 u117 117)⟩,⟨(R u82 Z998 82),Z2268,Z3835,(R u82 Z998 82)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1364 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z3980⟩,⟨Z615,Z1536,Z3013,Z4090⟩,⟨Z811,(R u98 Z1950 98),Z3496,Z811⟩,⟨(R u18 Z1094 18),Z2324,Z3875,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u88 (R u87 Z1216 87) 88),Z2363,Z3921⟩,⟨(R u65 Z434 65),Z1425,Z2710,Z4015⟩,⟨Z657,(R u98 (R u65 Z1694 65) 98),(R u127 Z3166 127),Z4124⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2126 34),Z3637,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1265,(R u127 (R u103 Z2428 103) 127),Z3942⟩,⟨Z513,Z1447,(R u88 Z2898 88),(R Z4054 u107 107)⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1796 u107 107),Z3318,(R Z4144 u117 117)⟩,⟨Z917,Z2223,Z3756,Z917⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),(R u34 (R u18 Z2561 18) 34),Z3965⟩,⟨Z565,Z1507,Z2968,(R Z4071 u32 32)⟩,⟨Z786,(R u103 Z1882 103),Z3445,Z4162⟩,⟨(R u82 Z1011 82),(R Z2273 u107 107),Z3849,(R u82 Z1011 82)⟩⟩,⟨⟨(R u87 Z340 87),Z1370,(R (R Z2646 u119 119) u123 123),(R Z3987 u32 32)⟩,⟨Z622,Z1541,Z3087,Z4095⟩,⟨Z815,(R (R (R u103 Z2008 103) u104 104) u119 119),Z3553,Z815⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2329,Z3897,(R u88 (R u82 Z1113 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u88 Z1223 88),Z2368,Z3927⟩,⟨(R u65 Z446 65),Z1430,Z2793,Z4037⟩,⟨Z663,(R u98 Z1731 98),(R (R Z3200 u61 61) u64 64),(R Z4128 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2145 98),Z3651,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1273,(R Z2484 u128 128),Z3948⟩,⟨Z531,(R (R Z1473 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z4058⟩,⟨Z757,(R u40 (R u34 Z1812 34) 40),Z3328,Z4149⟩,⟨Z952,Z2230,Z3762,Z952⟩⟩,⟨⟨Z244,(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),Z3971⟩,⟨Z597,Z1527,Z2995,(R Z4075 u32 32)⟩,⟨Z795,(R u34 Z1910 34),Z3460,Z4166⟩,⟨(R u87 Z1051 87),(R (R Z2299 u47 47) u61 61),Z3860,(R u87 Z1051 87)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z1390 u95 95) u123 123),Z2679,(R Z3996 u107 107)⟩,⟨Z633,Z1551,Z3112,Z4100⟩,⟨Z820,(R u40 Z2031 40),Z3574,Z820⟩,⟨(R u82 Z1121 82),Z2333,(R Z3903 u32 32),(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2345,Z3912⟩,⟨(R Z401 u104 104),Z1403,Z2691,Z4006⟩,⟨Z647,(R (R Z1655 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),(R Z4117 u107 107)⟩,⟨Z825,Z2080,Z3589,Z825⟩⟩,⟨⟨(R u1 Z104 1),Z1235,Z2376,Z3933⟩,⟨Z455,Z1438,Z2805,Z4043⟩,⟨Z695,(R u98 Z1740 98),(R Z3225 u128 128),Z4135⟩,⟨(R u82 Z903 82),(R u98 Z2157 98),Z3719,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1283,Z2499,(R Z3956 u117 117)⟩,⟨Z546,Z1493,Z2956,Z4063⟩,⟨(R Z776 u95 95),(R u98 Z1839 98),Z3385,Z4154⟩,⟨Z967,Z2265,Z3816,Z967⟩⟩,⟨⟨Z300,Z1337,Z2623,Z3977⟩,⟨Z612,Z1533,Z3007,(R Z4082 u107 107)⟩,⟨Z808,(R u98 Z1937 98),Z3488,Z808⟩,⟨(R u18 Z1081 18),Z2308,Z3868,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u88 (R u87 Z1213 87) 88),Z2359,Z3917⟩,⟨(R u1 Z423 1),Z1421,(R u55 Z2703 55),Z4012⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),(R u127 Z3154 127),(R Z4121 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2119 34),Z3613,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1260,(R u127 Z2418 127),Z3938⟩,⟨Z491,Z1443,Z2859,Z4049⟩,⟨Z722,(R Z1769 u39 39),(R u127 Z3255 127),Z4139⟩,⟨(R u82 Z910 82),(R (R Z2193 u47 47) u59 59),Z3735,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),Z3960⟩,⟨(R Z561 u107 107),(R Z1497 u95 95),(R Z2964 u123 123),(R (R Z4068 u32 32) u107 107)⟩,⟨Z781,Z1852,Z3434,(R Z4159 u117 117)⟩,⟨(R u82 Z1000 82),Z2269,Z3840,(R u82 Z1000 82)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z1366 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z3984⟩,⟨Z616,Z1538,Z3015,Z4092⟩,⟨Z812,(R u103 Z2002 103),Z3505,Z812⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2325,Z3881,(R u88 (R u82 Z1103 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u88 (R u87 Z1217 87) 88),Z2364,Z3923⟩,⟨(R u65 Z440 65),Z1426,(R u55 Z2713 55),Z4016⟩,⟨Z658,(R u98 (R u65 Z1695 65) 98),(R Z3175 u117 117),Z4125⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2131 34),Z3639,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z159,Z1267,Z2435,Z3944⟩,⟨Z518,(R (R Z1469 u31 31) u61 61),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4055⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 (R u34 Z1800 34) 40),Z3321,Z4145⟩,⟨(R Z940 u23 23),Z2224,Z3758,(R Z940 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1308 18),(R u98 (R u82 Z2577 82) 98),(R Z3966 u32 32)⟩,⟨Z569,Z1508,Z2989,(R Z4072 u32 32)⟩,⟨Z788,(R u103 Z1893 103),Z3452,Z4163⟩,⟨(R u82 Z1012 82),Z2276,Z3854,(R u82 Z1012 82)⟩⟩,⟨⟨(R u103 Z341 103),Z1375,Z2647,(R Z3988 u32 32)⟩,⟨Z628,Z1542,(R (R Z3092 u59 59) u64 64),Z4096⟩,⟨Z816,(R (R (R u103 Z2009 103) u104 104) u119 119),Z3560,Z816⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2330,Z3899,(R u88 (R u82 Z1114 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u88 Z1225 88),Z2369,(R Z3929 u107 107)⟩,⟨(R u65 Z447 65),Z1432,Z2794,(R Z4039 u107 107)⟩,⟨Z664,(R u98 Z1735 98),(R (R Z3201 u61 61) u64 64),Z4129⟩,⟨(R u18 Z894 18),(R u98 Z2148 98),Z3661,(R u18 Z894 18)⟩⟩,⟨⟨Z194,Z1274,(R (R Z2485 u104 104) u128 128),(R Z3950 u107 107)⟩,⟨Z539,Z1478,(R (R Z2934 u59 59) u61 61),Z4059⟩,⟨Z761,(R u34 Z1815 34),Z3333,Z4150⟩,⟨(R u87 Z960 87),Z2233,Z3763,(R u87 Z960 87)⟩⟩,⟨⟨Z262,(R u82 Z1325 82),Z2594,Z3972⟩,⟨Z598,Z1528,Z2998,(R Z4076 u32 32)⟩,⟨Z804,(R u40 (R u34 Z1916 34) 40),Z3462,Z4167⟩,⟨(R u87 Z1052 87),(R (R Z2300 u47 47) u61 61),Z3861,(R u87 Z1052 87)⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R (R Z1392 u95 95) u123 123),Z2680,Z3997⟩,⟨Z634,Z1552,Z3117,Z4102⟩,⟨Z821,Z2064,Z3575,Z821⟩,⟨(R u88 (R u87 Z1156 87) 88),Z2339,Z3905,(R u88 (R u87 Z1156 87) 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u88 (R u87 Z1210 87) 88),Z2356,(R Z3913 u117 117)⟩,⟨(R u1 Z408 1),Z1404,Z2696,(R Z4008 u117 117)⟩,⟨Z648,(R u34 (R u1 Z1663 1) 34),(R Z3123 u128 128),(R Z4118 u107 107)⟩,⟨Z827,Z2097,Z3591,Z827⟩⟩,⟨⟨(R u65 Z115 65),Z1248,Z2377,Z3934⟩,⟨Z459,Z1439,(R u63 (R u55 Z2808 55) 63),(R Z4045 u117 117)⟩,⟨Z713,(R u98 Z1742 98),(R Z3226 u128 128),(R Z4136 u117 117)⟩,⟨(R u82 Z906 82),(R u98 Z2158 98),Z3722,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1285,Z2511,Z3957⟩,⟨Z550,(R Z1494 u95 95),(R Z2959 u123 123),Z4064⟩,⟨Z777,(R u98 Z1840 98),Z3412,Z4156⟩,⟨(R u18 Z972 18),Z2266,Z3823,(R u18 Z972 18)⟩⟩,⟨⟨Z305,Z1341,Z2624,Z3978⟩,⟨Z613,Z1534,Z3010,Z4084⟩,⟨Z809,(R u98 Z1938 98),Z3489,Z809⟩,⟨(R u18 Z1082 18),Z2315,Z3873,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u88 (R u87 Z1214 87) 88),Z2361,Z3918⟩,⟨(R u1 Z424 1),Z1423,(R u55 Z2704 55),Z4013⟩,⟨Z654,(R u98 (R u65 Z1689 65) 98),(R u127 Z3162 127),(R Z4122 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2122 34),Z3620,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1262,(R u127 (R u103 Z2422 103) 127),Z3939⟩,⟨Z497,Z1445,(R u55 (R u40 Z2862 40) 55),(R Z4050 u32 32)⟩,⟨Z723,(R u103 Z1778 103),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4140⟩,⟨(R u82 Z914 82),(R (R Z2195 u47 47) u59 59),Z3739,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z3962⟩,⟨(R Z562 u107 107),(R Z1499 u95 95),Z2965,(R Z4069 u32 32)⟩,⟨Z782,(R Z1875 u39 39),Z3437,(R Z4160 u117 117)⟩,⟨(R u88 (R u82 Z1007 82) 88),(R Z2270 u107 107),Z3841,(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z1367 u31 31) u59 59),(R Z2643 u119 119),Z3985⟩,⟨Z618,Z1539,Z3016,(R Z4093 u117 117)⟩,⟨Z813,(R (R (R u103 Z2005 103) u104 104) u119 119),Z3521,Z813⟩,⟨(R u82 Z1107 82),Z2326,Z3895,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u88 (R u87 Z1218 87) 88),Z2365,Z3924⟩,⟨(R u65 Z441 65),Z1427,Z2755,Z4034⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u64 64),Z4126⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2135 34),Z3641,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z185,Z1268,(R (R Z2458 u47 47) u64 64),Z3945⟩,⟨Z519,(R (R Z1470 u31 31) u61 61),Z2912,Z4056⟩,⟨(R (R Z749 u31 31) u47 47),(R u40 (R u34 Z1810 34) 40),Z3325,Z4146⟩,⟨(R u87 Z948 87),Z2228,Z3759,(R u87 Z948 87)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),Z3968⟩,⟨Z588,Z1509,Z2990,(R Z4073 u32 32)⟩,⟨Z790,(R Z1903 u117 117),Z3456,Z4164⟩,⟨Z1023,Z2285,Z3858,Z1023⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z1381,Z2670,Z3992⟩,⟨Z630,Z1545,(R (R Z3094 u59 59) u64 64),Z4098⟩,⟨Z817,(R (R u103 Z2010 103) u119 119),Z3561,Z817⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2331,Z3901,(R u88 (R u82 Z1115 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 Z1226 88),Z2370,Z3930⟩,⟨(R u65 Z449 65),Z1433,Z2799,Z4040⟩,⟨Z666,(R u98 Z1736 98),Z3220,Z4131⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2151 98),Z3670,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1277,(R (R Z2486 u104 104) u128 128),Z3951⟩,⟨Z541,Z1479,(R (R Z2935 u59 59) u61 61),(R Z4060 u117 117)⟩,⟨(R Z773 u95 95),(R u98 Z1827 98),Z3337,Z4151⟩,⟨(R u87 Z961 87),Z2242,Z3764,(R u87 Z961 87)⟩⟩,⟨⟨Z275,(R u82 Z1328 82),(R u55 Z2600 55),Z3974⟩,⟨Z604,Z1529,Z3001,(R Z4077 u32 32)⟩,⟨Z805,(R u40 (R u34 Z1917 34) 40),Z3463,Z805⟩,⟨Z1057,(R (R Z2302 u47 47) u61 61),Z3863,Z1057⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),(R (R Z1393 u95 95) u123 123),Z2681,Z3998⟩,⟨Z643,(R u88 Z1643 88),(R (R Z3118 u123 123) u128 128),(R Z4114 u107 107)⟩,⟨Z822,Z2065,Z3578,Z822⟩,⟨(R u88 (R u87 Z1158 87) 88),Z2342,Z3908,(R u88 (R u87 Z1158 87) 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u88 (R u87 Z1211 87) 88),Z2357,Z3914⟩,⟨(R u1 Z411 1),Z1414,Z2697,Z4009⟩,⟨Z650,(R u34 (R u1 Z1666 1) 34),(R u127 Z3151 127),(R (R Z4119 u107 107) u117 117)⟩,⟨Z828,(R Z2111 u107 107),Z3595,Z828⟩⟩,⟨⟨(R u65 Z125 65),Z1251,(R u127 Z2411 127),(R Z3935 u117 117)⟩,⟨(R Z484 u2 2),Z1440,(R u63 (R u55 Z2811 55) 63),Z4046⟩,⟨Z718,(R u98 (R Z1745 u66 66) 98),(R Z3227 u128 128),Z4137⟩,⟨(R u82 Z907 82),(R u98 Z2160 98),Z3724,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1286,(R Z2537 u117 117),Z3958⟩,⟨Z555,(R Z1495 u95 95),(R Z2960 u123 123),(R Z4065 u32 32)⟩,⟨Z778,(R u98 Z1841 98),Z3417,Z4157⟩,⟨(R u88 (R u82 Z997 82) 88),Z2267,Z3833,(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R (R Z1363 u31 31) u59 59),Z2630,Z3979⟩,⟨Z614,Z1535,Z3012,Z4086⟩,⟨Z810,(R u98 Z1948 98),Z3491,Z810⟩,⟨(R u18 Z1083 18),Z2320,Z3874,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u88 (R u87 Z1215 87) 88),Z2362,Z3919⟩,⟨(R u1 Z426 1),Z1424,Z2706,Z4014⟩,⟨Z656,(R u98 (R u65 Z1692 65) 98),(R u127 Z3163 127),(R Z4123 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2125 34),Z3632,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1264,(R u127 Z2424 127),Z3940⟩,⟨Z512,Z1446,(R u55 (R u40 Z2865 40) 55),Z4052⟩,⟨Z724,(R u103 Z1791 103),Z3317,Z4142⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2196 u47 47) u59 59),Z3741,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3964⟩,⟨(R Z563 u107 107),Z1500,Z2966,(R Z4070 u32 32)⟩,⟨Z784,(R u103 Z1880 103),Z3439,(R Z4161 u117 117)⟩,⟨(R u88 (R u82 Z1009 82) 88),(R Z2271 u107 107),Z3848,(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z1369,(R (R Z2645 u119 119) u123 123),Z3986⟩,⟨Z621,Z1540,Z3071,(R Z4094 u117 117)⟩,⟨Z814,(R (R (R u103 Z2007 103) u104 104) u119 119),Z3525,Z814⟩,⟨(R u82 Z1109 82),Z2328,Z3896,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u88 Z1222 88),Z2367,(R Z3925 u32 32)⟩,⟨(R u65 Z443 65),Z1429,Z2776,(R Z4035 u32 32)⟩,⟨Z660,(R u98 Z1730 98),(R (R Z3199 u61 61) u64 64),Z4127⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2137 34),Z3642,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1271,(R (R Z2482 u104 104) u128 128),(R Z3946 u32 32)⟩,⟨Z522,(R (R Z1471 u31 31) u61 61),Z2922,Z4057⟩,⟨(R (R Z750 u31 31) u47 47),(R u40 (R u34 Z1811 34) 40),Z3327,Z4148⟩,⟨(R u87 Z950 87),Z2229,Z3760,(R u87 Z950 87)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),(R u98 (R u82 Z2586 82) 98),(R Z3970 u107 107)⟩,⟨Z590,Z1510,Z2992,(R (R Z4074 u32 32) u117 117)⟩,⟨Z792,(R u40 (R u34 Z1906 34) 40),Z3458,Z4165⟩,⟨(R Z1046 u23 23),(R (R Z2297 u47 47) u61 61),Z3859,(R Z1046 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z1389 u95 95) u123 123),Z2678,(R Z3995 u107 107)⟩,⟨Z632,Z1546,(R (R Z3096 u59 59) u64 64),Z4099⟩,⟨Z819,(R u40 Z2026 40),Z3572,Z819⟩,⟨(R u82 Z1120 82),Z2332,Z3902,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u88 Z1228 88),Z2374,Z3931⟩,⟨(R u65 Z450 65),Z1436,(R Z2802 u117 117),Z4041⟩,⟨Z671,(R u98 Z1737 98),Z3223,Z4132⟩,⟨(R u82 Z901 82),(R u98 Z2152 98),Z3716,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1280,(R (R Z2487 u104 104) u128 128),Z3952⟩,⟨Z543,Z1480,(R (R Z2938 u59 59) u61 61),Z4061⟩,⟨(R Z774 u95 95),(R u98 Z1828 98),Z3339,Z4152⟩,⟨(R u87 Z962 87),Z2261,Z3765,(R u87 Z962 87)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),(R u55 Z2606 55),Z3975⟩,⟨Z608,Z1530,Z3003,(R Z4078 u32 32)⟩,⟨Z806,(R u40 (R u34 Z1918 34) 40),Z3465,Z806⟩,⟨(R u87 Z1063 87),Z2303,Z3864,(R u87 Z1063 87)⟩⟩,⟨⟨Z384,Z1394,Z2682,Z4000⟩,⟨Z645,(R u88 Z1646 88),(R (R Z3119 u123 123) u128 128),(R Z4115 u107 107)⟩,⟨Z823,Z2067,Z3579,Z823⟩,⟨(R u88 (R u87 Z1161 87) 88),Z2343,Z3909,(R u88 (R u87 Z1161 87) 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
