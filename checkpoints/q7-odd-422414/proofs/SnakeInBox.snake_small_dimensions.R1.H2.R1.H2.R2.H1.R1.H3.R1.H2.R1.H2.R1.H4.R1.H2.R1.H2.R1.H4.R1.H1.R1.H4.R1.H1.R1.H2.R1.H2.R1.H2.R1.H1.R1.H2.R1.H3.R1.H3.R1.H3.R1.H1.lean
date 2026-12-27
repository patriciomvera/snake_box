import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 7181017131) (lf 1089990970954113170) (lf 3473723)) (node (lf 5301854223) (lf 133603213615283) (lf 1679517) (lf 3342701)) (node (lf 118209782161559) (lf 12684992669) (lf 130307900334283) (lf 113260167282716)) (node (lf 720663361889681550) (lf 7315529805) (lf 16712106216) (lf 133053390143546))) (node (node (lf 9597689991) (lf 7315234859) (lf 48934106587159) (lf 3162439)) (node (lf 7674566190327676371080) (lf 16443154611) (lf 1585318751787155488) (lf 3187075)) (node (lf 972865490711134356) (lf 827469) (lf 15906726061) (lf 119857371365406)) (node (lf 88521357631633) (lf 12322848423038629232654) (lf 3293443) (lf 133054732320846))) (node (node (lf 1138699) (lf 2886000655) (lf 5973401685) (lf 3408215)) (node (lf 12013756563) (lf 335897) (lf 57731273252903) (lf 102264245534736)) (node (lf 50031738707979) (lf 117661570228358) (lf 132506722107568) (lf 14630469667)) (node (lf 1417379) (lf 7583965201) (lf 3359007) (lf 15704342629))) (node (node (lf 112709673787531) (lf 97318323159184) (lf 119311374647448) (lf 3539297)) (node (lf 30238650327059) (lf 103916399648939) (lf 66527500754985) (lf 10201096216)) (node (lf 10537361557) (lf 99740291179273090748661770) (lf 13724904574675183108148) (lf 117659958689846)) (node (lf 819747502366670982) (lf 63228026183699) (lf 3309867) (lf 819747502366670982)))) (node (node (node (lf 1335431) (lf 7181000715) (lf 7852466261) (lf 3309885)) (node (lf 87420906365063) (lf 8929043885775664726162) (lf 778319) (lf 3482023)) (node (lf 118209782210711) (lf 1499295) (lf 129758144315562) (lf 126454307012636)) (node (lf 2214846489) (lf 15906480331) (lf 136905574121688) (lf 14630469699))) (node (node (lf 11208351879) (lf 7315365933) (lf 12617996333166656897046) (lf 3162443)) (node (lf 7674638256168252833928) (lf 3691405351) (lf 106994141352965631956762658) (lf 3383707)) (node (lf 1269787) (lf 1736908) (lf 1080994218401956012) (lf 131951999451166)) (node (lf 1335331) (lf 114363102478478) (lf 3482023) (lf 126458199326806))) (node (node (lf 2885902347) (lf 166029074677774) (lf 66526426882073) (lf 3178841)) (node (lf 10182981059645284720658) (lf 1531963) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 102814874558611) (lf 5973286983) (lf 1666395641519816754) (lf 15436374118)) (node (lf 1482925) (lf 132505178595473) (lf 3490079) (lf 128658296356966))) (node (node (lf 112711552868493) (lf 63225610018867) (lf 1558297154224275530) (lf 3359079)) (node (lf 47830836371463) (lf 4094124085) (lf 132506789404841) (lf 10201374744)) (node (lf 1302559) (lf 113813212455051) (lf 136905641320629) (lf 128655075131446)) (node (lf 401449) (lf 120410953392339) (lf 3457327) (lf 401449)))) (node (node (node (lf 89070240874630) (lf 129205167038635) (lf 16443416787) (lf 3506497)) (node (lf 113810124955783) (lf 4094074931) (lf 6376087583) (lf 3391859)) (node (lf 7896026202252887867526) (lf 401441) (lf 62129722712141) (lf 136349911810076)) (node (lf 2214830105) (lf 1941709) (lf 1941693) (lf 16241279043))) (node (node (lf 13356032135) (lf 12685025453) (lf 119311441748119) (lf 3359055)) (node (lf 3422740499) (lf 12282388631) (lf 133056343859362) (lf 3506559)) (node (lf 50029859676187) (lf 56630151012359) (lf 1657386792527921200) (lf 12215148598)) (node (lf 811043) (lf 5436465229) (lf 3162383) (lf 136353804124246))) (node (node (lf 11476787339) (lf 401425) (lf 5973286937) (lf 3473755)) (node (lf 117108525703317) (lf 32439015923739) (lf 127558852821190) (lf 133050571571216)) (node (lf 102815008776331) (lf 7047159881) (lf 134706483585203) (lf 16107462768)) (node (lf 6912548903) (lf 1728595) (lf 3227941) (lf 131957099724906))) (node (node (lf 43432789811215) (lf 63225878470707) (lf 14698569931) (lf 3178857)) (node (lf 87421443301523) (lf 4094009373) (lf 136355080093864) (lf 133051108442136)) (node (lf 10551960966121102983182) (lf 129206509461643) (lf 16712114357) (lf 12482797626)) (node (lf 11342766217) (lf 133604958691475) (lf 3277107) (lf 11342766217)))) (node (node (node (lf 4764852231) (lf 1053944578863022218) (lf 14564368533) (lf 3195205)) (node (lf 88520417992841) (lf 958517) (lf 5973352481) (lf 3342709)) (node (lf 5972893717) (lf 680003) (lf 16175177963) (lf 102265185058846)) (node (lf 2214797329) (lf 44535523139599) (lf 3187075) (lf 13825253454))) (node (node (lf 92919001325703) (lf 8707709976289488486540) (lf 118761685926038) (lf 3162451)) (node (lf 5570453523) (lf 450585) (lf 893029) (lf 86871082516496)) (node (lf 32437673615371) (lf 127008023109831) (lf 132507057856689) (lf 13825064995)) (node (lf 1859747) (lf 7583965263) (lf 3277079) (lf 131956025983066))) (node (node (lf 13624500363) (lf 7583703081) (lf 119311441764505) (lf 3375457)) (node (lf 17044108140551) (lf 1414163272302936090) (lf 1908841) (lf 10200834072)) (node (lf 8043618171440365453450) (lf 58829979639883) (lf 133605831098546) (lf 16644333688)) (node (lf 88859811120682653817520134) (lf 63227623530515) (lf 3162407) (lf 136355548954736))) (node (node (lf 5301723147) (lf 92487031301390908245950482) (lf 1794253) (lf 3391851)) (node (lf 100615985504407) (lf 103916399599773) (lf 1630362445917470794) (lf 10940022812)) (node (lf 10805829783) (lf 1053962173263995018) (lf 8121032793) (lf 12483076154)) (node (lf 15637749897) (lf 133605361344659) (lf 3211577) (lf 15637749897))))) (node (node (node (node (lf 9518817198302440800262) (lf 58827831877675) (lf 1744981) (lf 3506491)) (node (lf 81605370651179753903570950) (lf 133602945163411) (lf 119860996178076) (lf 3285391)) (node (lf 118208171532435) (lf 851282596235411612) (lf 130307900137643) (lf 117658213859356)) (node (lf 1318945) (lf 5436448781) (lf 16712106200) (lf 136351925076026))) (node (node (lf 11208302727) (lf 4094042157) (lf 48934106488855) (lf 3211591)) (node (lf 7674638247921714299016) (lf 16443154581) (lf 1859683) (lf 3219847)) (node (lf 972861642219094152) (lf 827477) (lf 16175177933) (lf 10604027934)) (node (lf 88521357598865) (lf 114912858300615) (lf 3326211) (lf 136353267253326))) (node (node (lf 1812062219) (lf 166029477363750) (lf 5973401673) (lf 3424599)) (node (lf 14161240211) (lf 991273) (lf 1612345848116297798) (lf 9664225296)) (node (lf 87421711769747) (lf 126457663250566) (lf 1990771) (lf 14631067738)) (node (lf 1482915) (lf 101553901283135817486237712) (lf 3408159) (lf 16107044965))) (node (node (lf 112710479093899) (lf 131953275011240) (lf 136354006204568) (lf 3162467)) (node (lf 47830836371475) (lf 12550758555) (lf 108807751456828358694338600) (lf 113259898847256)) (node (lf 10537361549) (lf 99740291233316286277107722) (lf 13724918087123332661300) (lf 119858981978166)) (node (lf 1384489) (lf 102157552558725185994768402) (lf 3359023) (lf 1384489)))) (node (node (node (lf 1204363) (lf 58827831861259) (lf 5973385237) (lf 3350935)) (node (lf 113809185431687) (lf 8929061900174174208146) (lf 778271) (lf 3506545)) (node (lf 118209782145159) (lf 12483739806) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 2214846489) (lf 13758980237) (lf 2007277) (lf 15435874371))) (node (node (lf 13355835527) (lf 11879686315) (lf 12617996333166656798742) (lf 3244363)) (node (lf 1204243) (lf 3691405335) (lf 106994141370980030466244642) (lf 3408255)) (node (lf 17044376608787) (lf 1630279) (lf 1974385) (lf 133051511095326)) (node (lf 319523) (lf 114363102445710) (lf 3514795) (lf 128657222615126))) (node (node (lf 5033385995) (lf 1450033) (lf 8120901717) (lf 3211609)) (node (lf 86321931657363) (lf 33539064487979) (lf 128108608643271) (lf 126453501706256)) (node (lf 102814874558603) (lf 7047028807) (lf 1666395641519685682) (lf 15704342563)) (node (lf 98967590600866) (lf 132505178579089) (lf 3522847) (lf 131956831289446))) (node (node (lf 112711552966797) (lf 63225878454323) (lf 1558297154224275482) (lf 3424615)) (node (lf 47832447049751) (lf 4094124077) (lf 136904835915945) (lf 126454038577176)) (node (lf 18144022454287) (lf 129207314784459) (lf 16443662549) (lf 131953610063926)) (node (lf 7046832169) (lf 133605092925651) (lf 3506479) (lf 7046832169)))) (node (node (node (lf 1105927) (lf 129204227498123) (lf 14295916693) (lf 3522881)) (node (lf 711647915559436422) (lf 7852171315) (lf 6376054863) (lf 3424627)) (node (lf 7896026205551422750854) (lf 175925887369248) (lf 62129722712109) (lf 10603487262)) (node (lf 2214830097) (lf 1679501) (lf 16376496316) (lf 16643981379))) (node (node (lf 7305658333200028598407) (lf 11879686285) (lf 119311441649815) (lf 3457359)) (node (lf 5570224147) (lf 100617260679318) (lf 133056612294818) (lf 3539327)) (node (lf 50031738724379) (lf 56630687883271) (lf 1657386792527724592) (lf 12482723875)) (node (lf 1368227) (lf 62127843434573) (lf 3211535) (lf 14630559834))) (node (node (lf 13624270987) (lf 925745) (lf 8120901657) (lf 3490139)) (node (lf 954862087519248530) (lf 11584825526706189451290) (lf 127558852821158) (lf 136349106503696)) (node (lf 120407194820747) (lf 1663051) (lf 134156727894226) (lf 16241279011)) (node (lf 3691307015) (lf 50033618231379) (lf 3260709) (lf 133056611369066))) (node (node (lf 5301739535) (lf 63225610002451) (lf 120410617757850) (lf 3309929)) (node (lf 100615582834835) (lf 11658617006051033448476) (lf 136355549880488) (lf 136349643374616)) (node (lf 10551960966121102950414) (lf 129207314768011) (lf 1117027414004367540) (lf 113262180548666)) (node (lf 15637749927) (lf 133605361377491) (lf 3309875) (lf 15637749927)))) (node (node (node (lf 2617434119) (lf 1417261) (lf 2007253) (lf 3227973)) (node (lf 97316511015049) (lf 7852236853) (lf 193520355442768) (lf 3252619)) (node (lf 84122774184073) (lf 811075) (lf 132507057873101) (lf 10603749406)) (node (lf 270361) (lf 12322848423588720623686) (lf 3195139) (lf 126457662455886))) (node (node (lf 92919001391241) (lf 3288686631) (lf 118761685827734) (lf 3277139)) (node (lf 14161191059) (lf 991287) (lf 958565) (lf 9663963152)) (node (lf 50029859659787) (lf 118211393151111) (lf 132506990739664) (lf 13825761358)) (node (lf 368681) (lf 5436465169) (lf 3375389) (lf 133055537627226))) (node (node (lf 7453250302387237781643) (lf 7583703057) (lf 136903762043033) (lf 3473761)) (node (lf 30238650343447) (lf 1414162721943142426) (lf 66528037642343) (lf 10939990040)) (node (lf 1286173) (lf 50033081278475) (lf 2007157) (lf 102266795671606)) (node (lf 127005875314855) (lf 63228026216531) (lf 3211559) (lf 136355683172466))) (node (node (lf 2080497671) (lf 92487031319405306755432466) (lf 14698520733) (lf 3457387)) (node (lf 118208171548823) (lf 12685107373) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 10805829775) (lf 1679437) (lf 1693419988130267224) (lf 126456320278586)) (node (lf 1044931881915957384) (lf 981902380739747986) (lf 3309881) (lf 1044931881915957384))))) (node (node (node (node (lf 1138823) (lf 3959775243) (lf 5973385299) (lf 3522875)) (node (lf 87420906365067) (lf 133603213598867) (lf 778331) (lf 3375473)) (node (lf 118209782145171) (lf 1532087) (lf 129758144512202) (lf 119857237147676)) (node (lf 2214846493) (lf 14027432139) (lf 136905574121688) (lf 13825065027))) (node (node (lf 13355786375) (lf 3288702989) (lf 47834326425623) (lf 3293511)) (node (lf 7674638256168252850316) (lf 1098981675319574676) (lf 63229100089443) (lf 3416479)) (node (lf 972865490711134344) (lf 11953940565911115726914) (lf 16175177901) (lf 126454441230366)) (node (lf 88521223381137) (lf 114363102478534) (lf 3350935) (lf 119861129461846))) (node (node (lf 2885804043) (lf 166029477363726) (lf 8120901719) (lf 3473751)) (node (lf 14161436819) (lf 991257) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 87421711769739) (lf 126458200121478) (lf 63228563054643) (lf 1335397)) (node (lf 1417385) (lf 132505178595533) (lf 3440927) (lf 16241279077))) (node (node (lf 95118293082253) (lf 1466419) (lf 1794139) (lf 3309923)) (node (lf 47832446984211) (lf 846779546229620890) (lf 108807751488355205353373736) (lf 117657945423896)) (node (lf 12684861589) (lf 120410416455883) (lf 16712114419) (lf 12214640694)) (node (lf 3288670247) (lf 102158438002440724053245970) (lf 3408175) (lf 3288670247)))) (node (node (node (lf 1335435) (lf 90068884532266470469812234) (lf 14564368595) (lf 3375425)) (node (lf 113810124972175) (lf 1482805) (lf 6376087639) (lf 3539313)) (node (lf 6715326495144419672198) (lf 499761) (lf 129207784521898) (lf 131951865233436)) (node (lf 2214846481) (lf 1712333) (lf 16443613373) (lf 15704342595))) (node (node (lf 11208417415) (lf 12684992683) (lf 12617996332616565440534) (lf 3293515)) (node (lf 5570207763) (lf 3691307031) (lf 133606435250403) (lf 3441023)) (node (lf 17044376608779) (lf 56630687948871) (lf 62129722695729) (lf 136350046027806)) (node (lf 352291) (lf 113813011087502) (lf 3547567) (lf 131955757547606))) (node (node (lf 13624254603) (lf 401453) (lf 5973385241) (lf 3359067)) (node (lf 117108257235091) (lf 33539064487963) (lf 128108608643239) (lf 128652524994576)) (node (lf 102815008776339) (lf 5973352521) (lf 1666395090623021106) (lf 15704809578)) (node (lf 1368103) (lf 114912791199888) (lf 3178789) (lf 133056342933606))) (node (node (lf 1171471) (lf 63225475784723) (lf 1558297154224209946) (lf 3457383)) (node (lf 47832446984199) (lf 4094124061) (lf 136905372803241) (lf 128653061865496)) (node (lf 17044242358287) (lf 129207314800843) (lf 16443662517) (lf 133053121708086)) (node (lf 860201) (lf 118211795902611) (lf 3522863) (lf 860201)))) (node (node (node (lf 1543626759) (lf 129205167022219) (lf 1777877) (lf 3547567)) (node (lf 1187857) (lf 499765) (lf 6376054815) (lf 3277173)) (node (lf 1253401) (lf 581699) (lf 13429720636300764741676) (lf 10940039198)) (node (lf 2214830097) (lf 1695823) (lf 3129438) (lf 117661569302606))) (node (node (lf 84122371432583) (lf 15906250925) (lf 118211661586583) (lf 3490127)) (node (lf 3422773267) (lf 450613) (lf 827491) (lf 83572547584016)) (node (lf 32437673615379) (lf 98530627489893313900199942) (lf 1657386792259289136) (lf 12483584058)) (node (lf 1400995) (lf 5436465225) (lf 3277077) (lf 126458467762266))) (node (node (lf 11476885643) (lf 7583703057) (lf 103972048106303450790821912) (lf 3539291)) (node (lf 1237015) (lf 1414163272303001642) (lf 127558852591782) (lf 85772107743256)) (node (lf 120409073868947) (lf 50033081294923) (lf 134156727894194) (lf 16241680498)) (node (lf 6912663591) (lf 63227757764691) (lf 3309861) (lf 136355146301546))) (node (node (lf 2080497675) (lf 63225878437907) (lf 1794261) (lf 3342697)) (node (lf 118207768879251) (lf 103916399665309) (lf 1925227) (lf 86871887822876)) (node (lf 10551960965571011592206) (lf 1053962173398221003) (lf 2039929) (lf 117660227125306)) (node (lf 11879653513) (lf 120410953375891) (lf 3424567) (lf 11879653513)))) (node (node (node (lf 4764917767) (lf 3288703019) (lf 16443416725) (lf 3293509)) (node (lf 114908697059465) (lf 12685058227) (lf 193520355442720) (lf 3375481)) (node (lf 720660063086346376) (lf 630857) (lf 132507057873069) (lf 113260301500446)) (node (lf 270353) (lf 12322848423588720623630) (lf 3227907) (lf 128656685744206))) (node (node (lf 92368641532038) (lf 3288686607) (lf 118211594469526) (lf 3342675)) (node (lf 12013723795) (lf 434201) (lf 1892455) (lf 10939924496)) (node (lf 50031738740763) (lf 127007486173319) (lf 132506990739632) (lf 14362001443)) (node (lf 10773348927599370633250) (lf 7583965261) (lf 3490077) (lf 136354072559706))) (node (node (lf 86321394720907) (lf 132503030833297) (lf 136903762026649) (lf 3490145)) (node (lf 47830836387863) (lf 12685107379) (lf 62129454243913) (lf 100065759117336)) (node (lf 10478020867438799962132) (lf 58829979607051) (lf 66528306159701) (lf 12214362166)) (node (lf 127004935774343) (lf 50033618214931) (lf 3162411) (lf 127004935774343))) (node (node (lf 43432789794823) (lf 133602945179827) (lf 1794205) (lf 3178861)) (node (lf 100615582834823) (lf 12685107357) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 10671579287) (lf 5436448843) (lf 136905641238745) (lf 128655343566906)) (node (lf 1400875) (lf 1089988771796639890) (lf 3359035) (lf 1400875))))) (node (node (node (node (lf 1204359) (lf 7181131819) (lf 7852433491) (lf 3277117)) (node (lf 113809185431691) (lf 6863008549520194945170) (lf 778327) (lf 3457393)) (node (lf 118208171532423) (lf 1532063) (lf 129758144512170) (lf 10469810204)) (node (lf 2214846493) (lf 1679563) (lf 16712007896) (lf 14362001475))) (node (node (lf 10134610055) (lf 7315267629) (lf 12617996333166656897094) (lf 3342663)) (node (lf 7674638256168252850312) (lf 1499191) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 972865490711117960) (lf 1745101) (lf 132507057627309) (lf 128653464518686)) (node (lf 88521290514584) (lf 936862535504150670) (lf 3449251) (lf 14362124374))) (node (node (lf 5033287691) (lf 166029477330958) (lf 5973401625) (lf 3490135)) (node (lf 7748434236364146507923) (lf 11511308763640348606488) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 120407194837147) (lf 5436416071) (lf 1666395641519816786) (lf 15435874339)) (node (lf 1482921) (lf 114912858316945) (lf 3473695) (lf 16643981413))) (node (node (lf 112710479126669) (lf 32439284441139) (lf 50033349713947) (lf 3342691)) (node (lf 30238650327047) (lf 1548349) (lf 136905372803303) (lf 119856968712216)) (node (lf 6936696433977169445004) (lf 129206509478091) (lf 136905641320661) (lf 126456051843126)) (node (lf 335911) (lf 102158438020455122562727954) (lf 3440943) (lf 335911)))) (node (node (node (lf 1335443) (lf 102815948431499) (lf 1745107) (lf 3473729)) (node (lf 113810124955787) (lf 434227) (lf 6376087631) (lf 3359091)) (node (lf 7895918115861830975622) (lf 499745) (lf 1941613) (lf 133051376877596)) (node (lf 270367) (lf 15906513101) (lf 2007229) (lf 16107044931))) (node (node (lf 13355901063) (lf 15906218155) (lf 119311441748167) (lf 3342667)) (node (lf 1812127763) (lf 1396146124410372118) (lf 128658297348258) (lf 3473791)) (node (lf 32437673631771) (lf 47834057990151) (lf 1657386792527921232) (lf 12214255651)) (node (lf 417827) (lf 1712209) (lf 3383707) (lf 133055269191766))) (node (node (lf 10403045515) (lf 401449) (lf 8120901705) (lf 3391835)) (node (lf 99516339658901) (lf 33539064422427) (lf 128108608413863) (lf 131951059927056)) (node (lf 120407194820755) (lf 7047094345) (lf 134706483716275) (lf 16107044899)) (node (lf 3691323431) (lf 131955422757008) (lf 3195173) (lf 136354877866086))) (node (node (lf 2080514063) (lf 32439284424723) (lf 12765570287405265141786) (lf 3539303)) (node (lf 84023517546404981246148614) (lf 4094074909) (lf 131957033582760) (lf 131951596797976)) (node (lf 10551960966121102983190) (lf 120410416439435) (lf 16712114389) (lf 136351656640566)) (node (lf 11879653543) (lf 133605361361107) (lf 3162419) (lf 11879653543)))) (node (node (node (lf 2617368583) (lf 837764100167843978) (lf 16443449557) (lf 3178821)) (node (lf 79724190736521) (lf 434197) (lf 6375989279) (lf 3309941)) (node (lf 5972893719) (lf 614467) (lf 13429734148748914294828) (lf 100066161770526)) (node (lf 270365) (lf 44535523139655) (lf 3162371) (lf 119860592590926))) (node (node (lf 92918464454791) (lf 15906349229) (lf 118761685926086) (lf 3178833)) (node (lf 5570256915) (lf 450601) (lf 860261) (lf 85771570872336)) (node (lf 50029859659795) (lf 98531217785703672605851654) (lf 132507057856721) (lf 1335363)) (node (lf 1466531) (lf 62127843434569) (lf 3211543) (lf 128657491050586))) (node (node (lf 13624369291) (lf 7583703085) (lf 136903762043093) (lf 3318163)) (node (lf 17044108140563) (lf 1414163272303001626) (lf 127008761233574) (lf 86871619387416)) (node (lf 120409073868939) (lf 58829174317131) (lf 134156727763122) (lf 16643981347)) (node (lf 6912532487) (lf 63228026200147) (lf 3326245) (lf 133057014022256))) (node (node (lf 43432789794827) (lf 92484965266054652776169490) (lf 14698586269) (lf 3359083)) (node (lf 87421443301511) (lf 12685107381) (lf 59930564976683) (lf 10469269532)) (node (lf 10805829787) (lf 981897982156300426) (lf 8121131113) (lf 119859250413626)) (node (lf 15637815465) (lf 133605092909203) (lf 3522871) (lf 15637815465)))) (node (node (node (lf 4765048839) (lf 4094009387) (lf 1761367) (lf 3342661)) (node (lf 6493974569610265067656) (lf 12148170901) (lf 193520355377184) (lf 3449251)) (node (lf 7969714099905612644488) (lf 696397) (lf 15906726093) (lf 117658348077086)) (node (lf 88521357631641) (lf 12322848423588720590862) (lf 3260675) (lf 131955220676686))) (node (node (lf 92369178402950) (lf 3288653839) (lf 1777753) (lf 3359063)) (node (lf 14161207443) (lf 991285) (lf 57731273482279) (lf 100065222246416)) (node (lf 50031738707987) (lf 127008023044231) (lf 132506990543024) (lf 14362632278)) (node (lf 1384611) (lf 7583965257) (lf 3522845) (lf 15435874405))) (node (node (lf 95117487743115) (lf 132503030800529) (lf 136354006221012) (lf 3514795)) (node (lf 47832447000599) (lf 12685107371) (lf 62129454243881) (lf 102264782405656)) (node (lf 10478020867438799962124) (lf 99739700883462732043010058) (lf 66528306159669) (lf 113261912113206)) (node (lf 127005875298439) (lf 63227757748243) (lf 3244331) (lf 127005875298439))) (node (node (lf 5301723143) (lf 102816485367955) (lf 1745053) (lf 3244397)) (node (lf 118207768879239) (lf 12685058205) (lf 1630361895557480490) (lf 10469531676)) (node (lf 10671546511) (lf 7315497035) (lf 136905574121688) (lf 131953878499386)) (node (lf 3959791659) (lf 1089990970819895442) (lf 3391803) (lf 3959791659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe6a3eec4b90a29 0x1f861dc87df8912 0x1f8e18a831b0985 0x1f960d581b10989) (w 0x18342e0c6a90b81 0x19ac34f85e68fcf 0x1fae22986ea8fd3 0x1bba3f6c6a90c19)) (q (w 0x5ba3f7c7d908a6 0x12140c787f1827a 0x1fce3de872d0f06 0xea23fac0510125) (w 0x16b430947f7878e 0x19ac34f85c48c27 0x1fae3f587ce8ff3 0x178a3fdc4ad09a1))) (q (q (w 0x122c25047fd8d52 0x170432c47ff831e 0x1652401c1731003 0x19622d7c5af0d4e) (w 0x1aa435348058d52 0x1284403c5950cb2 0x17f635485fc9013 0x202e3e583c10d95)) (q (w 0x203639483c10d71 0x6f430e86570ba9 0x19b2408c325101f 0x204e264866d8b52) (w 0x13ca2f1c7ed0bc5 0x9c1d5481583e6 0x20661c28328902f 0x1aa4342481b8756)))) (q (q (q (w 0xca240fc6a7103b 0xda41944821878e 0x20962d685ca9047 0x1744413c69b0cfd) (w 0x186a414c1bd0a2a 0x14561928515104e 0x1652413c1d50485 0x16b4359482b8d62)) (q (w 0x171a2e5c5cb0b2a 0x1c32416c5e90d12 0xcac1d5482f85da 0xf040cc84a09063) (w 0x20d607f843a9067 0x20de24284870f49 0x63c41cc13d02e1 0x206e40d83ac9077))) (q (q (w 0x20f6242848b0e41 0x1c6441fc2070489 0x15e62bc85349083 0x210e32c86850942) (w 0x21160db82850021 0x211e3d283390f69 0x9e42e686a10bdd 0x207433445ef837a)) (q (w 0x20761e283288cd3 0x8bc2c948498686 0x146429d484b845a 0x20662068818909b) (w 0x155a427c45b0b0d 0x1cfc00848518aca 0x215632f865c90a7 0xc4c24f88578c22))))) (q (q (q (q (w 0x18ce344863290b3 0x17ac31ac65f0c69 0x169e2d385f490b7 0x19322fac801093d) (w 0x16ac301464d8d52 0x217e35285fe90bb 0x4242ec85d0ca5 0x1cd400847438e86)) (q (w 0x16d434185d28e6b 0xe92064c0c9037a 0x1ab42ca45b58672 0x218622c83288d5b) (w 0x1e5a42bc8570625 0x17a2431c743011e 0x1a7c32148658b52 0x10ac2e2c5c50c87))) (q (q (w 0x18fe354863e90cf 0x1a3629a85ad0d19 0x1aba398c7310021 0x17a62ca85e90d12) (w 0x16b42f64869848e 0x21b615d87b090d7 0x11e4194486f8ec2 0x1d84222876e90e3)) (q (w 0x21d631f865890e7 0x160a2e4c5ab0b91 0x1a8c2e7487788b6 0x127a2fcc1bd0bf2) (w 0x72a2d5c5ab0cba 0x185c192473f8e7e 0x6f42d285d690f3 0xc9414b880e8b4b)))) (q (q (q (w 0x203e2b285828baf 0x10e243dc4870ee9 0x15942aa487d87ea 0x2206256850690ff) (w 0x18c632c86a90c61 0x1904441c6a50c9d 0x221631985c68c83 0x221e3d684e70f51)) (q (w 0x24a444c5230a7d 0x222e1d583a500a6 0x1a9a446c3db0f69 0x1fb62ca83130fda) (w 0x223e3bd82ed0e11 0x224638782ed0f01 0x1f1c2fcc5f9058d 0x1cee39d80109127))) (q (q (w 0x5ca44ac4a50e4d 0x10e244bc247105a 0x1c2244cc45907da 0x226e3bd8725025e) (w 0x5ca358c65f0d61 0xe141e7489d8b96 0x1a1a1e7c3ab075a 0x8dc28445a98b52)) (q (w 0x1aa433b4687845a 0x227e19e83aa8cef 0x1a3a349c69f0d25 0xcec019468f8d52) (w 0x1d8c0ea87b48067 0x22861d783aa8d53 0x1734451c6a10b2d 0x824452c1bd0006)))))) (q (q (q (q (q (w 0x1a9434848a78402 0x22a6125853e8d23 0x1f52455c2070491 0x178c18948ad8576) (w 0x165c00145e3848a 0xbc1d545978b32 0x22be1a283ac8b33 0x17962ff86a50bc9)) (q (w 0x17fe15c82bb0de5 0x1e82458c2070f05 0x12243af48b38912 0x22de24487a2916b) (w 0x22e624284890f2d 0x1b922d6c5ad0c09 0x75426446058572 0x12c60dc84b09177))) (q (q (w 0x143245ec36d0759 0x1e5245fc05100a6 0x20dc1b688c1890e 0x95429a48c38912) (w 0x146428348c58782 0x2326138854c918f 0x2302465c47510e1 0x1a2433d48c18912)) (q (w 0x1a2613882d68cf7 0x13fa33cc6a50cf1 0x68c36348cd894a 0x23462d682d4919f) (w 0xe54048848510c5 0x143c27c48639172 0x2356242877691a7 0x1eda46bc4850f69)))) (q (q (q (w 0xaec45b48d9890a 0x185c3508638916f 0x18a635086288c73 0x236e12982510d9d) (w 0x131a335c69f0cd5 0xeb234fc2430fd2 0x105419447e98672 0x237e1c6843911bb)) (q (w 0x13c240cc8190875 0x13c629d853f03ee 0xca2470c33b0879 0xe3446f88e3881e) (w 0x239626c858691bf 0x19a629a8669098d 0x912473c67b09f9 0x1a342f648e990ca))) (q (q (w 0x1a3636d80108bdb 0xc9400188a30c2d 0x99c13788a48c2f 0x6fe0df80108db7) (w 0x228e3d281330e05 0x1a2a42bc8570939 0xfcc21c468b8cbe 0x20d6430883491d7)) (q (w 0xfbc476c41b0aa5 0x23be1b683a487df 0x11ca478c06f0d7d 0x3740b748f3870e) (w 0x1a942e148f5892a 0x201e403849c8d4b 0x11a447bc8830d55 0xd6c30b48f98b2a))))) (q (q (q (q (w 0x12b42a948fb86aa 0x23fe273854091fb 0x185a327c6a50c9d 0x11b21eec3dd07a6) (w 0x128230bc3590262 0x4bc0b746a59002 0x37422388669003 0x8401f486791ea)) (q (w 0x10f2010c0a9014a 0x13c1d449018672 0x182c317405780ae 0x18be00183610b46) (w 0xd9c481c51f0a09 0x1976345865c920b 0x14ba345c6a502dd 0xed425046a58772))) (q (q (w 0x2426229849c920f 0x10ac2ca86b10c8d 0x172e2e587f08d63 0xc92355c6ab0b29) (w 0xac421c461f8c3e 0x14de29b857e9217 0x1a9e35388050935 0x1ac2323c65f0c8d)) (q (w 0x16b435946b181d6 0x24362ca82db100b 0x10e22fbc6150bed 0x201a487c437005e) (w 0xac1d249118336 0xd0c21b49138752 0x244c1a24915921e 0xee42994917874a)))) (q (q (q (w 0x246e28f83289233 0x165248ec0eb02dd 0x136c261481f903e 0x24862758586923f) (w 0x248e27581db09a5 0x24962b4827d0aa9 0xd0230dc61b0649 0x249e26884d30062)) (q (w 0x135a494c33d09ad 0x15fa40ac4d1102a 0x15942a9492b89ce 0x7f41a98508925b) (w 0x24c609e82da925f 0x11b2499c1f309dd 0x18741924935827a 0x1abe35785948c3b))) (q (q (w 0x165228ac2270a29 0x18c424f46a78d4e 0xc921cec071073a 0x11742c146318c72) (w 0x194e32f86528c73 0x130a402c8050b29 0x201416b493789b2 0x141402c8376900b)) (q (w 0x23dc23549398a0e 0xcb43f048f78b2a 0x24f619c84369277 0x5c249fc4e70a75) (w 0x6e4257407180e2 0xa2e0db828a895f 0x12ca0f0c1b303c1 0x6dc14444b38372))))))) (q (q (q (q (q (q (w 0x85e0da82168513 0x862143c1b7050d 0x218c41e4219836a 0x158625d856090c7) (w 0xd821b1c31706c5 0xc5c1af4361862e 0x8360d6820c86bf 0x1392271c4b709c5)) (q (w 0x12ec2b144e5896e 0x9ee0d7827a8ac7 0x9da13cc1af04f1 0x12e428b4277835e) (w 0xf9e18c83e68a2f 0xf921f1c31907c5 0x6ac0ec43e58632 0xcde18a833683b3))) (q (q (w 0x12a219ac3150669 0x6c425344a98362 0x12ae0d884aa894f 0x1fc244cc0f51131) (w 0x122c41d47f18922 0x17be0d785ee9077 0x18ba449c7571125 0x6b4453462f862e)) (q (w 0x23ee18b88fa914f 0xf72433c48b10cd 0x122c34543dd8632 0x16862d080028d17) (w 0xa2d1c5a30005 0x1674001459b8b36 0xe2cf80028b3b 0x6f22cfc5cd0379)))) (q (q (q (w 0x17440de45cd8b9e 0x17462e981bc8b9f 0xc920dec5d50379 0x1acc2ca43258c32) (w 0x16f632f85bc8b2b 0x198a2dfc6150b7d 0x1a8431045d38d42 0x16c635085b08bab)) (q (w 0x17722ecc6a10bb1 0x1a8c2cd45dd8d42 0x173635185cc8b37 0x1672192c6a30649) (w 0x1a6c2e7459d8d36 0x185634d861a8b9f 0x1742001c6830005 0x195c31245d18d06))) (q (q (w 0x186e32b862c8c33 0x18722d0c6570b41 0x182c2d1461d8cae 0x6ce0d980108b47) (w 0x420e1c1c30021 0x6a400841b98372 0x6d60da80108353 0x420dbc1b70021)) (q (w 0x1cdc00841c18382 0x18863a280108c17 0x42312c7150021 0x1d54008462d8e92) (w 0x197e3a880108caf 0x42331c6f90021 0x1d3400846838eb2 0x4635e80108d37))))) (q (q (q (q (w 0x72a004c0090395 0x3c0e5400d801a 0x72e18d84a8801f 0x12aa253c31b094d) (w 0x12d40e544a98636 0x129e25a84a68397 0x2472254c4b50951 0x62c43344ab892a)) (q (w 0x1a8e24a86b08d43 0xa1a358c32b0749 0x240db46b383be 0x16842f946bd801a) (w 0x1c5609884aa8df3 0x23b239bc52309e1 0x10442ac4745881e 0x22140b847498aaa))) (q (q (w 0x14c1bc474d8742 0x1d561d583a50ea3 0x3a43acc0e30b45 0xfac49e486782e6) (w 0x23b62d48532910b 0xfea48ec0bf07f5 0x128c2ac4941818a 0x18f62d1863c9287)) (q (w 0x251613283d10aad 0x250e13283d11285 0x251e41585c902dd 0xe824a4c3e111f5) (w 0x37c214494b8c66 0x253e28c8938929b 0x25462d18627066d 0x10f24a9c3d10871)))) (q (q (q (w 0xe1c28249558056 0x13e4110851692af 0x256e0cb885692b3 0x23e21f2c63107c9) (w 0xee4353463186b2 0x23e607d84388d4f 0x257623f84810651 0xffa4afc5a50d01)) (q (w 0x258621d8437017e 0x10ea4b1c4a30a91 0x12b4282496581f6 0x158614c856092cf) (w 0x25a62b583eb0aa5 0x15522b0c5610af5 0x168a4b5c27d0ada 0xe7c1cd8047002a))) (q (q (w 0x25b615582768737 0x15242a380b907c5 0x146c1b585048173 0xe2e1c580a087c7) (w 0x14ea4b7c5a50ce9 0xbb44ad458b8b16 0x25c61c3893892b7 0x10ea4b9c4ad12ce)) (q (w 0xa042aa4975867e 0x3544a949778ada 0x25ee1e8854a92f3 0x11de23d84770651) (w 0x152a4bec1070875 0x16ac415497f84ea 0x7824c0c3b90b57 0x260e26984d10062)))))) (q (q (q (q (q (w 0x10b24c2c43f0b05 0x14124c3c3df01c6 0x115c19449898a36 0x117622e83289317) (w 0x10544c6c38d0651 0x26462738586931f 0x240a4c9c5710b01 0x1a4c2a3490386d6)) (q (w 0xf4447c49958d5a 0x26662768586932f 0x142a4cdc03b0249 0xf5c4a4499d86a6) (w 0x252623c898a87af 0x15524cfc5250b25 0x167a4a0c5531282 0xd4c35849a18ba6))) (q (q (w 0x268e0fb84ee8d63 0x13424d2c55b0b01 0xd9c19449a78672 0x189c18e83369353) (w 0x12c05785a30c5e 0x109c234846b003a 0x8bc10b431d8852 0xcec40b843a8c4f)) (q (w 0x26ae2b78582902f 0x48a4a6c4471299 0x26b61a2802f004a 0xea218ec3db0639) (w 0xdc428689af80a2 0x26261b389889363 0x16924d9c0cd018d 0x5ca4dac25704b2)))) (q (q (q (w 0xebc42649b781d6 0x26ee14785ee9373 0x23724dec3530751 0xdc41d449bf870e) (w 0xfdc08284389383 0x27162b385529387 0x14ea3fbc3670fed 0xf1427385b50712)) (q (w 0x27261b383a4938f 0xeaa4e5c367122d 0x1d4619c85b50ea2 0xa1a4e6c32708bd) (w 0xe1c47149cf853a 0x18fc326831c93a3 0x9da18ec49d0cb2 0x187434b49d38be2))) (q (q (w 0x275e32e84a093ab 0x24a24ecc4e7134d 0x10341ff41df83be 0x10ec05f893c9253) (w 0xe3c19449db8672 0x277e275858093bb 0x14d24f0c3270a51 0xf6c21449e38cba)) (q (w 0x2596430896493cb 0x109a4f3c1430301 0x217416c49e987b6 0x27b62b8858293d7) (w 0x15fa4f7c3910b25 0x16b416c49f1931e 0xca41c8853a93e7 0x27de099846a93eb))))) (q (q (q (q (w 0x27e601680bf0365 0x8324fdc33b0875 0x3224fec59f0bba 0x4642058297015a) (w 0x57423581e9044a 0x16fc326831302be 0xbb433086590c26 0x3264cb846a815b)) (q (w 0x8941c1840b0bad 0x4660af815d03d2 0x1dba0aec1430e61 0x3ec36e415f858a) (w 0x8963b7887308a6 0x206a14bc4ad0a19 0xcec21d8383881a 0x5140ae440b91c2))) (q (q (w 0x16fe1ac876282bb 0x175e09a81390b45 0x265e126824f0b3d 0x27fe09b813b0b41) (w 0x6f2500c3cb1111 0x1cc2501c24d049e 0x1692502c00f001a 0x245024a078586)) (q (w 0x105c2068552940b 0x206a505c4ad1413 0x10341fd4a0d80da 0x21d643a87fe941f) (w 0x2472508c0470c5d 0xe141bc491d881a 0x11bc32084269427 0x15864ea85608c83)))) (q (q (q (w 0x8605481f90041 0x275604580870e61 0x5c250ac2310a7d 0x1bd250bc1310922) (w 0x24c1d44a19832a 0xcec04583a69437 0xcec04583aa943b 0x20f6465883c943f)) (q (w 0x21c2510c55b0b09 0x173c315487187d2 0x2896162872c9447 0x10ea513c3650651) (w 0x912514c43713f2 0x17b41234a2b90d6 0x28b6494843a8bdb 0x2632517c0bd036d))) (q (q (w 0xa1a518c473081e 0x15642a98a338542 0x284e50983aa946b 0x10f251bc8190755) (w 0x28ee1fa8a398686 0x237251ec21f1149 0x7cc0f04a3f91e6 0x1b9a0f0c4d109ae)) (q (w 0xeac1c289650572 0x116c37344d1875a 0x259615d82b90f7a 0x1d8c268817f0876) (w 0xe241d444d18612 0x1ef2520c84909e2 0x291622d8a438576 0x259618489650ec5)))))))) (q (q (q (q (q (q (q (w 0x1d0c06981450301 0x104405d82a310c6 0x1b9c07d88f90242 0xc243b182b90b06) (w 0x20dc4b284d10676 0xaec3de883d1172 0x34e41e83090ec6 0xc4a151c5e505b1)) (q (w 0x4822f2c2ed0326 0x103421d48638196 0x34a4b2c33b11c2 0x28fc21c40d3890a) (w 0x14343138504947f 0x291e1c883288c4f 0x1a32524c47d0e01 0x135a525c6e50206))) (q (q (w 0x11f43814a4d8672 0x81c2f18a4f85da 0x34a528c36d0f56 0x18143b040d39196) (w 0x295615c873094a7 0xaba52bca310751 0xae43714a598b4e 0x297619c81e094b7)) (q (w 0x297e0eb81d11149 0x298606981771079 0x298e2c983910905 0xea2532c50f0a11) (w 0xfa451388df91be 0x17742cf4a67947e 0xfd41b787308bbb 0xc2451f840b11be)))) (q (q (q (w 0x34c242876302f2 0x237e41e8a610612 0x90a534c6910a95 0x12143644a6b90d6) (w 0x29be24286e694db 0x20f4538c17901a5 0x1ef4472866894e7 0xf0415d832b148a)) (q (w 0x68c536848509a2 0x94c53382b914de 0x29cc46f80d303aa 0x299a268c83d14c2) (w 0x20f453080d302f2 0x19a6242876282f3 0xeac53988191201 0x5e446b83390fd2))) (q (q (w 0x28dc480417989a2 0x206a268c3390fd2 0x1ee240cc40d085e 0xae453748df890a) (w 0x237c1948a4108b6 0x19a4268840b02f2 0x20f440c843d0612 0x116422b85fe946f)) (q (w 0x20f41848669146e 0x92c26c869e946f 0x236429f853b040e 0x21241d483670712) (w 0x10ec195840f0652 0x235c0ea8a370872 0xc1c20588d509a2 0x237c41e83090cd2))))) (q (q (q (q (w 0x12d4452417982f2 0x29c40bc46698636 0xfa41944179907a 0x5e45398a668d3f) (w 0x68c52d417994c2 0x1b8a362c2510d8a 0x22dc15c858308b6 0x1a3e347854b0ab6)) (q (w 0xbb4371819f0e01 0x1a3c30683130572 0x12243b982710d8a 0xc2445a83070306) (w 0x28fc1f988b307a2 0x22e441e80d302ee 0x5ec41e8a7102f2 0x135a0bcc0d3107a))) (q (q (w 0x2942347c0290056 0x299429946c58306 0x7f410385a90f56 0xbb42f285e30c1e) (w 0x21ec362847d0e06 0x20dc46080d30306 0xf0412a848702f2 0x22ce183883c8d8b)) (q (w 0xebc29946c58d8a 0xea445bc50f116b 0x16a43d588c30a12 0x178c30781fd040e) (w 0x34c0c182ed0626 0x22e612981791182 0x1c0c45c83070ee9 0x1b14363808d0342)))) (q (q (q (w 0x5e446080d3107a 0x22dc48946c5890e 0x81c3d588c30a12 0x17f42d482d903fa) (w 0xbb4189860d0c1e 0x54c0a7870310a6 0x23040c18129028e 0x94c459887b106e)) (q (w 0x5e441e80d3090e 0x23044618a568c1f 0x181245bc179106e 0x1d841768703033e) (w 0x144c33448b98612 0x73c02180b504ce 0xb5427e84ff002e 0x17f433b824305b2))) (q (q (w 0x22e4189860d0ffa 0x295c1a983090ec2 0x1cf441b88c10306 0x183c45b87ab040e) (w 0x22cc43d86c500da 0x20f4069848704a6 0x121c3d6460f82f2 0x14f2362c60f02f2)) (q (w 0x143c125886d110e 0x13fc27e8313094a 0x18042fe867b0c1a 0x293c138818305aa) (w 0x233c30246018f5e 0x34c0c1831304a2 0x5e441e83090ec2 0x1ff61f783288c0b)))))) (q (q (q (q (q (w 0x183433b84ff0946 0x1eac10386010c0a 0x295c1a98365116e 0x21ec184876102f6) (w 0x1b144608177060e 0x34c0bc88370c1e 0xc1c43d8a4f107a 0x121c0bc8837107a)) (q (w 0x5de27384d281a7 0x1eda0bcc3870751 0x12942a4417b894a 0x142c17082868c03) (w 0x147c2c98387053a 0x160c504832885c3 0x15542a980c505c2 0xe2428642e18aca))) (q (q (w 0x20444e450b8a0e 0x183e07584288c0b 0x1dcc38e812f0e01 0x1ca4097870c8d8b) (w 0x94c29848378efe 0x21b64688594907b 0x21ee00680090cad 0x3c00680090e69)) (q (w 0x22de20783fe9167 0x3c004800d0c49 0x230620d85729173 0x12b426b48c38b26) (w 0x234625684d2919f 0x235617d85211185 0x141a46bc40f07f5 0x114c37348d98a42)))) (q (q (q (w 0x146429e48df8f7a 0xcac4a58650946f 0x15942c9465188d2 0x290625287669297) (w 0xd6e1ad835507b9 0x14a62c983910a51 0x291621c890f0219 0x1602527c41b1319)) (q (w 0xc042c94a519266 0x299619383cc94c3 0x299e043808b0c49 0x14c2536c3b9093d) (w 0x29c61298a6f89b6 0x25b614780b112d9 0x164a2eac5d50b3d 0x139c29e4a4f949e))) (q (q (w 0x28562928a148a7b 0x201a1e6c38d0799 0x2b6099849f015a 0x64c06988cb0e42) (w 0xebc39187130d72 0xbec38c83010dea 0x2b20c9c525149e 0x2b60cb87230e26)) (q (w 0xca405684750e41 0x1bd40c983cb01a6 0x293c17d83010e32 0x164a056c525075e) (w 0x160a0c9c57105ee 0x11942418a73882a 0x257439086f502b6 0x64c1c885711196))))) (q (q (q (q (w 0x263c2c5858082b7 0x56c45c84ed1332 0x162e28c859282b7 0x29d64cc89ed1171) (w 0xca429188a912b5 0x25744c784150dea 0x10fc0ad871901a6 0xd64236415b94ea)) (q (w 0x258400383429153 0x262c5074a7587fe 0x29e610384fa94ef 0x259a53dc6330fc1) (w 0x1d1253ec3670a3e 0x1d1653e8329095a 0x25ca53ec059042d 0x1ff253fc7450a06))) (q (q (w 0xdae2568a7f06d6 0x29fe1a0800707f5 0x1ff242dc85b048d 0x1ff6256836b0a16) (w 0xddc00289690681 0xdac28583290ffa 0x25a21b5c745095a 0xdac4b3891b095a)) (q (w 0xedc1d985608ffb 0x18fc2d4869d0a5e 0x1b5c22484270c8a 0x154c1e884130246) (w 0x282c28c856b0e52 0x94017891b0806 0x1c7c493834109b2 0x1c6c390848f0ffa)))) (q (q (q (w 0xcac25685430e46 0x143c39687450e3a 0x246a1d9c36b12ce 0x12b41b5896707de) (w 0x212c440436b8766 0x9f449188b90a42 0x12b42b282e10aaa 0x22e21b5c36b04fb)) (q (w 0x1410981e112d6 0x1fec25684d703e6 0xa0410b421386d6 0x22e41d9c56d0aaa) (w 0x12b426b81f3045e 0xede109836b0ff6 0x84c25681c90765 0xfbe35986248767))) (q (q (w 0xfbc003828303c1 0x2b429f43ef89ae 0xfbc2aa856509e6 0xecc45c822b0422) (w 0x135c0f98213076e 0x84e1b587fb095a 0x7cc13e851909e5 0x141c1b587fb09ae)) (q (w 0x1aba0f9c4ad0426 0x1bca109c4a51026 0x1b9213ec445088e 0x314145436b88a6) (w 0x15621d9c2a10aa2 0xdac3d843b787a2 0x40438f427d84fa 0x2f41588a3286d7))))))) (q (q (q (q (q (q (w 0x28241f584390aa6 0x7cc39542b18e92 0xc14184871883e7 0x63c0ce86b887df) (w 0x1dac1dc875e8893 0x154623f83288a5f 0x1d7a2b0c0cf024d 0x1d42d146458102)) (q (w 0x65c42c46b38c3e 0x11742b046f385da 0x1d16218891c8ac3 0x24d23fdc08d14cd) (w 0x3c35e47fd8922 0x183e24a860e8d7b 0x185a409c48d13c9 0x125c0384617891e))) (q (q (w 0x20e6248883880e3 0x26da42cc495130d 0x122c415491d892a 0x19a60d886688917) (w 0xf9246ac1c911a9 0x123432043e58632 0x24d60d58a5e8c83 0xc7224ac49510cd)) (q (w 0x121c4a6431d890a 0x123624689e890cf 0x256a4a6c48914d9 0x1224353495b890a) (w 0x18c624786308d4f 0xe7a4c3c2ed0fd9 0x121c19683bb00e6 0x25560138954890f)))) (q (q (q (w 0x13124dbc2291021 0xdb452b49e5894a 0x28ce19684c693d3 0x160252fc3430875) (w 0x15945284a678aca 0xcac1a9864094a3 0x13cc26946418752 0x141c53e850494db)) (q (w 0x2a064b784e294fb 0x24006800f0d05 0x141b888ae9507 0x2a1e1ac84fe950b) (w 0x151a1b5c36b0dad 0x23044cf454787b6 0x3400781b89183 0x3c0d9499f8012))) (q (q (w 0x181e2e886069513 0x168a545c3f30aa5 0x26d430f40d981b2 0x230c4f08572936b) (w 0x15bc53945738a52 0x29ce08086d693c3 0x11ca546c2550d71 0x18d41d04a8f86a6)) (q (w 0x41c5254a919056 0x3c3464a4b883e 0x1a6a549c009001a 0x2a56007800d0012) (w 0x2a5e00780090369 0x3c00680090e75 0x1e6c0ea875e8e77 0x2a6e09787049533))))) (q (q (q (q (w 0x260a54ec1711072 0x11742c44a9f89ce 0x2a8e25287b49543 0x2a6a552c3cb0651) (w 0x36c3724a9b827a 0x81c3b44aa781d6 0x64435a4aa98eb6 0x4f437a4195832a)) (q (w 0x3743b04aab8266 0x185a553caa70dba 0x243164aad9106 0x21ea557c00d001e) (w 0x29ac2ca487b801e 0x1dbc0ea87ce94d7 0x2ace1e485409563 0x200a55ac3f3147d))) (q (q (w 0x1d32401c94d0102 0x2041d0474d892e 0x11451e4ab7865a 0x236255cc2470486) (w 0x94c18948d98422 0x2af613782ae9577 0xa640de4abf815e 0x225a560c4bb03ce)) (q (w 0x7543e44ac38102 0x2b16123883f0ed2 0x29405081f504c5 0x2b1e05e843884c7) (w 0x1c0a564c32d073d 0x1bc0b84acb92ba 0x1bc38f4acd827a 0x2b4606985ae959f)))) (q (q (q (w 0x90c12380450419 0x241e227890695a7 0x90c122801703b1 0xbac1748a0695ab) (w 0x214a503c2530626 0x176456a4ad78292 0x1b41d545d98b3e 0x26f603689bc95ab)) (q (w 0xea256cc67b09f5 0x165a56dc08706de 0x139c2c04add8272 0x27ce4f9859495bf) (w 0x146c570c3670a11 0x15643a483fa95c7 0x2b9e073859695cb 0x28da1f2c3e508d5))) (q (q (w 0x112c30f4ae989d2 0x2bb606987ec95d7 0x101c2b14aef85da 0x158e06986aa880f) (w 0xb5a578c2d710be 0x156c4bd4af3825e 0x2bd6069859492f7 0x139257bc0810bc5)) (q (w 0x2be626284c90696 0x17dc1378abf1009 0x291c29f426f8b2a 0x9240b682ae948f) (w 0x2b7609a8adc957f 0x3845734afb8b3e 0x74c0e786da95cf 0x126a57ec1ff040a)))))) (q (q (q (q (q (w 0x81c4364aff889e 0x21fc3d5826510db 0x13142518b0185c2 0x7542b2858109b2) (w 0x2c0e3b086ad0cd6 0x94c26c8a370f59 0x7412384c70496 0x7fc0de85a1002a)) (q (w 0xb5415787ab040a 0x2c0c3d7827110da 0x17dc33582b7056a 0x1ab4137885f10d6) (w 0x1e9c3c386ab0b2a 0x1d840ea80d30e7a 0x1eb2137c77510de 0x143c12582530a7a))) (q (q (w 0x1eac10384fb0486 0x21ac58084a3095a 0x1ea435585950cf2 0x1eac28f88809603) (w 0x1b9443681fd08ba 0xae415482d5101e 0x2c043b086ab10be 0x22063ba80d30f52)) (q (w 0x1532580c56f1039 0x129c203c549080e 0x167c2d285d30d32 0x2c1615b82b51607) (w 0x1a44583c2d503fe 0x9c443686ab10be 0x1cf43d388810f5e 0x15d406987610eea)))) (q (q (q (w 0x2c2625682e09103 0x9be137888110dd 0x9bc440c2ed1595 0x157c2a4426f8eea) (w 0x129e33281bd094e 0x2c2e03d80750b41 0xa1a586c1ff0485 0xd3c2714b0f818a)) (q (w 0x88c11485330a62 0x2c4628c853e89c7 0x291a589caa70e3d 0x15452b4a47882a) (w 0x115258ac50d117e 0x1422192c3250c96 0xca2325c22b046a 0x149e552853f0a4e))) (q (q (w 0x1cfa58bc20705a9 0x26ea58cc25f04ba 0x26ee16c82d5016a 0x153258dc0650149) (w 0x232c1fd4b1d894a 0x203c2a98a090506 0x214a58fc5650aaa 0xb0c4144b2181e6)) (q (w 0x268e4d18a669647 0xc0a592c3af0b55 0x12b44b54b2792ba 0xb64497846c92d7) (w 0xc4c30685fd0c9a 0x1e94451870305da 0x146412588cb12ba 0x228c5928b109147))))) (q (q (q (q (w 0x2baa451c0d30eea 0x127450383bd077e 0x16bc30686591086 0x1e1c45187ad04a6) (w 0x34c3ba873d0f4e 0xc2438f48a38f62 0x1dd44c38aca925f 0x93418689ba940f)) (q (w 0x257e4af85169597 0x7ea575c37f0a2d 0x2acc26a8341006e 0x24ba01bc4e903b6) (w 0x9bc3ba8703025e 0x1dd410382d912ba 0x34c2ca85ad1102 0xe9a0fdc7750f56))) (q (q (w 0x228c0fd4b2986a6 0x228e4d5832883f7 0x1b1c1e58b2b91ba 0x281c12582511622) (w 0x2c7e58f826e965b 0x16941bf86810a2d 0x19e41358a7909fe 0x1ebc25286ab10da)) (q (w 0x14ac39e87a7163e 0x9341278775040e 0x1eac2578881140e 0x2c7e3ba87a9165a) (w 0x1b1c29280370e7d 0x1fb412582510a7a 0x220413784e71326 0xde0698775163e)))) (q (q (q (w 0x1eb412980d3140d 0x101a01bc1fb006e 0x1fb20fdc2750d32 0x15c4294488184a6) (w 0x1aac33c84fe8a53 0x63c4974a07894a 0x2b7201bc26f006e 0x9240b8889d0036)) (q (w 0x219441585c90102 0x19d457c492f8d5e 0x2cb60408838963f 0x13f2597cb0b1405) (w 0xa8c41f49bd937a 0xaec37d42a3840e 0x9ee37c827a9663 0x1be60b9882d0491))) (q (q (w 0x1daa416c5a11405 0x10b2599ca0509da 0x9ea59ac3150632 0x165213dc1af016a) (w 0x10fc42b4a2b9456 0x181e30382f2966f 0x167a59cc32d1175 0x8c429e4b3b856a)) (q (w 0x108c1cf4237846e 0x20ac404889d0c6a 0x2cfe03d89fe967b 0x2d062c1841508c1) (w 0xf24276825f0a81 0x191632287169687 0x57e2ff815f0db9 0x107c55380df0dad))))))))) (q (q (q (q (q (q (q (q (w 0x2d1e0408172968b 0x250254bc00d152d 0x147c57049418aca 0x194c210846a95c3) (w 0x2d2e4d485049693 0x2d2a40fc81f0a69 0x754434491b9236 0xdf403d86b290d3)) (q (w 0x11b450b83e1080a 0x220c1a6882508d6 0x1aac2d58595100e 0x2d244a346b38262) (w 0x84a5a4c8071056 0x1afa5a5c1d5065a 0x9445a6c6d30576 0x23b42e34b4f8626))) (q (q (w 0x2466129891891db 0x197648c865d1299 0x2d461dc89e31299 0x16925a9c5970cf9) (w 0x209450b4b5585de 0x11a405b859696af 0x1fc03c839908da 0x2d6609e8b488733)) (q (w 0x216e0ea885b1591 0x2d6e3cb81330e01 0x28aa5aec5c90915 0x28ae5ae8171059e) (w 0x2d7e25d84b70af5 0xb625b0c2cf0489 0x18443018313047a 0x2d9615d871696c7)))) (q (q (q (w 0x3ac3b14b678e5a 0x97458d4b698f4a 0xf1c03380a09637 0xd2419b4b6b88ba) (w 0x220c1be846c96db 0x2b5a5b7c6ab0b56 0x34422f4ad78296 0x2dce09e875a96e3)) (q (w 0x1f525bac0cf0239 0x63c5154b779162 0x1f0c3c7882c9457 0x13a42a0482d84a6) (w 0x16de2db80ee96f3 0x24ba5bdc0cf0241 0x17244cb8171059e 0x2040c7848b1456))) (q (q (w 0x9c4402448b85d2 0x65c0ce86b6925f 0x2df625184c89457 0x2bfa5bfc0f30c49) (w 0xf5c2354aff876a 0x75451943d788da 0x2e0628c8a4e9467 0x1142d04b839622)) (q (w 0x2e1e17a873e970b 0x1e8a598cb310e21 0x2a0a5c4c75f0576 0x4825c5ca050576) (w 0xed44044b8d81a2 0x3c32f4b8f8886 0x1c025c8c00d0012 0xf6c2a64b93832e))))) (q (q (q (q (w 0x65c4c34b9584e2 0x1d043c48810930f 0x97436948118f66 0x4fc0a085a0972f) (w 0x24c610389309733 0x11ba5cdc523127d 0x2a5a5cec13b06ba 0x2e860fb8b9f8456)) (q (w 0x19525d1c1d513c9 0x195630b818716ae 0x1df43938acd0d99 0x2e962fa8a1696af) (w 0x2e9e0c3818d0d6d 0x1f42546ca8d0e51 0x1ae25d4c77f040e 0x1c6250ccba71432))) (q (q (w 0x2e925d3c7730102 0x2d5c3db4bab8772 0x2eb60cd86ee96af 0x2ebe0c7819b0dad) (w 0x1f2a5d8c447100d 0x114c3d14bb3865a 0x2045d54bb58dc6 0x1dfc59687b89757)) (q (w 0x2ee62298782976f 0x65436a81990d6d 0xa5c1178966832b 0x1ade5dc86de852f) (w 0x127c5da83b90fdd 0x66436b4bb5893a 0x62c35a4199831a 0x189a0ccc1990d72)))) (q (q (q (w 0x1af443f4bb986da 0x2ef628c8a7c9777 0x20225dfc8bf1509 0xe1c02d4bc18772) (w 0x16d41c4853e9787 0x4f436043898ea2 0x5cc0b7806f0d92 0x2f1619c88148ea3)) (q (w 0xce449e841112c1 0x2f2619c843a978f 0x2a225e5c2150a19 0x1e5a544c00d0012) (w 0x5bc0408ba7027a 0x1d142a94bcd82e6 0x1c425e7c565101e 0x1e8c3ec87bd1756))) (q (q (w 0x2f4619c881a9757 0x2f4e37e81310eed 0x207a462c4db1189 0x21b43ea481f89b6) (w 0x2c2c2f94bd58f06 0x2f6649a8a6a97af 0x200640087f10e09 0x1eb25edc4130245)) (q (w 0x1dd25eec6ef088e 0xfa5efc6df088e 0x3ec525403f83f2 0x2b060d58ac09497) (w 0x2b225a2c2a71689 0x12144fb4ac98926 0x2e762488b9c97c3 0x2b0a55bc493156d)))))) (q (q (q (q (q (w 0x12244834ac3892e 0x2a0625b8a80920f 0x2bf2460c1c91181 0x12e44af4afd835e) (w 0x200e244880292bf 0x1b6a0ddc1bb09c5 0x125c30244e3835e 0x124e2498b4a892f)) (q (w 0x2a42302c4851749 0x123c1cc46db891e 0x121624286b28733 0x22a2244c48915fd) (w 0x124456646b3891e 0x149e12e85268923 0xf5a302c1870c09 0x61c24243d7891e))) (q (q (w 0x25540158a2c830f 0x123e1178a96890b 0x1e1a454c1330e15 0x4cc3da4a2d966a) (w 0x11143ba4a918e12 0x274e00189d28eeb 0x193416b894513ed 0x10fc4a949458bfa)) (q (w 0x1b040378a1692a7 0x762566c7770dfa 0x17342f785db0002 0x12e453c4001835e) (w 0xa440f28001096a 0x24c416c82490446 0x19e44328207107e 0x4f42e185c710be)))) (q (q (q (w 0x88e420872683cb 0x170e39f84451505 0x17363ec84450f59 0x1c62420c7750f05) (w 0x7945964a83959a 0x94c1214acd8102 0x2c860808b2095ff 0x1b5a07cc0f916fd)) (q (w 0x114c35b88df0b96 0xc1418488cb100e 0x11144034b3581aa 0x2cd40808b4b806e) (w 0x275c29a4b35860a 0x2dfe04389c093af 0xb0c15f84b9136d 0x29c41de87e30fca))) (q (q (w 0x220434288430cd6 0x136c12985af0d5a 0x1f8e403844b089e 0x1f243298b630545) (w 0x25745bf846b111e 0xa8e3bd83af1016 0x202e12985af1085 0x202c1dc82a30f35)) (q (w 0x111401b843907a2 0x1ed409e8807087e 0x94c3f1877b0e4a 0xa8e1828b350612) (w 0x94c23e888f10ad 0xdc43884389017 0x1f8c405843f088a 0xa8e1828b350546))))) (q (q (q (q (w 0x63c184895d0de9 0xa8e1518871832e 0xc2dc8b5901dd 0x20e403d80751212) (w 0x16bc41586590b92 0x40443e40ef8b96 0x32c0d2811c8b73 0xc24077872490fb)) (q (w 0x1dec3c58747054e 0xda077c7b50156 0x10fc22287eb0b72 0x1f8c31680ef1016) (w 0x3be43882a3060a 0x10fc2228439006d 0xbac4168bd88547 0x24c416c82910162))) (q (q (w 0x1e3c3a787d11752 0x4f42ca85ad0f86 0x2c945bf45b98efe 0x1e7c03d86cf0b72) (w 0x2edc2e5883b0922 0x1724020877f0f72 0x8f44f947e39056 0x1c340b882ed130e)) (q (w 0x1ca43f1847d106e 0x1dfc41585c90612 0x1f8e07787cb060a 0x16e427a862f0ff9) (w 0x4f403d807516de 0x1ca45db85cb1076 0x1dfc3a787b90612 0x20ac32985c90156)))) (q (q (q (w 0x2c841fa82a28b73 0x201c22287ef0b9a 0xc143f1865f0b72 0x1ca22dcc0ef0f96) (w 0x3bc2dc818f0612 0x1adc3f888de81df 0x16e606a81010dae 0xdae06a894706d5)) (q (w 0x59a317c3eb0aad 0x63c37a47e3834a 0x63c38e47eb832e 0x202e0c787248fdf) (w 0x2e12416c18f0c49 0x8740b881bd002a 0x27cc2e482bf0586 0xbb44158947130e))) (q (q (w 0x261c4ae871090e3 0xc143ec82530f06 0x11f43de490981de 0x101414789b4936f) (w 0x201c5b78805077e 0x261c09985ab17c2 0x26d6415865305da 0x2c96097847d0e21)) (q (w 0x194c403895308d5 0x251c06a89539056 0x2d265a487b0966b 0x297e1ff840d14bd) (w 0x2d8e0d781b10a99 0x2c724d7c059135d 0xc145a54b1d87b6 0x2e9608485b8970b))))))) (q (q (q (q (q (q (w 0x114c5d288b70545 0x20ac2e48b85100e 0x28e245bc3050016 0x1cdc1944a3994be) (w 0x10ec5dbc84914bf 0x10fc2298ba517b3 0x20ac2e482b1100e 0xc1445b8b4b095e)) (q (w 0x21244d742b19212 0xfac1a183710a12 0xdc5d282a30876 0x172421f844508a6) (w 0x242428c882b100e 0xac618288b70562 0x16e41a1c89917b1 0x10fc22988410d6e))) (q (q (w 0x242439a8309100e 0x297a2dcc82b0b92 0x4f431286d71132 0xc242d58953075e) (w 0x11142298037174a 0x20ac2e485b9100e 0xac618282b11212 0x23022dcc81d14bd)) (q (w 0x1ade5de88c7045a 0x21260dc81b5118d 0x22de19383c514bd 0x28e4314839506bd) (w 0x112c2278ba510f2 0x1d0c020880708a6 0x13ec1bf882b0b92 0x1294355867909fe)))) (q (q (q (w 0x1eec35b87b7040e 0x12c43c487b30f6a 0x237a4a9c7771212 0x414403843f0686) (w 0xac45c2890912a6 0xfac5db42b1860a 0x114c5d282a30876 0x20ac2e48807087e)) (q (w 0xc1415889091696 0x231c1168bbc8547 0xa8e46582a28563 0xdaa1a1c81d0749) (w 0x66c35a436b858a 0x1acc38e46b5833a 0xf245bf48df8e4e 0x11fc5528a5e92a7))) (q (q (w 0xc243f584491212 0x65c33142a38546 0x28e623e87ea8cc7 0x2dda5a5c3c90755) (w 0x2e1612882450d6e 0x1f545bb83531199 0x1e8c35b83c90752 0x1244596806d0da6)) (q (w 0x19e418287831076 0x1ef441586ab0b92 0xc24396818f1212 0xa8c3ed84b10f9e) (w 0x2b6e1e48ada919b 0x152a5c2c06f1709 0x187c14c826b07aa 0x2e3c24a889306fa))))) (q (q (q (q (w 0x1d5c06e8ab7167a 0x1a4c31a87c70f26 0x17245a380810d5a 0x9ac49a42999056) (w 0x1e4c5bb8bd50492 0x1e0c2ca886b0f8e 0x1fb409a824d0d6e 0x1e8c040848b02e2)) (q (w 0x1e0c5c286d315b6 0x16542e4886b060a 0x1e4c3ab89091056 0xc24396818f0f8e) (w 0x12c43e786830082 0x10646682a30fb6 0x24c42378265076d 0xea425787d506a6))) (q (q (w 0x1b4c3d183c912a6 0x20ec2488b2d00da 0x16b41828783027a 0x20ac2ca85c90ca6) (w 0xc24396818f1212 0xa8c34187bd0082 0x5c45b087ec86fb 0x295c369806d04a2)) (q (w 0x20ac2e4836f15b6 0x14321dbc59510d6 0x8ec196837316fa 0x26ec3d881fd16ee) (w 0x3540f4824d156a 0x1e8c2458b470fda 0x172433585ad076e 0x1d5c41586ad0b2a)))) (q (q (q (w 0x150c0c787c70f26 0x1041be83050f06 0x1cb43e78909054e 0x10615186830612) (w 0xf241d488b706f1 0x1b4c03687a30d6e 0x1e0c5c2883b165a 0x16542e4886b060a)) (q (w 0x63c48487bd1056 0x10400583090e5a 0xe921b9c2a30962 0x2ddc5038353068a) (w 0xf243ed87cf0faa 0xede1fa8a3e86fb 0x2c5dc837d020a 0x28ec01b437d8962))) (q (q (w 0x4e40f4824d0532 0x125c0b887ed01aa 0xdf43d180810916 0xc143c18b850da6) (w 0x20ac2ca85c910d6 0x1e4c3ab8909054e 0xc24396818f0f8e 0x1f6c25887cf0082)) (q (w 0x2d2214cc3730546 0xdce3de813d031e 0x270c06384190b71 0x24241b983f7020a) (w 0xa6418287830506 0xa8c184872d0082 0xdf65ae8b2c86e7 0xc143c183730f46)))))) (q (q (q (q (q (w 0xc24396818f0f7a 0x41455a43738546 0xcb4592874c87ab 0x1e8c04083d50f62) (w 0x11cc257835306da 0xc141fc85590f06 0x1f3c14c828306e6 0xa8c184872d031e)) (q (w 0x28c447740418082 0x81c3e9429986da 0x25941ff88e086e7 0x1c24243d5800e) (w 0xfe62b5862e87eb 0x293220cc08f1381 0xce44ed8a290372 0x12165a28b1288e7))) (q (q (w 0x29b2245c2bb0ed5 0x25f2248c1b3037e 0x139c49344958676 0x5340a8865e8a97) (w 0xac013843a829b 0x34c09e846a8057 0x16560ce86cc82a3 0x1c82317c0b10bdd)) (q (w 0x63c393474d831e 0x20ee0cd86ec8fdb 0x2c5c27f894308d1 0x19342fe8359040e) (w 0x24aa2fec0d30cee 0x81c57b45698ad2 0x17a4124464d8496 0x22e22f4c0d303aa)))) (q (q (q (w 0x150429f84ed0a3a 0xeec2fa80708cef 0xe34444407181a6 0x4f44f581508beb) (w 0x224e1c687369113 0x23361c3864b0be9 0xc244a1c2bb0ec5 0x291c12588570e9a)) (q (w 0x254e06987bd087e 0x25f63cb83b90f71 0x27063d182c50dc5 0x34c31889f70e15) (w 0x276e06986ab1106 0x1c9c21c80d51001 0x2aac4ed86b307a2 0x20ac2e486ab1106))) (q (q (w 0x194c5f0480181a6 0x23e416c83d10c06 0x1e744e082ed040e 0x180e3cb8b5b0e02) (w 0xf444ed89870e09 0x17d4125815f11f2 0x23e40af49eb81a6 0xc244f58483081e)) (q (w 0x1b8a301c95d0c06 0x250c3de49119222 0x1e7c0cb89b493d7 0x1e1439c87970e02) (w 0x2ed2503c0d30f32 0x28a6069882b10aa 0x28a447c83d113b5 0x94c3794a29940e))))) (q (q (q (q (w 0x28a438287b90772 0x1c32379c0d3140e 0x10dc099832b0fc2 0x220c31a83d10d66) (w 0xd64355882b13b6 0x23e441d46b381a6 0x1ace4ed86b307a2 0x1acc3f0c1970e09)) (q (w 0x1c02359ca070de6 0x1aca379c79717c2 0x2cd2301c95d0c06 0x34c555871d0fde) (w 0x20063f588008d67 0x99440246b38d66 0x1934500848307f2 0xbb454d80710d92))) (q (q (w 0x1c143db8721032e 0x180c06986b30f2e 0x1fbc4da879e80e3 0x1e643c287390e02) (w 0x1ee2326c80101a6 0x1fac32687971302 0x2574069860300e2 0x32c07a811e80e3)) (q (w 0x251c05888048c07 0x193606982ed10e2 0x34c5ad80c91381 0x1cb41b58b668193) (w 0xf4421c80d50b96 0x107c355888308d6 0x120a1b5c0d31556 0x25cc256839112d2)))) (q (q (q (w 0x253452f870c8d67 0x220c42a80c913ee 0x120c1c686ab1056 0x34c48a83d1081e) (w 0x1c4359830913d6 0x1c8454d864c8193 0x1ecc3a087bd0e0a 0x2574064836b0f12)) (q (w 0x224c20784828193 0xdae28c8973122a 0x112c35285150a69 0x12241dc86a709b6) (w 0x1c1c37f870d0e12 0x194c4fb86f30e22 0x16bc41586590d0a 0x120c1bd87e101a6))) (q (q (w 0x1acc48a83d1081e 0x1c406484f506d6 0x32624587d880e3 0x1c6407895d00e1) (w 0x1af21b5ca4f09e1 0x156c2b6857b172e 0x13a426585530ab2 0x291c52f853b09b2)) (q (w 0x10f44c78415087e 0x2e4c4ed83bb07a2 0x201c42a869d0936 0xe4421f882b0b5e) (w 0x105423180fb0906 0x201c3f580d300e2 0x118e0698071087e 0x254a244c6b31125)))))))) (q (q (q (q (q (q (q (w 0x1224231870505da 0x1c420a898f0906 0x118c24088dc88c7 0x65c386446380e2) (w 0x34c4038b930d4e 0x1f44129895a8917 0x10fc24545158e16 0x154e03884630917)) (q (w 0x201c5d686a71221 0x1c443080d3087e 0x118e2a9848108c6 0xa741818231148d) (w 0xb2449f84af10fe 0xe441c6856514c6 0x1c423184150906 0x17f45ad82d88607))) (q (q (w 0x81c33086590b5a 0x2e4c1dc8bac8aa7 0x15ee069849d0936 0xc0c2bd85530a29) (w 0x298c173845b087e 0x1c42318565082a 0x145609989448607 0x92c241838d148d)) (q (w 0x10fc382819110ae 0x159420a8a6305ce 0x1c4231845b0dce 0x94c3dc455381a6) (w 0xb9c21f88570aa6 0x159420a8a630aa7 0x116c37387050322 0x34c03884630606)))) (q (q (q (w 0x60c42b430392ba 0x85c04280550302 0x1d14444815b04c2 0x7f414e855707a2) (w 0x1424343824b133e 0x213458884ed0a0a 0xb9c2b2843f0592 0x34c28a405581a6)) (q (w 0x94c0cd88568a2b 0x196428a86d50e1a 0x159421f80550af6 0x15606982e708b6) (w 0x1b9c38281910aa5 0xe441c3805508b6 0x10545318483071a 0x1c423183030aca))) (q (q (w 0x1aaa02ac95d01a6 0xeec1ce4071955a 0xc0e5638a448323 0x19420c8c0d30321) (w 0x34c21c843b07a2 0xeee1298b50873b 0x24520c8c18d0321 0x1daa231c40f082a)) (q (w 0x195228ac7cb03aa 0x154e3b98719174e 0x203c22d82b90dbd 0xaec3ad457b8eb6) (w 0x17f602a85af8f06 0x17f2326c2bb0f05 0x1cb22bdc0550af6 0x34c38887d500e2))))) (q (q (q (q (w 0x220c07083e480e3 0x251c5b7834d0896 0x34c2d588070d56 0x1e8c380871d0262) (w 0x150c20f87990f2e 0xf962bd83070fd6 0x15ec18382bb00e1 0x15ea038ca4307ca)) (q (w 0x20432a43e5860e 0x1d8c37d83070e2e 0x15ec038875f0ed2 0x17f618387ea80e3) (w 0x1cb2328c2bb0fb1 0x34c15d83071756 0xeee26d83ba8cab 0x19543b787670ed6))) (q (q (w 0x118c24184891712 0x17f403886b30af6 0x1cb2038c95d0af6 0x63c38b45fd831e) (w 0x23da2fec5fd0576 0x14641b5465581a6 0x236c0ca885686d7 0x1a962768a66832b)) (q (w 0x2a4a353c4eb14cd 0xbec17b8a050572 0x12bc16e887e8d57 0x278453186ab0d4e) (w 0x1a9e03885650af6 0x203a355c99f1775 0x1a9e03886a708b6 0x656069843f0329)))) (q (q (q (w 0x652379c4ed0a75 0x1bcc4d18a670042 0x160c22d83e5034e 0xbec1c68393133e) (w 0x120c173859105ee 0x15942bd846314c6 0x1c435382e10d66 0xc242a9402192ba)) (q (w 0x1df43bb80210dfa 0x82038c95d00aa 0x1dfa0cac071060a 0x118c24184890776) (w 0x65435981970ef6 0x15437e87830ee6 0x656010830512ba 0x92c5d381fd0bc5))) (q (q (w 0xe1c2fa83090a12 0x160c1298b36834f 0xb9c2c881a70efe 0x65c2318a630906) (w 0x1542b286fd0d66 0x34c0ca802100e2 0x86010830512ba 0x8448a846314e9)) (q (w 0x1c6069816e80ab 0x109a0b7c0d302e5 0x34c250417381a6 0x69e069849c832b) (w 0x5d20b8c0d302e1 0x34c419417581a6 0xf96069846c8777 0x11a2213c0d308d5)))))) (q (q (q (q (q (w 0x34c24f446381a6 0x11ae069849a88d3 0x10b2215c0d30855 0x34c214442d81a6) (w 0x11b6069846e8853 0xe7a237c0d31085 0x34c1d0439f81a6 0x1226069889c8743)) (q (w 0x201a24dc0d3112d 0x34c42b449d81a6 0x128606986ac893f 0x1aba2a9c0d31055) (w 0x34c1cd457b81a6 0x178e069890c8737 0x2022353c0d3128d 0x34c10946ad81a6))) (q (q (w 0x1abe06989948427 0x2a722d5c0d30b55 0x34c43646b381a6 0x1c160698a6a8de7) (w 0x21a23a2c0d316b1 0x34c42d480181a6 0x201e0698b6e900b 0x261a404c0d313e5)) (q (w 0x34c5d8482b81a6 0x210e06988809067 0x2d5a42bc0d3125d 0x34c37c485b81a6) (w 0x1d4606987508df3 0x28b2434c0d31799 0x34c4eb486d81a6 0xa8e06982a290e3)))) (q (q (q (w 0x3ba440c0d31211 0x34c5e040ef81a6 0x207e069881e9113 0x2d1a2e5c0d30b95) (w 0x34c020489381a6 0x34e323842a8083 0x121655384850e2d 0x147628e864b0a7d)) (q (w 0xca22e2c5c50859 0x2b3c36345f58bea 0x21c4c584728c97 0xf1e3f485b5078e) (w 0x11b21fac02707e9 0x15bc495489792f2 0x1134228861e913b 0x17943f38170889b))) (q (q (w 0x21c1d54451825e 0x227c1b786568bcb 0x196423447e78752 0x42c4fd489f877a) (w 0x2426040839e91ef 0x160c15983050765 0x24361d884688767 0x168a488c12f02e1)) (q (w 0x19640ca492f81ae 0x90a4a3c5c1128b 0x79c51e495383ce 0x91405780490036) (w 0x21ac0b78171048e 0x23fa4adc295104a 0x1f7211ac93f046a 0x7b454048ff840e))))) (q (q (q (q (w 0x26064a985d892e7 0x10e42c389330765 0x184c4ad83129267 0x24ce22d893292b7) (w 0x8142d082b50379 0x9140e781d303fe 0x21f24c3c86b048e 0x25743874995812e)) (q (w 0x2824dac1971347 0x270608d80d1154a 0x2a24ebc98f024d 0x2824edc11f131e) (w 0x209457a416382c6 0xe3e1c7850893c3 0x178a4f9c82502dd 0x94c24f49f7840e))) (q (q (w 0x28064da849c93f7 0x220c2364a07887e 0x284e50983ac9453 0x28b65e78949101d) (w 0x11b2518c3db0ca9 0x56c3964a3b87b6 0x28fe25287d4947b 0x145a327c64f08d9)) (q (w 0xe1c1bb4a4396a6 0xca449f89ca948b 0x9c43bf4a5f903a 0x1edc58b88a894d7) (w 0x29b6159830a9153 0x290a53ac67d0a2d 0x2452105c20b0406 0x293c29d492b9256)))) (q (q (q (w 0x2a0609887109487 0x13e229bc56f0a6d 0x19ac33c84c30d62 0x21ec25284a10ac6) (w 0x1af454a8aaf10fe 0x143c2928519133e 0x1ac62c384ed09b2 0xeac459806d107d)) (q (w 0x7541958b33060a 0x21ac33584c50986 0x129426c8af50942 0x267c35e887f10f6) (w 0x2a5c55788c70d36 0x267c007800d0012 0x92c2c384ed0a56 0x228a549c6b10a7e))) (q (q (w 0x2a5e04783a906d2 0x2194541883f10b5 0x154c2bd82e50b92 0xda423c805b00da) (w 0x2574224805710b7 0xa242c1856f0652 0x231c119825d0496 0x14fc115894b0962)) (q (w 0x1ac45498a15152e 0xc14145885a9507 0xca44ae844900ae 0x5c242dc94b0ade) (w 0x216c2c14a9d80de 0x8cc12e824b1506 0x8ac4a584b1118e 0x28540e08a970a7e))))))) (q (q (q (q (q (q (w 0x286a119c6b11526 0xca4184885b870e 0x286e00585930ade 0x2b143bd88010eb5) (w 0x15bc0bc83289507 0x2194541806d0b26 0x8cc50d824b0af6 0x252c25888c704ba)) (q (w 0x14fc549822b142a 0x216c19441798d62 0x5e42c9856f060e 0x14fc12e82330016) (w 0x5e63588a93142a 0xca4119c3871225 0x28540bc85930ade 0x12220bcc6b11526))) (q (q (w 0x27b40bc46b180da 0x216e1ed842c82f3 0x16aa0bcc99102f1 0x5e41e483af0892) (w 0x293c29b881c9437 0x14dc2c785828a6f 0xe1449c453782f2 0x74438249398a0a)) (q (w 0x13fc1bf895f049e 0x158c33c820714f2 0x231a541c54904d6 0x1a4c5414a938422) (w 0x129439c87730942 0x23343ce83050f42 0x86c3cd852b0652 0x156c4cc89ed0e76)))) (q (q (q (w 0x26442c185650ade 0x2394262473b8a6e 0x1284335879b1532 0x2a0e29b873b1322) (w 0x2a0a54bc3af0b55 0x1e6c40787a1094a 0x2912541c9910a6e 0x146428280591196)) (q (w 0x2a0c3ce8a45918e 0xe1c1944a838a6e 0x2a0c40784b0954f 0x16a42bd4a839322) (w 0x15ec2d48578955b 0x2ad6323842c8af3 0x18d40ba84250741 0x29a6534856282eb))) (q (q (w 0xf9255bc3c90a7d 0xc1c38f4ac586a6 0x15ea563c18f006e 0xc1c01b48e791ce) (w 0xe407e811c959f 0x2bde22e886e8073 0x10fc0d34b1380ce 0x1eb458c80a8964b)) (q (w 0x2cd60b0811c9667 0x2cde55282530f59 0x2b5c01a8161024d 0x1a2c1d7816282c3) (w 0x1c7c56380d5004e 0x2b5c01a8acf0252 0x167a0b1c43f006e 0x2cd259ecae7056e))))) (q (q (q (q (w 0x2b5c01a816102c6 0x2cdc0544161806e 0x2cd64ad8af482c7 0x58259bc2f9170d) (w 0x44c0924b45834a 0x69401d81270196 0x2d1c0138124968f 0x69a5a3c03b034a)) (q (w 0x2a25a4c95b0cc2 0x2bdc1e5c0670796 0x2d465a3803b034a 0x1cf43d382531691) (w 0x10fc0368ac70f0e 0x2d443d6871f168e 0x2d441258b4896a3 0x1e9c0368b47087e))) (q (q (w 0x1c7c56387870e7a 0xebc58980a0968f 0xec0d28ac7032a 0x2dac3ca4b13968e) (w 0x19844ad808110de 0x1e1c39e87a71626 0x1c7c01d81a5158e 0x21ba589c24b168e)) (q (w 0x7dc5898b498b0e 0x14d426c8b489627 0x1ffc32d85a904a6 0x27c0338af7075e) (w 0xec0d28b13014e 0x224a589cb470e3e 0x209457b811f01aa 0x1ffc06887950cc2)))) (q (q (q (w 0x29c1d78aa50792 0x2c4c3d68b190796 0xec0e381a5158e 0x49a449cb470e3e) (w 0x224c21f803b034a 0x27c033832895ef 0x27c0fb8b48813f 0x10fc5a3803b034a)) (q (w 0x2b3c57b80d11126 0x2844c78124813f 0x83c553805a9127 0x59c06880cb10a6) (w 0x9bc04f8b3700ca 0x21ba553c1a502c2 0x106c15245618ac2 0x174429827f0652))) (q (q (w 0x1cfc06781670726 0x9bc04f8b37154e 0x1cfa152c1a502c2 0xe4c03285618ac2) (w 0x9bc04f8b3702ce 0xa9401a81a502c2 0x1eb4401879482c3 0x19405089c11042)) (q (w 0x58406880cf0e7e 0x2b3c38f8ac701aa 0xa9401a81a5013e 0x1cfc032889282c3) (w 0x58408e81a5019e 0x69404f82a5006a 0x19404b856082c3 0x44c06581670726)))))) (q (q (q (q (q (w 0x2b3c0d2802715ae 0x584137809f166e 0x59c04b811c854b 0x27c59b81a5012f) (w 0x476152816104de 0xa961d783b91665 0x58a1c9cac70b55 0x11a4330895b0496)) (q (w 0xd40458795054a 0x2b1c3c3873d0f4e 0x26c2fa416380da 0xe4c1dc82a50f5a) (w 0x58c42980870f2a 0x32c067873f00ca 0x5845a2811d01a2 0x69404f8acf0e3e))) (q (q (w 0x27e265857e8137 0x2d0208ec67b0af5 0x9ba0b0c80f08ba 0xbbc59e4163860e) (w 0xa9642186a705e2 0xa92177c45d101d 0x1b9404d87030262 0x1e1c39e87a70572)) (q (w 0x11a204dc761158e 0x289c1d442a58782 0x26c38f45619042 0x11d42b0409b82c6) (w 0x1d43ca809b0f4a 0x58c38f806d0102 0x1e1c39e87a7166a 0x94c0b1871f158e)))) (q (q (q (w 0x31606282888137 0x256c33082a50d8d 0x1c7c3d3809b0c96 0x94c39e878702c6) (w 0xee40ca409b958e 0xa960e4852882c7 0x154a294c2a915f1 0xe8c53245618c6a)) (q (w 0x213458c84d50652 0x1cfc2748ae903de 0x164c1c382f705f6 0xbc091457f8a32) (w 0x2374529841d0682 0x13541c283290746 0x2ba40f781f5109a 0x26c3d6857f09d2))) (q (q (w 0xbec52741f584de 0x293a1a0c4b30a32 0x14641a0873f05ee 0x24fc43743418966) (w 0x12c428481f50682 0x1eb4259851904de 0x15c443741f58136 0x1eb428c85930e7e)) (q (w 0x13a452143418136 0x1eb428c82df0682 0xe8e13782110136 0x1464461898f1241) (w 0x12c4274884d038e 0xbdc1a041c78966 0x7d21a0c26f0e7e 0x7d625884b30746))))) (q (q (q (q (w 0xd021c9c3af0725 0x2c44426821103ee 0x7d404d87ad118e 0xe8e1c9834184de) (w 0x64c1c885391541 0x221c26944e98ae2 0x91c40081cd0f52 0x13a458c86c700e6)) (q (w 0xaec3d882b90dca 0x2bd443587ad0496 0x2e8c443886e89a7 0x9bc269854109b2) (w 0x1ebc04d87ad0ec2 0x19b43d5839303ea 0x7d63ca83a30af6 0xae40bc845d0dc9))) (q (q (w 0x1d8429182bb0f62 0x26c3d6853b03ea 0x139c43741798726 0x7d604d87ad02f2) (w 0x2e8c1d1c66b0941 0x1ea41a087af0f56 0xe4c0bc84d903ea 0xd6447341798ec2)) (q (w 0x1eb4352886e83eb 0x21ba1a0c1790136 0x1eb417d85251296 0x26e13781790136) (w 0xe4e0bc856510dd 0x5e41c888e30aad 0x1cfa1c9c3930b26 0xe4c14083418682)))) (q (q (q (w 0x5e604d817904de 0x26c13782f70681 0xe1c1d2409b82f2 0x9be432857a82f3) (w 0x11400a82031149 0x1724353817105b2 0xa062b1885f0aa6 0xd0622084430c3d)) (q (w 0x34e19680d30aa5 0xea21c9c3dd02e5 0x75c26444d3937e 0xbec5c844e98952) (w 0x47427f453985ee 0x10ac5b487208aff 0x4f43bf448d891a 0x150c46045f58f72))) (q (q (w 0x1a9613885e28c97 0x1e32363c8dd1505 0x1b9618b831b09f2 0x1c0e3f8813d112d) (w 0x29401f81a30615 0x1c1201fcab30146 0x1db40ea803f0496 0x28e20a8702807f)) (q (w 0x158c57a8883104a 0xca401f83090e56 0x2b6c1b4804d0f76 0xcec1d48353136a) (w 0xeac19c87cd0f02 0xa541758668807f 0x2bb40eb81d100ea 0x136412584c7048a)))))))))) (q (q (q (q (q (w 0x13f4287853b0a7e 0x128433582070afe 0xca2026c57b10ca 0x2ee44c487bb0146) (w 0x19e4412804d0fa6 0x1cac2b18af51106 0xea41a989b50612 0x1f343c084b10656)) (q (w 0xcec32b80ab0672 0x264c3ed404d8756 0x97c12e82bb10f6 0x19ac26384d90a82) (w 0x1343b681d50942 0xeac19c87cd0656 0x26c41b9803e809b 0xeac19c84b1009a))) (q (q (w 0x2574448403f8f02 0x28e3eb8843009b 0x1f6a01fc9b5007e 0x150622283739436) (w 0x1db2381c51b14bd 0x127239ec3090576 0xc34379473f887e 0x93c03c807f09c6)) (q (w 0x81c38285e9049a 0x1e043e287910fa6 0x232c1bb476183aa 0x2ef42828059119a) (w 0x1f343b08519118e 0xc243b683070962 0x1f6c5038a83072a 0x1f6c50389910e7a)))) (q (q (q (w 0x21544a640598e7a 0x184655d861106ef 0xc1c4da80590145 0x26d40268aec80b3) (w 0x4f44f487ba809b 0x28e02c872b0252 0x20e2026c2530099 0x38c174827917ae)) (q (w 0x172c40485e3104a 0x1cf609e820715ea 0x1b1c35b84cb09e1 0x1f4c28c87f7109a) (w 0xfc1d587af0e7a 0xf241ca87530f22 0x1343eb830b054e 0x26d402c872b0f02))) (q (q (w 0x1cf64f08838807f 0x1cac4da803f00da 0x213201fc78100b2 0x2ee447784b10996) (w 0x26ea3b0cadb0792 0x6c56e899705d2 0x9240b8824d049e 0x21ac103883f0912)) (q (w 0x1e5657a85ad104a 0x2bbc23bc4770e1d 0x13f42878ab70496 0x1e5403683a906a6) (w 0x1f4c10385630cf2 0xa9c01f87bb0ec2 0x1f143c883c90616 0x16439589b50ea6))))) (q (w 0xfe02687d70f02 0xc2c03782a70f29 0xbac57d8170809b 0x209407382b5056e) (w 0x1d8657a848915da 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,133605294268622),(21,118761685377159),(25,64987400504012844940984455),(27,14362820694),(28,6752269527285920596103),(31,1089984921760571506),(32,1117019163707261062),(38,253196335554554613115518784142022034055185),(42,1035947775559917774),(43,114363102093451),(44,16241647730),(56,1288047087694594070),(75,3813489193755106067572164903706767),(77,14362787926),(79,9187577554025263595719),(81,73148682988722904401141787),(86,1085482420772519966),(92,916177787583101432530488442964),(98,1089987120515678387),(100,136355549462640),(105,463919145969901590),(108,1012654900665982928595003260938),(119,9150666050926625734777),(124,6752197464743073595422),(140,3166841945927421368051857362866618201696083994),(142,363),(166,8855279415932480438384),(168,1558295504352665631),(173,1121528809910419486),(174,6715331001493094449206),(175,16644489368),(176,1121530463943049420),(177,1585329197147611168),(183,1288047087694561294),(184,1288047087694594062),(185,1540279456911474758),(186,8701861847966236941350088009269262),(187,1121528813870399654),(188,114363102503110),(189,8634058074443668545626),(195,34760307072599182939512861),(200,43435675607057),(201,136905036882101),(202,193519952724000),(204,86871620321313),(211,23623041056),(212,80273610948643),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,111234457600773039487164461),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(227,1090003616210059433),(229,194621209362531),(236,10847144912192706764806),(239,1040455772629557383),(240,1040455772025569414),(242,5821333838919515698717910599196686),(249,1058472916629209118),(250,486447589735653418),(253,1010270902122921203043815292947),(261,18611402988577760685609519626504519686),(262,10994736881380184383498),(265,517972787932479526),(267,102266125508746),(268,128655344099466),(273,91282533294887394091450382),(274,9150404803113427607606),(281,114363102503047),(282,1121528813870252205),(283,1121528813870096557),(305,72543223797119520225738892),(311,303),(315,11289668611578937106450),(316,11289920813158069854226),(317,282270278373146871828672757766),(318,136353804386393),(320,1193225992035504769351963476334033625973735442),(323,837769598330101906),(324,1089971177462849682),(325,1089973376486105234),(331,1094503917571096749),(332,1058466322848465050),(337,1117019163707097209),(338,1121528264315601077),(344,1085496717980704954),(368,1121529913650462902),(375,136905506783385),(385,65289927304997659861041304),(398,19109802627393427073689786819157442592),(402,2434136767347830231678982132613144),(410,12027664488512367419398),(411,12027736546106405347334),(416,15052993573043837698114),(417,1085484072322023622),(429,2028466291749516073564784185065478),(431,12175256455500821782538),(432,12175328513094859710474),(433,12175328519691929477130),(437,1117025214511497404),(441,73148904390219922643288178),(443,235852828106784),(446,409871000759697439),(449,977397131509285006),(452,596757829619378413292138127536),(453,62871706699349633019265160),(455,1058460825156141226),(457,465522895143708307142464802077541291606022),(460,963221926005094775715224895503),(461,8296332496021207130562548075782162),(462,65289927034731647728173070),(463,1504246261309030414),(464,1504245711217672206),(465,359),(473,9187451442237627744406),(475,986406526230118547),(477,1585329197147168785),(483,75264155635160452833616006),(485,72845344589573134576918664),(486,14027440272),(487,1080977723311128718),(490,8929206034605582499975),(491,7017998479299016757760075512365062),(494,2028466291749516060052333485178886),(497,1085496717980950733),(498,190221619118106),(499,12470512453668838203410),(503,12281397278),(506,1089990971020664967),(508,133605092925618),(515,112443752355270242096021554),(517,968387729405624455),(524,1058460275534192779),(531,190221619183642),(532,1540279456911474710),(533,1540279456911376406),(534,1540278906820018198),(548,10604380193),(550,15052993573043099418649),(552,17833426870879088896253966),(558,136903761952921),(561,190221619183690),(564,23622975520),(565,23623041104),(566,1558295504352788506),(567,15200662114419358433312),(569,8523368657784717525126),(571,133055604736028),(578,963870386419859479),(579,1504258906229694481),(580,17594266599438),(581,131955959644316),(582,6937123890990246386647276030976070),(583,130304208887976),(584,74962256293718157952106630),(585,4243233078744013463607),(586,972895730904850567),(587,43432857034774),(589,1771058585456223633422),(590,720928),(591,48382538547232),(592,420),(595,549957784193497929607120731413282958934050),(596,194621209395299),(597,10551929453568162258970),(599,15705358563),(600,16242229475),(601,16242262243),(616,1040449725315334286),(617,119310971953294),(625,2028404386284037923462673126735878),(626,13282196226605859799080),(628,108211921663782136048041991),(632,1117025214578606288),(645,129207784546474),(650,1080990366620844071),(651,1639371844329504812),(654,1085496716772851885),(659,132505379643537),(660,7302553858654636807933865796984872),(663,1080977172481056822),(667,136905372664015),(668,1080967826968477808),(670,1121528814205984944),(672,599235824764681606293413896279),(675,13651113095330339184727),(677,9187564043226314358990),(680,1671325),(681,428),(688,335),(689,416),(692,9187573055923462799541),(697,74962330121231250302075052),(700,544997683292143664),(701,424),(703,58830449360938),(709,134156593750204),(714,128652524994593),(715,14351864145614343323654),(716,936862532081139847),(717,14499438098204019736582),(718,14647012050793696149510),(719,14315123789751604543522),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,3449143),(724,3481969),(725,655392),(726,3547451),(727,136351925583930),(728,3186959),(730,1040449725382910154),(731,118477903405421912725274630),(732,1117025214175805647),(734,3514653),(735,8043600130098720235574),(736,3383583),(737,9150548929847785488473),(738,1292580927314640918),(740,3514655),(741,409860003831472150),(742,1117024663345430617),(743,14647165183078376472610),(744,14794739135668052885538),(745,3187043),(746,12064621012759039246370),(747,123615100291544634567647238),(748,50180425894264476946820392258879422498),(750,11031603344631304355874),(753,32438948806682),(754,936862535235281035),(756,56628540162062),(758,4169432579003291844622),(759,282280554095039643588122443794),(762,8855419042361449373723),(763,3547447),(764,297135834566464203038352752664),(766,136351656951841),(767,16644243511),(768,13651113095330943262770),(769,65289927079803932852248712),(770,409871548636438542),(771,247606446115881701997610811420),(773,80273610948675),(775,12617969311018801094687),(776,62127709061152),(777,3547457),(778,14647165200672710262850),(779,12765628834200219279389),(780,3318087),(781,3318091),(782,14942313105852063088706),(783,15052993570294320398402),(784,80273610948709),(786,711649014735487006),(787,1058470170803519626),(788,3187019),(790,1035908187906162790),(791,282280554095039643588122443799),(792,58829979664463),(793,3481935),(794,3514703),(796,136905573965977),(798,12507189738243388162054),(799,3383639),(800,4219253764885110406635521900691482),(801,3449175),(802,927841589400092687),(803,3514711),(805,1117025211356913779),(806,136351924568119),(807,1292583126337929242),(808,136355548889143),(809,3514715),(810,6107578394),(811,1089951383434608754),(814,62129655373856),(815,1080944184179867760),(817,702641815480746017),(820,29922832695026112912244742),(821,3449191),(822,3481959),(827,616566986015657720641381187614),(828,3416427),(829,3481963),(833,1116972981198831736),(835,129206173802669),(836,11585073225236054728730),(837,3246987262537337356310),(838,684627416971264024),(839,127008760782983),(840,3416435),(841,3449203),(845,1053922586415644778),(847,120410953375948),(848,391851652568793113),(849,396364600662482975),(850,517946396431958042),(851,17594266632214),(852,1035947773277192231),(853,1121529909959033000),(854,5906235424),(855,63779392733266),(856,78617229123606),(857,86446239585456102966550542),(858,10201727009),(859,9150675064176684843194),(862,98968060395688),(866,7600896314770914394139),(867,136905372565582),(877,409871001766641678),(882,199027308986435),(889,58827899101234),(892,1549697656571709014030),(897,75264524660117768534352077),(898,3221569574),(906,86441553801710807428620317),(920,819735405792378934),(922,837749804301860922),(923,1117025214175772877),(925,1121528812863414350),(926,409860003831472142),(927,1777696),(929,981864992377716826),(930,409875398806208543),(932,133605831123122),(934,119857371365409),(936,86446239720610821031845910),(938,8634058125577939419334),(940,1012661248707141040212998701062),(944,2028404386284037909946376149786638),(954,963872582959571002),(1006,1639370194860736556),(1007,1504246261309063238),(1008,119857237147681),(1009,56825306493165181198278796),(1010,196819561537571),(1011,599232802560817564702544609394),(1012,1040449725315760270),(1013,10604478497),(1014,128653464518689),(1015,113260301500449),(1016,10551947470165694996502),(1017,86447346669393529881427990),(1018,770202407363797126),(1019,1058459725644046478),(1020,2941215),(1021,932325396946477086),(1022,1558295503815794719),(1023,193519952723999),(1024,56628540211214),(1026,31133049948876931300982798),(1027,50032946708506),(1028,32989308600346),(1029,126454441230369),(1030,1080950781651853342),(1031,16712098008),(1032,539769061058762446553242501160),(1033,12618090910408166268950),(1034,1117024664487215302),(1035,972895730972352647),(1036,977399330801049742),(1037,116562125701262),(1038,132505379938511),(1039,544997684231667760),(1040,116562259992721),(1041,116562125742219),(1042,3547423),(1043,1360143716006101034),(1044,269902968788123804504984715298),(1045,3959816221),(1046,711649014735487009),(1047,1080949679992578107),(1048,114363101986887),(1049,5838733337),(1050,968386083359498375),(1051,8855274911783164182555),(1052,10551947470165694996494),(1053,128653061865505),(1054,202317723697256),(1055,1360145915297792014),(1056,1117010367815032890),(1057,7583793184),(1058,1094477525801844870),(1059,8043712770668483002454),(1060,1085496712611577990),(1061,16375980203),(1062,132506923630800),(1063,136904768675993),(1064,136905506832562),(1066,3514721),(1067,517946946456313882),(1068,12618090908207934595091),(1069,12618090910408099020822),(1070,2842939),(1071,3416379),(1072,119311441690777),(1073,7969714102104837243027),(1074,3481903),(1075,1540278906819895321),(1076,708167596529302829294913052694),(1077,3547439),(1078,188030850195478),(1080,4169432583403485921312),(1081,1117010367546597430),(1082,188572150399007),(1083,136905573982361),(1084,14315123807345938333762),(1085,1089970077414260850),(1086,5792966772361025167496),(1087,136905506963634),(1088,1117024664419754118),(1089,3416411),(1090,8966158070098450620623),(1092,62128313196576),(1093,7674777888648294695046),(1094,8486484121853924925523),(1095,1035930179346415677),(1098,8633787858466026315806),(1100,118211795427475),(1101,8486340030308973068315),(1102,1121528813870317781),(1103,226506979254304),(1104,113812742193233),(1105,16711876812),(1107,264949393987766173110248816646),(1108,6369256037377223101650926905475099),(1109,1360145915297710094),(1110,136355146186807),(1111,8486466158039661658246),(1112,1116994970223206443),(1113,837768498281513018),(1114,1657439569421631536),(1115,1117025214175764685),(1116,810742502202261534),(1117,1612345298024710199),(1118,1058466322848465038),(1119,129207784038539),(1121,1117025764334076084),(1122,1657391190909968401),(1123,132506923581610),(1124,13651108582383788974135),(1125,219),(1126,132506923409581),(1127,1094503917571063974),(1128,1094503917638443174),(1129,1630433364417462346),(1130,1117025764266959021),(1131,119861130453138),(1132,129207784399021),(1133,16107307057),(1134,1777868),(1135,104580717400720310446309402),(1136,968389382498336903),(1138,16711876713),(1140,233649442471950),(1141,1094495120471548054),(1142,1292595222710714416),(1143,1058466322915647686),(1144,819734300642762767),(1145,120410617782426),(1146,10551929440923711389721),(1147,972895730905047175),(1148,972895731106177177),(1149,2028466290842674116885172300431366),(1150,1099011915513651410),(1151,13429720619805338599467),(1152,1040449725517127830),(1153,129207784661197),(1154,129207784562893),(1155,1585333594590093344),(1156,1504246261309030431),(1157,972895731106373811),(1158,193519348719648),(1159,118761685926023),(1160,10551803340134145040398),(1161,114363102478471),(1162,1035946675981140174),(1163,1035945575999725770),(1164,202317723697231),(1165,129207784603855),(1166,10551929453568162258958),(1167,13208413754460270772294),(1168,136904701575337),(1169,1121523315976364201),(1170,1121529913046130869),(1171,1044962122311319758),(1172,1089990971155439762),(1173,75264635367604908268863694),(1174,136905506963666),(1175,1012654900665982928595003195398),(1176,11585037213481465954335),(1177,75264487744112170787610774),(1178,255045873673483131460744527882),(1179,1612416766616289350),(1180,8707921672962785812686),(1181,12322934004626561294410),(1182,1040450275608510671),(1183,1121528814205984976),(1184,9187573047676253159636),(1185,119858982232154),(1186,226505301557280),(1187,157785824821280),(1188,136903896277207),(1189,136905507045564),(1190,193521630437408),(1191,8892389113699881304268),(1192,2068998919981883390543564107759622),(1193,166029477363753),(1194,118211594018951),(1195,129758144512205),(1196,901329760518984575619112189995),(1197,1072086299601816092997629239310),(1198,157),(1199,33853944681719847509622818),(1200,8929206035155875692742),(1201,1666456664482406450),(1202,968391031765778567),(1203,1094504467595583690),(1204,133605831139541),(1205,1094503917570941109),(1206,168229171781655),(1207,13318999609771288756258),(1208,8707921672962785788107),(1209,36271648864101102147436578),(1210,1040450275608019079),(1211,133605830910133),(1212,118761684885527),(1213,1666466566462398514),(1214,1080983771161509969),(1215,13651113095329265180691),(1216,6125540270295956658547411164413986),(1217,1044962122311057576),(1218,16712106073),(1219,8782530966338483356790588807725070),(1220,1085496717980852429),(1221,136903762043084),(1222,1736913),(1223,1777873),(1224,136905372786904),(1225,16712007861),(1226,47455983799181518172184717),(1227,1747451634491203618),(1228,136905372663977),(1229,7969754636150751019153),(1230,1062978719843696715),(1231,124806650757288),(1232,13097638680886774136866),(1233,16241279004),(1234,16712007797),(1235,1044962122311327951),(1236,129206845038795),(1237,16711876821),(1238,8486475169087005859988),(1239,114363102224523),(1240,1058470171206344843),(1241,64383048328715367900954771),(1242,16241279009),(1243,136349978919002),(1244,132506923630673),(1246,109415461452963107158966287),(1247,1777867),(1249,1094493471136735379),(1250,1121529913046376658),(1251,9187564043225576104141),(1252,1058460275534569670),(1253,8671005660219488985293),(1254,136354006221005),(1255,851282596369686674),(1256,1728715),(1257,1338782651207984607975840436797446),(1258,7637771781922016583734),(1259,941340293319524488),(1260,9187564043226314367183),(1261,435803256506617749804300730504),(1262,15906537681),(1263,136905574113449),(1264,287),(1265,1589832797848731696),(1266,13208386729564038815782),(1267,5903674262249538740366),(1268,1058466322848104590),(1269,136354073067610),(1270,16711876789),(1271,16376242364),(1272,136905574121681),(1273,1950076232918024206),(1274,132506722140368),(1275,58827831918618),(1276,116009685147786),(1277,62128313040928),(1278,2150183023526277184971203076702218),(1279,122407096840658888262115334),(1280,16241279064),(1281,1819509228529131554),(1282,819754099772031030),(1284,133605831155925),(1285,1094503917571219669),(1286,116562125701135),(1287,981904030141407378),(1288,262466865186225991416331493382),(1289,8634058125027579117706),(1290,132505111339181),(1291,10551947455322220896270),(1292,86871888756769),(1293,1121528812863611038),(1294,7933036814230610911367),(1295,968388282986668167),(1296,136904768684149),(1297,12212194965348715659298),(1298,136350045290521),(1300,1878051077896093722),(1301,10470162465),(1302,1121529913046392983),(1303,98416425255046),(1304,63228026216474),(1305,13208337187767973437495),(1306,8966135548799832473746),(1307,132506923630768),(1308,14698135585),(1309,12765664862997775466522),(1310,1085462078800461854),(1311,9150638968851158327395),(1312,8486321992267675230262),(1314,132506923581646),(1315,132505715474608),(1316,120410348306460),(1317,968361341193633816),(1318,1040455773166624934),(1319,15839404220),(1320,1121529913986039975),(1322,819735405792378905),(1323,986402131404865678),(1324,1896045683048497174),(1325,113259898847287),(1326,8523413693780991590534),(1328,134156257697949),(1329,1098998170074448028),(1331,16712098024),(1332,63779392602162),(1333,8855274888140710928435),(1334,837767398367150230),(1335,13577348635934797389872),(1336,1657391190910009447),(1337,7932924197298468274200),(1338,1747458235386396716),(1339,9187460452737296728210),(1340,1630362445917470779),(1341,1914091969341636678),(1342,1062978719843827884),(1343,8043744303020015993031),(1344,9150287688078612226075),(1345,136905372663886),(1346,8671005660219421343883),(1347,13355924648408021327914),(1348,98967590600871),(1349,1099011914909573335),(1350,1080950781651591198),(1351,120410617364555),(1352,8486484144393913065499),(1353,1085496717980688557),(1354,1053941280395296874),(1355,1712160),(1356,1035941176207327271),(1357,981870484633411611),(1358,1288047087694594065),(1359,9187564043226314096808),(1361,8486484121854260568154),(1362,132505379938449),(1364,1053944579600334891),(1365,711654509138894875),(1366,369),(1367,1035926881885814886),(1368,1117019163639873575),(1369,1085495067438088337),(1370,1932092074401251350),(1371,1085497266461343889),(1372,411077715929231053555777610326019267510278),(1373,175929444237344),(1374,11437247068317056942099),(1375,767614100285683726121861111835),(1376,222109200908327),(1377,2914801757321091604502),(1378,190229135450138),(1379,14362001441),(1380,12322888959833724805134),(1381,777460802746692386378156949544),(1382,2312459644815663563120083932020767),(1384,413),(1385,91284894117785883143143462),(1386,114363102445583),(1388,1914089222441812010),(1389,1085487920612253835),(1390,117570471193471488694116358),(1391,136905574195431),(1392,129206509478058),(1393,1085496716705767594),(1394,8966135553199758000274),(1395,117570471175457090184601610),(1396,1085496718316142761),(1397,1639371844329496620),(1398,4026925088),(1399,32438814507037),(1400,32989308665882),(1401,11584825526706189361181),(1402,432),(1404,891425031574052344718489354278),(1405,16616688732437931716369072554770653190),(1406,30225580726326077035995175),(1407,166033839439910),(1408,1121531013564604623),(1409,503637843795665278203456558679590902759458),(1410,61479228978963046655695382347459690530),(1411,4126065276321770656246495541122595498989338658),(1412,1121529913650503862),(1413,14942159955973921456143),(1414,1360119526280503334),(1415,950361788171845811),(1416,132506923434160),(1418,8670987648569691422859),(1419,1414189110893436978),(1421,72845455256526777952116878),(1422,111829881547431942942285874),(1423,1010267275345448851108805279782),(1424,6752197464743073595478),(1425,299614436646806670544692674594),(1426,23624097824),(1427,103916332548268),(1428,936862535235256395),(1429,2040012),(1430,10551947481162623221791),(1431,247607957051781775102520213519),(1432,136351656935452),(1436,13208332681419566997559),(1437,14315123791400871985186),(1439,122407096840658888262115343),(1440,136905573974168),(1441,1121528812259319953),(1445,1085481322938507406),(1446,136351656837136),(1447,11807033199946923212832),(1450,123616354679154344234074141),(1455,206716307021912),(1456,11142108172536653242382),(1457,203417369329699),(1458,100066162319390),(1459,136351656951838),(1462,12027736552154121953286),(1464,9150562459337358516373),(1465,6863008500583537827867),(1466,6678442016945168629896),(1467,1117021362931564587),(1468,1085494517749383337),(1469,7969808679346547925142),(1471,1058460275534078091),(1472,132506923442364),(1473,132506923270320),(1476,136353267761230),(1477,1116992775227015336),(1478,7969952794534623781014),(1480,1080962878159519856),(1481,113260167282721),(1482,111829881506892948957519927),(1484,122407096840672632358789126),(1485,1121528813870252237),(1486,12765628834200420605963),(1487,98967926169768),(1488,128105185681579),(1489,13208386729564038815799),(1491,927843788423381007),(1492,1080992565912535083),(1495,10604445729),(1497,8855473044873370263623),(1500,8670987648569691291786),(1502,1085496717980680364),(1503,8671005666816961405067),(1505,7563930766829495091339),(1506,9150666051479267893455),(1507,74055635715979087561023695),(1508,1040450275608486038),(1509,1058470170803527819),(1512,1040449725651345550),(1513,8043618171433854951451),(1517,7969952822571901829256),(1518,1080981568514555993),(1519,963872585039945786),(1520,1558295504352665629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b9c16b82e90b3d 0x2b7459d479582da 0x16b427187950d4e 0x1343e9479595ea) (w 0x26d43a987c50f22 0x1b443c080590e56 0x1bc395404d807e 0x27840b847a580b2)) (q (w 0x26d405187a50f53 0x1b4402680590e56 0x268a026c781007e 0x1cac4da825108a2) (w 0x134036878100b2 0x11da01fc03f0da2 0x2cb40b887bb025e 0x26d40408af5104a))) (q (q (w 0x1363d080590e56 0xadc03b807d0f29 0x1834189876105d6 0xfc02640a395a2) (w 0x23b40b8403f8f02 0x2c52026c06f0782 0xe141c5445186da 0x16602c872a8717)) (q (w 0x7de58881f71099 0x48223bc0fd1641 0x59a04cc1230132 0x15bc194472b8292) (w 0xe822c0c5810ec3 0x1bc24d47a58102 0x3ac2e2891c8f57 0x1ec64c78a468b8b)))) (q (q (q (w 0x216a3e6c40d0b05 0xe141c74803865a 0x1806300870a871f 0x1e7a429c41107fd) (w 0x214c2c1485b84a6 0x204392486f9252 0xd3e1a78972910f 0x22ca448c06d13e5)) (q (w 0x105c23048938436 0xeaa20bcadf1322 0x10f244bc3ad070a 0x41619c83f7020a) (w 0x652452c445034d 0x262c29b4195888a 0x17962f2888a8a6f 0x92412382531751))) (q (q (w 0x3e607e80f89183 0x1792434c16910d1 0x62c41945e5800a 0x123620f848c8317) (w 0x23fa105c1ad0415 0x95402642218442 0xa8e2ba82a2809b 0x24ca077c57501dd)) (q (w 0xbdc4cf48338202 0xe444a548e385f6 0x23b625b84c491cf 0x287a40ac33f1029) (w 0x1a3c5e848ff9042 0x27741d4493394ba 0xdd61c283749347 0x24e429f8ba10a75))))) (q (q (q (q (w 0x1e0a1c2c50b0a36 0x1dca49cc6df058a 0x26ee38e8797027a 0x1ace3598bd302e1) (w 0x27061fb82850ab1 0x21f24a3c94702e1 0x218430149f381ea 0x1ca4040879e8c07)) (q (w 0x31e07a80c6940f 0x1b22513c32d02e5 0x19ac2644a4384a2 0x123c2864a478942) (w 0xc24224448f8a0a 0x297e13e842894a7 0x1c92532cbb30f3d 0x27d2550c76701d6))) (q (q (w 0x1dfa4fac415131e 0x3044284aa78772 0x289436b40c18186 0x4260848a72944b) (w 0x1caa08cc34d0231 0x133c1d9472b8196 0xece080843b0872 0x1da2267c85d0d11)) (q (w 0x2aac37e485d915a 0x29ce54d87770262 0x5d254dc2ed0e01 0x81c40441758b92) (w 0x2b5e5b98762959f 0x61639481850e19 0x158c2a981751451 0x14ca0bac08106b2)))) (q (q (q (w 0x14c2394a2984a6 0x11ce40b85b50756 0x2b7e09982ed1011 0x167a57bc19d0da5) (w 0xad415b8997161a 0x81403c85e8961b 0x2af60728abc9627 0x2c560f681e70989)) (q (w 0x10e2381c3270e05 0xe1258cc3eb08b2 0x65c36a438587c6 0x1dea36ac19b07c7) (w 0x1da2590c77d094a 0x11143564a419482 0x2cd610388269667 0x272259bc47911b9))) (q (q (w 0x18d41d04b3b878a 0x2d162f0820c967b 0x12225a3c6470aa5 0x253a5a4c06d175e) (w 0x2a7a4abc51912ae 0x7be0bb853d03de 0x2022469c35311a5 0x58257ecaf115fa)) (q (w 0x65c24f41618aca 0x2d4e505832896a3 0x6025abcb811099 0x11b25acc08901ee) (w 0x2d761ed8b5b827a 0xd7a556caad0a69 0x12e41bf82291446 0x2da6037895a9447)))))) (q (q (q (q (q (w 0x2da23acc0750eb1 0x103408f4b6984a2 0x1f142a387a696d7 0x151e25d84b50f66) (w 0x1ca23d3c44502e5 0x1ca25b7c6cf00de 0x27bc22e4b73831e 0xa864f682a1053a)) (q (w 0xbbc407898f0465 0x8ce00382a10516 0x2bd2145c3670c4d 0x8cc15942a196d2) (w 0xca2119c0fd060a 0x11740918583083a 0xc401480fd112e 0xfba011c2330046))) (q (q (w 0xeac195842b01ba 0xeec1d786c10116 0x1dfc36f8bdf0d5a 0x21543238023006e) (w 0x256a018c3050aa6 0x1b5c30f86a70eb2 0x227c37486d90dc2 0x11042218bdd088e)) (q (w 0xd02119cad115ea 0x1b6437086d70bae 0x111c119889f0dd2 0xc3424e8ad117ba) (w 0x8c18280370026 0x2bec47a42338612 0x1ca4127824d057a 0x1bbc3c787c30e9e)))) (q (q (q (w 0xc24119884315da 0x8c01b80130062 0xc618285530b92 0x1662119c309175d) (w 0xc9c36343bb804e 0xc241ca8a1b08c2 0x274448944478046 0x111c2ccc10b11c2)) (q (w 0xe5421f873a888f 0xebc01182330d5a 0xebc2cc4447888e 0x10fc35684470062) (w 0xc6223803111ee 0x8e01880230465 0x20d4410838b1439 0x60c01a808b0676))) (q (q (w 0x47a018c0fd12ca 0x28441080d1082a 0x2dc44cd411f80ca 0x2dd408f80090072) (w 0xd401883090fd6 0x8c0c18a530116 0xe4411c403181fa 0x104c5b5403980d6)) (q (w 0x47e129887080d7 0x8ca1c5c10b11c1 0x26bc28440318062 0x13c14c423386e2) (w 0x13e1b687e90672 0xda403089af00b5 0x1ab2030c08700ae 0x13ca14cc2530af2))))) (q (q (q (q (w 0x2140c041f983f2 0x267c0bb4369828a 0x26fc23941779512 0xe960108339074a) (w 0xe9440e898f1109 0x116c47c43a58042 0x10562b385828827 0x2b8c1b3851d042d)) (q (w 0x40c4804217878a 0x24404781b907ee 0x6841b4444797a2 0x24f41f58bd086d3) (w 0x27e04f843689e7 0x125a28ec9e308d1 0x11445dc457981b6 0x122433d89bc88a3))) (q (q (w 0xae43b645998af6 0xb2401f45d7860a 0xfc2eb8780807f 0x113424e403f8de2) (w 0x175e2a98855121a 0x1e041d483530ff9 0x1e8403685530ca6 0x1e4457a895b0102)) (q (w 0x1f143a989b504a6 0x6f40f38ad28db3 0x2cc23646e98bc2 0x27fc2d0846d8d4e) (w 0x13d41d483530dd2 0x15ec43285530ca6 0x134441988808dd3 0x38c3b687af07aa)))) (q (q (q (w 0x4dc35380d501c2 0x1bc63dd803f136a 0x90c29884f707c9 0xbcc0f381ed0262) (w 0x194c37487d3037a 0x15ec43285a90aa6 0x1d40368843052a 0x256c04087a100f6)) (q (w 0x26d4129879115ea 0xb2430487c50ea6 0x100c19442f38db2 0xefc131861f00ce) (w 0x8a43878a29034a 0x1f143c8821b05e2 0x16a4421852b007e 0x26d4568889f0af6))) (q (q (w 0x1d42d187bb05e6 0x232c3788b0b00f6 0x14ac03680810f42 0x94c3c88af512b6) (w 0x98e3a987c5136a 0x1ab4201835110f1 0x98c1d78821155a 0x1e8446586f10b2e)) (q (w 0x1b4040807500f6 0x2b4457a889f12b6 0x1e443a9852b04a6 0x11b2131c9b50f8a) (w 0xbc62a98653026e 0x111420e85830fb5 0x287c19487af135a 0x2b6c1b287e70cae))))))) (q (q (q (q (q (q (w 0xeac05582f10f76 0x1f5c1e483a906a6 0x10fc4da803f04c6 0x10764da85aa85e7) (w 0xcec15d82a30ed9 0x4543d784550672 0x22941b94455807e 0xd341e1831f08aa)) (q (w 0x21543eb89b5087e 0x19240d383950aa6 0x2540b485970c6e 0xf241d5855310aa) (w 0x1ec03a82630fae 0x26d457a879112b6 0x25620e87c50ea6 0x287c3d780e30855))) (q (q (w 0xbcc3dd8adb0cae 0x26d404a80ab05e2 0xea41a985530c8e 0x1f5c1e483ab0656) (w 0x2264194409584c6 0xbce01f833b0cae 0xd9417985410f5d 0xf241d583a915b6)) (q (w 0x140c17242f3887e 0xde417a827f0a7e 0x19c02e865710f6 0x29c05280350076) (w 0x4c438781a51636 0x1ff41f287810252 0x92c50082f30f76 0xfc1d48353012a)))) (q (q (q (w 0xf242a9865302d2 0x26204ac2630fae 0xfc50b870f0196 0x22c32b85530b92) (w 0x1b424480d5010e 0xca2053c9b5012a 0x26406680bb11e6 0x195c01f80a70f76)) (q (w 0x122406a80870116 0x25403681710252 0x2c942a985c9136a 0x2562a98855136a) (w 0x69401a83cb0651 0x21ec0b280388133 0x2a4028803b0652 0x26432b805d014a))) (q (q (w 0x32c06880cf154a 0x280421f8121034a 0x98c3eb803f034a 0x256c125849701aa) (w 0x1f143a98af50f22 0x26d404a87a10102 0x4c446587ba8073 0x2040b880390e1e)) (q (w 0x154c2e480950f42 0x1d4c1504039936a 0x1b444da87c50f22 0x20a201cc0590072) (w 0x65c2d5403f8702 0x256497844c80b3 0x185413683d90a99 0x257c33e867f0b2e))))) (q (q (q (q (w 0x89c0f5852d0a2e 0x1c141a580470032 0x2bd443589e50492 0x158c348857b0cda) (w 0x266252857f06fe 0x1f7a053c8cf0071 0x10b4221849906b6 0x191c31a832d01a6)) (q (w 0x108421340a98aa6 0x1fc197839e8177 0x1264220846311f6 0x2bc05d40cd8886) (w 0xcb451380cd085a 0x2b2403f80a88177 0x194c05d84990842 0x2a62a986350c8e))) (q (q (w 0xe841ac84e906b5 0xec443c85d30732 0x2154336846b076a 0xf6c2a9857b0ca6) (w 0x11aa05dc32d07a6 0x3340b98463072e 0x196431a86470ca6 0xe2066cad10aa6)) (q (w 0x25741f1413191ce 0x33409f865482cb 0x5ce1708038819b 0x1daa131c311130d) (w 0x91a06fc6ef01be 0x171c43281cf03d2 0xb862ac803884db 0x14fa179c56d0071)))) (q (q (q (w 0x2aac46f431f949e 0x1514170432f8e42 0xe2170c3d10946 0x262c451434d90a2) (w 0xd964c589ec86b7 0x1dfc417818515d9 0x8d42b4817686e7 0xe6604087a8872f)) (q (w 0xe21d0c19d0021 0x155401c43c387e6 0xf4e2ab80388797 0xe21ecc4ad0071) (w 0x150c25943e3908a 0x10762a7803887e7 0xffa144c5430511 0x159401c43ff8a86))) (q (q (w 0x11362b58038884f 0xe21f5c3eb0071 0x150c1fe43f187e2 0x10062a1840087fb) (w 0xe21fbc3f70071 0xa1401c44558ace 0xa0e1418038850b 0x2582236c5430961)) (q (w 0x25a401c44998a86 0x12c63a48038895b 0xe2259c9670071 0x282401c44e99386) (w 0x140e505803889ef 0xe228bc54311a9 0x2a2c01c452d90fe 0x15164a580388a83)))))) (q (q (q (q (q (w 0x15ca2a7c5431185 0x299c01c45558a86 0x156651a80388aaf 0xe22b2c9770071) (w 0x25ac01c4567901e 0x15ae49280388ad3 0xe22b6cae50071 0xa5c01c45739612)) (q (w 0x182647e8038852f 0xe230ac543178d 0xfe401c463794a2 0x19262a186b687f3) (w 0xf521fac54307e9 0x8401c43d58a86 0x195e4a080388043 0xe235bc92d0071))) (q (q (w 0xbbc01c46d1945a 0x1b66468803885df 0x21ba0e3c543038d 0x150c49446e98a86) (w 0x1c3e2a188528de3 0xe2082c1050071 0x30401c473b938a 0x1aae35580388183)) (q (w 0xe23a4c9c10071 0x58401c43a5874a 0x1d4e5a9803882c3 0x151a223c4470071) (w 0x13cc01c45478a86 0x105620a803889e7 0xe23acc8eb0071 0x150c062476d9632)))) (q (q (q (w 0xe61cb8038818b 0xbac169821d0625 0xadc15a82ab0b3e 0x1dfa169c5ad0c26) (w 0xecc4274397905e 0x150e419845b0767 0x2b623c0c3af08d1 0x1e743c8c57b094a)) (q (w 0x2a8c27d47a18f36 0x1ea62bd867b03ea 0x1dda3d7c4450f79 0x1dea0fac77303ea) (w 0x14ca3ddc77d0426 0x29e23e2c729101a 0x1f4e3928727112a 0x9ac58b829b14d1))) (q (q (w 0x279214dcaf50b5a 0xd3c29847d789b6 0x1b4450434f8a66 0x1dec5d1875a8fb7) (w 0x66c0b247df8efa 0x1ff634a84068fcf 0x1daa407c27113ed 0x204a417c75f1112)) (q (w 0x257437d4813968e 0xadc5aa4835832e 0x1d5c38883410626 0x183422287930f8e) (w 0xdec5158ad1093a 0x92c12e832912ba 0x11341d2831f0136 0x2116213858f0436))))) (q (q (q (q (w 0x2002428c4450939 0x1c42039c24b00e6 0xbec2a74853832e 0x149418f486f8392) (w 0x21c64ae8a2b04ba 0x29243cc2bb10a5 0x974042805f149e 0x6745a6405f8a4a)) (q (w 0x21c41808878814b 0x21e60cb86fc90e3 0x1c2406680a90175 0x65c37b87070dfe) (w 0x8404d80a98fc2 0x2e4c2bd8633054e 0xac437988a88177 0x2ec236827110ae))) (q (q (w 0x2adc57a85ad10f2 0xb9c46585251456 0xbec1188301046e 0x218402a40bb90e2) (w 0x2e4c15380a90136 0x21e410c823900d2 0x1fac0c1805f060e 0x14f436a857b0c66)) (q (w 0x28ac12e8b83156e 0x149446588710176 0x71454f405f92ba 0x1e0c59a87ce80d3) (w 0x2ee03788008153 0x3363c187750939 0x1a5433a8529080d 0xad415b85d10b4a)))) (q (q (q (w 0x14ac3bc87330433 0x1284349866b0436 0x86415488ec8473 0x164c2ad8549035e) (w 0x86c295823905f6 0x1284349866b0a4a 0x253c1ca86c68473 0x15f44fa4301919a)) (q (w 0x1cc36645299506 0x14a4292831f0a4e 0x2c8417d85930ade 0x15d42928239094a) (w 0x1ce465846d0602 0x8e6292886f0b5d 0x223439284130135 0x1ed4318861707a2))) (q (q (w 0x164c15c86eb0a52 0x1dec3e4870905f6 0x220c11c830100e6 0x257429282a70ac6) (w 0x215a039c46d1196 0x8e6548870905da 0x1ecc463817b0431 0xaec09981ad03fa)) (q (w 0x14ac176868905aa 0x16b4138846d0436 0x1284349866b15ea 0x232c4ae80730472) (w 0xc7e252870a82f7 0x192c2ad83010c01 0x862180c5250b26 0x8b446382bb063e)))))))) (q (q (q (q (q (q (q (w 0x5ec37b87070602 0x128433586930472 0x14ac236807304e2 0x1ce465895d0436) (w 0x192c2ad896300d1 0x28520bdc5250b26 0xa9c138817b152e 0x1284349807300be)) (q (w 0x8dc5ab83f282f7 0x16ba034c06909ce 0x1cc034886f02f6 0x16aa034c525054e) (w 0x149429f83af00be 0xe3442284f080bf 0x106c24180690a8a 0x17c11888cb0b26))) (q (q (w 0x17e153895d0a4a 0x1d6c3b1873d0e2d 0x1ce0c6801080d3 0x20d20bdc95d0fd5) (w 0x65c384422d8612 0x8de3d885828463 0x8e621f88350939 0x8a40f682950c0d)) (q (w 0xee448c8abb023e 0x196c2d486610c26 0x20d4417430182c6 0x104e34984a0863f) (w 0x2f8220dc2eb1605 0x1c343b58397099e 0x220c2b144cf8efe 0x14a612988268a4f)))) (q (q (q (w 0x14ca1eac10b07a9 0x2ea2bec3c104b6 0x94447440bb84aa 0x1b43fd86b90af6) (w 0x1124043882c84ab 0xd0c40685aa8c03 0x1ae40ce805307d2 0x185c37485668c2f)) (q (w 0x1cb43128431086a 0x185e01380bf0546 0xa5412381d10bf1 0x15ec576821f10ca) (w 0x185c0878255022a 0xa9c03687250546 0x94401387130e46 0x45635c819d017e))) (q (q (w 0xcdc10f81e70ba9 0x9141238443003e 0x219414a8429085a 0x12842bd8aed0c86) (w 0x1c8c1e8819d04a2 0x1c7c25e86b90e26 0x160a00fc06d01aa 0xb14396804f0c2a)) (q (w 0x7c21886250212 0x2fc08a8395004e 0x1ca426c85ec809f 0x29344ec89a7039a) (w 0x79c02783f283cf 0xebc08482c50e5a 0x7c31280530b6a 0x1ae41288115004e))))) (q (q (q (q (w 0x159c0368395017e 0x10c408482c50e5a 0x7e1ca8115003e 0x1cb42228b470851) (w 0x1004027c5670e3e 0x2fc1e880d5141e 0x43c0118a248213 0x1fec00f4115817e)) (q (w 0x190c216832b075a 0x354084836f0942 0x3e438f80bf07a2 0x208400f40f9822a) (w 0x289200fc5e5075a 0x10c420881010b06 0x208c1a1410981f2 0x18940848822822b))) (q (q (w 0x3e405f843111ee 0x21c41083a683cf 0x4240f3801e84ab 0x10c447b84350c4a) (w 0x2d2200fc0bf01f2 0xeb400f810101aa 0x42609e864e81f3 0xc1436486c10ea2)) (q (w 0x79e1a9801106de 0x79c19bc06f0911 0x23dc07c844907a2 0x35405f801f0862) (w 0x42608487f083cf 0x21c1d5840f1041 0x2b54244408783ce 0x4243a183e91042)))) (q (q (q (w 0x1a340c483050e6a 0x3e41a981e7010e 0x35421888f70202 0x21e00f80bf07a2) (w 0xdc250864314bd 0x43c011830501f3 0x21c05f83d101aa 0x104427785848203)) (q (w 0x10a441083c90b86 0x1b432180110756 0xf4424484a10542 0x182c0d48621037e) (w 0x2832084c1c30382 0x11dc0848489081a 0x2fc06a810101fa 0x3e2080c087003e))) (q (q (w 0x6e4182802307a2 0x135c0dc80fd09ae 0x21c05f80d50202 0x3e600f818f13f2) (w 0x141b786010759 0x21c46b410191ae 0x1e042f24109817e 0x198444883ac821f)) (q (w 0x40406a836f021e 0x42404380bf003e 0x2ad42a9401f81f2 0x21c1828036810f) (w 0xc4a07cc32b07a2 0x35407c410191b6 0x1b3200fc01f086a 0x3e635f86cb1746)))))) (q (q (q (q (q (w 0x9c01784710759 0x42600f80bf0226 0x10a2027c0d5009d 0x118a087c44510ea) (w 0x6261a985530ca6 0x44c013802f075a 0x6a605f83d1003e 0x159c0d4810f0f79)) (q (w 0xeec1d7804f01aa 0x26c0848a0f0802 0xf4400f80bf0226 0x20844e48328809f) (w 0x42602783eb086a 0x1fd41b889dd0a11 0x10d41f580931116 0x24e02780ff0212))) (q (q (w 0x1cd417281290099 0xf2c2c6850f0b96 0x44039865f0a0e 0x6d40dc8a2f0e86) (w 0xeac1b8881d0c4a 0x35407f8093075a 0x13c1f58435017e 0x9c40d40118212)) (q (w 0x4408683eb086a 0x4602780bf003e 0x44026c40f0931 0x460278431086a) (w 0x16a40b78a8d0f89 0x11a4330865b104a 0x1424287847d1432 0x22f4036836d00a2)))) (q (q (q (w 0x1432049c8ef075e 0x208404981b50372 0xdb447780270686 0x35400883e9117a) (w 0x460278435017e 0x9c312882d02dd 0xeb405f80d500da 0x13c21a85530b92)) (q (w 0x426472872c8127 0x2a3439288c5155a 0x43635c8729101a 0x13643578a210da5) (w 0x1b3407c84a50fae 0x754250866b0176 0x2dbc0c6816e8177 0x63419b40f98d9e))) (q (q (w 0x23c4244410f8d96 0x3e408780bb106a 0x154c34285c9021a 0x1412a8a5d15a2) (w 0xf4406a83430126 0xfa421a8431003e 0x4402783c307e6 0x14b45b3409388e2)) (q (w 0x75415740bb895e 0x17dc06a80bb04ca 0x4438b872515ea 0x161439640bb803e) (w 0x2e8c3eb84d901f3 0x1ca405d870f03aa 0x19ac3938431017e 0x7c38b87250942))))) (q (q (q (q (w 0x2ee008804f0126 0x2e8c26c857701f1 0xf4438788950d5e 0x3e6250866b0e4e) (w 0x45440e88170c49 0x1c9405d80f907d6 0x13c21a8431017e 0x7c38b80930022)) (q (w 0xf440c487e8803f 0x9bc12340bb8e42 0x136455640f9839a 0x1b454680f909aa) (w 0x207441087290176 0x11cc1d7809307d6 0x13c00f84350862 0x13c21a8431009a))) (q (q (w 0x10c4026401f8126 0x1360278093086a 0x35435883eb1035 0x13c21a804d003e) (w 0xfac41084488177 0x179405d804f009a 0x66207cc04f086a 0x284a039c07301fe)) (q (w 0x354039848900da 0x440498435017e 0x4602780f9003e 0x4441084350755) (w 0x46027804d07d6 0x2fc00880270c01 0x18fc4a240118176 0x1361848010803f)))) (q (q (q (w 0x7a027c47111ad 0x9f41dd8429075e 0xf4406a809b0222 0x292a00fc04d017e) (w 0x41c02680bf14aa 0x1ba436840738022 0x134257815f017e 0x29741f984f28127)) (q (w 0x10c4083804d0126 0xdc40088073011e 0xff2039c07306de 0x7c1c185671356) (w 0x44401780110122 0x7e0268073017e 0x4400f80fb009d 0x5fc52b401f817e))) (q (q (w 0x21a017c01102fa 0x26c19583d101aa 0x1ce026804f886a 0xeb2049c2070bd1) (w 0x4400f807302fe 0x12841388a58803f 0x75406a83070e6a 0x2fc026801f106a)) (q (w 0x20841d040738022 0x6e4517801f0962 0xeaa039c073017e 0x44026817f009e) (w 0xcac043404f80e6 0x18b452e809b03c2 0x1341e880d5009e 0x219a027c0bf0372))))))) (q (q (q (q (q (q (w 0x26c0b285530c8e 0xf44027810701ee 0x13400f88350022 0x7e3f3801e809b) (w 0x7c07d80bf11ad 0xdbc01740118022 0x206a008c04d0022 0x8200fc43308b2)) (q (w 0x18c5e1402f87fe 0x13e276884e809b 0x18e193847b005d 0xf9a039c9890709) (w 0x21c20280b70c7a 0x10c03e832d01a6 0x58205dc4890d4e 0xc143ae40d388f2))) (q (q (w 0x91c24482ad01f3 0x94c137883f0ee2 0x43e2b087a4821b 0x9443618ab70f0a) (w 0x143c18b83150496 0x24840bb41118f1e 0x1e2c370845b0326 0xaec40082b90f26)) (q (w 0x17143c3805f0222 0x1e3c2878319062a 0x13d408e86e5021a 0x1e1c075886c821b) (w 0xc5c103857e8223 0x2f22089c7710636 0x1c6a08ac93d0022 0x18d43d2811d860e)))) (q (q (q (w 0xc5c18a85530226 0x1bc086417d8f0a 0x14ec1e486c30892 0x262c08a410d8e36) (w 0x4320c4c9c702ff 0x19e4372850f09ce 0x43627a817d0ac6 0x4340bec2bb0f25)) (q (w 0x2322086c113060e 0x2d6a0c6c3190636 0x6320ccc319062e 0xc54087418d8826) (w 0x3ac043410f862e 0x6d618c83150353 0xce408a8b3b11b9 0x1e340da8787037f))) (q (q (w 0x43c3c241b5821a 0x29f208ec11d036a 0x1e3408e83d900be 0x4343c68519021a) (w 0x4743b8410d831a 0x6343b8410d821a 0x1e2c0ea8a46823b 0x43618d8315021a)) (q (w 0x63618d83151175 0xbdc35584eb0aad 0xae437041b585f6 0x6343c5811508b6) (w 0x190c33587850222 0xc1c38d84a1021e 0x15cc3c5410f82fa 0x5f610f89fc8223))))) (q (q (q (q (w 0x15ea0e0c1dd014d 0x1e3c18b831514f6 0x43c08e41c3821a 0x7761ec8450823b) (w 0x1284335818d0221 0x44c3c6811d054e 0xc543d34111821e 0x205452e41e78632)) (q (w 0xe8c0c6425587b2 0x79c3c382550f16 0x2d1c3c681110f26 0x4341538113023a) (w 0x4360e18785021e 0x3e2087c5270331 0xc2438d40f9821a 0x1dc4086875d021e))) (q (q (w 0x3e6465878901f2 0x29fa086c2ed15e5 0x4ec0b8410f885e 0x362089c0770223) (w 0x261206cc0f901ae 0x47653488130ab6 0xca20c6c8871531 0xfb44d94199895a)) (q (w 0x79e1e48a1e8387 0x26a12ac4530939 0x9be19583390d46 0x89c129824f12bd) (w 0x1d64481875284fb 0xf0c017431587b2 0x1a3c2818bd1087a 0xf640038975067e)))) (q (q (q (w 0x12cc1b38020805f 0x12b418a83290a3e 0x2aec064431587b2 0x256a18bcad10c1a) (w 0x91c0d582ad0eca 0x219457a84970102 0x154a18cc0f90af6 0xcde5c4831b86ee)) (q (w 0x3e403f80790b2d 0xd0e18387288673 0xe5a19bc3370191 0x354268436d860e) (w 0x6844f3436f8136 0x5bc59f80708343 0x644a8437781f2 0x21c2218043026e))) (q (q (w 0xf6c40984890d4e 0xe34030438381f2 0x2dfa030c0210906 0xcfc05343859042) (w 0x1bba016c02f005a 0x29e22d802f8572 0x244219fc5611211 0xdcc40485c9047a)) (q (w 0x1c343bf87290aa6 0x1a9a0c2c185072e 0xc243b5437381d6 0xe9e2e6849c8743) (w 0x1c121ddc0eb0911 0x15ec43288ab165e 0x12943e843cb81f2 0x604036826287cf)))))) (q (q (q (q (q (w 0x602131c0f90306 0x4021f4c1a3011a 0x60c0d1819f06da 0x127408c80588203) (w 0x1d3c38683970266 0x3e43bf87b90f86 0x261c13188cb12ba 0x6043bf806d15ea)) (q (w 0x18342dd8101060e 0x1f0c3a780ab15a2 0x40607c876b01e2 0x4020d1c45b0191) (w 0x68c21c41018612 0x40418480c30f5a 0xf6c26741a381e2 0x1ee415d87d90182))) (q (q (w 0x1c0a681291196 0x4040d1876b0286 0xc243b5802f0612 0xd644ac8a86805f) (w 0x202411e8aec8183 0xc143bf87b90e7a 0xbc394818f1196 0x1e7c56687d08203)) (q (w 0x232c3dc8105062a 0xbc394818f054e 0x13342ab4105897a 0x53615986370a5a) (w 0xf20d1c0f30506 0x117c0908123034a 0x11fc44081db020a 0x32c07982830566)))) (q (q (q (w 0x68c00383050efe 0xf41828396807b 0xb143ec403d8202 0xd3405f814c8203) (w 0xa0c01e86ef0202 0x69c21f8566807b 0x1eb425585c10cb2 0xf43b5818f017f)) (q (w 0xf4064802f0e52 0x41601e80c88203 0x1bbc22d80f50871 0x4041fb81050572) (w 0x31a01ec03d0ed6 0x3e445340c787ee 0x41607c859c8203 0x1682001c0f90005))) (q (q (w 0x3e42d1412181f2 0x53607c861c8247 0x165a0d1c0f90c3d 0x3e42cd428381f2) (w 0xdb607c839a8567 0xc721cbc0f913fd 0x3e449a431d81f2 0xfb607c8ab88737)) (q (w 0x2b9a1fec0f91615 0x3e4271440181f2 0x103e07c8adc880b 0x9ea0c3c0f9030d) (w 0x3e45cc427b81f2 0x104e07c895a8823 0x261a105c0f90415 0x3e4140443181f2))))) (q (q (q (q (w 0x10ce07c87948503 0xc92051c0f90145 0x3e41a0432581f2 0x46607c81188683) (w 0x2bf2150c0f90541 0x3e42eb443581f2 0x118e07c8b6888a7 0x262238c0f913a5)) (q (w 0x3e404a409981f2 0x2ee07c80ba812b 0x32207cc18f0685 0x3e439f83050ace) (w 0xd0e0b48a7281f3 0x27da077c52b01dd 0x2d84189447384ea 0x184c435817108ef))) (q (q (w 0x11ee2a98af50b92 0x88e35c82510445 0x2792241c273055d 0x8cc10b44cd8746) (w 0x14c210bc3c50a36 0x2b443828685097e 0x42e085840a8467 0xe6a0c2c8370309)) (q (w 0x1bcc56780b5057e 0xb5402482d6878b 0x2bc415586a6897f 0x13561ec8558899f) (w 0x1c620d0c0f10341 0x267c24744d7831e 0x16b418782d489c7 0x1e42276c27115ea)))) (q (q (q (w 0x5ac51840998132 0xcb459e855282d7 0x13ce233808689df 0x422286ca6b0ed5) (w 0x2224556846f087e 0xd444b9410995a2 0x19641898163052a 0xec42d541638c1a)) (q (w 0x97e12f8b788a37 0x1f60b8807d07ad 0x5ba1ebc4571139 0x58a08bc825022e) (w 0x149e29a85330452 0x45c234c66108d1 0xaf413b41178772 0x94c209846884ef))) (q (q (w 0x16da299c3b90102 0xed403e453b8566 0x1f62a986530b92 0xca21dac0350249) (w 0x115c20a455981a2 0x7fc1028404882b 0x2bd42d682d71012 0x10161fe81bc85af)) (q (w 0x159a2b0c2b30c45 0x116c4f6457788b6 0x134400f81148b0b 0xffe03583fe803f) (w 0x292015c45b0055 0xae044802b0612 0x22621d86f10879 0x29622d82bb15ed))))))))) (q (q (q (q (q (q (q (q (w 0x941ff858d921e 0xc2441a80070112 0xac0c08a2b028e 0xa1a044c183020e) (w 0x163441a43ff96ea 0x163408781248b1b 0x963b68183004a 0x22401280a50875)) (q (w 0xc2441a8a2b028e 0x41c015840b0302 0x60c08383b50306 0x22615d87ce804b) (w 0xc3c15b87c705ad 0x20d42d780a58576 0xc24012845b0026 0xac0c08129060e))) (q (q (w 0x963f38183020e 0x2eba015c1311315 0xed42244107804a 0x940c1810701fe) (w 0x1c0318954820f 0x60c01a80a10116 0x11243f5886100ce 0x945d78025020e)) (q (w 0xeda012c107131e 0x198a031c103029e 0x28ac07d8181010a 0x18c012847d0fce) (w 0x198a081ca390306 0x18c0818153028e 0x2cc2031c0251472 0xc2447c845b032e)))) (q (q (q (w 0x18c0ac80c30fce 0x1bdc38382628187 0x198c0558af5032e 0x940618309106a) (w 0x30e3f380fb10f2 0x4a4081c30f10ad 0x43e41083a8820f 0x18c083876d00c1)) (q (w 0x604184883510f2 0x3ec51580c3010a 0x452030c1830fce 0x3ec3f34063887e) (w 0x60c22c8b8c8187 0x30e03087e70186 0x30c194848100c1 0xfac21b406182f6))) (q (q (w 0x41e2d281a28187 0x31a0a7c3850041 0x20b41f181490196 0x1fac5d78061004a) (w 0x112451c814e818f 0x53e3f5847f018e 0x9402d86010041 0x1740a58a390016)) (q (w 0x1fac0308449018e 0x33c17a816680b7 0x3444108020819f 0x3401d80a113ae) (w 0x33c51c820f00a2 0x31c0a5844900ba 0x60c0308baf0fd6 0x208406889d682a7))))) (q (q (q (q (w 0x56601d80a106ea 0xbe40b3804d0ab1 0x16c0298159001a 0x1740a780cf02a6) (w 0x60c51c80c70296 0x11243f58baf00c2 0x16e14482e4809b 0x52c10780c7860a)) (q (w 0x19417c872b105a 0x18401281830392 0x13422487eb175e 0x18406780c680cb) (w 0x2c02682fd0306 0x1845d787eb0296 0x275c068898c809b 0xec02680510142))) (q (q (w 0x60c0a580cf001a 0x11243f58baf00c2 0xec4f9400d80ca 0x20b40a480cf001e) (w 0x1840128183001a 0x19422487eb175e 0x3c13f81c2801b 0x52407a803b0652)) (q (w 0x174033882d0c06 0x1fac2248065001a 0x1840128183175e 0x1bba006c061060e) (w 0x213c21f86e31112 0xe6a007c00d0b0e 0x183438284770086 0x9657a886b15a2)))) (q (q (q (w 0x136129841315e9 0x14621d88190879 0x340c1806b07f5 0x1da41a688ac80c3) (w 0xc1c1ff87ed0612 0x2d640a380610612 0xd40cb870b0306 0x20ec3f680f70b2a)) (q (w 0x1da45ac81290206 0x1654183877d0612 0x1863f681831076 0x2c340ff82a905a9) (w 0xc3c21883390b3e 0x21ac18882b7056a 0x158c42f813f00cb 0x217c032406795ea))) (q (q (w 0x1df43ce8af50ac6 0x1fb41848769060e 0x10d2035c74b0f82 0x19c0358abd061e) (w 0x1d2c3ce8af50bee 0x1df418487690f82 0x3456387ed060e 0xa7c3f140678f6e)) (q (w 0x282035c9cf050e 0x286068811b1042 0xf6c138811d1159 0x2843f1858f07a6) (w 0x1da43db80670022 0xda406a80850efa 0x1a6c0a2805d00d6 0x2b1c184830700c2)))))) (q (q (q (q (q (w 0x1c2c3f68183001a 0x11f441d8595032e 0x25a008c1970e16 0x1760a180cb01e2) (w 0x276c2c8809d0a7d 0x94c3e8805d132a 0x1b457a84310496 0x2ac07880cb0342)) (q (w 0xc1c3b4877d0022 0x16540cb870b0612 0x1f043a587ed1076 0x25e432a40118306) (w 0x4dc353405d8d4e 0x5c00c821280c3 0x124025857e80cf 0x1ae0f489528097))) (q (q (w 0x1ed2042c4a3126d 0xb8204bc7410176 0x75459c82af04ca 0x2861758980813b) (w 0x255a05dc2eb0625 0xf6c3bb40c787b2 0x28440b840cb84e2 0x194c2e488071476)) (q (w 0x25342e640cf8aa6 0x3a40914103893a 0xe0c403834101c6 0x194c5ce411b893a) (w 0xe0a0a1c5530236 0x1c943a387b51542 0x51e0a68ac0828b 0x21043d787450e59)))) (q (q (q (w 0x1ab20a4c037088a 0xa0c338414b877e 0x6b40d58248829f 0xbcc17f858a82a7) (w 0x1f641dc846a82b3 0x1c5438841678f46 0x70e2bf885c832f 0x7a625481230ccd)) (q (w 0x1b6a107cb5f0f8d 0xd641468101003a 0x14943be88b303ea 0x14fc5888b790a1e) (w 0x68a0fac779072a 0xebc0fa42638896 0x104c2d5824b049e 0x21a441c81370ef2))) (q (q (w 0x154c2e483950732 0x2bd4435808102a6 0x135c1ed815083eb 0x220c0fa800d158e) (w 0x7620a8c1690ac6 0x6c15985db0576 0x743d2401b849e 0x129c30d812106c6)) (q (w 0x6c455824905a2 0x4e409a824f049a 0x146c1cc886908ee 0x1ecc3a687770f7a) (w 0x21ac040815302a2 0x1a442e486350c26 0x5a42b1855315ea 0x1fb200dc395097a))))) (q (q (q (q (w 0x2b1c1ca80c702ea 0x135c09e8169001a 0x54600d816903ea 0x81c209824f1595) (w 0x217c4a182a70102 0x31c3db856315ea 0x1ddc3d98741072a 0x5440b4874d0f7a)) (q (w 0x2574380401b8036 0x54639c8799030e 0x1ccc0c3895d0df9 0x28c401b41758ef2) (w 0x1cf406a806d09a2 0x5d40c3c13d0b96 0xda0a8c01b02a2 0x19041d5406380c6))) (q (q (w 0xfac48583f882eb 0x9e41fe85f283b3 0x3340a883a483eb 0x6ce0d98a4c84f3) (w 0xda0bcc1790ea9 0x9e41d2827f8e8a 0x2c40fa415182a2 0xc2a13cc5cb0522)) (q (w 0x79441c428782d2 0xf24125838883cb 0x81c43586c90486 0x29340e68af50542) (w 0x1d040df83f30f6e 0x52424e42898f66 0x1ddc0b48289053f 0x6e00d81510f2e)))) (q (q (q (w 0xe9401b87af0939 0x1fba00dc1510036 0x63c00d415182d2 0xa261dc82988037) (w 0x1dcc3c182d18efe 0x81c1b082f085af 0x260429d862905c3 0xbac435811b0b3e)) (q (w 0x1ec16282bf0586 0x172c57a880700ea 0x1e8c129804d1086 0xdf43cf87990e72) (w 0xbce09e82a7097a 0x1e5c3de82890f71 0xbce00d82d705e6 0x32217ac4010b3d))) (q (q (w 0xbe65c4831b0036 0xf0423742f385e6 0x7c49c425b84b6 0x12241c1806d006e) (w 0xbfe3998395097a 0x1de417f816d0099 0x46c01b42ff8e66 0x354036807509a2)) (q (w 0xbfc35381710673 0xe5425e85530b92 0x210217fc7330ef2 0x1dfa1b0c43f022a) (w 0xbcc00d877705fe 0xf04036894685ff 0xd8e21f86d3079e 0x12f439e83390b95))))))) (q (q (q (q (q (q (w 0xbca19cc13d072a 0x26a20c3c2ff030e 0x20443db83698806 0xebc1df82070752) (w 0x1b41618981113e 0xba402682530532 0x184c4358abb05d6 0xbcc25e8af515a2)) (q (w 0x1ecc3a082ff054e 0x61c00d87b90f7a 0xbcc0c389ea85e7 0x1b400f4187831e) (w 0xe643cf42f38e7a 0x14d217fc01b0bea 0x1e0a0b1c3b902c6 0xff21bac7a306fa))) (q (q (w 0x6f42ec861b05c2 0x1d415f82c305d6 0x201c435884304a6 0x1dcc4dd873d15ea) (w 0xdd418d87990e72 0xb8615384bd02d2 0xb844be82990f79 0xb8600d82ff05f2)) (q (w 0x7e406a8bdb0ddd 0x1b6434586a10c12 0x17341958503089a 0xeb44d181db006e) (w 0x12cc27183af0fd2 0xdc44d888bf052e 0xf642b481df0cbe 0x9e40f2403d807a)))) (q (q (q (w 0xf43e889f7159e 0x12f43bf874f0bea 0xd8424e403d854e 0x201c33e822083b7) (w 0x1d5c1a789810506 0xbac14a82530f8e 0x1a1457a886b1086 0x6b416d41df95a2)) (q (w 0x83c0ba85ef07ba 0x65422283af077e 0x196457a85ad100e 0xb0c0bacad10d3a) (w 0xc5401b80e303be 0x1b403d807501aa 0x1cf42e5829505d6 0x12f40ed813d1086))) (q (q (w 0xba400041df854e 0x94c382806b05d6 0x16b45bb8abb1262 0x1f5457a861310d6) (w 0x615384bd0f8e 0x134401b80e302e9 0xb0c175806d01aa 0x1ec03a85cb057e)) (q (w 0x4421825308f6 0xf40ef81db027a 0xb8415381870036 0x12dc25c85308003) (w 0xea41b48810807b 0x1b41d783bd077e 0xa6415f82c305d6 0x1ef4421825308f6))))) (q (q (q (q (w 0x81c4c041758f72 0xbac1748253030f 0x2bd4309886b1576 0x5d40efc7b703b7) (w 0x1d0417082a7097a 0x43dc87770f66 0x6e2d780018036 0xb8413f82f302bd)) (q (w 0x44f5801b0002 0x1e8a000c8cb031e 0x1a140b1401b8732 0x2cc2ae897e82eb) (w 0x103c14181a30d4e 0xbac348859f0b4a 0xef41df807b00ea 0x210c2b182bf0586))) (q (q (w 0x5d20f2c299009a 0x1dfa05dc60d0176 0x432107c7730636 0x1e0c3b7871104e2) (w 0x9e61688772821b 0x1e6439c81e50f3d 0xb464288036852f 0x2bd42d6847d0219)) (q (w 0x4bc17684ce821b 0xbce54d8ace85c3 0xbe60d58aff0e9d 0x1f6217fc73f0229) (w 0x1f1c3ab87a30a66 0x1dfc5d3804c862b 0xc6e0b487790e66 0x11dc0a9840f132d)))) (q (q (q (w 0xe64179436182e2 0x4c141867c85e7 0x44c15180c105e2 0x1d6c590890d06b2) (w 0x1ccc3b987830efa 0x172456886590eee 0x2cb43ce43698aa6 0xdd62a985c90f6e)) (q (w 0x13c428787a90f41 0x10fc35683af040e 0x11b44ab837500aa 0x1540b4829e80ab) (w 0x158c33c83690002 0x14ac000846d12ae 0x4236864880ab 0x2bc12a853a86d3))) (q (q (w 0x107c24b83990096 0x2c8415180cd0026 0x1dcc3c1877d0eb6 0xc341e242558e66) (w 0x1c44383824d1156 0x4bc09c847b0e16 0x5a41cc80811136 0x4be57a886b0002)) (q (w 0x5a43ce86c505e5 0x41b48255025e 0x24a02ac05508fa 0xdf43da87b70102) (w 0x4153864d1712 0xb841538b308127 0xda4049864d08fa 0xd0c1f2405580aa)))))) (q (q (q (q (q (w 0x234c27840938eee 0x1b041e481e7122e 0x1ccc3bc82a30542 0x19e42d7877d0f06) (w 0x1540008b210ac6 0xbc4105412f86d2 0x1cf400a857f09f2 0x107c192420b8b96)) (q (w 0x130c0a4809506a2 0x207419586ad0806 0xd741d483ad075e 0x19ac33c820b06a6) (w 0x158c403806d002a 0x1cf42e584a50942 0x1ef43e787d5027a 0x40b487c70eae))) (q (q (w 0x2ccc01b40958a56 0xea41d683af0676 0x1600288b706f2 0x22c41c8a4308f5) (w 0x154c2e4800500da 0x15400080950546 0xea20a4c12f06d2 0x19e41058353152e)) (q (w 0x1a40368563100e 0x1d8c56b87691482 0x14ac00081690292 0x526097836900aa) (w 0x2bd42d682711261 0x15415d80948417 0x156097814906d2 0x14ea04ac10b0545)))) (q (q (q (w 0xda097c2c504ea 0x232c02a4149914a 0x3bc045809480ab 0x1b0410780cd0b5e) (w 0x1e0c3bf8ad104b6 0x17d2066c0550002 0x3be0b489bb0512 0x3be0778399052d)) (q (w 0xcda12ac055062a 0x38c0674289854e 0x42e0858880852f 0x384022828305a5) (w 0xdc085876f0d4a 0x1cf400a806d052e 0x1d5c3de87f3027a 0x172457a81690f8e))) (q (q (w 0x522085c3950aa6 0x2b4432c82a307aa 0xba41758b228293 0x1dac403831714e2) (w 0x1d94397876315ae 0x456886850ece 0x408581490576 0x33427a805504aa)) (q (w 0x11b42288314819b 0x114402a820e8217 0x52600080cd08da 0x4e409a82bd0a75) (w 0x125c503839906c2 0x5a415382a30026 0x154c2e48ad10c1a 0x1d3c3cf8af510d6))))) (q (q (q (q (w 0xcdc09cc41f0f86 0x2b4432c879f0206 0x1ce40f241038002 0x79614c83b90f32) (w 0x154066810b0206 0x11b422880010292 0x9e2066c001019a 0x3be02a831501de)) (q (w 0x5a444083d5053d 0x3be077800100aa 0x1ef43ea820b0edd 0x1d43a2812e8207) (w 0x1a42e580671262 0x1da43b3872f0ec6 0x40c57a85ad02d2 0x406680ef0b5e))) (q (q (w 0x3bc2d781030576 0x4e41d34069819a 0xc540f2831505ae 0xcdc02a800105ae) (w 0x288c2bf40ef80aa 0xafc16180750482 0x13453887d71086 0x1df43bf877b1642)) (q (w 0x1a143bc87330f06 0x4250866b15a2 0xba458a8a228207 0x210c2bf84fb00ea) (w 0x1f645bb804d094a 0x1f1c3ab87cf0faa 0x612085c4a10cd6 0x1d1c0c3412f88fa)))) (q (q (q (w 0x178a09cc7c90f7e 0x103c141822104ea 0x12e42d2859f0d02 0x4e426d8a710fca) (w 0x11ec44f82c300ea 0x210c12982e905d6 0x4c081810b025e 0x2b4434282a71102)) (q (w 0x2bd443584a10cd6 0x40b485630cf2 0x1d9a081c39508ca 0x1d4511410b8576) (w 0x29c40e8857f05d2 0x1f5c5548317009a 0x1a143b487651482 0x136c3f28ad1072a))) (q (q (w 0x4250866b0216 0x16bc08680c90576 0x15406680ef0206 0xf2a02ac06908ca) (w 0x2bac2bf40698736 0x1a6420382cb09f6 0xba417585a50d02 0x13ea066c4a10d26)) (q (w 0x482077c203044e 0x5c42bf8015008e 0x9d416682cb0d4e 0x16940de8699080e) (w 0x154c2e482e905d6 0xfa081c4a10d26 0xc3453785350452 0xfe26d82bf0586)))))))) (q (q (q (q (q (q (q (w 0x2bc4058826b0501 0x25741a1410b8d4e 0x4be47b82a2821b 0xea2086c8cb0219) (w 0x2e9c36083c9158a 0x1b43298169153a 0xc6c2a985c902e2 0x10fc09741498eee)) (q (w 0xb443c18149093a 0x408685af0f06 0x212440e8056825f 0x13a447b81d90082) (w 0x16e2020c21711ba 0x1040a4c4af095a 0x1ef413f801b0083 0x1f6447f8362830b))) (q (q (w 0xe2c47b83eb0676 0x61e0c283151102 0xe6c1f684a91629 0xff417482eb0cca) (w 0x13d4129884300ea 0x128433587570f8e 0x178a0eccaf510d6 0x1f542b688b104ca)) (q (w 0x1f3c00381d9095e 0x38c3de873d002a 0x61c44080370d4e 0x6a003c1850fb2) (w 0xb84388847f0b72 0x10ca00dc0070ede 0x28c03b825904ae 0x7f415585e280ef)))) (q (q (q (w 0x14a2051c32915c2 0x1dc3d180a316ee 0x1c4423f801b0fb2 0x1cf4170886b01ce) (w 0x1c3b78af50d4e 0x1f1c3ab87cf0f7a 0x4bc08680550002 0xbac0588068800f)) (q (w 0x2b3c4fb807505d2 0x1e6439c8171040e 0xe642e4879b0f3a 0x1e5a00dc5530d4e) (w 0x8401b83990e8a 0x6541d784f080d3 0x1415140778a32 0x17240b8806d00ee))) (q (q (w 0xdc56885530cb2 0x15414380690082 0x146427840058002 0x1e6439c803e8083) (w 0x281c1cc8abb0f36 0x2b44342860d02d2 0x1a627a89e102e2 0x403480010035)) (q (w 0x4340978007000a 0x5c403680948037 0x6c16885530b92 0x1a60868001000e) (w 0xca203bc2c30c5d 0x1fdc37580a38eda 0x3543b386cb01b6 0x61e4828198830b))))) (q (q (q (q (w 0x96c0c2891f0946 0x2b44028832b0192 0x5c403684a10cd6 0x1a9c06a85530b92) (w 0xbac03b85e280a3 0xc5c554876505d2 0x1402a80510576 0x1a9c00d812f000e)) (q (w 0xb44086800100d2 0x2144264005800e 0x232c002400792ae 0x6e1e68040800b) (w 0x1ef2028c9a90751 0x1202ac7cf1006 0xb9c5ab4005831e 0x139c51b824b15da))) (q (q (w 0x2a9203bc00500d3 0x21642689f10ade 0x4364c5889d0651 0x14086838d1735) (w 0x1403b83f30a96 0x97c4c9817680ef 0x249a086c4e7046a 0x139c0868aa507ae)) (q (w 0x4be2738556821b 0x29b201cc9990071 0x1dc0974177883a 0x54c2094077800a) (w 0x10fc356412f90d6 0x1d3c3e1807c830b 0x1f64be85f50f3e 0x1f41dc89bb00b9)))) (q (q (q (w 0x1f603b897d02d2 0x25f40cac7450635 0x1cfc03b807d006e 0x1b7c08b830080fb) (w 0x2043bc87330efe 0xcac4d58498822f 0x2cb42e38633073e 0x2041d98605022e)) (q (w 0x66629987b8822f 0x45e08b87410f66 0x45c3cf82530a39 0x281c4a3411791ca) (w 0x8820ecc1690bea 0x1b8c06c89810d02 0x2e9c04080750e72 0x12dc14a8229025e))) (q (q (w 0x94c08f8abb1452 0x21a44c5837b03b2 0x184c43588250b52 0x5a43ff86610cb6) (w 0x45c06cc45b087e 0x33a08bc2a7097a 0x2d8c3cb89bb0286 0x1ab421184211212)) (q (w 0x1a4c2a3863502d2 0x21a407180e90942 0x45c01b85530b92 0x1dc03e8287097a) (w 0x2a9c3b9407d800a 0x45e010827e81d3 0x11a208fc97d01d2 0x1dfc5d38253025e)))))) (q (q (q (q (q (w 0x1ee20a1c1690ef2 0x3642b34117822e 0x1e5c56880ba81b3 0x36401b87450e82) (w 0x47c0a1811704a6 0x36625e8575054e 0x29e05f80a70acd 0x2fe2b3845b14b5)) (q (w 0xee405f8373006d 0x25f4074813d014e 0x6142b340a78a5e 0x1dc03e80d9014e) (w 0xcc43d24077800a 0x30433e828300fb 0x18d433c890d0226 0x158c17886590b92))) (q (q (w 0x1df4568855306b2 0x1ccc3bd87731642 0x2c54066810a814f 0x158c252866b0cf2) (w 0x1e6439c879d0942 0xe6400285750f36 0x14ac4ab80a7027a 0x1c3be40a788da)) (q (w 0x12841d783590cd6 0x2e9c19685ab09de 0x1d140b4877b0ee6 0x1dc0538021006e) (w 0x9ac28d895e800f 0x2bd42d68b1714f2 0x2c540668aed01de 0x15d44ab87b7094a)))) (q (q (q (w 0x1ecc3a087770a56 0x1284335846d0f2e 0x142b186790f6a 0xbba053c00700ee) (w 0x172435980bf8902 0x3742a980810dce 0x1e5c0108037012e 0x1403b8007014e)) (q (w 0x1de1be831a800f 0x35c16082eb0809 0x150c3718abb057a 0x2b442e5873d0c1a) (w 0x1dc3cc879f0e72 0x1de00380050636 0x1c03b8195006d 0x1ecc0cc879680ef))) (q (q (w 0xa1c00380770e82 0x8ac5c140079196 0x1de15888c7177a 0x24aa04bc3410939) (w 0x29e1e184271292 0x3661e189491229 0x3be421895d1535 0x139c04283f30219)) (q (w 0x1a142938aec8217 0x1364007410d95a2 0x6c43a384c50572 0x44e250866b0356) (w 0x6ca08bc69f0871 0x1f6c356411f8372 0x2f4209ec26f0912 0x18e20a1c11508ae))))) (q (q (q (q (w 0x3fc08f418588aa 0x27343a940f581ea 0x47e2ad8a6881ff 0x52a0cac1b103d1) (w 0x7d40b8414b889e 0x1a9c2e480b10522 0x6662a989f7159e 0xcd20d8c46d00ed)) (q (w 0x3ac07380e10ac2 0x9cc13481008367 0x169c24482af00f6 0xa3c13d41d98942) (w 0x264199810083cb 0x7a626f827304d2 0x7543ef82af0f76 0x1d6c3bd87330ef2))) (q (q (w 0x128433585a70efa 0x1ec0f282ae83eb 0x2d120f2c04303aa 0x2004024821d0242) (w 0x384073816d0bd2 0x1c40f2816e8093 0x16ca038c8250bee 0x540b7c0830566)) (q (w 0x18a101c043015e 0x154c42a849d114a 0xa6c23382da80c7 0x82e57a85ad04d6) (w 0x6f41cd841108e5 0x13fc289835d0416 0x1cbc3b28a410f22 0x75c0e885630cf2)))) (q (q (q (w 0xebc01c420b8ece 0x12742d5843f10e6 0x3b404e80868073 0x2ce45898abd032a) (w 0x17dc27a81d5065a 0x21e250866b15ea 0x2762968b0f0d6d 0x15341e88a8f0afd)) (q (w 0x22ea107c4a10d26 0x143c4ce422794ca 0x6e60dc84908457 0x2a1212ac00d158d) (w 0xf6c08e4257811e 0x128c5ca83d8823b 0x141538b6684b3 0x20c287857c84b7))) (q (q (w 0x1140fe85b10a0e 0x209c1578b0d002a 0xe5412981d51002 0x21ac568868504e2) (w 0x1f643e78af50bee 0xaec3c187570f8e 0xdb212fc46d000a 0x1541aa834101ca)) (q (w 0xcb423e87bd02ce 0xa2412a88531276 0x154c32c86350c8e 0x1f643e78ad10772) (w 0xaec3ab87c70f46 0x156236864904be 0x54110857d0105 0x173c15785b10cfe))))))) (q (w 0xbac1658205161a 0x1a1444f886b0bee 0x200438282b7056a 0xa9c5688af5062e) (w 0x1d5c1ca800504a6 0xb3c7d90f8e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(2,16644522015),(3,113262180171807),(4,98967590600839),(6,1761313),(7,9187559540175704539160),(8,15704342561),(13,9150670557278186881168),(15,1040449725315358862),(16,119861197521010),(17,136903090692231),(18,17115838832783799473094385795219021842),(21,1121515618656813170),(22,1058472920454586482),(23,131952066846832),(24,113811735502881),(25,64987400504012844940984455),(27,14362820694),(28,72846303991413845055160352),(30,202317723639856),(31,911160443089524823708710445090),(32,1117025214511497424),(36,262474420308425724203454652439),(37,58830448975883),(38,4169414539314941124622),(39,1121528812796190873),(40,1058462474624950414),(42,9150643532928690053175),(43,114363102093451),(44,655389),(45,465521978768795551508016021619),(46,7969961763792337756186),(47,16174653495),(48,409845160357314579),(49,1040445325859299360),(50,8783060814951904854053788800262162),(51,517972787932028935),(52,1121528814138875936),(53,20267221033),(56,1072090532207288853195393327126),(57,1085496717980836020),(59,132506923581626),(62,12322888955435275247623),(66,1121528814138884241),(67,71028598223926865468809271),(68,136354877718583),(73,104580127014836858540998687),(74,8486470661638013960313),(75,1837523629387644960),(76,284758551601791832739608313890),(77,14362787926),(78,9187496464489939107954),(79,75264635322574959376261330),(80,50180425894266592825286160888082284578),(81,968386080339574898),(82,9149850803176737030150),(83,9187564036628506329202),(84,747790745615525802462866235440),(86,1085482420772519966),(92,916177787583101432530488442964),(93,8356649896469834601653363630424096),(95,136899735003250),(96,901329760518984575620118863948),(97,972895731307823218),(98,950359589014364275),(99,8892389116448660373618),(100,136355549462640),(101,65893319875754501448589363),(102,492748808054210104164257477494990757494818),(103,156547502900490542402913964823707813822470),(105,136903896252530),(108,9187514497032605253746),(111,8855256894083166822423),(116,1080977172749492282),(119,927803650880266272),(122,8523364149783419871370),(124,131953945624688),(127,9150643533480527052914),(128,32342455257716895141478406),(129,163354645944955315847611964280853858877471),(130,1787947744971800582),(131,247613398103517349159771635746),(132,47756739199269914879983646),(133,9187564043224971616371),(134,297139765346391501690844233760),(135,954876934013198478),(136,10551947455322220773387),(137,75264487744112172330311715),(138,127008090284239),(139,986407080080015510),(140,47189622311702688609602414458645487642),(141,156546838469044242619863246397053558013962),(142,9186996512698122256406),(143,134697892593714),(144,1823976541990764550),(145,1841990940500246534),(151,15975330754185635553294),(152,136902956515442),(156,6125867125758188055375005291511852),(158,571990866776021933899389329430),(161,1121523315238363278),(162,4665494005708967104870681561120800),(163,35364769950886800243654695),(164,74962293200719307907653746),(165,66528037380128),(166,1824012830304206920),(167,1625818158386462726),(168,113254932422687),(169,20267163662),(172,1085496714960543858),(173,1121528809910419486),(174,6715331001493094449206),(175,16644489368),(176,136903560626290),(177,68462706006797076615649057241429196832),(178,10200817688),(179,41210936160200664203361761165056458784),(181,4243161012350258241551),(183,193128923104871765245213884422),(184,1288047087694594062),(185,1121525514999611506),(186,8356649896469834601647316048035872),(187,74055082110966301847634034),(188,1053962173532463302),(189,1294369),(190,2150183024433192946639856491315210),(191,1121523315238363340),(194,136903493099634),(195,1058470171676106866),(196,1121528813870309583),(197,5838725145),(198,69520835506141546326319119),(200,43435675607057),(201,136905036882101),(202,4206335084793312657414),(203,5801383212056397883288890477117471),(204,282282669899700407778874220570),(208,5866771764703640297614),(209,1837523629186318408),(211,23623041056),(212,391858252256043039),(216,1085496718249115763),(217,193140409412957761349448032266),(218,1121523313493368946),(219,98416089710726),(220,9150666051473898553478),(221,111234457600773039487164461),(222,14905419600110310195234),(223,1085496718316462287),(224,8671010155020405497970),(225,9150639002934877700138),(227,1085492317383893107),(229,194621209362531),(236,19109822904840388575423500195379535894),(237,279806791407756816896328220704),(238,8671010166567828144242),(239,38884340721807665523239063332728356896),(240,1040455772025569414),(242,6287829258592954823230600203386895),(243,1085485721588998279),(244,1282446674325913446501296919814730836045250594),(247,9187564045975429071030),(249,1058472916629209118),(250,4746653355894327899029282692218902),(251,132506923434153),(252,136355549880457),(253,1010270902122921203043815292947),(257,23575307996205114928005135),(261,318542514434560526362806688835797975908391),(262,10994736881380184383498),(263,66194370739048437453832234),(265,517972787932479526),(267,1085496716705767610),(268,503677388429974213412066381604505008832546),(273,91282533294887400533901326),(274,9150404803113427607606),(275,7261696918846990185164403112599607),(277,1058470168655405131),(278,10670751777),(280,126454307012641),(281,4169450606049607680042),(282,1121528813870252205),(283,136905574195376),(284,14564114486),(298,704545),(299,8671005660219421483147),(300,916146661986501892092209881143),(301,136351925387319),(305,15053088154683460649032),(310,157783609909262),(315,11289668611578869784594),(318,490934144315301922),(321,1751918947952836614),(322,102816350888050),(324,1117024662808092704),(325,8670987641972487307402),(331,156547502900490542402913964823707813863430),(332,66528037437472),(336,450378656582459409),(337,126456119214201),(338,1121528264315601077),(345,1769933346462318598),(375,136902889119858),(378,2028377149487147582856308617043978),(380,166042362265635),(383,127008023109664),(384,279804675270969081088132251676),(385,65289927304997659861041304),(395,1117024661197520928),(396,819698566112215071),(398,2332739578539236703331272804810784),(399,1080977172481114166),(407,856725237389638850569405161502),(410,12027664488512367419398),(411,1117024662809133088),(412,38385657297625856647109243543734190111),(415,43985767284767),(416,1837523629521952844),(422,136903291977842),(423,7464223873909382567507512227364898),(429,16711868620),(431,12175256455500821782538),(434,136903627735221),(437,1117025214511497404),(439,8523328107241766830103),(443,122414291183437625738649622),(449,2332729671694228797331117286088726),(455,129206643695786),(457,465522895143708307142464802077541291606022),(459,14942272545964605792262),(460,43432857034778),(461,31133529438102815655477258),(462,65289927034731647728173070),(464,131952066560054),(465,359),(466,1085494518420791410),(477,391843406298734606),(483,75264155635160452833616006),(492,129208120270962),(497,842271545871089778),(498,190221619118106),(499,8855491060922825105507),(500,7637668203529170501777),(502,50180385232885341968700090921890496518),(503,12281397278),(504,117112149532786),(505,15705333875),(506,981902925864427635),(507,118211661160562),(508,118211795632242),(510,1823976542863245327),(512,14351814606019314769930),(515,112443752355270242096021554),(520,14942272559708702466054),(521,130869909538289826031460366),(522,136903627808882),(523,1121528813870301336),(524,1058460275534192779),(525,4125801216374089959042716460785138797541392418),(531,16712114290),(532,1540279456911474710),(533,1540279456911376406),(534,1540278906820018198),(536,1072086299343593208859802615822),(547,69823841872944780985753714),(548,10604380193),(552,1058470171944542394),(553,1837523628850413593),(558,136903761952921),(561,15975330746489054158865),(566,15436898419),(568,143617366974359995321851920390),(573,265738768441663502),(577,11437499269896189689875),(578,963870386419859479),(579,1504258906229694481),(580,17594266599438),(581,131955959644316),(582,846816880043695580120248672326),(583,1058470170803470504),(585,4243233078744013463607),(586,972895730904850567),(587,43432857034774),(588,8043753311868605218931),(589,1771058585456223633422),(590,720928),(591,48382538547232),(592,420),(596,194621209395299),(597,10551929453568162258970),(598,124259244089458),(599,15705358563),(600,124259109585010),(607,1414163272303001611),(614,517972787999858726),(616,1040449725315334286),(617,119310971953294),(618,71032915243979706371031154),(626,13282196226605859799080),(630,517946396431958049),(632,1117025214578606288),(633,3357699275819103510550),(635,124259378307186),(645,129207784546474),(646,8855274924974552252467),(650,1080990366620844071),(651,1117021912754921587),(662,136904365719666),(663,1080977172481056822),(667,1121528812796502220),(668,1080967826968477808),(669,212942008510136900825406062598),(670,1121528814205984944),(672,1099002568590942322),(674,136905036890226),(675,1666451723256750181),(677,9187564043226314358990),(679,1117022462577901683),(680,1671325),(681,428),(682,74962256307208068395270259),(683,16712007794),(689,416),(690,124257364779122),(691,16711876722),(693,1121520564311597170),(694,8338910223695174844530),(697,1121525515335155826),(699,136903627317362),(700,355814609279770649),(701,424),(703,58830449360938),(704,16712007884),(706,136903627546777),(716,515045622238861879591110434838),(719,14315123789751604543522),(722,15089887040847405711394),(723,3449143),(725,655392),(726,3547451),(727,136351925583930),(728,3186959),(730,1040449725382910154),(734,3514653),(735,8043600130098720235574),(740,3514655),(743,14647165183078376472610),(744,14794739135668052885538),(745,3187043),(750,11031603344631304355874),(753,32438948806682),(756,56628540162062),(762,8855419042361449373723),(763,3547447),(766,136351656951841),(767,16644243511),(770,409871548636438542),(771,247606446115881701997610811420),(775,12617969311018801094687),(776,62127709061152),(780,3318087),(786,711649014735487006),(787,1058470170803519626),(790,1035908187906162790),(793,3481935),(794,3514703),(801,3449175),(802,927841589400092687),(803,3514711),(806,136351924568119),(808,136355548889143),(809,3514715),(811,9187496482084272898162),(814,62129655373856),(815,1080944184179867760),(820,29922832695026112912244742),(821,3449191),(822,3481959),(827,616566986015657720641381187614),(828,3416427),(829,3481963),(833,1116972981198831736),(835,129206173802669),(839,127008760782983),(840,3416435),(841,3449203),(851,17594266632214),(852,1035947773277192231),(853,1121495274805854322),(854,5906235424),(855,63779392733266),(858,10201727009),(859,136904365981810),(862,98968060395688),(867,136905372565582),(876,1058473471284396146),(889,58827899101234),(892,1549697656571709014030),(897,9187564045424532250829),(898,3221569574),(920,819735405792378934),(922,837749804301860922),(923,1117025214175772877),(925,1121520566325100658),(927,1777696),(929,981864992377716826),(932,1017931725836279922),(934,119857371365409),(944,16712114380),(960,23624032288),(968,517973337956999210),(978,1504245711217672223),(981,1771058585456223633425),(983,1117012560395837527),(984,16175014064),(998,136905573966035),(1001,896339319089276680710371368990),(1003,108203325485551235583762470),(1006,1639370194860736556),(1007,886435798775119776134854410298),(1008,119857237147681),(1011,1245217),(1013,10604478497),(1015,113260301500449),(1018,770202407363797126),(1019,1058459725644046478),(1020,2941215),(1022,120906233092572646318964786),(1024,56628540211214),(1026,31133049948876931300982798),(1029,126454441230369),(1030,1080950781651853342),(1031,517972784979566618),(1038,132505379938511),(1039,544997684231667760),(1042,3547423),(1043,1360143716006101034),(1044,269902968788123804504984715298),(1045,3959816221),(1048,114363101986887),(1049,9187559539076192723097),(1050,12214255649),(1054,202317723697256),(1055,1360145915297792014),(1057,7583793184),(1059,8043712770668483002454),(1061,16375980203),(1062,132506923630800),(1063,136904768675993),(1064,8120885280),(1065,136349911810081),(1066,3514721),(1068,12618090908207934595091),(1069,131955220398129),(1070,136355146809450),(1071,3416379),(1072,119311441690777),(1073,7969714102104837243027),(1074,3481903),(1077,3547439),(1081,1117010367546597430),(1083,136905573982361),(1084,102265050841121),(1086,5792966772361025167496),(1088,1117024664419754118),(1089,3416411),(1095,1035930179346415677),(1097,837768498012176429),(1098,8633787858466026315806),(1099,113813212414094),(1103,226506979254304),(1105,16711876812),(1106,193522167373856),(1110,136355146186807),(1111,8486466158039661658246),(1114,1657439569421631536),(1116,810742502202261534),(1117,1612345298024710199),(1120,11142914413086481104910),(1123,132506923581610),(1125,219),(1132,129207784399021),(1137,124807254859944),(1138,16711876713),(1140,233649442471950),(1144,819734300642762767),(1152,1040449725517127830),(1154,129207784562893),(1155,1585333594590093344),(1161,114363102478471),(1162,1035946675981140174),(1163,1035945575999725770),(1164,202317723697231),(1165,129207784603855),(1166,10551929453568162258958),(1167,13208413754460270772294),(1168,136904701575337),(1169,1121523315976364201),(1177,8523413693781327339702),(1181,12322934004626561294410),(1183,1121528814205984976),(1188,136903896277207),(1195,1085496717980942542),(1198,157),(1199,33853944681719847509622818),(1206,168229171781655),(1207,13318999609771288756258),(1208,8707921672962785788107),(1213,1666466566462398514),(1217,1044962122311057576),(1221,136903762043084),(1223,1777873),(1224,136905372786904),(1227,1747451634491203618),(1228,136905372663977),(1231,124806650757288),(1232,13097638680886774136866),(1234,16712007797),(1237,16711876821),(1243,136349978919002),(1244,132506923630673),(1247,1777867),(1252,1058460275534569670),(1253,8671005660219488985293),(1258,7637771781922016583734),(1263,136905574113449),(1268,1058466322848104590),(1270,16711876789),(1272,136905574121681),(1274,16175136985),(1275,58827831918618),(1277,62128313040928),(1281,1819509228529131554),(1282,819754099772031030),(1283,1080977170870697999),(1287,981904030141407378),(1293,1121528812863611038),(1296,136904768684149),(1297,2211005499581924213504224828604426),(1298,136350046289950),(1304,63228026216474),(1305,13208337187767973437495),(1307,132506923630768),(1309,12765664862997775466522),(1310,1085462078800461854),(1311,9150638968851158327395),(1312,8634112154473641828406),(1314,132506923581646),(1316,120410348306460),(1318,1040455773166624934),(1326,8523413693780991590534),(1328,134156257697949),(1329,1098998170074448028),(1330,8855473096552094556231),(1332,63779392602162),(1336,1657391190910009447),(1338,1747458235386396716),(1339,9187460452737296728210),(1340,1630362445917470779),(1342,1062978719843827884),(1344,9150287688078612226075),(1345,136905372663886),(1347,13355924648408021327914),(1353,1085496717980688557),(1354,1053941280395296874),(1356,1035941176207327271),(1358,1288047087694594065),(1359,9187564043226314096808),(1362,132505379938449),(1364,1053944579600334891),(1366,62129386946608),(1367,1035926881885814886),(1368,1117019163639873575),(1369,1085495067438088337),(1371,1085497266461343889),(1373,175929444237344),(1374,11437373171306787553299),(1375,767614100285683726121861111835),(1377,2914801757321091604502),(1383,58827899101210),(1384,413),(1385,91284894117785883143143462),(1391,50031738830877),(1392,129206509478058),(1393,1085496716705767594),(1396,1085496718316142761),(1398,4026925088),(1399,32438814507037),(1402,432),(1403,136349106503713),(1404,891425031574052344718489354278),(1407,166033839439910),(1408,1121531013564604623),(1409,503637843795665278203456558679590902759458),(1410,61479228978963046655695382347459690530),(1411,4126065276321770656246495541122595498989338658),(1414,117276946786431952537042978),(1416,132506923434160),(1417,463914196288331787),(1418,196819494387753),(1419,1414189110893436978),(1422,111829881547431942942285874),(1423,1010267275345448851108805279782),(1424,8634112156672665083962),(1427,103916332548268),(1428,936862535235256395),(1429,2040012),(1432,136351656935452),(1433,66526292607008),(1434,11142315362309506523184),(1435,1794265),(1436,13208332681419566997559),(1440,136905573974168),(1441,1121528812259319953),(1445,1085481322938507406),(1447,11807033199946923212832),(1448,48382538547229),(1452,5903674260600472608903),(1454,104576326557677776622018591),(1457,203417369329699),(1458,100066162319390),(1459,136351656951838),(1462,12027736552154121953286),(1465,131951999451169),(1467,1117021362931564587),(1469,7969808679346547925142),(1472,132506923442364),(1476,136353267761230),(1477,1116992775227015336),(1480,1080962878159519856),(1487,98967926169768),(1489,13208386729564038815799),(1492,1080992565912535083),(1495,10604445729),(1503,8671005666816961405067),(1506,9150666051479267893455),(1509,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c5ac81290149 0x2340b281a10d06 0x2bdc429819b04ae 0x2ac40b38183001a) (w 0xa9c32682bb0f9e 0x65459c40a584b6 0x12842fb866b157a 0x201403f807915ea)) (q (w 0xee4129828904aa 0x1e8c3ec87cf1562 0xa9c05282bb0f06 0x10202ac05509ea) (w 0x6e23a801b154a 0x2bb403cc2e706d5 0x131426c8a370496 0x1fe3e784a10cd6))) (q (q (w 0x26c00dc01b0041 0xa9c250866b1672 0x2ac403f40a58f46 0x1dc25182a70576) (w 0xe8c59c407f80aa 0x6561e4804082cf 0x2bdc0ca81670f45 0x1fc12a82bb0f9e)) (q (w 0x15602a80770946 0x22ea032cabd00c9 0x25ec48a407f8952 0x36401041678b06) (w 0x6861c689ca81b3 0xfb2110c07b07d9 0xabc55e81ad01da 0xb2c12dc1d5104e)))) (q (q (q (w 0x9a6153830a84bf 0x2004413804502f9 0x2c0a0bec7330ef6 0x9c4175825b0e8e) (w 0x210c15b829502fa 0x2bd42fb886b04a6 0xa0a0bec4a10d26 0x2c3451880130282)) (q (w 0x14543dc865f157a 0x5f43a7802f0efe 0xd6c04d82570a8e 0xa9c2368451120a) (w 0x17dc435857509ea 0x154250869315ea 0xb9c4ae8a628027 0x197a0a0c4271086))) (q (q (w 0x1e0420c80510122 0x232c20a8141005e 0xbc0d08160805f 0x2b4432c82690026) (w 0x12d42a4401380aa 0x44c2e7402f8976 0x8a41c087dd0cfe 0x136455685310972)) (q (w 0x94c5688685001e 0x28cc3cc400f852a 0x26c0be84b70f7e 0xae442182b7001e) (w 0x12843358575054e 0x14622d8166801f 0x2af4048c0ed0505 0xae437780510136))))) (q (q (q (q (w 0x14341578b0d1626 0x1f2c3bf85150f3e 0xa9c007874f0f86 0x1a4c57a85f710d6) (w 0x147c2a2400f8942 0x146421816105ce 0x144089c2270f95 0x5cc25180d90136)) (q (w 0x13d41538013001e 0x3e02a84a10cd6 0x143c29884d90b01 0x94c41381fd0a0e) (w 0x7fc5814013920a 0x1dec3a3827105aa 0xc3c15b82b50026 0x21ac568868509ea))) (q (q (w 0x1a4c2a38af50b5a 0x1144007800d0942 0x4e02a857508da 0x28c418882030861) (w 0x5a40ce8abd055e 0x1dfc28a850d0f72 0x151c0098b730e9e 0x17dc153846d08a2)) (q (w 0x34250869315ea 0x4e1ca800f04aa 0x6840cd82ef02c9 0x3c00680550026) (w 0x2464115893a8027 0x2442cf40d98ee6 0x2af40ff802f055e 0xadc15a80d904e2)))) (q (q (q (w 0x209c02281ad03fa 0x94c23681d51002 0x9c41878b068123 0x2443bd87470f7e) (w 0x95402a857509ea 0x1454032879e8123 0x2443a787c30efe 0x21ac5688685054e)) (q (w 0x18d457a85ad0bee 0x95425086930aa6 0x5ba032c013001e 0x1140b48abd033a) (w 0x1fbc3b987390666 0x2ce445d8801104e 0x2bd42fb886b03aa 0x24612a84a10cd6))) (q (q (w 0x8c40cd80bf02c9 0x5cc25182530122 0x128c0898055054e 0x954009806502e6) (w 0xa9c250866b001e 0x54141400f80aa 0x7544008abd055e 0x6b40ff8b030b3e)) (q (w 0xadc15a84bf05aa 0xbc12a8253061e 0x1364510401384e2 0xcac1e884c714d2) (w 0xabc06a843b0872 0x12843358af50bee 0x2fe04d806588b6 0x1fa06cc12907d1)))))) (q (q (q (q (q (w 0x2c340b785d30032 0x209c40081ad040a 0x9540ea8abd0622 0x19ac57a85f710d6) (w 0x1b1a00cc1690942 0x1b1a03fc395120a 0xe540078055042e 0xa5415b825e8227)) (q (w 0x17dc4358aed104e 0x6c4007416795ea 0x2bb4125823682df 0x1464213854505ce) (w 0x1560b78055001e 0x6c63bd8b390ee5 0x620ffc95d0461 0x21c048879904a2))) (q (q (w 0x1dc25181b103fe 0xc2c250866b09ea 0x15412a82a7001e 0x2c0a007c11302de) (w 0x20ac15b82b5049a 0x12f427a895d0e22 0x9c42508693005e 0x3c32682bb0eae)) (q (w 0x10ac19581e08033 0xd3a02ac0d501ee 0x1a1444f82eb1052 0x1f1c3ab8ad1062e) (w 0xadc15a87d904a6 0x12f427a82bb0f06 0x3c00c83d900ee 0x7c44c14087854e)))) (q (q (q (w 0x2461ec81f90db2 0x34426a847d07f5 0x594092812701e2 0x3fc15d88530336) (w 0x340c1800103e6 0xf6403b8091010e 0x6153800f0032 0x213c2b784cb0931)) (q (w 0x27b200cc45b10ee 0x24140bf408788ba 0x34622e88a28123 0x1b7a078c73f13d9) (w 0x3de00082b901a2 0x3fe13889a50a91 0x1412089c51f06b5 0x246048811312e2))) (q (q (w 0x1ee404380df0239 0x260c26c883d1722 0x37e5688685054e 0x3da089c4eb0b01) (w 0x44c28780df04e2 0x3c0008a7d0a3e 0x212a06fc2a70136 0x123c28383870ec2)) (q (w 0x37c0e481c50a42 0x232c000800f0122 0xae400c86de8123 0x164a00cc001001e) (w 0x9c42a4855b164e 0x3c41ad851f0032 0x128c00084a10d26 0x164c4df868681bf))))) (q (q (q (q (w 0x15241e8855b013e 0x148400c82710a9a 0x3c25080df0d26 0x1aba00cc4a30002) (w 0x3fc3bb83db134a 0x1a4c078899f09d6 0x6404d84a30942 0x232c0488001001e)) (q (w 0x1d04582409f854e 0x12f427a827104b2 0xad42d2809681bf 0x1ccc07b82b706f6) (w 0x1284349854701be 0x26c0008575001e 0x6404f821b054e 0x403488cb0122))) (q (q (w 0x21c3f34019801e 0x21e412c87e080d3 0x1a2043c255001e 0x32c35740698902) (w 0x25e25086930a92 0x277c4cf852114c1 0x21c03480970ab6 0x128c25086931196)) (q (w 0x95400780010122 0x11e404b40698032 0x2c042a584a301a2 0x2144f886b50ab6) (w 0x95403484e7109a 0x3c0008019001a 0x3a4129810c8033 0x1a6399877f0ee6)))) (q (q (q (w 0x210c15b82b50835 0x21e1f8873a810b 0x2c043828b0651 0x3c2b980008017) (w 0x1f2a000c019054e 0x9cc3fe400f87ce 0x19c00cc1010ba2 0xad44608aff043e)) (q (w 0x75426d84df1576 0x2c843ef877d0efe 0xa9c39987790ef6 0x2bd44358ad10c1a) (w 0x425086930cd6 0x5f40ea80be810f 0xa9c3e887c90dda 0x21c3498271005e))) (q (q (w 0x1f542ba80010942 0x24600082bb0572 0x9c4379830d1669 0x104423e86a8812f) (w 0xadc57f81bd03a6 0xbac04b87cb111e 0x203c37982f905d2 0x9c40178091040e)) (q (w 0x2bd443582a7010e 0x1aba043c4a10d26 0x1094080854d0526 0x137c07680e515fe) (w 0x1dfc0fa81d51176 0x1dec59087df0efa 0x2bd443582a70ef2 0x425086930cd6))))))) (q (q (q (q (q (q (w 0x1f4415d80128123 0x1a4c57a85ad0bee 0x95404880010942 0x81c2764013810e) (w 0x9540488013013f 0x6b417c4013810e 0x248444985a4810f 0x127421f834113da)) (q (w 0x12f403489330136 0xdec19387790e66 0xad436f85af01a2 0xa9c15b82bb0572) (w 0x1a6000801307e6 0x60404d834100a9 0x67c44f8b89149a 0x2cc40b181cd00da))) (q (q (w 0x2bfc41f815f0b4a 0x12f412982b70576 0x154c3238ad10d0a 0xbb457a886b010e) (w 0xa9c18b82eb05d2 0x203c0948651040e 0xbc1f982a710ba 0x156250869304e2)) (q (w 0x9c401780850fa1 0x21ac04384a10d26 0x47c2c9408595ea 0x10c2878283016e) (w 0x20fc2cf834f03a6 0x1a1412982b715fe 0x1284349802f15a2 0x81c57a886b010e)))) (q (q (q (w 0xbac17482e7101e 0x1c32021c2710de6 0x1bcc176804312ba 0x12f402a8575010a) (w 0x9a4000801304e2 0x257443c401380d2 0x4202ac0130087 0x4c02a8001013e)) (q (w 0x27414e82a48027 0x415380558a5a 0x11e453140698026 0x1b7c4ae82ef030a) (w 0x109c42182b905ce 0x1514287865c810b 0x1932048c61105ce 0x2163bf8013010a))) (q (q (w 0x5fc19384471265 0x10e0218084817f 0xaec45682530151 0x19440008af510d6) (w 0x12c2088a22810b 0xaa40e589f70386 0xd3c0de866703a6 0xbac2d280bb15fe)) (q (w 0xadc3e38b77056a 0x94c15d884310ba 0x2bd4342886b010e 0x4c00082a715a2) (w 0x32404284bd0086 0x2a1c3de40a9854e 0x13fc023847d0106 0x167c33385b10396))))) (q (q (q (q (w 0x1f1c17482eb0b4a 0xaa458b40478eae 0x20fc0e781d3008e 0x214c1298aff033a) (w 0x16b433c82070576 0x10c57a856310d6 0x4c04284bd000a 0x32400080a90022)) (q (w 0xb9c0984047854e 0x9f2041c1611086 0x15141738aed056a 0x29e427f850f06fe) (w 0x21c04187d11752 0x2bd42b1886b0cf2 0xa9c021830b017e 0x1a425784a30026))) (q (q (w 0x3ba042c001008e 0x11f424540a98122 0x1e7c54387b90ace 0x19e405487d11752) (w 0x4c02180850ac6 0x402380690946 0x9f41548704810b 0xb9c58b81af04ce)) (q (w 0x29e4287837f0a8a 0x158c2bf85ad0cf2 0x214008820715ea 0x402380690946) (w 0x1ef2009c0430026 0x25743888adf1196 0x415d8b770f06 0x4c41b281608087)))) (q (q (q (w 0x11e296809d053a 0x209a034c96f09c9 0x862042c201049a 0x15d4009852b1642) (w 0x1a4c33587790e66 0x2bd443580850942 0x43be877b0086 0x109c39f8582813b)) (q (w 0x2ee021809d0153 0x2484068898b082d 0x2fe0f78a9f0a46 0x155a010c0a70041) (w 0x29e27380bf07e6 0x4c00082a70176 0xc3425f40bb8086 0x3b455e81670506))) (q (q (w 0x1bb458680650136 0x75404b82af0e96 0x16b42fb886b054e 0x1a4c138802f15ea) (w 0x1ed2032c2b90942 0x1c1400b841108fa 0xc3444781bd107e 0x81c4fb86f305d6)) (q (w 0xadc03287c90e8e 0x4138802f056a 0x12843498af510d6 0x12bc02380430176) (w 0x29c0218001054e 0x10c0098001054e 0xa9c1f980be802f 0x11e00980430002)))))) (q (q (q (q (q (w 0x272032c0850431 0x5c0008011013e 0x10340698656812f 0x25c21386b70b06) (w 0x340218001095e 0x155c0238001802e 0x4c021800109ce 0x4e38186c68003)) (q (w 0x5e39680310545 0xc5c018c685007d 0x2b44018404395a2 0x10e02187668063) (w 0x20d43b580478ede 0x13d4000872f0eca 0x1c940188842812f 0x1ca439687130e46))) (q (q (w 0x25c27a8309000a 0x27600280168063 0x25c18480970062 0x68c225849c8063) (w 0x20f42d285110296 0x74417482eb0d0a 0x94c3828ad109b6 0x1dbc3b38769062e)) (q (w 0x1d9441a876b1552 0xc4000875b0e5e 0x494201845e812f 0x3f401981a50346) (w 0x2204406814b006a 0x73441f851100da 0x21ac41e86f50b4a 0x289416187050d0a)))) (q (q (q (w 0x207c57782e905d6 0x81c5688af509b6 0x1c9c39282531086 0x1cb438c87130e46) (w 0x25c01880050e52 0x5a018c0970612 0x1404b80310612 0xc61d78040802f)) (q (w 0x1cb404a80371666 0x1400b80010e2e 0x11b40bb85928067 0x2bb403b851905ce) (w 0x22c01486b904a2 0x5c1518033004e 0x1400087170e5a 0x13f428784f0804f))) (q (q (w 0xebc014c91306a6 0x19e404a80371666 0x1cb400b82a30ac6 0x1c9c10380010e2e) (w 0xce0028719004e 0xcc036808b0445 0x2bd443582a3004e 0x1400087170e5a)) (q (w 0x6040cf815e804f 0x69a019c00102ba 0x20ac09980590232 0x154c42a85bd05da) (w 0x89401886ac806b 0x5c01a86fb0066 0x1d8c3b2872f0eb6 0xc600080271196))))) (q (q (q (q (w 0x2b3c5a780d90db9 0xcc37d82ed058a 0x1834000876f0eb6 0x3ec04d403395a2) (w 0xb1419586dd0856 0x89435683af0756 0x3542a986470ede 0x9c01887690066)) (q (w 0x8141cd40318002 0xbac0558245048e 0x2d3c398825105d2 0x1b4046808f0d7e) (w 0x2bd4306886b0062 0x1d943ad802715a2 0x2d3a018c0010ece 0x2b44306819500f2))) (q (q (w 0x26c21f84948067 0xebc3b78b330d5a 0xcc55487690052 0x42b180310cf2) (w 0x9c1848027002e 0x5c04e8834802f 0x5c41a83090002 0xba405040178002)) (q (w 0x94c57a884310d6 0x1cb40318016804f 0x1dba014c17b000a 0xc2400b800100c6) (w 0x411640178052 0xa411680168063 0x3cc43140178002 0x1b7c04981a508ba)))) (q (q (q (w 0x22bc39a818b06a6 0x1fdc1ad8bbf006e 0x13444186c100da 0x1dfc38c85630542) (w 0xc2c01187330ef2 0xa62368451002e 0x19f426f87dd1079 0x1ec03a82830b3e)) (q (w 0x2ac44f82e905d6 0x1ee43a18843009a 0x2b443428b5d0f6a 0xce57a886b010e) (w 0xba417582cf0049 0x94c4218a3b0156 0x1ca439287210c4a 0x1a441a985470066))) (q (q (w 0x2efc2b186271106 0x8c482835b006e 0x114427a80170616 0x502014c02908da) (w 0x5c02888cb082a 0x14628089168067 0xa600b80290151 0xd9c57083c70fe9)) (q (w 0xa5a02cc17f0286 0x1341c1807b02da 0x1de43bf87190eee 0x1b9a031c3950e66) (w 0xb041a986d716ba 0x2b84581850901a2 0xd3c0fe82cb0a1e 0x21ac2a38087004e)))))))) (q (q (q (q (q (q (q (w 0xbac44186910d0a 0x158c5688af505d2 0x15d4000884304a6 0xdc46584bd09ea) (w 0x5c185802300b2 0x23619c87b88117 0x22c3a787c30e52 0x232c02c803700c6)) (q (w 0x13d400b830b0046 0x15b2031c029097a 0xd9c1b8817f036e 0x248c2b5800b091e) (w 0xa403183d903ba 0x2e00b830b0046 0x5c011c48101a1 0x2c014c7eb175e))) (q (q (w 0x11c434b84068017 0x18e03d807507fa 0x1841f080b10a99 0x134348829500c6) (w 0x2c843bb85631086 0x1ccc3bc877f0e32 0x2c00b85750002 0x33c1a383348117)) (q (w 0xb3c2638aad0f6e 0x6f438284df040e 0x188c250866b0736 0x1d403d83fd0566) (w 0x23e5688685007a 0x35c01b88330dd9 0x4d44fb86a701c6 0x4e2049c01704ea)))) (q (q (q (w 0x11ec14a82eb011e 0xe5400082531086 0xb62047caf510d6 0x3c2fa806b0206) (w 0x23c3e18ba90fa2 0x217c43580870126 0x5c2ba856315ea 0x232c045800b0616)) (q (w 0x16940fd839a80d7 0xbac0e8869106ba 0x1c142b1857f052a 0x1c9c129820715da) (w 0x1ca439288950e42 0x22c03587130e46 0x232c00580170aea 0x1adc3e6814080d7))) (q (q (w 0x12bc00b877f084e 0x23e27b89aa8117 0x5045d485f50bc5 0x12bc2968265011e) (w 0x2c00b88cb0116 0x232c0a0408b80d6 0x1ac0458729011e 0x1ae0058017095e)) (q (w 0x1ddc08d816d0705 0x1d40a180371196 0x1de43bf804d00da 0x21ac04384bd072a) (w 0x77a045c01715ea 0x4129803d0672 0x23e5688685097a 0x232c04787c30119))))) (q (q (q (q (w 0x2bd443580870116 0x1b40a180828117 0x1de43bf804d0107 0x5c57a886b010e) (w 0x94c041847a811b 0x232c2fa4083802e 0x23404187d10332 0x2bd443580870116)) (q (w 0x20e005806b0002 0x1c9a045ca0f0acd 0x1c4c391872903b6 0x1ac25e80830e32) (w 0x2e0bd800b0002 0x5c005873f1435 0x4e1ca80128017 0x2642035c06d025d))) (q (q (w 0x2a041c4e713ea 0xfbc3ad400b8052 0xa600581690002 0x28ec167813f0049) (w 0xdc12b862706a6 0x194c17482eb06b6 0x94c2a98aed120a 0x1d943b587670ec6)) (q (w 0x2c01480170002 0x2c184846d08a2 0x82c23e8762804b 0x94c57787050df6) (w 0x43b58aa90ed2 0x23e184800a811b 0x960148025011a 0x2c00080330741)))) (q (q (q (w 0x15400b4029804a 0x23c01484af004a 0x1bec5708550804b 0x12f4013882b03fa) (w 0x94c3b2872f0eb6 0xc2401280010ed6 0x2aa401340298016 0x1d6c39787650ed6)) (q (w 0xa401284bd0002 0x2a0a012c00b0612 0x400b83950472 0x8b40058309004a) (w 0x422005c0010016 0x1c7439483b904a6 0x960058007002f 0x8e412988e51559))) (q (q (w 0x2c29782990ede 0x9418480010ed6 0x94018817b004b 0x12741d88262804b) (w 0x9342d289070b56 0x2bb442a82bf0586 0x1c8c389872d0aa6 0x1438e871905da)) (q (w 0x144ae86f50016 0x2c003400582f6 0x1bcc147895e800f 0x2c5427f80cd06ae) (w 0x1c9c44a87d3040e 0x14ac0ad80770436 0x1c4c38c8575004a 0x19e4392871d0e46)))))) (q (q (q (q (q (w 0x2c2bd866d0ac6 0x1c005802108da 0xcba013c025000a 0x257412e86771196) (w 0x2c0ad81c9015a 0x1ae438c8005004a 0xdc392871d090e 0x15ec31985631106)) (q (w 0x2e0058007004e 0x940ad80ad0469 0x5ec00380050016 0x1e15f827c800b) (w 0x1cbc01a88cb0ec5 0x1d6c4ae86fb0eca 0x141848001106a 0x16439849c8003))) (q (q (w 0x2005c08b0d6d 0xbdc00040258592 0xa61088000804f 0x2018c2150001) (w 0x55c000403387c6 0xde0aa8000806b 0x202ac2e50001 0x94106407785fa)) (q (w 0x23618280008117 0x2047c3070001 0xb74000409385c6 0x25e16f8000812b) (w 0x204ec2850001 0x145c000409f85f6 0x29e012896c8143 0x2b4a054c1930001)))) (q (q (q (w 0x159400040ad804a 0x32e01286068177 0x2066cbcb0001 0x236400040cf91c6) (w 0x35e549800081a7 0xc0206cc7490001 0x6d400040df804a 0x3b629c800081d3)) (q (w 0x2077c0f90001 0x9413b400180b6 0x3c601281e480b7 0x1c2024c0250091) (w 0x940314071804a 0x2cc520854c804b 0x1f3a031c0e10162 0x5435340b1947e))) (q (q (w 0x3ce2a985c902e2 0xd601b80350c59 0x1ebc43983db0351 0x154c323809b091a) (w 0x27a401e806a806f 0x2d9c19b868504a6 0xc5a035cad115ea 0x3de17380770fd6)) (q (w 0xf455882bb0085 0x1a141298aff010e 0x10e2bd886515a2 0x3e606484f503fa) (w 0x7f412988271015 0x3e441a857b10ca 0x8bc2aa40f98192 0x3de07c80f70a9e))))) (q (q (q (q (w 0x2bfc12288270319 0x18433440f984a6 0x1ae03580c881f7 0x322024c04902e1) (w 0x3f627a80438086 0x882024c0490911 0x94c02682950482 0x2ac0f180c9005e)) (q (w 0x406982650d7a 0x6b418b82e700aa 0x2d9c348886501fa 0x3dc23685630af6) (w 0x6f40f6883c805f 0x15542a7821b0a1e 0x1ec03a80ab0242 0xa5401e804d0002))) (q (q (w 0xc5c129808705ce 0x15ec4328ad10d0a 0x3dc0178b670192 0x51404d402f8bfa) (w 0x3e448289e906b6 0x3de129846d104e 0x3e600080ab07d9 0x3dc07ec1fd0482)) (q (w 0xa54173802f056e 0x1ec03683191086 0x21940438af50826 0x1a14129803d0af6) (w 0x216401240f795a2 0x1a1441e82330982 0x219457f825315a2 0x38c1bb40ff8af6)))) (q (q (q (w 0x3fc11481bd0736 0xa542bd886515fe 0x2bd420980751086 0x2b443428253007a) (w 0x281404d81e301fa 0x27a4069835b0ec6 0x3dc3b3875f120a 0xc64209806d00f6)) (q (w 0x2bd4017857508da 0x1a442a986470b92 0x15ec43280870ac6 0xf4421829505ce) (w 0x3de568868504a6 0x2b610f85dd0159 0x1c5c0ea8827056e 0x21c27a80f70e4a))) (q (q (w 0x210c14a857b10ca 0x2b443428253007a 0x152428980fa81ef 0x11e42ad883d0f6a) (w 0x213c1ad887709b2 0x1d403d8843052a 0x21940438af50826 0x1a14129803d0af6)) (q (w 0x232c0a240fb95a2 0xab415480fb0136 0x209c57f87c90dd6 0x15ec432831903fa) (w 0x3ee15b82b904a6 0x19cc0de81d50375 0x4055812107da 0xbc2ba82b701f6))))))) (q (q (q (q (q (q (w 0xa5417385630d22 0x1d403d80f71086 0x21940438af50826 0x1a14129803d0af6) (w 0x2d410740fb95a2 0x4353876303fa 0x94055806300c2 0x104c07d8a410ed2)) (q (w 0x1a4457a802f0aea 0x15ec43280870ac6 0xf4421829505ce 0x3dc568868504a6) (w 0x7f403380f8804b 0x7544138801056e 0x9439287170e4e 0xb9c14a803d01ee))) (q (q (w 0x21944218253010e 0x96568857b0d0a 0x2bb2055c0d31171 0x18415a8a0307da) (w 0x26c0f180eb06ee 0x34c3dc835b1722 0x281c03d890513d2 0x1724432804900da)) (q (w 0xbc23685530af6 0x1dac39487c30e9e 0x13d401285150f96 0x2194336806480c3) (w 0x1f442b1857b0d22 0x1dac3e58061001e 0x15d4012874f0f86 0x5ac2f44025805e)))) (q (q (q (w 0xabc132805503fa 0x12842d3825501d6 0x11f43a6880b03aa 0x21f2017c7eb00ee) (w 0x154000803b017a 0xbc57f81fd0156 0x15ec4328b7308da 0x1fac03b8baf0892)) (q (w 0x641a880b03aa 0x84c26681e91639 0xf6c5b180010022 0x11f40ea85470e9a) (w 0x95400687eb1016 0x158c3488b73106a 0x25c2a74001804a 0x4623688c70a32))) (q (q (w 0xaec55840258002 0x2641d68738805f 0x15fc19584b706a6 0x22b42528213099a) (w 0xee2f4806d0102 0x93c26684b70201 0x2004024806301ce 0x1a4c2a985c90912)) (q (w 0x1860d684a1056a 0x87c3e380b10431 0x18411e8aed0576 0x19b4295803b035a) (w 0xee25086930af6 0x2bb2017c02f0112 0xdfc2a782e7000e 0x1e3c8857f0a1e))))) (q (q (q (q (w 0x196120823b025d 0x157c2f8805b0a91 0xcb408080030a76 0x12243af8063003a) (w 0x1a4c125823d1566 0x1cbc23186bf0942 0x136426487690412 0x1d9403284c509c2)) (q (w 0x15ec3368a4115ea 0x1b45a5405b8ece 0x16c18c84130ebe 0x1c03284c90656) (w 0x1dbc3b484630d7e 0x1cbc3b287671482 0x15ec3368af5005e 0x1e000802516ce))) (q (q (w 0x1e72012c07f1489 0xbe3668a951686 0x143c39c8ab70d75 0x84c3c884b70132) (w 0x1bc125802f1746 0x7542f488270102 0x21425b821880b7 0x1bc01784a51746)) (q (w 0x16c0d680610102 0x21942ba852b03aa 0x1284349857b0cda 0x1bac027809a805f) (w 0x1e6c24b857901d6 0x2abc23186cb1686 0x17c01787470f7e 0xa0c53a402f95ea)))) (q (q (q (w 0x1e442bf81d706fe 0x13e2bd88650492 0x84c57c8331029d 0x93c126804f0476) (w 0x20418c80af0096 0x1da45418399092e 0x1cbc3b382391482 0x19b42ba852b005e)) (q (w 0x17c51e402f8af6 0x15d4012802f0e2e 0x1e000846d000e 0x154c2e481530091) (w 0x2e22012c57b10ca 0x48c58f402f8102 0x18c07381eb0412 0x1a4c24488010bd2))) (q (q (w 0x19b40ea84c50942 0x7b457c40498af6 0x16e0ea804f898a 0x54c01284a50091) (w 0x1a2024c57b10ca 0x20042f481eb0402 0x1a6188880080c3 0x27a41d5832b006d)) (q (w 0x1b404081510792 0x20d4006844900d2 0x1a404086c6806f 0x1c41a803700e6) (w 0x1c405800108da 0x129415d804e806f 0xd12027c52b115a 0x2d0c02f83ab0012)))))) (q (q (q (q (q (w 0x11240a8804f0792 0x1b404083fd0ce6 0xabc0d7827300d2 0x20d4075800d03aa) (w 0x169c2bd866d04aa 0x401b880b0942 0x56c0084009800e 0x1122006c46d01ae)) (q (w 0x18403683ab0792 0x1c741958b65056a 0x2e8c24982130696 0x15ec336800d0e4e) (w 0x1c4c391872503aa 0x1c12a88350012 0x10a000c0010a56 0x172003c4f5047a))) (q (q (w 0x1ef443081bd072e 0x142c10f803d056e 0xc5c06482bb02be 0x1c140d681fd00d6) (w 0x1a14146846d000e 0x1ec0ea800115a2 0xfb2003c4f5004a 0x94c004c0870f8e)) (q (w 0xadc15780b5062e 0x32407584ab0576 0x75403d80070136 0x1724000828d004a) (w 0x169c2bd88650aa6 0x1e04484f50942 0x1c054851f1655 0x2b457f40078002)))) (q (q (q (w 0x361298843056e 0x1c8c392872903aa 0x414680070e26 0x1e27a857b10ca) (w 0x143c2c484d90a61 0xfc3b780a90ae2 0x210c008c7650e5e 0x1d9c11c876b04a6)) (q (w 0x1a1400084f5000e 0xd2c0d9400795a2 0x2e8c1098209004b 0xc341ca803d03b2) (w 0x21c15b885d15fe 0xa9418b83370192 0x21945688685004e 0xde0ea857b0cda))) (q (q (w 0xaec17382a50f9d 0xde01b87cb1086 0x9cc15780b30a99 0x2bfc40080670202) (w 0x7545d184df04a6 0x1c943948727112a 0x219414680370e46 0x1a4c2d3857b0cda)) (q (w 0x2ca42bf40378942 0x207c120832b075e 0x15ec33687d7123e 0xa943b7404380da) (w 0x94c17386450086 0x29043b48843009a 0x1d943b387170ed6 0x400380370e5e))))) (q (q (q (q (w 0xde0ea8704800f 0x120a027c8e90af5 0x2a41b5405d81c2 0x1c00080270a32) (w 0x8240e782f480d3 0x13c12384890402 0x2dea035c57b10ca 0x4b422d8709034a)) (q (w 0x36c200809b0dd6 0x122448e817101aa 0x1ce3a385530b92 0x1de11f805d07f9) (w 0x22403fc4d31505 0x1bc3cd86cb0792 0xa34035806d0102 0x222035c7bf0e8e))) (q (q (w 0x265c365807700e6 0x1f2403582a11406 0xa343a387bf0e4a 0x12842d380070002) (w 0x87c189406b80d2 0x19d402d84a50116 0x1ec08281230bbe 0x15d40ea852b00ba)) (q (w 0x7240ad8045035a 0x16e01d8b66808b 0x183401b8801008a 0x169c2bd866d15a2) (w 0x2a0a01bc1d50942 0x56c02480810f62 0x92c29581c90aea 0x1ac0ea803700b6)))) (q (q (q (w 0xde03480070002 0x82410080630735 0x219402782470912 0x11625086930af6) (w 0xcac27f80650425 0xf241d483ab06a6 0x114036864511e2 0x15ec33d8af5051a)) (q (w 0x290438b87670eca 0x7426440458ed2 0x18c02581210736 0x154c2e4848902e2) (w 0x1284349857b0cda 0x8f404c84c8803b 0x934501801d047e 0x1c5c5208769008a))) (q (q (w 0xdc39787650ece 0x1c034857b0cda 0x60bd8001051a 0x1e2368093118d) (w 0xadc15a82ad07d9 0x1f2c55d8253003b 0xd6a01bc7470f7e 0x22022c46d120a)) (q (w 0xad415d8253056e 0x75402280c9062e 0x2b4430680f3006e 0x26c070857b10ca) (w 0x4a400386a701d6 0x87c04540098002 0xff42f08aff1576 0x2454c8a070e72))))))))) (q (q (q (q (q (q (q (w 0x2194070817100ea 0x15ec35385c90c1a 0xe64003855315a2 0x2627a80010252) (w 0x35c024c2bb1479 0x219415a800d0e52 0x1c8c38984f50af6 0x11b4004872503aa)) (q (w 0x4842fd82c68013 0x78c04d80e301ba 0x443b78a05008a 0x94c4218295007e) (w 0x1a140b880d300ea 0x1a9c079875f0b92 0x11b41cc855315a2 0x1d9439784f50252))) (q (q (w 0x1dac3b382390e2e 0x1e0048001000e 0x2e8c10984dd0365 0x22ec01284c48013) (w 0x15ec336874f001e 0x94109400f83aa 0x463ce87391746 0xd41a983e5108d)) (q (w 0xf240f383a90756 0x4a43cd86cb006e 0xd604c8212804b 0x1b341e4807f0075) (w 0xf2435d403783aa 0xcac1a583ab0366 0x19b401b8ba30426 0x4201bc1d50af6)))) (q (q (q (w 0x754004401183aa 0xee15a800c8013 0x3c04380090f82 0x940ea8011006e) (w 0x26c031806d00ea 0x2a741cc80f302e2 0x183409484ab0d4e 0x2bd4412886b15a2)) (q (w 0x1a4c33585530ca6 0x7b400c40098942 0x2e8c34980670576 0xd410084a10cd6) (w 0x182007c1d5056a 0x3c12382530576 0xd2c57a886b056a 0x84c250866b1746))) (q (q (w 0x1c8c393889503aa 0x400487250e26 0x10c2034009800e 0x210c12980a7052a) (w 0xde2007c4a10d26 0x15c39b83a91196 0x3c3b58a1b0792 0x1da43b382391482)) (q (w 0xe643af8a9d0d7e 0xff434b85f300da 0x128434986a700c6 0x2094000812902e2) (w 0x1c5c397800715ea 0x7442140018012 0x13443cc879f10b6 0x12ac06a80e10136))))) (q (q (q (q (w 0x20403d806d0d4e 0x2bd44358087104a 0x94c01e83ec800f 0x2b443428843056e) (w 0x2f12004caf510d6 0xa3c004400f8286 0x17dc03d805d055e 0x4657a886b010e)) (q (w 0xeb41af832b09e5 0x15fc27d835306fe 0x166200cc5630cf2 0x765688685116a) (w 0x18ac00c82b50cd1 0x1ec03a806d020a 0x73c120816d0102 0x10241a481468033))) (q (q (w 0x2dc42c842914d2 0x144c2888019016a 0x8fc120803d003a 0x191c56886850022) (w 0x2bd443580870aa6 0xe0c3dc401182da 0x3c04d80111196 0x20403683f3097a)) (q (w 0x5b457a886b010e 0x6f2008c001000e 0x1e5a00ec6730376 0xff41bb812b1492) (w 0x210c15b82b5003a 0x2043cc879f0576 0x21c4128ad10d0a 0x960b68af510d6)))) (q (q (q (w 0xad43db83970039 0xaec42182b71196 0x9400887d10f82 0x425e8087000e) (w 0x21ac568868500f6 0x280c121401195ea 0xaec15b87c70202 0x8a42cc4025856a)) (q (w 0x26c36980190792 0x90452682bb15da 0xff401281cd047e 0x2bd4435806f00f6) (w 0x660b683f3017e 0x4ac59882bb136d 0xfcc05f8019026e 0x1a9c255836e8033))) (q (q (w 0x2afa012caf5104a 0x640d681af0356 0x17dc435806d004a 0x2fc017885d15ea) (w 0x461f980010022 0x3c00cc68f14b9 0xad43e18a02801f 0x91c104812104a6)) (q (w 0x122407380e10492 0xab457a886b02a6 0x1f0402640258912 0x21ac0a980250fa2) (w 0xab4123402595ea 0x18ec06080b8805f 0xc8419187990cfa 0x100400186690976)))))) (q (q (q (q (q (w 0x92415a82090202 0xbc126824f055a 0x128434980250a56 0x39c07085630cf2) (w 0x3ac57a886b02a6 0x6426840038912 0x3ac04d885d0006 0xfcc05f848901aa)) (q (w 0xe0008011004a 0xaec122820102e9 0x425e871304a6 0x1c9c57a886b15a2) (w 0x472008c0030e52 0xbc39080198552 0x2d9c12988cb048e 0x4438e800f0e3e))) (q (q (w 0x21ac1f980010e52 0x2d9a008c00315ea 0x400183f3017e 0x5a008c011004b) (w 0x2201ac003004a 0x10b400a82ad01ca 0x3441ed88970656 0x232c36b82b50e42)) (q (w 0x3c38f8b670572 0x1b40128729006a 0x1c4c2a986470022 0xe1f980010006) (w 0xcac46585bf0f49 0x229404d40098876 0x35411c8009001f 0x45400740098912)))) (q (q (q (w 0x18d442a80090ebe 0x405f876f0aa6 0x1da438b823907e6 0x1cbc02640098006) (w 0x563b580118eca 0x2600187170012 0x43a012c8a50edd 0x160c2b78329070e)) (q (w 0x26c5688659004a 0x1b432288f1022a 0xc11c87170012 0x17c02440038002) (w 0x341548b028013 0xad44358693043e 0x210c250804f056e 0x12f412982bb15ea))) (q (q (w 0xc391871309ea 0x9600487290002 0x6200bc009002d 0x50c006871f055a) (w 0x2bd45b382b510d6 0x1b400b88cb0e42 0x1c8c0048729004a 0x400184f50e26)) (q (w 0x3624b8b888013 0x5e23c8b37022d 0x1a4c3ab87c71605 0x93c15d82b50556) (w 0x13d418c84a1049a 0x400684bd1712 0xe3a00cc0030012 0x15bc0e38329012e))))) (q (q (q (q (w 0x139c08589f104c2 0x6405f853d127e 0x4001805f0a32 0x2e440148054804b) (w 0x248421c80c501da 0x4a4377845b0b0a 0x36c017817104a6 0x1224435882501aa)) (q (w 0x94004800315ea 0x26a014c0190002 0x2401480358776 0x34423c87968053) (w 0xad400e86e306ee 0x20940b682b70572 0x2bd400388430d0a 0x1e642ba84bd15a2))) (q (q (w 0xa450380810e72 0x2400080250032 0x16423c83f4800f 0x183a00cc14302fe) (w 0xff41ef885916da 0x21c01e801d0c32 0xad4323886b0d0a 0x154c57a8ad1056e)) (q (w 0x9603d82531086 0x3ac1ca84bd0705 0x232c01287b90e9e 0x6404d8013006a) (w 0x400184bd0aea 0x4e00383950012 0x122457a886b005d 0x17fa00cc0c904a6)))) (q (q (q (w 0x6fc00c806d003e 0x1c00480010006 0x257454040078026 0x232c35382bb0f7a) (w 0x4c003809b01d6 0xd4c0c840078012 0x2a45cf86bf0a12 0x146429e810b1332)) (q (w 0x1d7c32280110ed6 0x1c38b82390006 0x1fdc45140098002 0x1dac026806d11e2) (w 0x1c5c11c80091436 0xc00387650e5e 0xcfc26589b88013 0x10ec00b832b12ae))) (q (q (w 0x2812008c49701aa 0x2ba45888b81004e 0x1984007876e8027 0x44009824b0826) (w 0x1d7c32280150142 0x1d9439787170472 0x1c00480010006 0x1cbc439831c801f)) (q (w 0x12f446587630136 0xe54004800309ea 0x8e4000800f022a 0x10fc1ce4001800e) (w 0x48c229853a8007 0xa92003c0af0276 0x2340004009804e 0x12e441e87c28003))))))) (q (q (q (q (q (q (w 0xdc4066400f896e 0x23c0bd80008023 0x1d7a009c01b0003 0x7ca00ac6e30572) (w 0x3ba006c001001a 0x57c00080210122 0x109c5a04017802a 0x121424b80148033)) (q (w 0x2bd200acbaf002e 0xae438b401780e2 0x23c04680150dae 0x10bc4e48a76802b) (w 0x232c1fb8567131e 0xac181401b8002 0x23400d834d012a 0x54046815f0002))) (q (q (w 0x8620684608037 0x2542a2898f00a1 0x5cc2b38021069a 0x54000808d0ae6) (w 0x12c448d401b8036 0x702010c00107b2 0x34c01986bd067a 0xf6401080bb0022)) (q (w 0x6c0af40118002 0x25c571401b811a 0x428c85370a8a 0xdac04a83f88043) (w 0x40108041103a 0x3a409840218022 0x57a012c00102fe 0x540128027811a)))) (q (q (q (w 0x109c2a08140804b 0x9425784ad01de 0x9601380010036 0x94046818902bd) (w 0x10bc0bc4027802a 0x207450d86b71292 0x12bc0a48001095a 0x540008025004e)) (q (w 0x400c40158036 0x2ebc046815f002a 0x1c43cd4015811e 0x660008af5092e) (w 0x159a00bc001002d 0x1fe445d401b8002 0x281c53287cb123a 0xad44d040258e52))) (q (q (w 0x1be456184a9043a 0x94075891d04da 0x1d3c3cf85150f86 0x960008729140e) (w 0x2e2415d8ab11585 0x3c4255402784a6 0xae00085728053 0xc7c04d89fb0049)) (q (w 0x68428f854505ce 0x6c21f845b08ba 0xac27a80150002 0x21c0a6801c804b) (w 0x21942218441001e 0xadc15a8685113e 0x210c568857b027a 0xa200ec0eb097a))))) (q (q (q (q (w 0x179c2f585a70b92 0x142a014c0eb0002 0x12b40dc83290062 0x41ec802d01b2) (w 0x36075800c8057 0x26c008800103e6 0x181406f402d8056 0x1d8c32288730a5e)) (q (w 0xb439787650ebe 0x4400081f31196 0x1daa016c0250056 0xac04d802d001a) (w 0x40f980250022 0x21840618328801b 0x1b426487f70656 0x1eac24d866f0da6))) (q (q (w 0x543e78ab100e2 0x61c25182bb0002 0x9e0008253004e 0x225c0d9806d0221) (w 0x1324262832b09ba 0x179c2f5866b0b92 0x1d5c55887bd104e 0x7f415d83950f9e)) (q (w 0x61c05184a315c2 0x401380d5066e 0x3401288cb002a 0xa401d402784a6) (w 0x1f3c3ab8ab10936 0xaec07582530f8e 0x3427a80270136 0x1d940234027804a)))) (q (q (q (w 0x3427a80270e5e 0x3240128b67004a 0x7da006c08d004a 0x151400d80cf131e) (w 0x6e28c800102e6 0x460008011018d 0x43b780a50f9d 0x4400d89570946)) (q (w 0x9415d8004804b 0x4e00d80110026 0x92c1288ab70da5 0x1eac0ca86d2804b) (w 0x1dbc55880eb004a 0x86c06540258a32 0x127c16182bf1716 0x56423f881d03ee))) (q (q (w 0x1cbc00d80010df6 0x1e45a840278eca 0x844398011004e 0x2adc35f40278036) (w 0xaec013824b04a2 0x4c010809b004a 0x6c46580110a32 0x3400d8b67001a)) (q (w 0x8c00a400d811a 0x2d9c0c7800c8023 0x23400687eb0022 0x15141c880d0801b) (w 0x109c4ef86ab013e 0x3400080150012 0x2742bb800a8013 0x12bc00a80010a5a)))))) (q (q (q (q (w 0x2c04180088017 0xcda004c00d1196 0x745c4400b85fe 0x3ac42884970192) (w 0x2e004800b0136 0x275407a83f71201 0x42da801f00a6 0x20c41c94011802a)) (q (w 0x190c036807b00ea 0x26c43984a1009a 0xefc1de86bf0022 0xa641d7852f0782) (w 0x1dbc3b588cb0ec6 0x24005872f0eca 0x4600083a48017 0x65a009c8cb0016))) (q (q (w 0x172415d87bd12ba 0x232c009809b0aa6 0x4401c40138012 0x2c00080131196) (w 0xd64001849c8017 0x1f543de87a30102 0xe00c82bb01aa 0x1d400b808505e9)) (q (w 0x13415b87cf056a 0x217400780870576 0x4001814901de 0x15ec4328ad10d0a) (w 0x3ac03880888007 0x457a80030136 0x232c004800b001a 0xd6403e80068007)))) (q (q (w 0x19143af81710912 0x15ec31987650e5e 0x112c2898106800f 0xafc0a5849d14e2) (w 0xca4077837b0586 0x107c25680070292 0x1d9439784af0002 0x1d9c3b1876f0ed2)) (q (w 0x17240028ad10d0a 0x2c00680030aa6 0x245b388cb0012 0x245b3818f011a) (w 0x8f011a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h28 h32 h48 h55 h59 h61 h95 h96 h97 h100 h110 h112 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u23 Z1027 23),(R Z2116 u97 97),Z3594⟩,⟨(R u23 Z320 23),Z1268,(R u126 (R u110 Z2375 110) 126),Z3817⟩,⟨Z548,(R u126 Z1546 126),Z2732,Z3949⟩,⟨(R Z772 u111 111),(R u34 Z1917 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4062⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1083 18),Z2174,Z3642⟩,⟨Z401,(R u82 Z1323 82),(R (R u48 Z2460 48) u64 64),Z3866⟩,⟨(R Z614 u92 92),(R u34 Z1724 34),(R u126 Z2788 126),Z3971⟩,⟨Z805,(R Z1984 u55 55),Z3325,Z4111⟩⟩,⟨⟨Z194,(R u23 Z1141 23),(R u48 Z2224 48),Z3718⟩,⟨(R u65 Z449 65),(R u32 (R u28 Z1411 28) 32),Z2604,Z3902⟩,⟨Z638,(R (R Z1794 u97 97) u100 100),(R (R Z2910 u119 119) u128 128),Z3997⟩,⟨(R u82 Z902 82),(R u48 Z2031 48),Z3460,Z4143⟩⟩,⟨⟨Z277,(R (R Z1229 u87 87) u96 96),(R (R Z2271 u100 100) u112 112),Z3764⟩,⟨Z524,Z1478,Z2656,Z3926⟩,⟨(R u110 Z704 110),Z1875,(R Z2990 u62 62),Z4039⟩,⟨(R Z964 u87 87),Z2083,Z3524,(R Z964 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u23 Z1039 23),(R u34 Z2131 34),Z3603⟩,⟨Z331,Z1285,(R u63 (R u48 Z2390 48) 63),Z3830⟩,⟨Z557,(R u127 (R u95 Z1598 95) 127),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨(R u32 Z783 32),(R u98 Z1937 98),(R (R Z3123 u92 92) u128 128),Z4083⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1094 18),(R Z2193 u59 59),Z3661⟩,⟨Z405,(R u28 Z1343 28),Z2512,Z3881⟩,⟨Z618,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R Z2802 u114 114),Z3977⟩,⟨Z830,(R (R Z2008 u111 111) u119 119),Z3335,Z4118⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2233,Z3725⟩,⟨(R Z483 u2 2),Z1447,(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨Z650,(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),Z4006⟩,⟨(R u82 Z910 82),Z2047,Z3465,Z4153⟩⟩,⟨⟨Z289,Z1239,(R (R Z2297 u46 46) u61 61),Z3784⟩,⟨Z530,(R u32 Z1501 32),Z2680,Z3932⟩,⟨Z724,Z1882,Z2995,Z4045⟩,⟨(R u28 (R u18 Z981 18) 28),Z2091,Z3540,(R u28 (R u18 Z981 18) 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1058,(R u98 Z2151 98),Z3618⟩,⟨Z344,(R u18 Z1293 18),(R u63 Z2398 63),Z3835⟩,⟨Z562,(R u32 (R u28 Z1623 28) 32),Z2756,Z3959⟩,⟨(R u48 Z790 48),(R u110 (R u98 Z1948 98) 110),(R u126 (R u110 Z3223 110) 126),Z4097⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),Z2200,Z3680⟩,⟨(R u1 Z420 1),(R u95 Z1379 95),(R (R Z2538 u97 97) u114 114),Z3885⟩,⟨Z622,Z1765,(R (R Z2881 u55 55) u64 64),Z3984⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2013 48),Z3382,Z4122⟩⟩,⟨⟨(R u65 Z232 65),(R u32 (R u23 Z1190 23) 32),(R u48 Z2241 48),Z3738⟩,⟨Z498,Z1464,(R (R Z2641 u119 119) u123 123),Z3915⟩,⟨Z658,(R u34 Z1813 34),Z2948,Z4010⟩,⟨(R u23 Z924 23),Z2064,Z3491,Z4158⟩⟩,⟨⟨Z309,Z1248,(R u110 Z2307 110),Z3793⟩,⟨Z539,(R u32 Z1514 32),(R (R Z2697 u100 100) u114 114),Z3937⟩,⟨(R Z748 u31 31),Z1894,(R u126 Z3004 126),Z4051⟩,⟨(R u82 Z999 82),Z2100,Z3559,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1075 u87 87),(R u98 Z2158 98),Z3633⟩,⟨Z384,(R u28 (R u18 Z1303 18) 28),(R u48 Z2453 48),Z3849⟩,⟨(R u28 Z581 28),(R u34 (R u1 Z1668 1) 34),(R u126 Z2781 126),Z3965⟩,⟨(R u48 Z795 48),Z1962,Z3318,Z4106⟩⟩,⟨⟨Z175,Z1126,(R (R Z2219 u111 111) u123 123),Z3697⟩,⟨(R u1 Z426 1),(R u32 (R u28 Z1400 28) 32),(R u34 (R u18 Z2560 18) 34),Z3897⟩,⟨Z632,Z1789,Z2898,Z3993⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2019 48),Z3427,Z4129⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1200 32),Z2253,Z3758⟩,⟨Z517,(R (R Z1471 u31 31) u61 61),Z2647,Z3920⟩,⟨Z669,Z1866,(R (R Z2964 u123 123) u125 125),Z4014⟩,⟨Z941,Z2074,Z3498,Z4163⟩⟩,⟨⟨(R u23 Z316 23),Z1259,(R u126 (R u110 Z2363 110) 126),Z3803⟩,⟨Z544,Z1534,(R (R Z2721 u55 55) u61 61),Z3942⟩,⟨(R u95 Z756 95),(R Z1903 u97 97),(R u28 Z3091 28),Z4057⟩,⟨(R u82 Z1012 82),Z2109,Z3582,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1032,Z2117,Z3595⟩,⟨Z322,Z1277,(R (R u110 Z2377 110) u112 112),Z3823⟩,⟨Z551,(R Z1547 u96 96),Z2736,Z3950⟩,⟨Z777,(R u34 Z1918 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1087 18),Z2179,Z3644⟩,⟨Z402,(R u82 Z1334 82),Z2488,Z3868⟩,⟨(R Z615 u92 92),(R u34 Z1726 34),(R u126 Z2793 126),Z3973⟩,⟨Z808,Z1985,Z3327,Z4112⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R u23 Z1151 23) u31 31) u55 55),(R u48 Z2228 48),Z3719⟩,⟨(R u65 Z450 65),(R u32 (R u28 Z1412 28) 32),(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨Z645,(R (R Z1795 u97 97) u100 100),Z2912,Z3998⟩,⟨(R u82 Z903 82),Z2034,Z3462,Z4145⟩⟩,⟨⟨Z282,(R (R Z1230 u87 87) u96 96),(R (R Z2275 u100 100) u112 112),Z3765⟩,⟨Z525,(R u95 Z1487 95),Z2671,Z3928⟩,⟨(R u110 Z706 110),Z1877,(R Z2991 u62 62),Z4040⟩,⟨Z970,Z2086,Z3536,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1043,(R u34 Z2132 34),Z3613⟩,⟨Z333,Z1286,(R u63 (R u48 Z2392 48) 63),Z3831⟩,⟨Z558,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2751 u125 125),Z3956⟩,⟨(R u48 Z784 48),(R u98 Z1938 98),(R u126 (R u110 Z3220 110) 126),Z4091⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1103 82),(R Z2195 u59 59),Z3665⟩,⟨Z406,(R u28 Z1344 28),Z2513,Z3882⟩,⟨Z619,Z1746,Z2859,Z3978⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2009 u111 111) u119 119),Z3337,Z4119⟩⟩,⟨⟨(R u1 Z212 1),Z1182,(R u48 Z2235 48),Z3726⟩,⟨Z486,Z1452,Z2623,Z3912⟩,⟨Z652,(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2053,Z3467,Z4154⟩⟩,⟨⟨Z293,Z1242,(R (R Z2299 u46 46) u61 61),Z3787⟩,⟨Z531,(R u32 Z1502 32),Z2682,Z3934⟩,⟨Z726,Z1886,(R u126 Z2997 126),Z4046⟩,⟨(R u18 Z983 18),Z2093,Z3542,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨Z88,Z1059,(R u98 Z2152 98),Z3619⟩,⟨(R Z347 u87 87),(R u18 Z1297 18),(R u63 Z2399 63),Z3837⟩,⟨Z564,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2757,Z3961⟩,⟨(R u32 Z791 32),(R u110 (R u98 Z1949 98) 110),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4099⟩⟩,⟨⟨Z139,(R u82 Z1114 82),Z2205,Z3684⟩,⟨(R u1 Z421 1),(R (R Z1391 u92 92) u123 123),(R (R Z2539 u97 97) u114 114),Z3886⟩,⟨Z628,Z1766,(R (R Z2883 u55 55) u64 64),Z3985⟩,⟨(R u82 (R u65 Z859 65) 82),Z2014,Z3384,Z4125⟩⟩,⟨⟨(R u65 Z233 65),(R u32 (R u23 Z1191 23) 32),(R u48 Z2242 48),Z3739⟩,⟨(R Z510 u66 66),(R Z1468 u31 31),(R (R Z2642 u119 119) u123 123),Z3916⟩,⟨Z659,Z1852,(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R u23 Z934 23),Z2065,Z3493,Z4159⟩⟩,⟨⟨(R u23 Z310 23),Z1251,(R (R Z2328 u111 111) u125 125),Z3799⟩,⟨Z541,(R Z1525 u62 62),(R (R Z2699 u100 100) u114 114),Z3938⟩,⟨(R Z749 u31 31),Z1898,(R Z3015 u114 114),Z4053⟩,⟨(R u82 Z1000 82),Z2102,Z3560,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1076,(R u110 (R u98 Z2160 98) 110),Z3635⟩,⟨Z385,(R u18 Z1306 18),(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3854⟩,⟨Z593,(R u34 (R u1 Z1669 1) 34),Z2782,Z3967⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z1979 u55 55),Z3319,Z4108⟩⟩,⟨⟨Z184,(R u23 Z1130 23),(R (R Z2221 u111 111) u123 123),Z3703⟩,⟨(R u65 Z441 65),(R u32 (R u28 Z1401 28) 32),(R u34 (R u18 Z2561 18) 34),Z3898⟩,⟨Z633,Z1790,(R (R Z2906 u119 119) u128 128),Z3994⟩,⟨(R u18 Z890 18),(R u48 Z2020 48),Z3451,Z4130⟩⟩,⟨⟨Z244,(R u32 Z1202 32),Z2259,Z3761⟩,⟨Z518,(R (R Z1473 u31 31) u61 61),Z2652,Z3921⟩,⟨Z671,Z1867,Z2965,Z4034⟩,⟨Z952,Z2076,Z3500,Z4165⟩⟩,⟨⟨(R u23 Z317 23),Z1260,(R u110 Z2364 110),Z3806⟩,⟨Z545,(R u126 Z1535 126),(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨(R u95 Z758 95),Z1905,(R (R Z3092 u59 59) u64 64),Z4059⟩,⟨(R Z1021 u92 92),(R Z2112 u97 97),Z3586,(R Z1021 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u23 Z1037 23),(R u34 Z2119 34),Z3596⟩,⟨Z328,Z1280,(R u63 (R u48 Z2385 48) 63),Z3826⟩,⟨Z554,(R u127 (R u95 Z1592 95) 127),(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨(R u32 Z780 32),(R u98 Z1932 98),(R (R Z3121 u92 92) u123 123),Z4079⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1088 18),Z2185,Z3649⟩,⟨Z403,(R Z1337 u92 92),Z2499,Z3875⟩,⟨(R Z616 u92 92),(R u34 (R Z1729 u2 2) 34),(R u126 Z2794 126),Z3975⟩,⟨Z814,(R (R Z2005 u111 111) u119 119),Z3328,Z4114⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u23 Z1153 23) u31 31) u55 55),(R u48 Z2229 48),Z3721⟩,⟨(R u65 Z452 65),(R u32 (R u28 Z1413 28) 32),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨Z646,(R (R Z1796 u97 97) u100 100),Z2932,Z4003⟩,⟨(R u82 Z906 82),Z2040,Z3463,Z4147⟩⟩,⟨⟨Z287,Z1235,Z2276,Z3773⟩,⟨Z528,(R Z1498 u125 125),Z2673,Z3929⟩,⟨(R u110 Z716 110),Z1880,(R u126 Z2992 126),Z4042⟩,⟨(R u18 Z971 18),Z2088,Z3538,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1048,(R u98 Z2145 98),Z3614⟩,⟨Z335,Z1288,(R u63 Z2394 63),Z3832⟩,⟨Z559,(R u32 (R u28 Z1617 28) 32),(R (R Z2752 u119 119) u125 125),Z3957⟩,⟨(R u48 Z786 48),(R u110 (R u98 Z1942 98) 110),(R u126 Z3221 126),Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),(R Z2196 u59 59),Z3668⟩,⟨(R u1 Z415 1),(R u28 Z1349 28),Z2525,Z3883⟩,⟨Z620,Z1763,Z2872,Z3979⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),Z3339,Z4120⟩⟩,⟨⟨(R u65 Z227 65),(R u32 (R u23 Z1184 23) 32),(R u48 Z2236 48),Z3733⟩,⟨Z489,Z1453,Z2624,Z3913⟩,⟨Z656,(R u34 Z1810 34),(R (R Z2938 u59 59) u61 61),Z4008⟩,⟨Z917,(R (R Z2059 u100 100) u112 112),Z3488,Z4155⟩⟩,⟨⟨Z300,Z1245,(R (R Z2300 u46 46) u61 61),Z3789⟩,⟨Z532,(R u32 Z1503 32),Z2691,Z3935⟩,⟨Z735,Z1892,(R u126 Z2998 126),Z4047⟩,⟨(R u28 (R u18 Z985 18) 28),Z2094,Z3543,(R u28 (R u18 Z985 18) 28)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1069,(R u110 (R u98 Z2154 98) 110),Z3620⟩,⟨Z353,(R u28 (R u18 Z1299 18) 28),(R u63 Z2401 63),Z3847⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R Z2778 u62 62),Z3962⟩,⟨(R u48 Z792 48),Z1958,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4103⟩⟩,⟨⟨Z172,(R u82 Z1115 82),Z2211,Z3686⟩,⟨(R u1 Z423 1),(R u32 (R u28 Z1395 28) 32),(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨Z630,Z1768,(R (R Z2884 u55 55) u64 64),Z3986⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2016 48),Z3417,Z4127⟩⟩,⟨⟨(R u65 Z237 65),(R u23 Z1192 23),Z2247,Z3741⟩,⟨Z512,(R (R Z1469 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3918⟩,⟨Z663,Z1854,(R (R Z2960 u123 123) u125 125),Z4012⟩,⟨(R u23 Z935 23),Z2067,Z3495,Z4160⟩⟩,⟨⟨(R u23 Z314 23),Z1254,(R u126 (R u110 Z2361 110) 126),Z3800⟩,⟨Z542,Z1532,Z2700,Z3940⟩,⟨(R Z750 u31 31),(R Z1899 u97 97),Z3071,Z4054⟩,⟨(R u82 Z1008 82),Z2103,Z3575,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1077 18),(R u98 Z2163 98),Z3639⟩,⟨Z386,(R u82 Z1319 82),(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3858⟩,⟨(R Z612 u92 92),(R u34 Z1719 34),Z2783,Z3969⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z1982 u55 55),Z3321,Z4109⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u23 Z1132 23),(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨(R u65 Z446 65),(R u32 (R u28 Z1406 28) 32),Z2594,Z3899⟩,⟨Z634,Z1791,(R (R Z2907 u119 119) u128 128),Z3995⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2025 48),Z3456,Z4131⟩⟩,⟨⟨Z275,Z1224,Z2265,Z3762⟩,⟨Z519,(R u95 Z1474 95),Z2653,Z3923⟩,⟨(R Z694 u46 46),Z1872,Z2968,Z4036⟩,⟨Z953,Z2077,Z3517,Z953⟩⟩,⟨⟨Z318,Z1265,(R u126 (R u110 Z2365 110) 126),Z3810⟩,⟨Z546,(R u126 Z1536 126),(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨(R u95 Z762 95),(R u34 Z1906 34),Z3111,Z4060⟩,⟨Z1023,(R Z2114 u97 97),Z3589,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u23 Z1038 23),(R u34 Z2125 34),Z3602⟩,⟨Z330,Z1282,(R u63 (R u48 Z2388 48) 63),Z3829⟩,⟨Z556,(R u127 (R u95 Z1595 95) 127),(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨(R u48 Z781 48),(R u110 (R u98 Z1936 98) 110),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4081⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1089 18),(R Z2191 u59 59),Z3651⟩,⟨Z404,Z1341,Z2511,Z3880⟩,⟨(R Z617 u92 92),(R u98 Z1739 98),Z2795,Z3976⟩,⟨(R (R Z826 u96 96) u112 112),(R Z2006 u111 111),Z3333,Z4116⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R u23 Z1154 23) u31 31) u55 55),(R u48 Z2230 48),Z3722⟩,⟨Z455,(R u28 Z1418 28),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨Z648,(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),Z4005⟩,⟨(R u82 Z907 82),Z2041,Z3464,Z4149⟩⟩,⟨⟨Z288,Z1236,Z2294,Z3774⟩,⟨Z529,Z1500,Z2678,Z3930⟩,⟨Z718,Z1881,Z2994,Z4044⟩,⟨(R u28 (R u18 Z972 18) 28),Z2089,Z3539,(R u28 (R u18 Z972 18) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1057,(R u110 (R u98 Z2148 98) 110),Z3617⟩,⟨Z341,(R u28 (R u18 Z1290 18) 28),(R u63 Z2396 63),Z3833⟩,⟨Z560,(R u32 (R u28 Z1618 28) 32),Z2753,Z3958⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1943 98),(R u126 (R u110 Z3222 110) 126),Z4095⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),Z2198,Z3670⟩,⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3884⟩,⟨Z621,Z1764,(R (R Z2880 u55 55) u64 64),Z3983⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z3341,Z4121⟩⟩,⟨⟨(R u65 Z231 65),(R u32 (R u23 Z1187 23) 32),(R u48 Z2240 48),Z3735⟩,⟨Z497,Z1455,Z2630,Z3914⟩,⟨Z657,(R u34 Z1811 34),Z2947,Z4009⟩,⟨(R u23 Z922 23),(R (R Z2063 u100 100) u112 112),Z3489,Z4156⟩⟩,⟨⟨(R u23 Z308 23),Z1247,(R Z2302 u61 61),Z3792⟩,⟨Z536,(R u32 Z1512 32),(R (R Z2696 u100 100) u114 114),Z3936⟩,⟨(R Z747 u31 31),Z1893,(R u126 Z3003 126),Z4048⟩,⟨(R u82 Z997 82),Z2096,Z3553,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1070 u87 87),(R u98 Z2157 98),Z3632⟩,⟨Z380,(R u28 (R u18 Z1302 18) 28),(R u63 Z2402 63),Z3848⟩,⟨(R u28 Z575 28),(R u34 (R u1 Z1666 1) 34),(R Z2779 u62 62),Z3964⟩,⟨(R u48 (R u32 Z793 32) 48),Z1959,Z3317,Z4104⟩⟩,⟨⟨Z173,(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3689⟩,⟨(R u1 Z424 1),(R u32 (R u28 Z1399 28) 32),(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨Z631,Z1769,Z2897,Z3991⟩,⟨(R u82 (R u65 Z864 65) 82),Z2017,Z3424,Z4128⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1197 32),Z2252,Z3756⟩,⟨Z513,(R (R Z1470 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3919⟩,⟨Z664,Z1855,(R (R Z2961 u123 123) u125 125),Z4013⟩,⟨(R u23 Z936 23),Z2070,Z3496,Z4162⟩⟩,⟨⟨Z315,Z1256,(R u110 Z2362 110),Z3801⟩,⟨Z543,(R u126 Z1533 126),Z2710,Z3941⟩,⟨(R u95 Z753 95),(R Z1900 u97 97),(R u28 Z3086 28),Z4055⟩,⟨(R u82 Z1009 82),Z2106,Z3579,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1081 18),Z2170,Z3641⟩,⟨Z400,(R u82 Z1322 82),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3861⟩,⟨Z613,(R u34 Z1723 34),(R u126 Z2787 126),Z3970⟩,⟨Z804,(R Z1983 u55 55),Z3323,Z4110⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),(R u23 Z1135 23),Z2223,Z3716⟩,⟨(R u65 Z447 65),(R u32 (R u28 Z1407 28) 32),Z2598,Z3901⟩,⟨Z637,Z1792,(R (R Z2909 u119 119) u128 128),Z3996⟩,⟨(R u82 Z901 82),(R u48 Z2028 48),Z3458,Z4141⟩⟩,⟨⟨Z276,Z1227,(R (R Z2270 u100 100) u112 112),Z3763⟩,⟨Z522,(R u95 Z1475 95),Z2654,Z3924⟩,⟨(R Z695 u46 46),Z1874,Z2969,Z4038⟩,⟨Z963,Z2080,Z3521,Z963⟩⟩,⟨⟨(R u23 Z319 23),Z1267,(R u126 (R u110 Z2374 110) 126),Z3813⟩,⟨Z547,(R u126 Z1545 126),(R (R Z2726 u55 55) u61 61),Z3947⟩,⟨(R u95 Z767 95),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),Z4061⟩,⟨(R u23 Z1025 23),(R Z2115 u97 97),Z3591,(R u23 Z1025 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
