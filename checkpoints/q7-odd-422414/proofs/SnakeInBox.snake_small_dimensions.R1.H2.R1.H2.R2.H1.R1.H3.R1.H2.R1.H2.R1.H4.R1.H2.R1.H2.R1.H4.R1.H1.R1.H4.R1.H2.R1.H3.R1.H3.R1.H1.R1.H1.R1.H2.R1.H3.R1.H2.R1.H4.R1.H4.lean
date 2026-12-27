import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 548875) (lf 129204361715851) (lf 7718199315) (lf 3342701)) (node (lf 216190375440777224) (lf 6863008549520194945170) (lf 655392) (lf 131951999451166)) (node (lf 50031738724379) (lf 1548349) (lf 8855504637150434525356) (lf 131955220676686)) (node (lf 1335331) (lf 50033081294923) (lf 139104664527069) (lf 1335331))) (node (node (lf 13355901063) (lf 15906250925) (lf 14832836821) (lf 119856431841296)) (node (lf 14161191059) (lf 16443187381) (lf 7047012391) (lf 1876131)) (node (lf 120409073885339) (lf 139100906021037) (lf 132506722107568) (lf 16913309820)) (node (lf 1876141) (lf 1053955576194228362) (lf 3326211) (lf 1876141))) (node (node (lf 1269899) (lf 7583703087) (lf 50583642390554) (lf 119856968712216)) (node (lf 2080579607) (lf 1515577) (lf 128108407095464) (lf 128654538260526)) (node (lf 8117288054694580748428) (lf 680003) (lf 16309182643) (lf 8117288054694580748428)) (node (lf 819747502366670982) (lf 1695823) (lf 3162411) (lf 819747502366670982))) (node (node (lf 13892722823) (lf 32439284441139) (lf 8389369933) (lf 15369207836)) (node (lf 100615985488007) (lf 33539064487979) (lf 68727060930667) (lf 12483076154)) (node (lf 2214846481) (lf 113812943986823) (lf 1990839) (lf 2214846481)) (node (lf 32438747504683) (lf 5436416017) (lf 3162443) (lf 32438747504683)))) (node (node (node (lf 1335431) (lf 8633913990596238000266) (lf 120410819158163) (lf 3252619)) (node (lf 10805715081) (lf 3825639475) (lf 128658163130530) (lf 11678277678)) (node (lf 50029859659787) (lf 8389107771) (lf 62129722695729) (lf 15369715802)) (node (lf 811043) (lf 58829174300683) (lf 139104597409980) (lf 811043))) (node (node (lf 92919001391241) (lf 26941189349415) (lf 5570617367) (lf 131951059927056)) (node (lf 12013756563) (lf 1499191) (lf 6979895334) (lf 16107462768)) (node (lf 120407194820747) (lf 851282596235411612) (lf 64329148424243) (lf 133057014022256)) (node (lf 30239724216359) (lf 7315497035) (lf 3162391) (lf 30239724216359))) (node (node (lf 13624369291) (lf 7583703081) (lf 120960977617098) (lf 131951596797976)) (node (lf 3691175955) (lf 3825655833) (lf 59380809351210) (lf 102266795671606)) (node (lf 8117414157133615890572) (lf 1745097) (lf 7852679253) (lf 8117414157133615890572)) (node (lf 3825606697) (lf 5369356358) (lf 3162419) (lf 3825606697))) (node (node (lf 11745353867) (lf 92484965266054652776169490) (lf 139103053766869) (lf 138548935098396)) (node (lf 119307280490633) (lf 32989308665898) (lf 68727060930637) (lf 133053390143546)) (node (lf 2214830105) (lf 7047094345) (lf 7785480248) (lf 2214830105)) (node (lf 58827831894059) (lf 132505178595529) (lf 3260753) (lf 58827831894059)))) (node (node (node (lf 89070240874630) (lf 7315234859) (lf 133055135768722) (lf 85771570872336)) (node (lf 1812127763) (lf 7852204085) (lf 860261) (lf 12483584058)) (node (lf 87421711769747) (lf 8389107765) (lf 62129655578672) (lf 138553095848026)) (node (lf 1859747) (lf 120410416455883) (lf 1139544861982818492) (lf 1859747))) (node (node (lf 1138699) (lf 3154460710) (lf 5503500310) (lf 86871619387416)) (node (lf 46732801187861) (lf 30790016974870) (lf 7584161865) (lf 16912769148)) (node (lf 8043618171440365453450) (lf 4094042145) (lf 63228495937586) (lf 8043618171440365453450)) (node (lf 3691372583) (lf 14027432139) (lf 3277083) (lf 3691372583))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 1810525) (lf 10469269532)) (node (lf 3691175943) (lf 3825639449) (lf 130307900334251) (lf 15369420854)) (node (lf 2147737622) (lf 1876181) (lf 7852433461) (lf 2147737622)) (node (lf 12416524455) (lf 1712209) (lf 3277117) (lf 12416524455))) (node (node (lf 13892837511) (lf 100617462112403) (lf 139103053766813) (lf 100066161770526)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 110016824881924623227781164) (lf 15704342595)) (node (lf 2214797329) (lf 13490512009) (lf 68727329366109) (lf 2214797329)) (node (lf 90068884478223274941366282) (lf 941365585509941392) (lf 3293523) (lf 90068884478223274941366282)))) (node (node (node (lf 1122439) (lf 11879686315) (lf 14564368595) (lf 95667175669776)) (node (lf 5570256915) (lf 12148170901) (lf 1908965) (lf 14630469667)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 132506990739664) (lf 16108003440)) (node (lf 1417385) (lf 120410416439435) (lf 3227907) (lf 1417385))) (node (node (lf 5033517067) (lf 1450033) (lf 51133398278171) (lf 100065759117336)) (node (lf 117108525703317) (lf 100617327796375) (lf 7584161833) (lf 113261375242286)) (node (lf 121508719763613) (lf 4026925088) (lf 134706483716307) (lf 121508719763613)) (node (lf 96218610196615) (lf 14832771277) (lf 3227941) (lf 96218610196615))) (node (node (lf 11745239179) (lf 132503030833297) (lf 6241869853) (lf 102265050841116)) (node (lf 87421443301511) (lf 101717107974297) (lf 129758144512170) (lf 138550679928886)) (node (lf 2214846493) (lf 647239) (lf 139104664330421) (lf 2214846493)) (node (lf 15637815465) (lf 5436465169) (lf 3227973) (lf 15637815465))) (node (node (lf 927828394321723526) (lf 102816619585683) (lf 6241787937) (lf 119857371365406)) (node (lf 17044376608787) (lf 103366643826858) (lf 139104127639725) (lf 119860592590926)) (node (lf 88521357631633) (lf 14564270217) (lf 68727262249052) (lf 88521357631633)) (node (lf 102815948431499) (lf 7718215763) (lf 3342691) (lf 102815948431499))))) (node (node (node (node (lf 9518817198302440800262) (lf 129205167022219) (lf 63228026183699) (lf 3285391)) (node (lf 9731940489) (lf 8929043885775664726162) (lf 1859683) (lf 133051511095326)) (node (lf 32437673615379) (lf 4094124085) (lf 9298226494919463764140) (lf 133054732320846)) (node (lf 319523) (lf 58829174317131) (lf 139104664395965) (lf 319523))) (node (node (lf 9740205152083657170950) (lf 15906349229) (lf 16443449557) (lf 9664503824)) (node (lf 10403111059) (lf 12685058197) (lf 6644359207) (lf 15704342563)) (node (lf 102815008776339) (lf 139100906021021) (lf 1085497268139327664) (lf 131957099724906)) (node (lf 1876149) (lf 1053962173263995018) (lf 3350935) (lf 1876149))) (node (node (lf 1400971) (lf 3288702993) (lf 50033282596890) (lf 10201374744)) (node (lf 3691192343) (lf 3825655861) (lf 1925227) (lf 131953073193006)) (node (lf 8117414157133615939732) (lf 811075) (lf 1099011914909499570) (lf 8117414157133615939732)) (node (lf 1384489) (lf 44535523139655) (lf 3244331) (lf 1384489))) (node (node (lf 11745353873) (lf 63225878454323) (lf 6241755165) (lf 128653330300956)) (node (lf 819738705199775878) (lf 33539064487963) (lf 62129722712109) (lf 15369453626)) (node (lf 2214846481) (lf 13423403142) (lf 1982646) (lf 2214846481)) (node (lf 58827026571307) (lf 7583965201) (lf 3244363) (lf 58827026571307)))) (node (node (node (lf 1204363) (lf 1417261) (lf 133604958691475) (lf 3187075)) (node (lf 97316510998665) (lf 4094074931) (lf 133056209641634) (lf 12214255651)) (node (lf 50031738740763) (lf 68723570860077) (lf 62129722499121) (lf 128657491050586)) (node (lf 1368227) (lf 58829979607051) (lf 139104597278908) (lf 1368227))) (node (node (lf 110511187435657) (lf 26391433527334) (lf 671814) (lf 133050571571216)) (node (lf 14161240211) (lf 31339772796951) (lf 6577242150) (lf 16241279011)) (node (lf 120409073901723) (lf 1135011022027194524) (lf 63779392733266) (lf 138554572243056)) (node (lf 3154452519) (lf 6241787981) (lf 3211543) (lf 3154452519))) (node (node (lf 13624500363) (lf 7583703057) (lf 120960977617050) (lf 133051108442136)) (node (lf 30238650327047) (lf 466999) (lf 59380809154602) (lf 113261912113206)) (node (lf 1302559) (lf 1876169) (lf 7852679221) (lf 1302559)) (node (lf 7046832169) (lf 5302206534) (lf 3277107) (lf 7046832169))) (node (node (lf 13892837515) (lf 92487031301390908245950482) (lf 121510733455517) (lf 10603487262)) (node (lf 6789122479188201341064) (lf 32989308665882) (lf 68727060930605) (lf 138550948364346)) (node (lf 2214830097) (lf 14027399367) (lf 950328) (lf 2214830097)) (node (lf 58827026554891) (lf 132505178595473) (lf 3342673) (lf 58827026554891)))) (node (node (node (lf 1105927) (lf 4094042157) (lf 1744981) (lf 86871082516496)) (node (lf 3422740499) (lf 7852236853) (lf 893029) (lf 1335363)) (node (lf 87421711769739) (lf 4094009373) (lf 62129655382064) (lf 15704342629)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 3162371) (lf 10773348927599370633250))) (node (node (lf 2885787659) (lf 97318524510375) (lf 14564360392) (lf 10200834072)) (node (lf 86321931657363) (lf 30790016876566) (lf 860233) (lf 100067235512366)) (node (lf 8043618172539877081226) (lf 3825606689) (lf 16443662563) (lf 8043618172539877081226)) (node (lf 3154436103) (lf 14832738507) (lf 3293467) (lf 3154436103))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 6241869909) (lf 10940022812)) (node (lf 84022336846697872777953286) (lf 466997) (lf 130307900137643) (lf 128655075131446)) (node (lf 2080587798) (lf 125358554317000) (lf 112434676543674628493180980) (lf 2080587798)) (node (lf 11342766217) (lf 5436465229) (lf 3350935) (lf 11342766217))) (node (node (lf 13892968583) (lf 102816485367955) (lf 139103053717661) (lf 102265185058846)) (node (lf 7969822190145161576584) (lf 103916399648923) (lf 139104396091627) (lf 16107044931)) (node (lf 270361) (lf 14564335817) (lf 68727329366077) (lf 270361)) (node (lf 90068884532266470469812234) (lf 1080978823225868432) (lf 3244381) (lf 90068884532266470469812234)))) (node (node (node (lf 1237127) (lf 12684992683) (lf 14832804051) (lf 100065222246416)) (node (lf 5570453523) (lf 16443154611) (lf 1941733) (lf 14631067738)) (node (lf 120407060603027) (lf 103916399665309) (lf 132506990739632) (lf 16241279077)) (node (lf 1482921) (lf 129206509461643) (lf 3260675) (lf 1482921))) (node (node (lf 10403029131) (lf 3288719405) (lf 51133398212635) (lf 102264782405656)) (node (lf 954862087519248530) (lf 12282388647) (lf 132506789159081) (lf 119858445107246)) (node (lf 121506572181645) (lf 3758489632) (lf 134706483585203) (lf 121506572181645)) (node (lf 100616656707719) (lf 15906513101) (lf 3260709) (lf 100616656707719))) (node (node (lf 13892722827) (lf 132503030800529) (lf 68725718605853) (lf 113260167282716)) (node (lf 100615985504407) (lf 101717107875993) (lf 129758144315562) (lf 12482797626)) (node (lf 2214846493) (lf 5302181895) (lf 1135041812513980596) (lf 2214846493)) (node (lf 15637881001) (lf 7583965261) (lf 3260741) (lf 15637881001))) (node (node (lf 927837190414745734) (lf 133603213631667) (lf 753744) (lf 10604027934)) (node (lf 17044376608779) (lf 103366643826842) (lf 139104396091597) (lf 13825253454)) (node (lf 88521357598865) (lf 15638012041) (lf 68727262249020) (lf 88521357598865)) (node (lf 129205167038635) (lf 63228026200147) (lf 3178861) (lf 129205167038635))))) (node (node (node (node (lf 1138823) (lf 6862972516324592599178) (lf 102158438020455122562727954) (lf 3309941)) (node (lf 11879456909) (lf 8929061900174174208146) (lf 7718396003) (lf 138549069316126)) (node (lf 50029859659795) (lf 4094124077) (lf 9298240007367613317292) (lf 138552290541646)) (node (lf 352291) (lf 58829979639883) (lf 139104127525053) (lf 352291))) (node (node (lf 84122371432583) (lf 8707709976289488486540) (lf 16443482325) (lf 15369109520)) (node (lf 12013723795) (lf 16443220149) (lf 6980124742) (lf 15704809578)) (node (lf 120407194820755) (lf 139100905971869) (lf 1990771) (lf 133056611369066)) (node (lf 1026919682631073954) (lf 5436448843) (lf 3326217) (lf 1026919682631073954))) (node (node (lf 1663115) (lf 7583703085) (lf 121510733373595) (lf 15369175064)) (node (lf 30238650327059) (lf 3825655861) (lf 58830516477995) (lf 133052584837166)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 2007157) (lf 8117414157133615939724)) (node (lf 3288670247) (lf 43985767317574) (lf 3326251) (lf 3288670247))) (node (node (lf 13892837521) (lf 32439284424723) (lf 8389369885) (lf 131951865233436)) (node (lf 819742003734659206) (lf 33539064422427) (lf 68726792478797) (lf 128655343566906)) (node (lf 270367) (lf 1646665) (lf 7852597305) (lf 270367)) (node (lf 58827831877675) (lf 101553901283135817486237712) (lf 3178833) (lf 58827831877675)))) (node (node (node (lf 1335435) (lf 3288703019) (lf 133605361344659) (lf 3219847)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 1876069) (lf 12215148598)) (node (lf 85232590831888008332066826) (lf 68723570860061) (lf 62129454063665) (lf 131956025983066)) (node (lf 1400995) (lf 99739700883462732043010058) (lf 139104060407996) (lf 1400995))) (node (node (lf 110512261177481) (lf 3221610538) (lf 671766) (lf 138548129792016)) (node (lf 14161436819) (lf 31339772698647) (lf 1908841) (lf 16241680498)) (node (lf 120409073868947) (lf 4094107697) (lf 63779392733234) (lf 138554706460786)) (node (lf 3691323431) (lf 7315529805) (lf 3277079) (lf 3691323431))) (node (node (lf 9887797121270329483274) (lf 91882494582086001678942224) (lf 120960977551514) (lf 138548666662936)) (node (lf 2080563207) (lf 3825655849) (lf 58830449360938) (lf 119858981978166)) (node (lf 17594266632214) (lf 1745101) (lf 8389566549) (lf 17594266632214)) (node (lf 7046897705) (lf 14027448523) (lf 3309875) (lf 7046897705))) (node (node (lf 13892968587) (lf 92487031319405306755432466) (lf 139103053766861) (lf 10940039198)) (node (lf 7969714099905612644488) (lf 32989308600346) (lf 110016382146554406048989228) (lf 14630469699)) (node (lf 2214830097) (lf 14564270279) (lf 852024) (lf 2214830097)) (node (lf 58827831861259) (lf 132505178579089) (lf 3162451) (lf 58827831861259)))) (node (node (node (lf 2617434119) (lf 7315267629) (lf 6241820755) (lf 9663963152)) (node (lf 5570224147) (lf 12416622771) (lf 958565) (lf 13825064995)) (node (lf 102815008792731) (lf 8389107757) (lf 62129386946608) (lf 15705350250)) (node (lf 1384611) (lf 129207314784459) (lf 3187075) (lf 1384611))) (node (node (lf 2885902347) (lf 11745452199) (lf 1794139) (lf 10939990040)) (node (lf 99516071190675) (lf 30239925518358) (lf 860201) (lf 102266258800686)) (node (lf 1286173) (lf 4026990640) (lf 16443662547) (lf 1286173)) (node (lf 3691307015) (lf 15906480331) (lf 3178789) (lf 3691307015))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 6241869901) (lf 95667980976156)) (node (lf 87421443301523) (lf 466985) (lf 129207851638955) (lf 131953610063926)) (node (lf 87971601793174) (lf 1630279) (lf 139104664576213) (lf 87971601793174)) (node (lf 15637749927) (lf 5436465225) (lf 3178821) (lf 15637749927))) (node (node (lf 13892968607) (lf 133603213615283) (lf 139103053652125) (lf 10603749406)) (node (lf 7969822190145161560200) (lf 103916399583387) (lf 132507057873101) (lf 16241279043)) (node (lf 270353) (lf 15638077641) (lf 68727329235005) (lf 270353)) (node (lf 102816082665643) (lf 1728595) (lf 3318163) (lf 102816082665643)))) (node (node (node (lf 1368199) (lf 15906218155) (lf 16443416787) (lf 102264245534736)) (node (lf 10403094675) (lf 12685090997) (lf 2007269) (lf 1876003)) (node (lf 102814874558603) (lf 139100906021045) (lf 1085497268139327664) (lf 16242221170)) (node (lf 1876137) (lf 129207314768011) (lf 3285391) (lf 1876137))) (node (node (lf 11476770955) (lf 3288719401) (lf 50583642456138) (lf 10201096216)) (node (lf 1237015) (lf 12282388631) (lf 131957033566408) (lf 11677769774)) (node (lf 121508719730829) (lf 581699) (lf 16309313747) (lf 121508719730829)) (node (lf 100617059360903) (lf 15906611405) (lf 3309861) (lf 100617059360903))) (node (node (lf 10671497351) (lf 797232803100295312) (lf 8389369941) (lf 119857237147676)) (node (lf 100615582834823) (lf 101717040857256) (lf 129207784521898) (lf 113262180548666)) (node (lf 2214846489) (lf 5302181895) (lf 1103514964915290292) (lf 2214846489)) (node (lf 8560118009301034123400) (lf 5436448785) (lf 3293509) (lf 8560118009301034123400))) (node (node (lf 927837191354269830) (lf 133602945163411) (lf 753696) (lf 15369224222)) (node (lf 32437673631771) (lf 103366643761306) (lf 139104396091565) (lf 15369617486)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 68727262117948) (lf 88521223381137)) (node (lf 102816082649227) (lf 7718264915) (lf 3244397) (lf 102816082649227))))) (node (node (node (node (lf 1204359) (lf 8633859947400709554314) (lf 133605361361107) (lf 3342709)) (node (lf 14026940557) (lf 1482805) (lf 106994141370980030466244642) (lf 11677319203)) (node (lf 32437673615371) (lf 4094124061) (lf 1974385) (lf 14630559834)) (node (lf 417827) (lf 50033081278475) (lf 139104597410012) (lf 417827))) (node (node (lf 92919001325703) (lf 1433647) (lf 16443416725) (lf 128652524994576)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 6980124710) (lf 16107044899)) (node (lf 102815008776331) (lf 139100905906333) (lf 64329148555347) (lf 138554169589866)) (node (lf 1368103) (lf 6241755211) (lf 3178765) (lf 1368103))) (node (node (lf 11476885643) (lf 3288670225) (lf 120410684874907) (lf 128653061865496)) (node (lf 2080563219) (lf 3825655849) (lf 59380809351242) (lf 138550143057966)) (node (lf 8117414155484147122316) (lf 1679561) (lf 8389566579) (lf 8117414155484147122316)) (node (lf 3825541159) (lf 5369356362) (lf 3211569) (lf 3825541159))) (node (node (lf 13892968593) (lf 63225878470707) (lf 105181121517887267174711324) (lf 133051376877596)) (node (lf 1253401) (lf 32439015923739) (lf 68726792478765) (lf 131953878499386)) (node (lf 2214830105) (lf 5436416071) (lf 950376) (lf 2214830105)) (node (lf 32438747488267) (lf 132505178595533) (lf 3211601) (lf 32438747488267)))) (node (node (node (lf 1335443) (lf 4094009387) (lf 133055538430163) (lf 83572547584016)) (node (lf 1204243) (lf 4094107701) (lf 827491) (lf 12482723875)) (node (lf 85232590957988797898440714) (lf 4094074909) (lf 62129655578704) (lf 133055537627226)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 1139544861982818492) (lf 1466531))) (node (node (lf 900812294115631238) (lf 3221610534) (lf 573462) (lf 85772107743256)) (node (lf 7748434236364146507923) (lf 30790016974886) (lf 925801) (lf 16912449571)) (node (lf 120409073868939) (lf 4094107681) (lf 63779392602162) (lf 120409073868939)) (node (lf 30239724199943) (lf 7315628109) (lf 3244315) (lf 30239724199943))) (node (node (lf 86321394720907) (lf 97318524526737) (lf 120410617757850) (lf 86871887822876)) (node (lf 3691241495) (lf 3825655833) (lf 130307900334283) (lf 12214640694)) (node (lf 2147737626) (lf 1876173) (lf 8389566517) (lf 2147737626)) (node (lf 11879653543) (lf 114363102478534) (lf 3326259) (lf 11879653543))) (node (node (lf 11745353863) (lf 102816619602099) (lf 121510733389981) (lf 95668115193886)) (node (lf 7969822190145161576596) (lf 32438948806682) (lf 110016824868412175078228012) (lf 1876035)) (node (lf 270365) (lf 15638012103) (lf 2072701) (lf 270365)) (node (lf 90067113590792198824411146) (lf 132505178546321) (lf 3277139) (lf 90067113590792198824411146)))) (node (node (node (lf 4764917767) (lf 7315365933) (lf 7852499029) (lf 10939924496)) (node (lf 3422773267) (lf 12685058227) (lf 1876195) (lf 13825761358)) (node (lf 120407194837147) (lf 8389107741) (lf 132507057856689) (lf 16107044965)) (node (lf 1482915) (lf 129207314800843) (lf 3195139) (lf 1482915))) (node (node (lf 5033385995) (lf 96768768688294) (lf 51133398278219) (lf 95667712540696)) (node (lf 99516339658901) (lf 12416639155) (lf 7584161865) (lf 11677491246)) (node (lf 3394471143134332092428) (lf 4026990624) (lf 16443662515) (lf 3394471143134332092428)) (node (lf 100617059377319) (lf 13758980237) (lf 3195173) (lf 100617059377319))) (node (node (lf 10671497355) (lf 132503030849681) (lf 8389369947) (lf 100066027552796)) (node (lf 100615582834835) (lf 466969) (lf 129758144512202) (lf 133053121708086)) (node (lf 1318945) (lf 598087) (lf 139104664576181) (lf 1318945)) (node (lf 12416589993) (lf 7583965263) (lf 3195205) (lf 12416589993))) (node (node (lf 783713206245867654) (lf 133602810945683) (lf 995415378645057692) (lf 113260301500446)) (node (lf 1269787) (lf 102816351084699) (lf 132507057873069) (lf 16912449603)) (node (lf 88521357631641) (lf 15638143177) (lf 68726792364093) (lf 88521357631641)) (node (lf 129204361732267) (lf 6107603027) (lf 3162467) (lf 129204361732267)))) (node (node (node (lf 1630343) (lf 12685025453) (lf 14295916693) (lf 113259361976336)) (node (lf 12013707411) (lf 12416622741) (lf 7047241767) (lf 1335397)) (node (lf 120407060603019) (lf 103916399599773) (lf 132506990543024) (lf 16912449637)) (node (lf 1482925) (lf 981897982156300426) (lf 3293443) (lf 1482925))) (node (node (lf 13624254603) (lf 3288719377) (lf 50583642456090) (lf 113259898847256)) (node (lf 30238650343447) (lf 828762948696850582) (lf 131957033566376) (lf 15369355310)) (node (lf 6936696433977169445004) (lf 614467) (lf 16309313715) (lf 6936696433977169445004)) (node (lf 783718705347707014) (lf 8707854109071898132620) (lf 3326245) (lf 783718705347707014))) (node (node (lf 11745239175) (lf 1466419) (lf 6241820701) (lf 10469810204)) (node (lf 100615985488019) (lf 1531963) (lf 1941613) (lf 119859250413626)) (node (lf 2214846489) (lf 581639) (lf 1135041811574325428) (lf 2214846489)) (node (lf 1400875) (lf 7583965257) (lf 3342661) (lf 1400875))) (node (node (lf 1187857) (lf 133603213598867) (lf 6174670880) (lf 128653464518686)) (node (lf 50029859676187) (lf 102816283967642) (lf 132507057627309) (lf 128656685744206)) (node (lf 88521156264080) (lf 1663051) (lf 68726725247036) (lf 88521156264080)) (node (lf 129205167055019) (lf 6107586579) (lf 3309933) (lf 129205167055019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbe12582410c31 0x1cc619e83430949 0x1cce0c18189094d 0x53239ac37306a5) (w 0x12bc2b347378216 0x17742fa85bc8e73 0x112239dc3450326 0x12bc28a473d872e)) (q (w 0x16e430485fc8e7f 0x8aa277c19309de 0x90419d47418362 0x1c3422c86648e87) (w 0x1d1e18386648e8b 0x1d2633781ff0ce5 0x5943a5c10b029d 0x1d3e0f4822c8e9b))) (q (q (w 0x1d460c7827f0021 0x16d42e4c60b0b91 0xaba135c19304d6 0xc2419a47538596) (w 0x57c05f81508eab 0x1d5e1848336817f 0x135a3acc4f30a31 0x1d4365475b89e6)) (q (w 0xb6c075475d8d66 0x46c08f80108ebf 0x423b0c6910dbe 0x46408e869b8d36) (w 0x423b0c7610242 0x1a4400847638d62 0x11b41c8844c8d23 0x1a8635080108723)))) (q (q (q (w 0x1d9609281290021 0x1d9e2478493098d 0x1da624d849d0b0d 0xd4a346c68d0021) (w 0x16742e5476b88da 0xd122cec5bb04da 0x12742c4476d8baa 0x1ac40d2476f8936)) (q (w 0x168c2df46b18e42 0x3540aa45a38326 0x1a6a390c1230b7f 0x1dc609581270246) (w 0x136a3b9c1ff046d 0x11403b477583fe 0xc1c3344777879e 0xc5c19c47798612))) (q (q (w 0x199c18386e88ef7 0x1dfe34480108efb 0x19fa34bc6970021 0x1e0e3418781890a) (w 0x13020dfc18b037d 0x1e1628f851b06ea 0x1e1e1a583510865 0x1e261b983770a41)) (q (w 0x1e2e10d822309b5 0xcea3c6c1e905d9 0xeec281478f847e 0x6740ed85210a36) (w 0x113c1d983a08f23 0x75c12e47938896 0x1e5e0ba86208f2b 0x184a3ccc4af0a1d))))) (q (q (q (q (w 0x126c281479b82ea 0xa5414e82fa8f3b 0xbfc10d82068f3f 0x182c2c947a185f6) (w 0x64c00185b50f47 0x1e9e0f181eb0f4b 0x18723d4c5490ad5 0x1b7433987ab80ca)) (q (w 0x1ebe0f482308f5b 0x1a12017c379005d 0x97c15f47b18a8e 0xa3dac1a70f67) (w 0x14ba2c9c5950b26 0xb2c35945958a8e 0x1ee6095844a8f6f 0x15f23ddc3e906a5))) (q (q (w 0x6c425547bd8a8e 0x64424b848a8f7f 0x1f0e184857a8f83 0x13723e2c4650af1) (w 0x13723e3c0470092 0xcea3e4c043008a 0x12bc2b647cb8596 0x1f3e27984d88f9b)) (q (w 0x162a3e8c5450b0d 0x1f562a287d38602 0x135a3ebc4f30b0d 0x158424547d98b0a) (w 0x1dae234876a8917 0x1f423edc0a702a9 0x112a3e8c52b09be 0x99c17547dd825a)))) (q (q (q (w 0x11a420384488fbf 0x150c14b82808fc3 0x10423f1c5610b16 0x121426647e5883a) (w 0x1fa626f858c8fcf 0x16323f5c12b05fd 0x182c2f647ed884a 0x8b23f7c5d50bdb)) (q (w 0x182c2f047f1847e 0xe361a2838d0baa 0x1dfa2f0c5470e09 0x113a3f9c07100ea) (w 0x6343d047f5872e 0xdbc0ee47a185fe 0x8fc31447f786e2 0x89c12087f98d86))) (q (q (w 0x1cbe39787f88ff7 0xbfa3fcc4e10afd 0x138428947fd83be 0x200621083528fff) (w 0x146428f81d90981 0x201620d83529007 0x423e8c7d1098d 0x1e8c2ea46358c6a)) (q (w 0x1e922eac3450006 0x157a130c26104ca 0x422afc583054a 0x9ec17f4195832a) (w 0x1e8e21185868b07 0x12223fbc7f706c5 0xb41a94489892e 0xf8c240402d833a)))))) (q (q (q (q (q (w 0x20261cb83ce900f 0x64a405c58b0d8d 0x3040a6459d8b3a 0x203e2a3856a901b) (w 0xe82408c4570879 0x204e22584490092 0x157240ac317066d 0x140a40bc29b0a76)) (q (w 0xb9c2984503877a 0x15142b34819899a 0x135417f481b895a 0x20761eb83c689ab) (w 0x175240fc4e1098d 0x1482410c3ff07ee 0xcec2b68239095a 0x3fc220482385ae))) (q (q (w 0xcbc2b54825870a 0xa9417c482788fa 0x3f40a648298536 0x20b622b84409057) (w 0x15f23bbc01d0eed 0x143a413c547104e 0x1ad2258c4b107be 0xf5c287482f85f6)) (q (w 0x20ce0b786549063 0x11f241ac3d50901 0x73c0df483788a2 0x20ee0ad86549073) (w 0x81241ec46508f9 0x1ad241fc751043a 0x1952420c66f0e6e 0x116436388438646)))) (q (q (q (w 0x115c405884588ae 0x211e22b847c9017 0xd12405c4511015 0x20ec23e45df8bbe) (w 0x15aa41dc45108d6 0x120c26e48498f6e 0x213625784a49097 0x874425484f8d86)) (q (w 0x1acc3db82b09097 0x214e22b847a90a3 0x215e2aa88558d8e 0x14fc26e8043107d) (w 0x10417f8840907f 0x19bc30c807702c6 0xfac3cc86c280ef 0x137c33780cf00ee))) (q (q (w 0x13cc42a407787a2 0x134403b806507e6 0x1584359883f0a86 0xf441a6868910ae) (w 0x1de35d8363079e 0x55241fc0c3085d 0x33c217484182ae 0xe1c068882090ab)) (q (w 0x10bc21583d307aa 0x1a1c35b83c90796 0x1acc42bc3590d7a 0x1dc35c88598ac2) (w 0x20ec33740778d76 0x1dc22787650892 0x115c2bc40778d12 0x1554363854509be))))) (q (q (q (q (w 0x55c23e483b8d76 0x33c428485b82aa 0x2a4052885b0cde 0x97c35986890022) (w 0x21462b0804508ae 0x1ede25787b70ad9 0x1b1c279885d8d86 0x150c35d856110a2)) (q (w 0x214603b84cf1076 0x1a243b288550cdd 0x1ad4186857e8ecb 0x109432a85430ea2) (w 0x112a42fc45108d6 0x150a3b2c85f0eca 0x11a42aa844b0152 0x441ac87650d8e))) (q (q (w 0x21441cb839d0d72 0x1dc26785610d66 0x11f203bc4df0d12 0x7c1e7476582e6) (w 0x217e1e8847a90a3 0x1841f9486190a2 0xd6442643f390a2 0xfce36183f30d72)) (q (w 0x1952431c8510d71 0x215433781170f8a 0x1ae41ac86c709be 0x20ec224844b072e) (w 0x1acc2a28555084a 0xf5c43147c58ac2 0x1b0c257850f07a2 0x36442d483b89be)))) (q (q (q (w 0x218442b86b890b7 0x1b1c22b85610d66 0x1aec03b883b09e6 0xf8c03086189077) (w 0x1f8c36348578d86 0x1a2422884571016 0x1b0c42b87988fc7 0x1c4337479989be)) (q (w 0xe7c3f1847d02ca 0x141a6883b099e 0x1aec03b87c5000e 0xfcc4258504899f) (w 0xbdc10243f38d7e 0x1ad23f1c53f09ba 0x15fc180830d05f2 0x13dc3f1854309a2))) (q (q (w 0x11ac363865507e6 0x113c22487e108a2 0x141a684df0d12 0x1de26780770f8a) (w 0x1ae4186c3590795 0x133c03b837f072e 0x1864032866e80ef 0xf3c428836287e7)) (q (w 0x1346184857e899f 0x133c35c84af1061 0x1b0c1dd83b509be 0x1afc03b835309ea) (w 0x1f161ac842a80ef 0x1e6435c47e18d72 0x137c36184af1062 0x1f8e067814c8f33))))))) (q (q (q (q (q (q (w 0x154c2ee85f50c09 0x15b41ed8291068a 0x12bc258850f0ace 0x17662ec83449017) (w 0xed41dd84cf0fc1 0xe6c3cc80109077 0x1e66344821d09ba 0x1e64282856f1015)) (q (w 0x1af435b88310d72 0x1b0c25784df0d7e 0x20ec1a984130816 0x14f41fa85250d7e) (w 0x10c26e479980ee 0x10fa405c0110736 0x18dc337885b01ee 0x202c21680c3019e))) (q (q (w 0x1f8422b86b30d12 0xd4c20584070d76 0x1e6427984f50d8e 0x1dc1fa85610a7a) (w 0xf5c23d40778d7e 0x1a2608584408817 0xfca2eec5dd0689 0x1ad21f9c16502ea)) (q (w 0x1e6608580ff1086 0x10143f0c7ef0689 0x202e097844e8fdf 0x208241dc0cf0561) (w 0x2044416866f0212 0x133c30c837f00ca 0x11ec1e883e307b6 0x1b0c427835706be)))) (q (q (q (w 0x115c35e86870d6e 0x20b6234858686bf 0x136426b804b073d 0x12cc1e987ee9087) (w 0x10ac25283c5012a 0x1b1a3f7c359085e 0x212e22884570b0e 0x158442e485788f6)) (q (w 0x2176256851a90b7 0x1afc40183d110ad 0x11ea42dc07710b6 0xd64427486188a2) (w 0x135c1bf83ca909f 0xd64427848310c7 0x114442f84ce90cb 0x219435c873d072e))) (q (q (w 0x219642d86bb00ee 0x1fbc1bf88610891 0x149435e86b70906 0xd6443186bb0826) (w 0x1ae4430873c8fdf 0x219440183d10fde 0x1dc35f885b0d76 0x161c1af86c68fdf)) (q (w 0x133c26b83b90906 0x212c20586b90726 0x213c35c435f8d86 0x112424183b9099e) (w 0xd7c35d839509ae 0x112442b86ba86bf 0x200c1e883b10772 0x1afc3f7835306be))))) (q (q (q (q (w 0xd641e2435f80ee 0xd7c2a288488727 0xb5c19b435f8ac2 0x1fbe164833a8907) (w 0xa12244c1910911 0x12742ae4285831e 0xa0e0c782828abb 0x822102c18d0409)) (q (w 0x6341034209831a 0x7060c581c0840f 0xa022adc49d0ab5 0x126c2804281831e) (w 0x12fe24c84be8a03 0x141225ec4990979 0x126426045058936 0x1fce03587f28983))) (q (q (w 0x205a245c1910915 0x10942af4817893a 0x7c60c281f08abf 0xe3a2a9c4950aa5) (w 0x6140f9438f867e 0x9b60c3826c83e7 0x13c2134c18704d1 0x124c27644f18926)) (q (w 0x10161a0840489db 0x121a0f7c18503dd 0x61c13544878312 0x1e9e0c287a684d7) (w 0xa410c3411041 0x1684001459f8b3e 0x165e2cb80028b43 0xa2ccc5990005)))) (q (q (q (w 0x16d40c940038b36 0x16d62db81928b37 0x64a2dbc5b90325 0x16f40c945b98b76) (w 0x16ee2eb83448327 0x17da1a2c5db0689 0x182c2d445bd8c16 0x170630585c08b53)) (q (w 0x16d22cbc60d0b2d 0x18342dd45b58c1a 0x166630485988b77 0x17622dbc6090b6d) (w 0x180c2f445d78c12 0xe30180028bb3 0xd122dcc6030b71 0x17d42d943458c06))) (q (q (w 0x176e2fa85f08b67 0x17722cfc5f50b3d 0x174c2d245dd8bea 0x17162e985c48b4b) (w 0x16822e7c5d30b9d 0x62c00845a18ba6 0x65e0cb80108317 0x420c8c1910021)) (q (w 0x63400841818302 0x63e0c78010831b 0x422e9c6930021 0x19b400845e98d3e) (w 0x17d635680108be3 0x422fbc6a90021 0x1a9400846038ca6 0x4630b80108c13)))))) (q (q (q (q (q (w 0x692004c0090349 0x3c0d2400d801a 0x123c1a18486801f 0x121e20e8816834b) (w 0xe4a2afc49d0abd 0x240c74393870a 0xc1c19b460b801a 0x185e11c83388c1b)) (q (w 0x194e25984b50e75 0x81a071c01b01c5 0x2ac3d0466d808e 0x167c2e646938016) (w 0x1a9627d88028d3f 0xe8a354c14f0cdd 0x1b0a356c3cf008a 0xbea40bc6c1103e))) (q (q (w 0x31c2d0484b822a 0x168a427c151019a 0x10c1034857862a 0xbf4020875090b7) (w 0x147c11c833a90c3 0x3c004877e90c7 0x10742c54865801a 0x21a6180833890cf)) (q (w 0x1412435c3230b15 0x135c26e886d843a 0x21c6061842c90df 0xcda439c01d0315) (w 0x13cc42148758602 0x13b42ee85fe90ef 0x21e62a387388bff 0x111c02088510efd)))) (q (q (q (w 0x13ac274873a888f 0x4a4092877e89d7 0x21f607b844c90f7 0x21ba43fc37f0891) (w 0xc2419c486f872e 0x220e152858c9103 0xbea442c2a50ab9 0x10f2443c0f704be)) (q (w 0x22142c6443d870a 0xecc26b48858b0e 0x131c10884f09113 0x219635f88649117) (w 0x1632446c16f08f9 0x1b12422c451108a 0x216635d86b910b2 0x1ae4447c3fd0f89))) (q (q (w 0xd4a42cc6bb10b2 0x1802448c47308ea 0x10843d146018b46 0x96c12c88648f47) (w 0x225640c84429127 0x14aa44bc4e10af1 0xf0442c489987fa 0x3fc0a74859886a)) (q (w 0x13b62fe84ec9137 0xdae1b7836b0a31 0x17f628f83750a35 0xf2a44ec3150325) (w 0xe14186435b86b6 0x15b41488552913f 0x132c36045538ace 0xf2a450c4df09e6))))) (q (q (q (q (w 0x204a451c42b086e 0xf04452c4f309f6 0xd141ea83c8914f 0x22721a2c6b70d7a) (w 0x734259828f0bba 0x151c40785670af6 0x11841a285ef080a 0x1af426f88a70d8e)) (q (w 0x114435d86870d6e 0x10bc04a841507ea 0xf1244ec3590856 0xfc2453c3ab074e) (w 0xd3428c851b1126 0x159c25688850692 0x16342c38545054a 0x14641e883c8854b))) (q (q (w 0x151c2b384ad06b2 0x101429282a50d8e 0x227445383450bde 0x10ac2178415012a) (w 0x114442c83c106b2 0x10bc04a8404868b 0xed41d044058856 0x1f863f084048bdf)) (q (w 0x119a449c2ab04d1 0xf22233c5d70be6 0x17ce1eb85d786b2 0x135a1a2c3450d86) (w 0x131a44ec4f5072a 0x1f12454c3af074e 0x13ec40988ab87ea 0x209c36382a509e6)))) (q (q (q (w 0x1b0c42c86bb0782 0xa9629283450816 0x1b1c419c4711065 0x1aec152847d104e) (w 0x15f2152c34510b2 0x1f82413c56b065e 0x1af41ac88270a9a 0x11f415288590d6e)) (q (w 0xd1423d83d307aa 0xfd443f83ca854b 0x1b1c41983590856 0x216435d847d054a) (w 0xc8410342a5868a 0x48417d420785fe 0xbf414b8282868b 0x1d62413c2ff0fc3))) (q (q (w 0xbf2419c37306ee 0x21fe1018859823a 0x22b622680ab0821 0x148a457c5610d65) (w 0x2b4349452389be 0x22c61ac842e8d27 0x148a274c4e90a1d 0xe842264523895a)) (q (w 0x104400580ab1167 0x1f5419b48b59026 0xf5c23f47d58ad6 0x11bc2358352916f) (w 0x13741de886c88df 0x170c0f8486d89ae 0x15c426341f18b6e 0x11341fa837f0a56)))))))) (q (q (q (q (q (q (q (w 0x119432a81170896 0xfd41bf87d08b87 0x10c23e8c44b089a 0x1cd245cc401018e) (w 0x112239ac4210772 0x1e2c2c648ad915a 0x46c225478b89f2 0x13e4190858c9177)) (q (w 0xbf40548282917b 0x121429548bf85f2 0x13e4193858c9183 0x231601480f29187) (w 0x2196192832710c9 0x22540f684030b41 0x114c42285df0d6a 0x1a1c35b86bd08aa))) (q (q (w 0x100e26384df099a 0x114422c88c30ca9 0x230e1e88520912b 0x1622463c45110f9) (w 0xd3445648c989fa 0x1ae2465c86f10da 0x233623e82a507e6 0x1aa201cc0390719)) (q (w 0x21ec354438d8fe6 0x10ac1fa844f01ee 0x1aa61e7885106aa 0x171a43dc21d0409) (w 0xcea126c24d0b6a 0x16c3bf450d8a1a 0x107439e45b580c2 0xe5c46545c7884a)))) (q (q (q (w 0x121e243858e8eff 0x1cf422680ab088d 0xd2423b4447872e 0x91412485a29197) (w 0x12d40d684a6848b 0x234607b814e919f 0x14a415848d38cde 0x235606781508a53)) (q (w 0x235e206812d089d 0xd4a1f3c3e70f75 0x1eee27988330f46 0xa0246cc3770865) (w 0x9fc17f4281852e 0x135c1d9880491b7 0x1dc29a853d0b0e 0x112a03bc6bf06be))) (q (q (w 0x101c2c5854305e6 0x172c134453d8aaa 0x237612f8530900b 0x3dc3cc810b105d) (w 0x13242588038905f 0x1adc35e8485102e 0x1b0436184e1054a 0xe43e0877e8073)) (q (w 0x118422e82a50d72 0x1b1446684570d76 0xf4424040398d8e 0x233422884470963) (w 0x812223c2a50d72 0x1f0426b84dd09ee 0xe5c2268121023e 0x1aec232865508a2))))) (q (q (q (q (w 0xa9435c88cd08ae 0xfd4468844a902f 0xdfc26385710a56 0x121424083d10d52) (w 0x233422b86bb08a2 0x205c36082a50d72 0xe636280390d8e 0x170a0f6c1ed0999)) (q (w 0x11341cb86c1090a 0x11442328655022e 0x1ae446684570d76 0x1b1401c866f054a) (w 0x103445d40398d8e 0x19bc06788ae8b87 0x22ba354c42d0fe6 0x3dc08b866f0fc6))) (q (q (w 0x170c35483f50896 0x195415286b90072 0x1b1c22b86bb08ca 0x20ba01cc8cd08a2) (w 0x2fc35a86b304f2 0x50a05fc14f0e96 0x18dc3cc80b302fa 0x19433780bf029e)) (q (w 0x13641cd8204817f 0x13cc44a884509ae 0x170e1ef84808737 0x16d403288d3017d) (w 0xe6c36188070c32 0x114415286b90f82 0x233422c86550072 0x13ec44240bf8d76)))) (q (q (q (w 0xe2c2d044fb869a 0xd5c04985df0806 0x10b42158531002e 0x1af405f86c1090a) (w 0x115401c86870d6e 0x1b141fe88cd08a6 0x49433740bf8d76 0xe3607b838d029e)) (q (w 0x81417a87e50b15 0x113426e87c70156 0x114439e83970f16 0xe405f82a50d72) (w 0x1f42201c8cd0f82 0x100c3608485071a 0x2fc15286b908a2 0x2fe46686c50072))) (q (q (w 0xd7c25d83e90eb1 0x1f5c2c6853910ca 0x1954228839b09e6 0x18142a9435f88b2) (w 0xd94257838d8bba 0x1af41af86c300ee 0x15bc15286b90d6e 0x115401c80bf0a4a)) (q (w 0x1de46686bb08a6 0xe8a1afc6a506a5 0x133c1af8045069a 0x8c01980808737) (w 0x8e425a88a11042 0xf9421b80c301a2 0x10ac21785210aa6 0xdbc2d286050bce)))))) (q (q (q (q (q (w 0x17742dd835506d6 0xd1c1b286ad0bbe 0xf443db86c30736 0x1dc2b086b30902) (w 0x1a1c35b86bd0d7e 0xe42b782a50d72 0x114c22a80bf0a4a 0x1402011c8cd0d76)) (q (w 0x14342b64033869a 0xbcc14040778902 0x20622585430152 0x10343f988d50cdd) (w 0x1ae42b086b30102 0x2334228858b054a 0xe405f84470912 0x158405f40238046))) (q (q (w 0x8e01185451092 0x10aa01cc3fd0859 0xfcc011408187fa 0xbea011c2a50d72) (w 0x37c0aa40bf8ea2 0xdb441986ac8503 0x173c2ef42a5868e 0x155c2c442f384d2)) (q (w 0xfce05684108737 0x13aa201c2210b11 0x152223c54f0a9a 0xc8c32b4055876e) (w 0xede22b84590db2 0x1a32275c1fd05f9 0x7fc17f450d8222 0x1436089850c8a73)))) (q (q (q (w 0xcda2d2c20305fd 0x166a2dac2d30622 0x22322ddc23b047a 0x8f40c945e788b2) (w 0xa5c17f46058476 0x34346461985fa 0x186a32ac6d1001e 0x48417e466f87b2)) (q (w 0x195600486548d0f 0xbf2352c1730c71 0x7fc17e46a98646 0x1ade0ea84c08d6b) (w 0x112235cc2970b15 0x158a055c44d0156 0x1a3235ec4890a86 0xe7a35fc1270246))) (q (q (w 0x1b0626e84d9076a 0xbea32ac6d10ca9 0x4640a146c384fe 0x2a417c46c78646) (w 0x87c28f473d85fa 0x1d74031866e8f17 0x5b4327466f8d66 0x1d763b5844a8d67)) (q (w 0xf3a3ccc2670a59 0xa6c14147b787d2 0x1fce00d818e8507 0x9443c24817814a) (w 0xa5c195482f8332 0x296052818e908b 0x1e92424c4e70af5 0x7f44134865841e))))) (q (q (q (q (w 0xc1c0b58338911b 0x137443d84d682d7 0x22561b880ec90f7 0x6ae0d981ab0f49) (w 0x1e92450c267055d 0x13323d2c343091e 0x88c28248af86fe 0x23362a385689177)) (q (w 0x2202469c78906a5 0x11c422648df847e 0x81c17d48e1822e 0x104420d844c840f) (w 0x77c11648e39016 0x239e20d841091cb 0xd2423488670eb9 0x23a60d3822a90cf))) (q (q (w 0x7a4475c4850991 0x23be11f862091db 0xd8a1d9c3b30745 0x121429648f186de) (w 0x13641da84dc91e7 0x23de1eb848091eb 0x196a47cc0cf0859 0x23ee36e867701fa)) (q (w 0x1b9c34080fd0cc9 0x23fe27b84d891fb 0xbf2480c30d0e01 0x22ee47a84d91176) (w 0x17d2481c30905d1 0x241638e800d0012 0x8da483c1250b7d 0x34004818d0316)))) (q (q (q (w 0x8dc02088729213 0x242e1fe843e90e7 0x2422486c73d10e5 0x243417e4909801e) (w 0x2400685f0921b 0x243e33e800f0cfa 0x24462c484250ab9 0xadc17c49138b1a)) (q (w 0x14841dd879c856f 0x2b422749158a36 0x246614e82f8922f 0x75e0eb81d1046d) (w 0xc8427c89111179 0x22fe19088be917b 0x20ba3f6c7ed0ab9 0x13e426c491189fa))) (q (q (w 0xa5448c41f783ee 0x156e3f6855a9233 0x1fb61ec83e30e01 0x246e22b84590cd1) (w 0x4248ec4590cb1 0x247e037806300d2 0xbf2490c457087d 0x119438849238256)) (q (w 0x1c0a48dc91b0cba 0x1abc32949258bc2 0x249e24885470a96 0x24a631685470c55) (w 0x24ae093804305f9 0x1b2a40bc81705f5 0x24ac40b492d86b2 0xe1c1c08820902f))))))) (q (q (q (q (q (q (w 0xe1e1de85008703 0x1b02495c31d05f1 0x7fc26e492f83fe 0x2c3ed87929263) (w 0x24ce270867e8fb7 0xe1e2c483870b15 0x7fc48a49358542 0x17c0c64937846e)) (q (w 0x62a49dc1fd1273 0x24ec11b805f00b2 0x17c02c85f09277 0xee43b58476927b) (w 0xfc249fc4251122 0x1842f84941869a 0x12bc288494380b6 0x243a4a3c241128b))) (q (q (w 0x3b24a4c25904b6 0xc8c343494b8056 0xa2404988928d0f 0x13cc44187d69127) (w 0x162449f858c9107 0x1a0c3c1852c927f 0x253e2798588929b 0x11024a8c3850cf1)) (q (w 0xfbc1a94953870a 0x255e090844a92ab 0x13224acc3250b15 0x115c33c495b83d2) (w 0x1fbe0b987ee92bb 0x8da4afc4850955 0x8d417f49618086 0x5943cd496384f2)))) (q (q (q (w 0x259605b80f48f37 0xce22acc55906a5 0x1a324b3c30702de 0x3d24b4c0d501b2) (w 0x3d6260837706f6 0x1521bbc4970915 0x126c281403f807e 0xdee032894280ab)) (q (w 0x20b2245c0db12d1 0x3c30545038aaa 0x20b60d089108c17 0x1e92152c3730549) (w 0x67c45e43738312 0x219e1a888668f4b 0x14f23edc1250fb5 0x124c223446988d2))) (q (q (w 0x6ae0c181aa888f 0x249a29ec4910ca5 0x68441746538a92 0x2236005888c905f) (w 0x1402241c1730905 0xf641e44501843a 0x114422543c986b2 0x244624284a6917b)) (q (w 0x249e38283d90c59 0x250e30883d90cb5 0x8dc4b0821d0411 0x1e761a3879c92d3) (w 0x25ae24c849b0a35 0x6fa4b6c3590e09 0x1e74260496f8336 0x25c608882808f3b))))) (q (q (q (q (w 0x8124b9c0db02a9 0x81626c84d70096 0x25d6039806d0be1 0x141626c88f50a09) (w 0x24324bbc3850999 0xf3426b497983fe 0xafa4bec51f12f7 0x25fe00380a3037e)) (q (w 0x156e27e855b1191 0x24006800f0321 0x9bc30548c9892e 0x1cac2a387289303) (w 0x16e62dc85d09307 0xbea2e8c7b10d05 0x168248bc12d122e 0x113207cc0fb01f2))) (q (q (w 0x16ac06949858242 0x15842e845978b2e 0xbf418f89808b57 0x13409b45d185fe) (w 0x4de13d82f8809b 0x17c24c3c2450bbd 0x6c2f8498980be 0x24d60cf89349317)) (q (w 0xe1c48980330ab9 0x263613c82f88067 0xafa4c7c26f0655 0x88448949918036) (w 0x88426c49938066 0x1e7448a49958a0a 0x22f61fa88bc8f3b 0x265e3c184af094d)))) (q (q (q (w 0x19da4ccc12d10e5 0xe5c267499b86b2 0x267e13382b0933b 0x18224d0c31d05f5) (w 0x1c54007800d0012 0x26960fa873c9347 0x269e00780090319 0x26a608580fd0cb9)) (q (w 0x26ae36481e90da5 0x26b630184590d35 0x26be301816d0021 0x5a60b681690c1d) (w 0x26c6080810b0c9d 0x26ce06780c10c71 0x24124dac00d0021 0x6c41174905801e))) (q (q (w 0x26e61f58520936f 0xce24ddc0cf0565 0x99415a49bd8482 0x71c148819284cb) (w 0x8542bd4291892a 0x270622e85dc937f 0x1a1a42bc31110ad 0x205c0aa49c383fe)) (q (w 0x13a24e2c115102f 0x77c26544e987b6 0x2726230853c938f 0x272e230845d0bbd) (w 0x27024e6c39d09b9 0x12dc2ef49c188c2 0xb3416285a2896f 0x14442b2857a939f)))))) (q (q (q (q (q (w 0x274e027813e93a3 0x15ce2b485730a21 0x14aa4eac1110b7d 0x10343ee49d787ea) (w 0x22be0ef88ae93b3 0x23a24edc3970155 0x272c23e48e983be 0x16d441a89dd8b46)) (q (w 0x27861cb885093bf 0x22be17f88af0899 0x13b24f1c1070b25 0x59419b44ed8b6e) (w 0x279601583528b6f 0x261a4f3c0cb0b25 0x17f43b5498787b6 0xdce25c837293d3))) (q (q (w 0xd4a25cc2411101 0xef628f8789077a 0x27ae16681a9055d 0x279a4f1c10313c5) (w 0x7a417449e7818a 0x27be2aa858a93db 0xef24f8c4f30a3d 0xfb44aa43bd8842)) (q (w 0xa8414e858892ab 0x27d6242853093e7 0x27de4b08209046d 0x2592300c60109e1) (w 0x151c33449f985b2 0xb2c32b49fb8cce 0x27fe1fe859493fb 0x9b2500c8470d99)))) (q (q (q (w 0x8fc3e5469f8d3e 0x21660fe88589407 0x43e2cc85af021d 0x16be0c380970d3d) (w 0xc6234fc2470675 0x16e614583198b72 0x1efa502c4570af9 0x250c24047bf86b2)) (q (w 0x11944938480940f 0x18a2504c47d140e 0x1fb63f6861f07ae 0x115c505c3d90df1) (w 0x18e2506c47d0902 0x1b62507c2cb05ae 0x30c3184a019402 0xf643104a119366))) (q (q (w 0x269e00689a69427 0x10b250ac89b0cc5 0x10e623e814d0872 0x281a482c71d1209) (w 0x186a503c47d08b2 0xcdc11f8a178596 0xb2c19b4a198672 0x287625d85209437)) (q (w 0x17ba461c4ad1185 0x136a2f7c04b09a6 0x115c31044db873a 0x25743424a1f8c5a) (w 0x199418b872a92bb 0x288e2ee86049443 0x118e231845f0bbd 0x288a512ca1b0ce1))))) (q (q (q (q (w 0xc5c3de4a2385a6 0x28a61b38404944f 0x198a172c2e50459 0x159a515c66513e2) (w 0x64a516c4950922 0x177416982d5060a 0x28be1f0878f0672 0x115423f83a50881)) (q (w 0x51602881449463 0x28ce00689811341 0x26d251ac96b0e31 0x1b224dac009001e) (w 0xc9c0a24a378216 0xc9e05b80ea828b 0x1f2a462c2db1189 0x12ec4dc4a398482))) (q (q (w 0xa1c3024a3b84b6 0x3ac1bc8890947b 0x7841164a3f81de 0x7ec27b82249483) (w 0x5d4308422580a2 0x35c2f844f782de 0x2916165856c9487 0x12aa408c3fd1021)) (q (w 0xc6c4874a4786b2 0x13843804a49863e 0x5d419c4a4b8dfe 0x293e16586ca949b) (w 0x34004800f0c05 0x294e02b85f694a3 0x3c2fb4a558e5e 0x1cea52bc00d0012)))) (q (q (q (w 0x1cee35387170de6 0x296639384570e15 0x6cc52dc3f90ba9 0x10ac1c4838307aa) (w 0xc342eb88b912be 0x2542cb438386b2 0x154a217c42f0856 0x116441245978966)) (q (w 0x22e61c58442904b 0x8644d34a5d8212 0x1962530c1d914bf 0x1bfa412c6e5104a) (w 0x3f40a74a63911e 0x56c0b1861094cb 0x1b9c0f4872282b7 0x1bac3a5868494cf))) (q (q (w 0x56c359861294d3 0x1ace24d820482b7 0x1922535c4df0a25 0x5cc3184a6d82e6) (w 0x30421c4a6f82ca 0x34004869a8873 0x1c6452b400d801e 0x36384800c94af)) (q (w 0x18424dac6251369 0x5a60b4862f02e2 0x203631f88fb1019 0x120423e8457124d) (w 0x29ce1cb887a94e3 0x8121c6c4170719 0x219c1f94a7589e6 0x484238895705f6))))))))) (q (q (q (q (q (q (q (q (w 0x287c506871087e7 0x1c42433c47d14e2 0x42c3884a0d94d2 0xf643154a1f8dd6) (w 0x203c3944a698e06 0x27ec39c4a778e56 0x1bac0f4872694f3 0x18a4494873894f7)) (q (w 0x100e20183869253 0x143a48ec91d0dbd 0x1ce42058a7d8ae2 0xe32205c3d7095e) (w 0x11f439c83db07be 0x23ca1c6c4af0902 0x29fe39487231306 0x198c3e8c4850fa1))) (q (q (w 0x2a0607b80fd0cce 0x1994541c89b0e19 0x2a1e0c684dc950b 0x22b2528c66114a1) (w 0xe561a6839510da 0x2a2630883e30cc9 0x17da545c1250501 0x1d44ba4a8d8f9a)) (q (w 0xa460c1829092eb 0x24d2508c2a91421 0x9641124935853a 0x1e164b58784844b) (w 0x258a2adc19f0ab5 0x2a44bf49638246 0x17fe24985fe92ff 0x542276c49309d9)))) (q (q (q (w 0x124c3004a8f82c2 0x9860c382608c03 0x8921f9c32307e5 0x25ac1de4225863e) (w 0xe5644e8394877b 0x238a548c3d9078d 0xd244a04a93808a 0x38406f818c9283)) (q (w 0x1c044928738952b 0x24a61f18928952f 0x104420d834d1165 0x20437a441b8f26) (w 0x63c17f48b3867a 0x2a6e4a2870c9533 0x17d210ec21d134d 0x3dc3b889ad1216))) (q (q (w 0xee44014a9d824e 0x16242128477068e 0x198a1dcc1a30b1a 0x1562212c66711da) (w 0x68c3b5858b09f6 0x15660058a9288ef 0x139c1fc82630a79 0x256c295852d09ca)) (q (w 0xafa476c547090a 0x255a4b7c29712de 0xc4024a9387ea 0x1c9c4b6895e900b) (w 0x1e763ce8784953f 0x15fc2bd846513f5 0x2a863e68a7693f7 0x2a8e375883d0cb1))))) (q (q (q (q (w 0x8aa4cbc9970d01 0x29943424aa5893e 0x1a02334c6eb0cd2 0x203433b4aa78e72) (w 0x24a64948480901b 0x1bac37388790dd1 0x2aae0db89609553 0x8aa556c91b08f9)) (q (w 0x48c1404aaf8482 0x2a7608a8a9c9563 0x9e406f8963057d 0x247e0ba891e81bf) (w 0x55c5378ab114de 0x193443c864a92c7 0x88c39e4ab18c92 0x2a8416b8ab09567))) (q (q (w 0x5e41404ab18ac2 0x37c03485f6956b 0x37e06f891e956f 0x2ae62fa88790ec5) (w 0x2aee34188790d09 0x24a447b805b152d 0x2afe0bd8720957b 0xc0415f88e91319)) (q (w 0x90455089bd0582 0x2ae406b82790046 0x2a9a474cab1157a 0x29e408e89730b56) (w 0x1c842d58738931b 0x5bc0b2898d1572 0x16ae55888e902ae 0x270442b86050671)))) (q (q (q (w 0x25ca474c47d1396 0x5943328681022a 0x23a40ab898d82de 0xb5416985670966) (w 0x1c5c395898314ee 0x8c2d586a70de6 0x1f1c45d45ab9562 0x23dc0338a969177)) (q (w 0x247a494c5ab1252 0x59455d8a978e42 0x16ac558892902ae 0x1c34549852a9253) (w 0x211c24284510cca 0x2a4e391847d107a 0x17da45dc1fd1175 0x7fc26c85051566))) (q (q (w 0x37c34048bb9176 0x2a4c53b81650582 0x1cac4c187291176 0x37e3e085ab1252) (w 0x37a2d5c157152d 0x15242ee40df8ac2 0xf7c18281930e72 0x1abc37b872d07b6)) (q (w 0x22ee25c8481137a 0x25c40aa80411571 0x55c0b28abb01b6 0x9044b38a791176) (w 0x1a0407b89729177 0x24a60ab816505da 0x12cc29e88e903c2 0x15f42b3846108ba)))))) (q (q (q (q (q (w 0x1bcc39589830612 0xb5416988bb0d4e 0x2ac45548aa1145a 0xce245dc0df0046) (w 0x177c0c98245060a 0x1ccc39c84170bba 0xf7c51684af0e62 0x11f416a82d307b6)) (q (w 0x247a549caa10902 0x29e455d8a9792e2 0x2a4c0ab816f02ca 0x22ee06f88bb1552) (w 0x85410889290671 0x11742b3857b0a7a 0x2a843de82d308c2 0x1ca44c186f30d4e))) (q (q (w 0x2aa445d872b0612 0x37e2b08ab101be 0x22ee17e83211465 0x28ca3ecc7d90155) (w 0xca45dc8bb03f2 0x9ec0c7887f03f2 0xbf417d827904de 0x137c2c7487f8646)) (q (w 0x15142288301128e 0x90439c847d0672 0x5fa2c7c0df0046 0x55402b80430d52) (w 0x24a619189c48d53 0x5bc0b98a6f0c5e 0x251e06f858f02ae 0x28ce34180390cf1)))) (q (q (q (w 0x80c0fc826f0065 0xbfa53cc2fd05f6 0x2a4e06b818d014a 0xbf417d82790319) (w 0x25cc43f864e9543 0x5bc0ab894701be 0x193a43fc58f02ca 0x290a4a3c127023a)) (q (w 0x4543014a4381b6 0x4642f84aa78246 0x21fc4a38aa70c9e 0x21fe2c7816f02ca) (w 0x18a453c83011499 0x21fc005805714aa 0x29e24a3c56101be 0x1c02526ca850646))) (q (q (w 0xe741cc87230706 0x1c5c37986a711c6 0x1a0452687290016 0x37c0118561128e) (w 0x1fec19c494790fe 0x1f252acabf149b 0x1a0454287d9072e 0x120c324837714aa)) (q (w 0x2a8410383010646 0x8c4a385f704f2 0x1a023ecc87f01be 0x4740978947950a) (w 0x48c4a34a55824e 0x29542fb812d0232 0x29b23ecc87f0fb2 0x21fc3ec8157131a))))) (q (q (q (q (w 0x21fe41b844c8fb3 0x251e4b980570c1d 0x19dc4c6c3d70e7d 0x5cc4a3879b00b6) (w 0x8c120817502ca 0x3aa4a3c58f02ae 0x1a5a52ac0b302fa 0x17c453cc01100ca)) (q (w 0x2aa6192800e950b 0x51644881450286 0x295405980290056 0x1e6c33e864f01ae) (w 0xb04542828114de 0x55c39f856d07ae 0x290c0aa4a85895e 0x2a12558c6350be2))) (q (q (w 0x163c0b7817502ca 0x8c06f89470482 0x18d2542c041128f 0xbaa521c0a31486) (w 0xf5c3d6822f0f6a 0x1f3439f82c1065e 0x3dc0b281750482 0x2a140b281731486)) (q (w 0x1f644a3858f0046 0x18a43fd8a2e8b1f 0x11f41d5845300ae 0x1c5c37986a70902) (w 0x2f421647b58e1a 0x1144022844c928f 0x8c23e87b5145f 0x1d343864a438dce)))) (q (q (q (w 0xf2a559c6e7150b 0x1c0426682310946 0xe741cc872314ce 0x23f40a744a386fe) (w 0x2acc251844d08e2 0x37c0118a430d02 0x1a02251c58f0fb2 0x8c3da88fd829e)) (q (w 0x23f23dac0f70dce 0x128c07b87b50252 0x1e3a094c7d90b1e 0x18a432484a385ae) (w 0x1ed61408ab502ee 0x1ed4521c74508f9 0x1ed43a686808f6b 0x1f9a3dac6e70e1a))) (q (q (w 0x1c04404872314ce 0x1ca4215830d06aa 0x112c1bf83f5081a 0x11f41e88451089a) (w 0x1ed62fb87b50902 0x23f409281110e89 0x17dc3da80f708fa 0x163c3ec80230252)) (q (w 0x1a044b88a528253 0x5d40b286650c52 0x163c094815702de 0xce410b89448253) (w 0x105c2ef82450b46 0x1f3439c82d505a6 0x28b425787310e66 0x120423e83db07be))))))) (q (q (q (q (q (q (w 0x163e10089cc87b7 0x1ed60ff827905fd 0x29c3ecc8370fb9 0xafc160856c9013) (w 0x193a404c2791012 0x2ac24e6c16f02ca 0x2734191885902ca 0x55c4b185ab01ce)) (q (w 0x15c4e989cc9573 0xa1414b829902ae 0x28ce0b28a3293a7 0x19da4cbc165132d) (w 0x1f244cb4abb82ca 0x2af63e082bf034e 0xfd4560c4710895 0x2af405e842d1466))) (q (q (w 0x15844e6879b13a6 0x2ae43e682c100d2 0x2ac60b98ab093a7 0x55c4e98ab982ca) (w 0x2b0e1918aa093a7 0xa401587870289 0x1f341608a5501de 0x35c4e6879b0166)) (q (w 0x274c0ab828114de 0x5161ed812901be 0x258c2d5811d1399 0x5bc0b9862e8b57) (w 0x274e005891e92c7 0x2b1605e85611465 0xa5c14c8a3f0291 0x55c55e82850346)))) (q (q (q (w 0x15844e68a6f0016 0x47c3e682c1158a 0xec2d589d3139a 0xa6648f81288077) (w 0x5a4077802f01d5 0x25c415f81b700c6 0xa6405480a3013a 0x5140ab87cd0582)) (q (w 0x17c2017c12907b6 0x273408c816982ca 0x265c27c8aa88533 0x10cc44887a30b16) (w 0xac2b081a70f0e 0x295415f80ef0052 0x1f3439c82c10a8a 0x27343cd8a6f02ae))) (q (q (w 0x5a405480a3013a 0x37c0a2803b005e 0x1202017c3db0252 0x1d4031803b8fda) (w 0x8e44b041458252 0x22ec18081b70672 0x2acc1edc1fd05fa 0x28bc23e44338e32)) (q (w 0xafa219c6810866 0xb5c0db86491526 0xc842db8a570582 0x2a8413c8301063a) (w 0x17dc340812901be 0x20640a744f9805e 0x1c041cb8723090a 0x1034394842b06b2))))) (q (q (q (q (w 0x2ac225837f07ea 0x17dc23e8451150a 0x37c21984f90dce 0xbc0a286810252) (w 0xbc0a288fc81bf 0x1a0206fc0df01ee 0x5bc0b28665152e 0x4a401780df02ae)) (q (w 0x223c035865a805f 0x1aa206fc4590cce 0x2f4310815502f6 0x1ac37c88b107b2) (w 0x11f448d80df0902 0x109c0a341298ac2 0xbec14d855d007a 0x1144191858b05fa))) (q (q (w 0x25ca01ec47d14e2 0x1ac01e414582ee 0xf62b0812900ae 0xb5c034878f0d75) (w 0x51401e86410c42 0x1ab201ec12900ae 0x2041aa87c909f6 0x11f41e8845112ba)) (q (w 0x1a0c44786770902 0x15843e0803d0cf2 0xd54356403d805e 0xe0c04084fb0cb6) (w 0x28b41e886510cce 0x114422c891b1166 0x4a650a847d0902 0xbfc17e88ff131d)))) (q (q (q (w 0x8a213c2030f9e 0x19841ed41298252 0x4a423e84591236 0x4a62b087c1084e) (w 0x16840c381890a61 0x33406383570bbe 0x10ce1fe80390102 0x10ec0ef84df0995)) (q (w 0xc8c0a782fd0b1a 0x211c219872d0e4a 0x11542298451145a 0x158401888b308fa) (w 0xf401781290f92 0x118a094c5610f82 0x31c1b185a106ca 0x1be40a886ad019a))) (q (q (w 0xf6c27d80230706 0x1204388845107a2 0x1974385883d08fa 0x1f04018802f084e) (w 0x1c2434c87070dda 0x4a401e85610e1e 0x31c087814e86cb 0x1bb40188151019a)) (q (w 0xd9409a82df0d32 0x289a01ec03d0252 0x43e388865d1236 0x2ab2094c9ad08f9) (w 0xd960948279040e 0x14c41b3854b05e5 0x10ac04783838a56 0x1d8c1edc48507fa)))))) (q (q (q (q (q (w 0x114c22a8a590e5a 0x120442388b3145a 0x13e6154842788fa 0x13e22aec3fd13e9) (w 0xf416f83651586 0xce4511833686cb 0xff4215830106ce 0x115439686af1542)) (q (w 0x211c4598a2d08a6 0x13e6011847d0902 0xf4419c82391455 0xc0423e848108b2) (w 0x130c27c8ac31542 0xf4017850706ca 0x1ed40ff8a9886cb 0x1ab416087f689f3))) (q (q (w 0x196c19b8255036e 0x223c1808a5107a2 0x199c55089a10902 0x26b422c84fb04f2) (w 0x109c416847d08a2 0xbc27c82a905be 0x109c5618365007a 0xaa416f803d09f2)) (q (w 0x84c19b436586ca 0x1cb437b86530676 0x211c2b6856b08aa 0x15841b245ab88fa) (w 0xb5425988e886cb 0x151c40785b50ace 0x22141a488028ca7 0x194c388820709e6)))) (q (q (q (w 0x11f4240845107a2 0x1c1c376802f0d76 0x1a6c13c87090d32 0x1aa61b2870f007a) (w 0x159c29684b305e5 0xbce2a385b508ba 0x6dc16d80d7057d 0x2684411800f0c82)) (q (w 0xf441798711105a 0xaa423e84811152 0x1c2438386ed05be 0x1c2c2428279011e) (w 0xbc38786a909f2 0x15841b2803d0d36 0x25b40358684807b 0xc439680810866))) (q (q (w 0xbce22a84531166 0x196c33b81450c7d 0x13ec356888f0866 0xd96018808106aa) (w 0x514354c74b0d05 0x1ba433386bb8c96 0x1144459882306ca 0xf4422a845908a6)) (q (w 0x11f451682f30902 0xbce017803d108e 0xd9644784330ced 0x180410b843b05d9) (w 0xb54242895b099a 0x16ac52c86af05a6 0x211c3758a7b0e5a 0x1f2221dc47d08aa))))) (q (q (q (q (w 0x1a7a179c2f30f82 0x211c506469f85aa 0x61c177868e8f47 0x158417947f7830a) (w 0x1f5c40d875885e7 0x11f4240845107a2 0x206e12a8aaa9033 0xe0e1fe83830101)) (q (w 0x11f4240845308aa 0x23c36d86e10552 0x1ba434886e5090a 0x22a641180d28db7) (w 0x5c1b3876d0b52 0xf4451680390102 0x51432548bb9166 0x19da47ec6671046))) (q (q (w 0x223c531836514ba 0x25c6354896187fa 0xd5404786ad0d2d 0xf44040888f1176) (w 0xf44154814b11fa 0xd5404086a891fb 0x23f44b8898f8d5a 0x28b417986db09f6)) (q (w 0x114401785070876 0x11f422a845908a6 0x8c459848107a2 0x168a21dc561007a) (w 0x177c2ee86051482 0x16ac1b382d305aa 0x1bac35786f70102 0x114c22a872d0e3e)))) (q (q (q (w 0x16ae23e8481108e 0x29d43e7821b0ab5 0x1bde1848a048db7 0x1b6c2d548fd8a8e) (w 0x10ec01e80230f82 0x1e8a21dc561005e 0x1cb4040896d00ea 0x12141c145ab908e)) (q (w 0x1ba41ed86e48707 0x1d2c2f843db8d22 0x4a44118635028a 0x22a24b8c48107a2) (w 0x22a604782a90296 0xd1c1a783b51005 0x25824cbc6ad079e 0x20400b8a2d1152))) (q (q (w 0x1db42d489970072 0xf44040835506ce 0x208c35d45a9945a 0xf6c4b885a90cce) (w 0x11541e88a2d1166 0x11f4240845308b2 0xf4179802f0552 0x17d447e876285e7)) (q (w 0x16ac21d45a98d22 0x9544be443b807a 0x1da427d800f073e 0x16ae27984d71106) (w 0xbc17988190875 0xa5c2c842f38ac2 0x1be214bc2850536 0x23c425283cf06b2)))))))) (q (q (q (q (q (q (q (w 0xdfc26f8519095a 0x7a424287e70992 0x2064240870b07a2 0x1c1c37686530e22) (w 0x10ee38786df0d32 0x159c2bd82150a79 0x151c18488810b6a 0x120423e83ab08ba)) (q (w 0xf842ee82908d77 0x14f4310856d094e 0xfe426481e500b2 0xa5c298852d09be) (w 0x1a6438386ed04be 0xa5e38784850dbe 0x2f406d81510cf1 0xd644cb86f89153))) (q (q (w 0xafc0d3895f06aa 0xa1c16c82971152 0x208c006870b0c82 0x1aec388882d1032) (w 0x120422883ab07a2 0x1b7c34c86ed08fa 0x8c34d881b0e1e 0x8da006c02f0876)) (q (w 0x1be214bc255036e 0xd241d18359099e 0x69c20784fb12be 0xb6405a82bf015e) (w 0x35c14b800f04e2 0x208c104870b0c82 0xf44388882d1032 0x11f424086bb08a2)))) (q (q (q (w 0x1b7c38486990dda 0x8c006800b0e1e 0xf4179802f0876 0x23a42ed8a28807b) (w 0x11742da823d0c0a 0x2d6240847d1102 0x159c4ad832d1549 0x16342a284df0ad6)) (q (w 0x9c60f483010b16 0xf2179c3670951 0x86c53a403d8ac2 0x2c47145db8f9e) (w 0x13ac550481b8096 0x22a61ce88e289d7 0x277a3dac7b509f2 0x151c49286f50d56))) (q (q (w 0x1bd435588e891c7 0x238c2b3852f06d2 0x8f411d8a2d0902 0x23a619b82d30672) (w 0x23a447ec96d0855 0xbf417f830104be 0x1d8a025c3990096 0x6042e985f50ca6)) (q (w 0x28b41fa86930096 0x11f4228844b089a 0x148c2bd404b8046 0x9e43fe45238ace) (w 0x15c439285f50996 0xf4411c85230a8e 0xdfc23e84810672 0x13ac180802f089a))))) (q (q (q (q (w 0x22ba3fec837007a 0x11f413c848508a2 0x1ff43b1872d0e4e 0x12e01e804b0ab2) (w 0x1ff6550881b05f9 0x17d240dc00b1151 0x17a40c085d30ca6 0x75441c851a9153)) (q (w 0x29c26982bf037e 0xb04228844b089a 0xbfc2a383370afa 0xe5c471451b84f2) (w 0x8ec11e844d0a46 0xce422883d10472 0x146c38d847d0902 0x23f228dc0231152))) (q (q (w 0x112c22683f5072e 0x146c454c47d08a2 0x1ed43fe83011036 0x12e01e802f0096) (w 0x11428dc18f040d 0x1144225844d0d26 0x206401e804b08fa 0x27a23dac04b005e)) (q (w 0x206e4b587fd8b0a 0x12b40ea88090329 0xf4411c85211212 0x156418e84810672) (w 0x13ac41b87690602 0xf402587b5105a 0x61c329404b805e 0x1f9c39346538b2a)))) (q (q (q (w 0x2d23dac65314f6 0x1ed4374872d0d56 0xdfc516842b067a 0x1144225844d07ea) (w 0x12c011843508fa 0x194c38140b5807a 0x10ac4b6833d06b2 0x112c22683f5072e)) (q (w 0x8c23e8451145a 0xce205ac03d016a 0x272c42b85a3137e 0xfd429581890686) (w 0x159c516844b06d2 0x203c22882d305aa 0x194e2a3847d0902 0x64c0d382f31381))) (q (q (w 0x132c0ef81e5046e 0xb542b8856506fe 0x16d419b8523089a 0x120411c845107a2) (w 0x1c94184888108fa 0x1ba438d86f50d56 0xb5430042f38ca6 0x152c17081e5066e)) (q (w 0x14ac29884cd098e 0x112c22683f506fe 0x120424284510756 0x1cb4375872708fa) (w 0xbce28382f30d5e 0x29c20489e514a9 0xe741cb85f514d2 0x112c226864b0582)))))) (q (q (q (q (q (w 0x11443338483066e 0x1c7423e8481107a 0x227432986e90612 0xbcc45482f30f82) (w 0xbc01e804b016a 0x119c09a8328816b 0x162c20984fd12de 0x15bc3f284110b0e)) (q (w 0x20e450e42f388a2 0x102415f835f037e 0xcf41b382f3015a 0xeac1e884350856) (w 0x6fe1fa84510ed2 0x6fa179c29b0d71 0x1f541fa82c1128e 0x120451684510896))) (q (q (w 0xbc05a803d08fa 0x1d41d041bf8096 0xc940a3439d80d2 0xfc4d181479502) (w 0x19c14b80a1029e 0x1bfc1cc82090c12 0xd643e886e50cfe 0x3a241c44d0896)) (q (w 0xa5c0a7803f028e 0x17d410480670142 0x1ba434187030732 0x10ac1ce83590906) (w 0x113427d876907ea 0x206423e84510896 0xbc0df80b5105a 0xf62b0804b007a)))) (q (q (q (w 0xb625d802d06f9 0xf201fc1191559 0x1d84087404b8082 0x12c16f84270e1e) (w 0x1a6a05ac03d0552 0x4443d1410f8b52 0x2d4025810f155a 0x1aec36f404b807a)) (q (w 0x1bb434c870f0e22 0x1ef2025c0b50096 0x1d8c18b80b588ca 0x4b409786030bea) (w 0x20f430141478242 0x49408b81bf8ec6 0x174c0c086ba873b 0x60634885f50ec6))) (q (q (w 0x9ac33485470a45 0xa2411c81c9041a 0xbac19c82ed066e 0x12041e88a2d0ef2) (w 0x604047811b1546 0x3dc1548041073a 0xf4017804b028e 0x1d8c1fe89208097)) (q (w 0x3dc01f869b0bea 0xf402587c10f8e 0x48409681be807f 0x1f0401e87c7007e) (w 0x1f1c01e403f8096 0x25720a3c04b0f82 0x11f448d8111029e 0x83413541bf81ee))))) (q (q (q (q (w 0x51c0df810e84d7 0x19a2087c03d007e 0xa2416a84ed13f6 0xce41758337041a) (w 0x2a8c1d5877905da 0x130c3fb847d0902 0x3dc0c081250236 0xfc08787c10f8e)) (q (w 0xf401785070096 0x199c219864e807f 0x12e22984591166 0x12c087c14f0cf1) (w 0x12e23e84810756 0xc4093811d145a 0x2974219414781ee 0xff42f88a3108a6))) (q (q (w 0x17a42e98a9d08fa 0x51c304869b0bea 0x6320a3c03d01ee 0xbc0a387cf0f8e) (w 0x51e01f87c1007a 0x116433383830cc5 0x1be20c0c3ab08a6 0x257c1aa83590d5a)) (q (w 0x40c0870f0e16 0xb0415f804b034e 0xf4451684fb0faa 0xaa423e848108a2) (w 0x244a000c08f05be 0x13cc3e782f50772 0x48c08c80010f82 0xbc0a380a90146)))) (q (q (q (w 0x601f803d01ee 0x63c0c582c1057d 0x11f405e84510faa 0x4b409785f1029a) (w 0xf407b80010256 0x37c0064001807e 0x11f401e80010262 0x10ac1aa8996801b)) (q (w 0x12041fe869707a2 0x44c34d85f5111e 0x36017803d001a 0x3401e80410265) (w 0x1094011400d8002 0x8e426f807512ce 0x265c47885210a32 0x114c45d86668097))) (q (q (w 0x37e1d5843b08b2 0x281c098ca0b0c41 0x12c06f802300c6 0x11f4240891d07a2) (w 0xbc15481110296 0x401e800d011e 0xd8c1a3898e8097 0x22e41b240df932e)) (q (w 0x37c35483fd14c6 0xf4422988b307b6 0x28b423e84810756 0x4ce214852a81bf) (w 0x3dc15480df021d 0xf4006804b0016 0x16aa006c001005e 0x1f1c417818d106e))))))) (q (q (q (q (q (q (w 0x3427987cf0db6 0xbc01f87c1007a 0x9c4176400d8002 0x12e304869103d2) (w 0xca42ee8a3d0671 0xcf41b384fd0602 0x104c21585870b16 0x112445683f50fca)) (q (w 0x1fdc0258049023e 0x12041d5845101ee 0x25d2025ca2d08fa 0x25a206fc0f7029e) (w 0xce411c85210d6e 0x1074401858b0602 0x37c45a88130692 0x13ec3b4804b0046))) (q (q (w 0x11f4240845107a2 0xfc006802f007a 0x20e4290404b8002 0x2a44bf82bf03aa) (w 0x2a63ea82c10146 0x180206fc14f0ce5 0x193c2638967042a 0x37c0a787830cfe)) (q (w 0x3c14387d505aa 0x2a44168209052e 0xeac055876906fe 0x11f4240845107a2) (w 0x12c00581250236 0xf407b85070fee 0xfc006802f0ade 0x46c194404b8002)))) (q (q (q (w 0x11140c688830b1a 0x1b6c3e384d7105e 0x3402584f30f9e 0xbc3e0803f0002) (w 0xf341cf4001807a 0x62b08000801b 0xf60ba81730c1d 0x28cc01fc0db00ae)) (q (w 0xff4460404b817a 0x1a0c44786768153 0x16c06dc1650cf2 0x55c02581550f36) (w 0x40ab8ab90002 0x9e434980ae8097 0x43e3d8852a81bf 0x265c1b1836d1129))) (q (q (w 0x35c05980db07d6 0xa04537879b139a 0x40ab802f0096 0x55401f8ab08097) (w 0xfe0ab814b0502 0xd4420c88c5134d 0xbfc057831b081e 0x35c11282791542)) (q (w 0x1ec437b41478166 0x19e434186850ce6 0x51c36d818182ca 0x12c06d805b02d2) (w 0x29bc3e08157005e 0x401f89cd0f36 0x49c0b78aa68097 0x5d44478a78828f))))) (q (q (q (q (w 0x6fe020869b0bea 0x184444780650cb5 0x5bc0ba865d0cce 0x12c00081bf0222) (w 0x273408e8298837f 0xdc404e80ec8413 0x265c0b4836306da 0x6041f586db0082)) (q (w 0x55c51980db017a 0x8243cd8a6f0f82 0x4017804b037e 0x5bc301404b8ac2) (w 0x2a2c01f8041022e 0xe641e7409d82ae 0xd541ac867707d6 0xccc293856a8303))) (q (q (w 0x10bc0d9822f0956 0x19d401881810856 0x59434181650cd6 0x1e6c01782a902d2) (w 0x2740118a6f01ce 0x2312018c0010096 0x29244a483530f12 0xc6c20481650cfa)) (q (w 0x2b0c55080af072a 0x1e6c0ab827901be 0x2cc06b800b0f82 0x37e04e89cd14de) (w 0x137c2ff820b0409 0x15ec33f845d08c2 0xc2425988ed0f7a 0x141c3d886850ace)))) (q (q (q (w 0x19cc011866b0cea 0x1b6c3e8867e8303 0x1a0c0c0868308e2 0x1f0401880df02ca) (w 0x12c04e89cd005e 0x5a2018c5610002 0x47e08f80df8236 0x12c04e89cd0062)) (q (w 0x12144bb40318002 0x1a0c3c1810e8097 0x2b0c05783f502ca 0x2cc06b84f904f2) (w 0x43e4e68a6f02d2 0x36e3cd806701b5 0x15840008031007e 0x44403184f6807f))) (q (q (w 0x158406d4181923e 0xc4000803f0302 0x36e0b2867c807f 0x1e6c02c8561021d) (w 0x4018803f013a 0x15ec10889c8821f 0x240c16983f90f7a 0x15ac2b3852f0612)) (q (w 0x19ac33a87b10d0a 0x35c057825f1582 0x59433986830166 0x1e6c4e6805902d2) (w 0x274087803114de 0x19da087c001007e 0xfd4215835900ce 0xc43cd8165021e)))))) (q (q (q (q (q (w 0x43e000803f013a 0x43c206827d015d 0x1640b480d70166 0x27343cd8a6f0062) (w 0x47c000803f013a 0x401f809d139a 0xc62008a5a8003 0x1aca01fc2c110e9)) (q (w 0x81a04ec4970342 0x7fc12e410f84f2 0x126424d8518823f 0x6fe09588168303) (w 0x8161a684071025 0x14640ec8219023d 0x17da08fc51f09b2 0x135a105c123024e))) (q (q (w 0x25a428f42258776 0x19dc21e867e84e3 0x5d430f427d8cf2 0xa260ba86268503) (w 0x19fa14cc1650cf1 0x5cc323434d82ca 0xd8e1ec847e86a3 0xd963828927078d)) (q (w 0xaca1b6c1b10461 0x1a021b8c2cd035a 0xf5c38643839266 0x13cc2fe43958df2) (w 0xe7e1a388ca873b 0xee633b83d70d01 0x19921ddc2d30b35 0x216405f43cd82de)))) (q (q (q (w 0x4640c68872817f 0x1d443d043db823a 0x101e08c819087f3 0x1c1437f8a4b0991) (w 0x4640c682f88813 0x2fe42c80bf0ea2 0x632203c11d080d 0xc04486440f83fa)) (q (w 0x1b5220cc3370472 0x106419d44258362 0x109e0b286708833 0x200a214c9510cfd) (w 0x10be3b784f3127e 0x19c2219c2790fe5 0x70221dc9b31422 0x115423f41c1803a))) (q (q (w 0x22440a4446587a6 0x120e09085d08293 0x26620a80990ba9 0xd400a81c710c9) (w 0x53c117822d0122 0x1e2a20ac28f02a2 0x5e40aa44bb89fa 0x105419c4179822a)) (q (w 0x4442fa44158676 0x15c02e852382aa 0xb0c18183348a4f 0x7840f3859f0326) (w 0x8bc11681a9035e 0x159602b85f4835f 0x149c315457180ba 0x1a0c0b7866702ea))))) (q (q (w 0x1592293c15702ca 0x18ac29380d501b2 0x5cc0ba86830c96 0x3542fa452782ca) (w 0xf3c38140d981b2 0x159609385a4879f 0x3a60a080e90119 0xda42a945a580a6)) (q (w 0xb4c2d186070bbe 0x1f541d5823b047a 0x15bc240847d0672 0x1aac37a871b0a4e) (w 0x10842c583010826 0x3698846 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1499270),(1,14794586003383372562438),(4,1026919682631073927),(6,981899631423742090),(7,1026919682631073939),(8,657604719695413264),(17,1425454),(22,4888595568657767060404891605606545),(23,16107626630),(24,2332724717515814161207132285911046),(25,76473487395749536770457772),(28,7718264854),(29,131955220938784),(30,10201727009),(31,12685090848),(37,517972787127246890),(38,44531004028663239178086170507574640650),(42,1135037413930541228),(59,7583760416),(64,7718264902),(76,16617236416925606785221221818539524102),(78,129207985717422),(82,98416425255046),(84,63779392807003),(85,120960977551507),(90,68727194746909),(95,8965964399368870273158),(108,8928940288138948984946),(109,15369224225),(111,66194518502178602443915297),(113,100065759912082),(116,36558171682005433899783182154179158156),(122,8597011493049802629268),(124,123615100178952994481725446),(135,626468388938756412872705859722),(143,72846488553454369890590864),(148,8043483057952845250592),(152,981897978128842833),(153,522480785270824983),(155,1094478076094898346),(162,824246153520562329),(163,842260551895662625),(164,626466576029664847147148935308),(173,86871888756769),(180,711649014735487009),(181,32438814482449),(188,842260552030011537),(192,16175112400),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14905419600110310195234),(202,92918531571846),(203,99515601338502),(210,194621209395299),(213,247607957051772773401360482314),(215,247607957310063221429873426450),(223,986391685037818015),(224,12215189671),(235,101716571013289),(246,481939041164943371),(247,10994520702001000833034),(248,2150183021712667094620374800023562),(249,10994736881380184383498),(251,1139539913509036205),(258,8966171583096624423118),(259,76473192009122789901680778),(260,842260002139848737),(261,8855279415932480438384),(270,1067478468093370536),(274,1058470171273437386),(290,15089945614031377539106),(294,2271877479334687806636249575604240),(304,2028404386284037923462673126735878),(306,265742617134940179),(308,11289668611578937106450),(309,2312442299146564760276648040136722),(310,11289920815357093109778),(312,72846414644858892733243558),(318,70730204155700334916419614),(320,113259361976353),(321,1103514961828012178),(322,1089973376486105234),(324,128652524994593),(328,1819518574713471015),(331,1085468127255675049),(332,119857371365409),(338,9335137988668561154249),(347,846779546699489450),(370,274752016084230171),(377,139102986346675),(390,647242),(396,2515266397298923014271456770277404),(403,55617266144289887205113992),(418,986391685037965469),(422,128653464518689),(424,128653061865505),(429,5302206471),(431,9335137994165783757000),(433,50582836740113),(434,1135020365459718218),(436,9335142491718163513391),(437,132506990485703),(438,3691372586),(440,3691323414),(441,279806186833950364108616450054),(443,1859767),(445,113809252556830),(448,247615513981987629636415406086),(449,8855491084563197567006),(451,9335151511563211866284),(454,4575306002766607433760),(455,12175328519691929477130),(456,1139531116141191322),(457,58829979648079),(458,1080983771161509969),(461,1139544312226742453),(462,1139543212648112304),(463,121510666248348),(473,1053963823470960778),(475,6973711533054328791094),(476,1080977170870444062),(477,14315123792500383612962),(478,1085489020795486384),(484,647185),(486,131951865233441),(487,8929160991461878939726),(493,6899875013319594303622),(499,1085492868750647503),(505,1139543761330069661),(508,73450877460084016599351430),(513,9335151511563211866289),(514,1522279352254496838),(515,1022419930287661190),(516,76171182126832587670929450),(517,8389533775),(519,842269349062525062),(522,30225580676782081947467807),(524,842269348994678816),(525,73148646149313139567640714),(530,1080963973643624487),(531,100066161770529),(532,8634058098081557733406),(535,1139543212648104124),(537,842273747645948042),(540,50029926801433),(541,100066162573335),(542,481935743771099215),(547,309520375071023889232731373602),(561,15052993575241854238749),(562,50033081294880),(563,2515266406971510306941989988876316),(564,9335147000265996673211),(567,1026942225773822109),(571,76473487400244890865991861),(577,68916852234211894783967389),(579,9335115471769533120691),(580,1917155),(581,716156463526002742),(593,25840670941201),(600,1712160),(603,123314603037785776271753282),(604,563012079788089376),(605,1139543210836074669),(606,16108036296),(607,16108036264),(608,15638003880),(615,114363102478536),(616,68726725247035),(618,8670992143371883397274),(621,1062978719373934731),(628,68727060889677),(629,6936818045462168944774),(630,277331515939561726010775109666),(631,2515288693821595256373964144181282),(632,13429788193594314162220),(635,10470162465),(636,71031291808897980798419078),(637,1139543762806735053),(640,1080994218401956011),(641,1139544312226996437),(642,9298240006267967209642),(646,6715331001493094449206),(653,626468388938715869480406302854),(657,599211341913680401271933157490),(659,16241279009),(660,4317056072838673784854),(668,1058448728716075162),(670,31737402160198258094604322),(684,1089991518897520779),(685,1139543762806472877),(686,63229099991090),(687,16443482301),(690,1058448728715944075),(696,1089958530797150322),(697,4612194982363979513904),(705,1094477526070542490),(711,1058470171944280203),(713,14351864145614343323654),(714,68727194927154),(715,1675407238753845321),(716,14647012050793696149510),(717,14315123789751604543522),(718,2312442300355490579888528234397714),(719,14942159955973048975366),(720,15089733908562725388294),(721,15089887040847405711394),(722,36558171682014199202284711022618157201),(727,282270278373146871828672757766),(729,3318043),(730,8389042208),(731,4026990623),(732,2515266397298923009767857142906908),(733,14315123789751940145186),(734,3187043),(735,720663361889706131),(736,3186987),(737,7583899680),(738,3350827),(739,1103511116020621519),(740,3186995),(743,3350835),(747,655439),(748,3285329),(749,76473450479738993235148974),(750,14942313105852063088706),(751,15052993570294320398402),(752,1135020363647705166),(755,745501),(758,3187027),(759,130305953980587),(760,711649014735487006),(761,925775),(762,1089951383434608754),(763,1080944184179867760),(766,132506990485680),(767,277331515939597768003812868140),(768,307042983687456028022492430370),(770,14905419600110645796898),(772,1053922586415644778),(773,1026919683100868776),(774,32439351377949),(779,11878760480),(780,102816485294234),(794,684627416971264024),(810,819754099772031030),(822,1053937981860438171),(823,819742548792098862),(835,1139531114798727325),(836,414381198463688735),(838,819735405792378934),(841,1053958323832209555),(843,927821796849270862),(847,2751725585),(848,125903880405126),(850,100065759117345),(854,8634058125577939419334),(856,1135006073687965820),(858,1058449279075868826),(862,1099006966033203378),(863,6899902026121131114550),(864,8670987648019868237962),(865,1094478076094660755),(867,76472675500278829288685715),(877,76473487400253688703828142),(912,842261101920067731),(919,131953073455153),(920,852035),(921,852003),(922,125359158403281),(923,409860003831472150),(924,950385),(925,594245071879327059109264850984),(926,103366643761299),(927,7583957040),(928,30239791374378),(929,62126165450784),(930,1080983767806247005),(931,1080949679992578107),(932,8670739917045080899614),(933,50031738748959),(934,6107389983),(935,58827831902255),(936,1094477525801844870),(937,3691397158),(938,68723436617776),(939,68723436617760),(940,1139543212648366288),(941,1139543212648317130),(942,9335079442422691332250),(943,55314591967526261657600136),(945,1134987379708313724),(946,753689),(947,7181475914),(948,16980418780),(949,1139536064883155144),(950,14315123807345938333762),(951,16980418748),(952,842260551895662682),(953,1058448728581857446),(954,1062978718233223343),(955,62871780463815627778539664),(956,138548934582331),(957,68722698223645),(958,1089973374874959933),(959,76171255940846431783051471),(960,1053929181941620766),(961,1089999763288121374),(962,132506990280872),(963,1876185),(964,132505715417264),(966,481918149437284378),(967,30789479956497),(968,76171219020309195453202601),(969,8634062630277010899082),(970,833263249520951440),(971,119856431841313),(972,522480785270726711),(973,10604380193),(974,9298244509314483323048),(975,102816753819802),(976,8633918497494601515146),(978,1139543762403811501),(979,2170465435547780508135207559380998),(980,7718215736),(981,932347388117860368),(982,837712415536955408),(983,58827831894054),(984,1134993975368638494),(985,828762947891413043),(987,1085481323207401670),(988,990912328639144095),(989,9335137998015148269772),(990,68727195009084),(991,53881371811887),(992,1982691),(993,68727262249019),(994,671823),(995,129207784136843),(996,15772434571),(997,3691380768),(998,925752),(999,1139543212648317098),(1001,139104597278781),(1002,139102985322528),(1003,1139544862318485724),(1004,986403779665616928),(1005,8634062628074900676755),(1006,990912328639144083),(1007,517946946456313882),(1008,73146911988722182323912850),(1009,30238717501466),(1011,63229099851818),(1012,139102986403949),(1013,986391134678106271),(1014,131955220938833),(1015,3691380761),(1016,3154460689),(1018,1058466323049865370),(1020,563012083009683516),(1021,131951059410991),(1022,76473450448211049077776560),(1023,563012083009585200),(1024,1026942225639637192),(1025,1085497267870892232),(1026,1338782651207984607975840436797446),(1027,7583563793),(1029,986403780672577675),(1030,62266542610603335683260448),(1031,8389550136),(1032,68727195000906),(1033,8634067138824709456076),(1034,68723235094557),(1037,9335137990317962666160),(1038,7583948874),(1039,563012083009732682),(1040,247615513981974117185715519494),(1041,132505110052889),(1042,70729023338862801624449055),(1043,8929066404872709161106),(1044,134702725243050),(1045,265729972281516054),(1046,139104395583661),(1047,132506990272685),(1048,62129655578703),(1049,1139543212648243401),(1050,5302198304),(1051,1810464),(1053,30790016974879),(1054,8388870173),(1055,4698071065),(1056,87421510402081),(1057,8707921672962785788108),(1058,1135011021960085660),(1059,8389353504),(1060,563013732276863021),(1061,846779546229530781),(1062,7584104518),(1063,15089733908563665084426),(1064,114363102478471),(1065,8389353552),(1066,4698071071),(1067,15089999657227509891106),(1068,846779546028187787),(1069,128654538801323),(1070,132506990280809),(1071,1712220),(1072,8965964399369138815110),(1073,1085497266527469600),(1075,1135026966690398240),(1076,12683968544),(1077,1139544860908806301),(1078,9298240006267967611082),(1079,76171182131347190535807180),(1080,5503377433),(1081,792729753094414482),(1082,12684034080),(1083,76473450479738995181469900),(1084,8389550193),(1085,8670987639222433071242),(1086,120960977551387),(1087,120410080493600),(1088,68723436552224),(1089,1139543212648267957),(1090,1139543762471190740),(1091,103366642786331),(1092,1062978719844114637),(1093,901257829432717505183217172523),(1094,8929066404873044705419),(1095,7718264911),(1096,1139536064882999453),(1097,1378133375638200343),(1099,563013732679901276),(1100,63779392733275),(1101,50029926801437),(1103,7181393999),(1104,517946396499173414),(1105,51133398245446),(1106,76473450488742895968469198),(1107,51132592922694),(1109,1728591),(1112,647190),(1114,73148646153823889913397452),(1115,62128581632032),(1118,120406858768467),(1119,76473487157030168680571050),(1121,132502963167313),(1123,120410079993883),(1124,124806650757288),(1126,68727195107384),(1127,6577119273),(1128,10402136095),(1129,8892357583554284716208),(1130,3691249695),(1131,1094495119531794579),(1132,15638143188),(1133,1094477525197996179),(1134,98414009008210),(1135,562982392168710161),(1136,1139531115805270173),(1138,11476009007),(1139,133055739748498),(1141,63229167231018),(1143,981863889644167215),(1145,63779392806962),(1146,129207784546474),(1147,7583948832),(1148,5503377439),(1149,7600896314770914394139),(1151,1085496717980573866),(1152,131955220676682),(1154,1089970077414260850),(1155,986376289995923603),(1157,63228093358106),(1158,846779546095444138),(1159,810742502202261534),(1160,63229100097574),(1162,9298244509318241452204),(1163,986399381686542483),(1164,102816753819818),(1167,96217938935841),(1169,986391685037899935),(1172,1139513520800653469),(1173,1139513522210095274),(1174,113261912055862),(1175,71032730812578761746538634),(1176,1058470170803527855),(1178,1139542662825058485),(1179,623994626140594960057253593254),(1180,788223952833093770),(1181,842269899086774417),(1182,788216806007513118),(1183,9335115476167445512380),(1184,117112015798416),(1185,927827294809628700),(1186,7584186416),(1187,1237074),(1188,8892141388778314014750),(1189,65289410570967669760229521),(1190,8929278060857431310366),(1191,1139544862318485692),(1193,481935743771074586),(1194,1085492868750647441),(1195,990912328639144093),(1196,1139544860908757149),(1197,486447590205251631),(1198,1135026963468754974),(1199,63229099819046),(1201,10470228001),(1202,65288783476248604570755208),(1203,3959816221),(1205,16175112368),(1209,824246703410593945),(1211,481939042305957930),(1212,1058449279075877039),(1213,1062978719844016335),(1216,8412557571359201657000),(1217,1135040163111411824),(1218,990912328102273181),(1219,2292159898610926742703633380810786),(1220,6457072074813548347422),(1221,711651764051460126),(1222,7583948848),(1224,828762948696850567),(1225,76473487395749536770457777),(1226,9298240006267967250602),(1227,8892384605701536342214),(1228,8080516174183870578843),(1229,113260301443102),(1230,1058466322915647688),(1231,517946396499173398),(1232,1139513522210095258),(1234,846779546028318867),(1235,1026919682631098536),(1236,981870484633411611),(1237,8633913996085943459883),(1238,8043483057952845250653),(1239,5756041755717075517473),(1240,711654509138894875),(1242,810742502202146832),(1243,3691380783),(1244,1085495067438088337),(1245,30790016876575),(1246,62126433886240),(1248,14942425704639981224002),(1249,9335110967618539217053),(1250,846779545021571229),(1251,94015492808778),(1253,15053106169082238533698),(1254,10604478497),(1255,15089887043596923011106),(1256,4612194984562935668784),(1258,720663362091032723),(1259,116006262300770),(1260,1094495670428459155),(1261,1058466873409659027),(1262,2535548810227415836540813604831264),(1264,1058466322915647623),(1265,117570471193471488694116358),(1267,117570471175457090184601610),(1269,30239925592105),(1270,481918149437308975),(1271,1139544311153205436),(1272,1139543212648169648),(1273,139104060121269),(1275,8633913992795529773222),(1276,65288746582760457151651976),(1278,100066027577372),(1279,68727195000882),(1280,1135026965079048224),(1281,30239724142609),(1282,68727262109756),(1284,1135020366265188384),(1287,12215058489),(1289,981863889644429391),(1291,100065222270992),(1292,819734301045547040),(1293,4026982432),(1294,1085481872895901865),(1295,9298140900131283918875),(1296,1135039057962598461),(1298,819741997626818590),(1302,101),(1306,15369371760),(1307,6863008500583537827867),(1308,62126098341920),(1309,1085481323140030609),(1313,1080983767806246944),(1314,852023),(1315,6577315878),(1316,6973711525362110013470),(1318,1080943079433035808),(1319,113261912113209),(1321,8855153307995417395312),(1322,55616380669045303061651592),(1323,1080962878159519856),(1326,481935193410887691),(1327,1026919682966642856),(1328,1049464069583937707),(1330,32437740757021),(1331,8855491099955487432747),(1332,1089984369185931345),(1333,130299711848496),(1334,131951596797985),(1335,10604445729),(1337,71032730817082911062605962),(1338,76473450479738993033724076),(1339,1135040163111370808),(1341,9298212957725321977899),(1342,4612213001713177305168),(1343,9298249016216537399346),(1345,8855419001674150436893),(1347,8670987639219748421766),(1348,1080949682140225564),(1350,1080944184179867704),(1351,2080555025),(1352,5302206481),(1354,824252750724522122),(1357,1080983764584841264),(1359,9298212968720438812710),(1360,6936818045460759527558),(1363,6899798441129537486876),(1366,138553096110112),(1367,62125561430054),(1370,6752224489640446550161),(1371,594267742928275589940359774320),(1373,113260301500449),(1375,842260551761551505),(1376,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63a006c3b10019 0xbfa210c07300da 0x1e4a211c2790146 0x110a053c12d014e) (w 0x954011455387fa 0x16ae16482b28b53 0x8a0e0c1c1046d 0x17ec27845d190e6)) (q (w 0x150c1bb86bc8ba7 0x85c10882ec8bab 0x10ec53781508423 0x180e279893e8bd3) (w 0xec626b83b11085 0x161a080c1010f19 0x7fc20c4647914a 0x194e1fe852e8833))) (q (q (w 0x19a60c281890999 0x147a348c2750f81 0x8fc19c469b87d6 0x1ace1bf84408d53) (w 0x9e01380dd0ebd 0x23235bc01b01d9 0x15ea1f6c05307da 0x8844bc46b989c2)) (q (w 0xf8c23f42238446 0x1af6049859c8d77 0x162237bc28b0b39 0x15b23afc31d1052) (w 0x132a3b0c4811186 0x32c07c478b870a 0xbe23d1c14f02a2 0xbe2336c2fb0cda)))) (q (q (q (w 0x10343c947b590c2 0x1f9647b86d48fa3 0x5523f9c3d90901 0x22c4365448b8916) (w 0x89c33747f780ea 0x195c037850c8cdf 0x12040ab816d02aa 0x2f433780630c36)) (q (w 0x22c0a4416d8fee 0x151c2bc408b8056 0x15e627987748293 0xcdc12182470775) (w 0xf843b642478672 0x6cc25543bb87ba 0x100c48643dd834a 0x1c8c242852d0a8a))) (q (q (w 0x1ca43e0804909ba 0xbe409b85f704be 0x1260de84eb0e7a 0x4b439480a90e19) (w 0xe1c2fb85610a8a 0x7fc0fa81fd0e46 0x1260de84eb0092 0x12418e832114ad)) (q (w 0x275c0574049836e 0x7f439185f7090a 0x532054c2ff0a72 0x1c8c242895f0266) (w 0x2a407b82f50a0a 0x260c55b868102b2 0x19942b083770e52 0x295c14e831b0546))))) (q (q (q (q (w 0x6dc0d387191302 0x2a0a054c049037a 0x56410d821f1332 0x82c340831f0cca) (w 0xbfa057c0a9037a 0x86c05781338576 0x6f427540a98152 0x4742fb40af8152)) (q (w 0xaec17c411d8232 0xbe209bc0a903ea 0x242c3944047808e 0x4b4386845b0ac2) (w 0x4dc4c080470bee 0x12439581b70e32 0x47433280f70152 0x21a2023c1bd015e))) (q (q (w 0x1a0431484eb02c2 0x1a402c80410472 0x7f40028047046e 0x75c10f8a568093) (w 0xafa054c29d046e 0xcc53f40af856e 0x97c3b9823705e2 0x75e4c98a7e826f)) (q (w 0x1374039837f1201 0x86e3e081d703fe 0xa7634081610671 0x18a410d830100de) (w 0x66409b823904a6 0x13640eb413784be 0x7d411b821f0442 0x15843e0813714ae)))) (q (q (q (w 0x17dc137825f008e 0x2ba024c04904f2 0x11c02482bf0152 0x29dc19183cc8153) (w 0xb042b08301066e 0x2be0248047057e 0x2bc53b89350065 0xb0405481ff03ea)) (q (w 0x11c2b08049057e 0x11e0ae81508067 0xcc00d80410bed 0x126019842305fe) (w 0x8e4034829d0c51 0xae411b843300b2 0x12601983010092 0xcc02482bd05f1))) (q (q (w 0x35c02386488093 0x1a0405e801b0bee 0x12401981fd152a 0x1a0c29388d48067) (w 0x80c3f040478dae 0x157c22540498aca 0x2a629b853505f6 0x1e12057c2510045)) (q (w 0xbba06bc19909fa 0x279c36b413784ce 0x1dac2e387d682bb 0x1e4a0ebc3e907ce) (w 0x80e005812d0d26 0x1d6210dc17d1295 0x20020ecc9f103b2 0xa7607580ef06f2)))))) (q (q (q (q (q (w 0x226078808901dd 0x4fa006c0450019 0xc8c42542a38232 0xae61bf88c6856f) (w 0x182a15dc7350779 0xa5c11b82bd84a2 0x226433c42f184de 0x157437f431b8d06)) (q (w 0x10b218fc6f90e06 0x1c2a1bcc47d117a 0xff438783bd91e6 0x22c437c44038a5e) (w 0x10ce4ae847e8847 0x1362255c3170c21 0x90428a44eb83fe 0x157e17a89988a6b))) (q (q (w 0xafa2b2c19f117d 0x6ee06e81bb05b6 0xd1210ec49b0439 0x49c55343458646) (w 0x7ee0fd88fe8b8f 0x2ad2236c46d09f5 0x2c05344fb8222 0x43e005810e814f)) (q (w 0x13aa337c00b0fa1 0x25ac15d42238446 0x1a4e0c088028577 0x7c239ac76f127d) (w 0x57c21c41f1830a 0xb61a4802c82bf 0x169204cc3410131 0xd04018443982fa)))) (q (q (q (w 0x12600580488063 0xb22acc12f0ab1 0x2a42a1402d87de 0xc8418e88c887df) (w 0x1dbe16586708b4b 0x19e2185c30b1091 0xbcc305477393fe 0x1dd63e4892e85e7)) (q (w 0xec428f8a610a31 0x2fa1d8c8f509ea 0x2c03c44f58646 0x58c1b14079800e) (w 0xd8e0b2868082c7 0x1b523c2c2cb0d91 0xec443b47d18596 0x1f8616587568763))) (q (q (w 0x92e340824b0c25 0x1baa22bc4570e09 0x1de63bc8659062e 0x1be23fbc55712b1) (w 0x95415e445788ae 0x1134473844e84ab 0x135c10e84dc857b 0x5c60b88480843b)) (q (w 0xbbc18482670e59 0xd6438042ef85da 0x200e067882a9003 0x266c21588f91259) (w 0xf544e548098856 0x7c240bc47d0902 0xbac1748035041a 0x206616b863083e3))))) (q (q (q (q (w 0x93e1278253121d 0x19e41fe806704f9 0x1b1c341845108e2 0x25e400380b309ea) (w 0x273449d88298646 0x20ae0ab8a6f049e 0x118412284b70ad9 0x153c2a687f9066a)) (q (w 0x19ac33a867f0d72 0x8da122c6810cf6 0x76c49b82450e92 0x66411382c103a2) (w 0x22c20e8c68505be 0xa40e88a55017a 0x7460338677139a 0x93c41583011276))) (q (q (w 0x1a041dc87fe896f 0x1a140e883310a3e 0x1642f880670cfe 0x4fc02a808700be) (w 0x8242f880b30286 0x27340cc805f00b2 0x20ac25b897902ae 0x156537819b049e)) (q (w 0x93c17c86911329 0x89c3a4897904ae 0x11e43fc408785be 0xac4199832f0ffe) (w 0x17c401280eb017a 0x9bc13982950ce2 0x74605b815704be 0x93e33f87830991)))) (q (q (q (w 0xc542b983ff06e5 0x1dbc122843f0662 0x132c1c5856112ba 0x1a04143867f0992) (w 0x292404386850706 0x4c33c89cd00aa 0x48408c85f1049e 0xbe417d81df01ee)) (q (w 0x1a14340838303a2 0x292442c80870cfe 0x21e53789cd00aa 0x74612b805f07b5) (w 0x14c139898b0539 0x4fc17d879f0286 0x55c05b808703a2 0x292442c8a6f0cfa))) (q (q (w 0x2622029c055139a 0x14c043c90f134a 0x273402a8a4910b2 0x3743b7856a80a7) (w 0x74615380eb0a8a 0x2f41584245926a 0x93e338876f01d6 0x91412f826f052a)) (q (w 0x2dc42c81190be2 0x9bc12741199492 0x4644d0879f04be 0x1cf44c44119816e) (w 0x46416f82270e92 0x216433e82570116 0x742045c0b71492 0xa844d083db004a))))))) (q (q (q (q (q (q (w 0x67c1c380b70536 0x20a4072411992f2 0xac10d89f900be 0x2dc33e88910576) (w 0x744363898883a3 0x216405b808b0232 0x14c42c80871492 0x29bc02a89cd1492)) (q (w 0x1214426405382ae 0xa7c076405586b2 0x26c432c408781e6 0x22e4d486df01fe) (w 0x5aa079c3070cb5 0x5843104119847e 0x74651b86cc82d7 0x1fec31481610829))) (q (q (w 0x91635387170de6 0x93e3c586530e49 0x9be19b89bd0fa1 0x9ce340899b1099) (w 0x56634081590cc9 0x4c2143c2410a25 0x11f4240894308b2 0xa560f3836c8263)) (q (w 0x129a132c0c904c9 0x27ba0e3c1cd038e 0x5bc31741cd88e6 0xa7624286e48537) (w 0x1d0214fc4850da5 0x11b43dd42a183d2 0x27c40ec825c854f 0xcce3a885388577)))) (q (q (q (w 0xdce279888910ed 0xe0e279897b0575 0x5c21c5ca6b09ad 0x42c221417187b2) (w 0x71c3d343db87fa 0x14b429884950802 0x77c26282f904be 0xc0419d828f045a)) (q (w 0x1a0a1ffc33f0672 0x1c6c355843f882a 0xcfe0ad833f07fe 0x23721ffc6f5087d) (w 0x77c3d382f90802 0x71e24287e7038e 0xce4180833b051e 0x10fc0a78674887f))) (q (q (w 0xcfc3b3866907fe 0x3dc090812b02b6 0xd0c0e383fe867f 0x77c26584cd0926) (w 0xce4147830105fa 0x1e6c33480230676 0xcfc15e807106fe 0x158403980230026)) (q (w 0x56c0a78612838f 0xaf407b81210256 0x137c42e84a6867f 0xdfc3f384c70452) (w 0x8fc3158485067e 0x8c0e382390ff6 0x10520e3c56100e6 0x19fc0b0833f847e))))) (q (q (q (q (w 0x1bc438986a30c4e 0x1cc0118071038e 0x4840ad88d0838f 0x1a021a1c397057a) (w 0x1dec34281d70716 0xd0c309864f047e 0x56c3e084d70936 0xaf4428812107a2)) (q (w 0x1cc01181c7072e 0x1c03080710ac2 0x24269891882b7 0x1edc1d181fb023e) (w 0x141a3836107d2 0x15843e0815b0982 0x76c25f81db0932 0x14441228680823f))) (q (q (w 0x8b40ef84d909be 0x8c39786ad00e2 0x1cc1a3836106ea 0x12b42b087c1097a) (w 0x1c1c44c871a838f 0x20120edc495091e 0x14ac216828d0126 0xff42ae848514ba)) (q (w 0xcfc31586210c4e 0x76c15487310e66 0x224c2e483ba848b 0x120401c855d0a92) (w 0x1e0c33c831b0f1e 0x184c33a86830cfe 0x8c0ed879b048a 0xb7c009807100e6)))) (q (q (q (w 0x9160ad84ad0ac2 0x18ac31089ff0c59 0xd0e3b986848637 0x1cc4399833f07fe) (w 0xc6e0ed831b047e 0x97c25887771321 0x7ec25683830636 0x1f040ad811f038e)) (q (w 0x91403980230ac2 0x47e00f80710f36 0x19e20e3c0710f35 0x71c19d416b82d6) (w 0x8a0fdc2c10ff6 0x7ee0fd824580e6 0x189a18dc3d110a1 0x5843c143478aba))) (q (q (w 0x5ac1fe8531068e 0x19e42ae867e82c3 0x1bc43518414868f 0xcfc31043618aba) (w 0xd1c1b086990dda 0x1cbc011807102c2 0x15840ad807303b6 0x149c03883fe82c3)) (q (w 0x1cbc01181610d56 0x56c2b0807303b6 0x6c00e82be82c3 0x5860fd816104be) (w 0x1cbc18081c70671 0xdfc07b855283f7 0x23941b0c4dd05fa 0x1cbc011852702d6)))))) (q (q (q (q (q (w 0x1f04039816103f6 0xffa0b5c15b0ac2 0x137c54d83610d56 0x8c0b588e509b2) (w 0x5840fd81db0e5e 0x56c2b087c100e6 0x71c258416180e2 0x53c1a1868282d7)) (q (w 0xce418082fd01ee 0x97c03881c70ac2 0x73c0ec84d3057e 0xed43ca825d0746) (w 0x148428c82390442 0x1400d816b10a2 0x1cc0b0811f02b6 0xd8c120873e823f))) (q (q (w 0x260416c82be82b7 0x18408f416194be 0x5ae16c8326823f 0x71a0e7c5610509) (w 0xf9c4cb41c780c2 0x73e0e782be83f7 0x2ee078819b0175 0x3c629c88450d69)) (q (w 0x1a8a110c2230a09 0x88e0c2818912ee 0x9760c281890991 0x272a16cc50b0901) (w 0xc9e23e848107be 0x15c2110c1ff0441 0x241c2fa43438e42 0xdd63e48a7286c3)))) (q (q (q (w 0x1c4483806b0be9 0x84c20b853c8707 0xcec2b5856d0526 0x11f424083ab066e) (w 0xb5c0b986f50d56 0x11c44c2438b8c96 0xc8427e858c8747 0x53404a84428643)) (q (w 0x1aac1208414876b 0x149c362871b0dea 0x41608283b48777 0x20c16088750545) (w 0x5f405980ed0112 0x1d3444d86e90cce 0x16c03085f50716 0xa8e2938151017a))) (q (q (w 0x86c041846f0281 0x3b60be80b301da 0xc3c550815d0b75 0x1c6c37a86ab0602) (w 0x1fd43d0415d8d8a 0xb04044809f0142 0x2994374815d0b6e 0x1c3c076866701f6)) (q (w 0x17d41c5871d0546 0x1bd420a805b00c2 0x2f438d86ab0d8a 0x149c0a780f702a2) (w 0xe441b488d28113 0x116441e870f0e5a 0x149c23e86c50e3a 0x16dc1608a54813f))))) (q (q (q (q (w 0x50c0a083010106 0x27c333817d0166 0x3dc044847d08a2 0x53c2fa8239017a) (w 0x18402d841502a2 0x1b1438d86f50d56 0xeec39485270716 0x77405c88d88107)) (q (w 0x144482802705b6 0x9400e808d02d6 0x3a2013c38b02fa 0x9c2fa408982fa) (w 0xd4a013c38b0166 0x181401585dd0826 0x16dc16082d301d6 0x13c01381430602))) (q (q (w 0x1c7421c80470112 0x8e40a880bd0296 0x1c6c35586f5082a 0x5f4362814f01ee) (w 0xf541e983d10716 0x114404187030902 0x50a013c52708fa 0x241201fc0ef007e)) (q (w 0xd4c00f8051005a 0x1c7401283ed011a 0x13fc1df401f82fa 0xac0148353120a) (w 0x17d4027808d008a 0x2cc05c80b7003e 0xf442288027007e 0x1ca438e848108fa)))) (q (q (q (w 0x8e40a880bd0776 0x1c6c35586f5082a 0x149c362814f01ee 0x13200fc38b02fa) (w 0x18142d380b1061e 0x167c2c985df08c6 0xd9c00b83d301f2 0x24411d83cb078e)) (q (w 0xdfc43f402781f6 0x199c07f870f004e 0x10540a780f7003e 0x1aac041870302a2) (w 0x149c362871b0dea 0x1aac19f401f80fe 0x18ac293871b0dea 0x163200fc6c5003e))) (q (q (w 0x13cc4f882bb043e 0xaec25d855a804f 0xb629384808053 0x364291403f87a2) (w 0xe2c02e817b00ae 0xd82023c01f0d06 0xe2c0bd805d00ae 0x2712026c01f0d06)) (q (w 0xc5c374866702ee 0x1a0c1c583010612 0x1aa43154083803e 0x149c36280470113) (w 0x13404440838106 0x20c41e86668113 0x40437440838a4e 0x5ec02383430cce)))))))) (q (q (q (q (q (q (q (w 0x8fc4f8862b0e4a 0x7c341838b0472 0x1c3c041872d007e 0x1b1429389bd0e52) (w 0x1b1404485270672 0x1fa439640898a4e 0x114404483010106 0x28647282fc813f)) (q (w 0xe0c0bb877d0256 0x18ac11f802d14d2 0x1a0c1c586c5009a 0x1360448301003e) (w 0x1b1404483010141 0x214422c86b28143 0x48c08a85f50cce 0x1a0c05080f70082))) (q (q (w 0x134387803f003e 0x2843a786e88143 0x1df2050c6c50e4a 0xe2c0bd80470686) (w 0x7e044801f0d06 0x1c3c3818a690725 0x282023c04d003e 0x1b1400f862b047e)) (q (w 0xa1a023c725008e 0x1ca41f1847f013e 0x7c31580470052 0x149c01f80830e5a) (w 0xeb4277401f8d8a 0x11e17182b0807f 0x18aa026c075003d 0x134381817100c6)))) (q (q (q (w 0x13600f80d90c96 0x1360268069003d 0x1a0c05e852702a1 0x1ff43eb404d809a) (w 0x2261ce86028107 0x27e2fe87350a3d 0xf12050c2d50675 0x215c50d40b1886e)) (q (w 0xbf44e38724816f 0x2614090837f0d6a 0x11f438784510aee 0x220433386e9108e) (w 0xc0400f872d062e 0x18aa05cc5270672 0xf5c1f1870300ce 0x1c0c10b824e81b3))) (q (q (w 0x151412f870f0eea 0x162c15f83f3023e 0x1b5c00081bd06ee 0xb5418c820f0f96) (w 0x7c38d86ab026a 0xb0419c828f0602 0xb7c2b785270676 0x165a074c04d0172)) (q (w 0x64c2d185dd0c0e 0x1c6c37a86ab05aa 0x149c19d8339051e 0x3a4333845f0626) (w 0x114405c856f0672 0xb4293847d0756 0x66c0cf82f281d3 0x3740de81cf057e))))) (q (q (q (q (w 0x192c00080eb800e 0x3a43e582d70dae 0x7c38e847d08a2 0x2e4293833b0582) (w 0x36606c801e8173 0x8d400e80010381 0x1ca4290801f03aa 0x3a601683d101b2)) (q (w 0xf441aa83c3079d 0x77c26584a906fe 0x137c00f80e9046e 0x12b44f887250a3e) (w 0xf4406c87290a42 0x3a605c8239005a 0x408f805f14d1 0x9c42b682cb0dae))) (q (q (w 0x148425680e9034e 0x7c06c872913e2 0x2e411c802d07a2 0x36606c872881d3) (w 0x1a7c12183e113b9 0x6f400040ed8b6a 0x1d4c443814e81f3 0x9340bc81c50d06)) (q (w 0x1ba41808213009a 0x20543ab83370cce 0x89c38d86ab0596 0x18ac29385b5003e) (w 0x1b5c02f8000809b 0x141c076862b009a 0x7c38d86f50d56 0x1cb405c802d0a4e)))) (q (q (q (w 0x7e01680d901d2 0xcda016c08913e1 0x1ae2023c14d008e 0xcc4115404d8a8e) (w 0x11543b6408985da 0x2c423d40b988a6 0xe141ee83808163 0xf4c3b685bd0796)) (q (w 0xfdc1fe80b107aa 0x18c53740d986b2 0x36431b40e9807a 0x190c31e863301d2) (w 0x55c4a3815481d3 0x17431a40fb94de 0x29bc07d81130222 0x3a601e829b01d2))) (q (q (w 0x29bc07480650c7d 0x19453740e9807a 0x137c26840fb807a 0x2f4458863e81ff) (w 0x45c0ab815501f6 0x3a4320829b14de 0x192406186d481d3 0xd241b781fa81f7)) (q (w 0x14cc00f41018982 0x57612f82b48283 0x7a0bcc37f0619 0x92c19d417b91b6) (w 0x5d4008419b8ede 0x67e10a84ec8023 0x14aa0e7c4af0e45 0xb0c0f841d58a8e)))))) (q (q (q (q (q (w 0xa120eec1c904ce 0x158400f41f18a4a 0x86e13a801e83f7 0x7a11ac277003d) (w 0x150c00f424b8aae 0x9c63a8801e849f 0x7a13ac53f003d 0x149420842778aaa)) (q (w 0xa1e206801e850b 0x7a147c541003d 0x14942b1429b8a76 0xaee29b801e8547) (w 0x7a13dc27b003d 0x14943e0427f84fe 0xb6e29288848587 0x22d2179c503003d))) (q (q (w 0x235c00f43438a4a 0xd86292877e86ab 0x22321b4c469003d 0x1b0c00f436f8a4a) (w 0xe0e29287a48703 0x29da1c5c9d9003d 0x149423b43b58a4a 0xefe2928a7e8777)) (q (w 0x1b6a1e1c5250ab1 0x149423643c58a4a 0x2fe05f801e879f 0x7a102c205003d) (w 0x160c00f43dd87f2 0xfa6292841a87c3 0xa0a1f6c5d5003d 0x2a400f42838a4a)))) (q (q (q (w 0xfce337801e8153 0x1221fcc7b5003d 0x149418f40498a4a 0xffe2928826863f) (w 0x7a206c5251299 0x14942b243ef87de 0xaf629282bc8823 0x7a209c4f5003d)) (q (w 0x1494177441b8fee 0x7360e6801e85df 0x100a014c5250051 0x14940ed44038a4a) (w 0xcce199801e83b7 0x7a153c525054d 0x1d1c373401f8736 0x10de0cc87908737))) (q (q (w 0xe061c0840f05f9 0x14ba21cc45b12a5 0x98e13189ed0526 0x1b7221fc3df130d) (w 0x8a221c6e711ee 0x4240a744538832 0xd9c05c859308ab 0x31c066848108fa)) (q (w 0x57c31c445b8072 0x15c245445f8d9a 0x186c213805d0a1a 0x1a940b7865702ea) (w 0x174346442782ae 0xc0450c446980ae 0x35e10f80d688db 0x13f42c485450ad5))))) (q (q (q (q (w 0x70206bc2cb01ae 0x286a0ccc19903ea 0x1d2c33841c18602 0xe210fc6c90d9a) (w 0x27cc00f8a55017a 0x9f200fc3250056 0x8d41f6446f82ca 0x160423783f507fa)) (q (w 0xa64228801f09e6 0x1e6c06d889108e2 0x214290401f94de 0x21c051813f0202) (w 0x13f42c2800f054a 0x11cc4aa847109e6 0x224451d802b0166 0x3d44f9800e810b))) (q (q (w 0x21434d851904b2 0x255444881571476 0x2cc239879b01b6 0x23200fc01f14de) (w 0x2872028c25900a2 0x7c028800f04b6 0x29bc44889550056 0x11cc0ab879b01b6)) (q (w 0x84072401f939a 0x864f9851706fa 0xa9455d80d904f9 0x19d433d82570046) (w 0x20cc3cd86790cd6 0xd4c23884510f12 0x5944e6847308ea 0x24f435b807c810b)))) (q (q (q (w 0x23409d804f06f6 0x21c0108964809f 0x214027894913f2 0x1e6c53789550056) (w 0x5941a9801f02ae 0x36c4e6847308ea 0x860b980e8803f 0x1b2a015c74b0d99)) (q (w 0x19f2027c4270fca 0x1104085809d00ea 0x68c10e884306fe 0x126c1a7819d092e) (w 0x1c24371876908a2 0x1d43a6890e80fb 0x11c43718709033a 0x16240d081a30652))) (q (q (w 0x2163b4849b093a 0x19f40318a910c49 0x21437e83850d12 0x1b8c384807d0e2a) (w 0x68c194847108a2 0x126c24e85890342 0x90451a40858ed2 0x214011874f0472)) (q (w 0xca4238807d0e2a 0x16240d081a30dc6 0x1f63b4849b093a 0x19840b788370ed1) (w 0x126c24e85890646 0x1384475407d80fa 0x21bc4088708810b 0x8741bf881d0dfa))))))) (q (q (q (q (q (q (w 0x1f4358834f092e 0x1c640d0819d0346 0xf5c26786fc810f 0x1c54242881f06fe) (w 0x1ac41a58719010e 0x6840ce81a300fa 0x8344e8408787a2 0xc9c2ba89cf0996)) (q (w 0x138439c87cd08fa 0xdfc384899d0e2a 0x12341a584cf108e 0x1f435886ef0d3a) (w 0x1bf40d181a1033a 0xf440c0871907ae 0x604043407d8da2 0x7ec03e408787a2))) (q (q (w 0x3ba03ec481010e 0x1a8416e80b301aa 0x26d402b805d0002 0x5cc0ba86610c8a) (w 0x68c3c380db02de 0x1f40ab81a1033a 0x21e228859080fb 0x1da04ec0730001)) (q (w 0x16c0b440a38596 0x10c202dc0050f36 0x225c34240d987ea 0x1dbc3a140db92ba) (w 0x116435d40e58d02 0x1b5430d86cd0cae 0x3d60f4836c81df 0x1daa080c07d06a5)))) (q (q (q (w 0x1f4007413b80fa 0x2603e8008801f 0x1d7209fc07d0c15 0x1f41f3416980fa) (w 0x67603e89808303 0xd7a0d0c07d134d 0x1f44aa41a380fa 0x8d603e8482843b)) (q (w 0x75a12cc07d14bd 0x1f417841d780fa 0x95603e825484b7 0x58213ec07d0761) (w 0x1f4041416180fa 0xa9603e82a68107 0xb2075c07d01d5 0x30c2d5402d80fa))) (q (q (w 0xa9e21b879c80fb 0x1f441f84a10ad9 0xb3e318807d859e 0xb2156c2ad0675) (w 0xcec50d82390602 0xcf421542dd8596 0x4b40c542f18682 0x62e0de858f09f2)) (q (w 0x2782193c21d0a3d 0x8964378397044a 0x18c2194c4450b19 0x180219ec4510eca) (w 0xd0610a8241047a 0x1d0a0b3c1670c19 0x10521a5c701149e 0x8bc0c182ad0d9e))))) (q (q (q (q (w 0x2632156c2f102a2 0x1b9a1a5c34b0482 0x8c40ef82e105f2 0x10943e882af04be) (w 0x9bc180834b0daa 0xd3e46a86d48697 0x220a1a9c4b30acd 0x624523435f86e6)) (q (w 0x279c05c43738306 0x120423e83d508aa 0xd7c13e437d85e2 0xd7e3f685d684fb) (w 0xec6004819d1255 0x19943738a650d01 0x4b4092815982b2 0x2b0439541258236))) (q (q (w 0x59450d839b0612 0x1b9c14381250d02 0x49441b844a87cf 0x49456083cd050e) (w 0x241c53643ed850e 0x1cac184833702ae 0xaa437387d107da 0xf9e0fd86d507ce)) (q (w 0x1c13884d507dd 0x494143844f07ce 0x9c41f784890016 0x494005800707ce) (w 0x1f441da4125850e 0xf9e00082a2876b 0xad414881b50b3d 0xfb617880cf1076)))) (q (q (q (w 0x496092800707cd 0x19221fec007005d 0x1c8a218c62902e2 0xbc36a4437890a) (w 0x111645887008883 0x16fc0ab81771485 0xe6c50d444f824a 0xf3436a80070416)) (q (w 0xe6e22783fd0222 0x30c15484250b55 0x1d603a80228187 0x30e1cd86490186) (w 0x59e33282d702cd 0x30e00380c30881 0x30c15480fb0889 0x13ec21843cd8736))) (q (q (w 0x1b5406187010736 0x59c32440c3879a 0x1d12061c0c30736 0x211c23e872b056e) (w 0x1c3413c816794da 0xe6c06186e7024a 0xe41388166879b 0x2c00383cd01f6)) (q (w 0x1b9c1cd81250e1a 0xcfc01140c38186 0x222c4bb416785e2 0x1f8c36a43cd870a) (w 0x10c617887a687fb 0xa220c2f10b31 0xbc42cf400385e2 0x113e17885a0888b)))))) (q (q (q (q (q (w 0x119a237c2f1109d 0xbc42ee446785e2 0x11d6178876c88e7 0x164a23bc2f10bbd) (w 0xbc4223448385e2 0x6ae17881aa888f 0x17fa245c2f10a79 0xbc44e0448d85e2)) (q (w 0x126617889ca892f 0x278a130c2f104c1 0xbc4231449b85e2 0x127617885ae88c7) (w 0x10521c6c2f10719 0xbc40d7441585e2 0x128617887a2835f 0x205a21fc2f1087d))) (q (q (w 0xbc419f44a785e2 0x12a61788804867f 0x2e2076c2f101d9 0xbc422d40b985e2) (w 0x8c21282b285e3 0x1b42fb445b8daa 0x22e0a5808a896f 0xce20a3c1470411)) (q (w 0xbb2172c14f05ca 0x1f8437244bb81fa 0x16a25ec7270da6 0xe6443f806b0016) (w 0x276c543400b8082 0x2ac00581910016 0x16e0b286848083 0x11fa1ccc8f70e55)))) (q (q (q (w 0x14a42b543a7874e 0x1edc26744bf8596 0xc5416a859a8983 0x13162da83390676) (w 0x1b7433b8a650cb5 0xb043d944c7861a 0x7b2267c33705d6 0x127c2b641ed8712)) (q (w 0xc0c19683410992 0x15442b543898612 0x120c0d5847505a6 0x134e4f6878d012e) (w 0x1356174803505d5 0xaae17582ab0299 0x102277c4830b35 0x19ca27ac9e1072e))) (q (q (w 0x80426d44f982ca 0x136e22887d48403 0xe9e1e983a7078d 0xc0c18281c50499) (w 0xf1e50d87cb0ea6 0xbb40f081e704c1 0x63436041e185d6 0x18c01144fb8322)) (q (w 0x1f7c197899e80c7 0x13fe033802289fb 0x11da281c5470f85 0x16401145058b46) (w 0x143612b802280b3 0x105228bc4510f79 0x84c2bf45198482 0x143c288819308f2))))) (q (q (q (q (w 0x1534274844708e6 0xf7c53e847a8327 0xb3416285670326 0x15c30441938ada) (w 0x1822162c15501aa 0x17416281130222 0xd44144816f0cc6 0xe3a088c157069a)) (q (w 0x1cda089c4410bc6 0xdc266416f86fa 0x99c15a4289806a 0x7d60fa8022856b) (w 0x11f2162c4db08f9 0x15d419b435188b2 0xb5e16b847d0ad6 0x10b21c7c4190ce5))) (q (q (w 0xbc40404419897e 0x19dc44786788103 0x10142f6847485e3 0x1204453845d07aa) (w 0xe4211440588fa 0x53c01b830c8073 0x229c1ea87c50062 0x22c423e8481019a)) (q (w 0x24c4011403186b2 0x267c19681dc8847 0x1b84347803083bb 0x33c15a442d8dba) (w 0x23dc38b8030856b 0x1abc040444186e6 0x1dc3404447908e 0x223c50944598ede)))) (q (q (q (w 0x666128819888f7 0x1c32128c3851039 0x131225fc6a70102 0x60c11844db8b76) (w 0x1f841c744e9830a 0x147e13b8180871f 0x64a291c6cf0719 0xc944a74525895e)) (q (w 0xd6405843258496 0x120414087970f8a 0xc2451240b18fda 0x1b3c20245278ce6) (w 0x113c2fc44058d96 0xdf40a841a5834a 0x744370868f0a53 0xdf436445338216))) (q (q (w 0x99c1e345378dc2 0xe1408284828a77 0x115436786d308ea 0x14fe3a586dc8a7b) (w 0x1b7436587e10e09 0x1e1440786ea8a83 0x154616e86c88a87 0x17322a9c2cb1075)) (q (w 0x124c2884445888a 0x1cc25b45118922 0xf4c230847e896f 0x15562d184a687a7) (w 0x10740b442d185a2 0xb41ce81010106 0x1de405a4083879e 0x1b6205ac6eb0cb2))))))))) (q (q (q (q (q (q (q (q (w 0x154a080c8810f96 0xe7636c816984ce 0x4ee0eb813b09e9 0x14ea16dc4f305b5) (w 0x14ee36c86af0e3e 0x154e24884931061 0x155e22e82150919 0x5422acca6508cd)) (q (w 0x3dc1bc455b8196 0x2abc3534561829a 0x13436c45638306 0x209436e45659436) (w 0x120c2fd45718dbe 0x41e681050026 0xa74232838508aa 0x1a3c36e86e50d92))) (q (q (w 0xc437c43cd8dbe 0xf340ed874b0d32 0x141c2b782c304fa 0xdfc0a584c6879b) (w 0x131e16184f309ae 0x2b041f8811b1271 0x1f5c1a4841d0d26 0xf3c263847105b6)) (q (w 0xf1427982010f9e 0xc1c25d411b8586 0x46e08d83cc8403 0x20d41c481b309a5) (w 0x197c11d81e90f5e 0xe9c27482e50cc6 0xb6e0a780fd020e 0xb6c0a588fb029d)))) (q (q (q (w 0x3f432f803085b7 0x133a018c373029e 0x203400080f901ba 0x52c01880f311f6) (w 0x46c21682db0046 0xb6e00280008063 0x53c07b844d0742 0xf3c08d803108e2)) (q (w 0x299432b4031879a 0x23ac173814e8713 0x14ac2a2858709be 0x11c440983f50a62) (w 0xc4369829f0712 0xf341e7811b085a 0x5ba08dc2dd0063 0x3cc0c2865d0cbe))) (q (q (w 0x15c43ef81371006 0x8342dc408b8116 0x286c02588cf0562 0x1e1414e85370f96) (w 0x1b8434786dd0dca 0x22c09a82a90dbe 0x58c1d385588117 0xef41e388350a92)) (q (w 0x99c3a586990e0e 0x58e29f86f881e7 0x1d2c07980f50e15 0xb12045c08b02c6) (w 0x58e15480f38f0a 0x6d40f680c509dd 0x11c1818305035a 0x27f450d8753090a))))) (q (q (q (q (w 0xaa433186510cbe 0x162a0b7c80304ce 0xfd429785450382 0x5bc32d420d9026) (w 0x99c401820d08e2 0x46c04583cf02c6 0xc6283856f0062 0x22e161809d0789)) (q (w 0xaa08dc0310aa2 0x22c161875b072e 0x22e018811b05ba 0x8c19f80610c39) (w 0x1a3c370800100e6 0x58e018811b81e6 0x1843a588ef05c9 0xc400080730046))) (q (q (w 0x5be0a5821f02c6 0x5bc16580cf008d 0x184313416f82c6 0x40398023067e) (w 0x83636987130d46 0x126c2cd81e50fcd 0xb4c16a80cd029e 0x19a451682c50ac2)) (q (w 0x4346420d841a 0xf4422888510156 0x8341bf848108fa 0x58c0b781690016) (w 0x202018c0310116 0x22e36f868f0dc2 0x23dc040c6950101 0x76c2408395097e)))) (q (q (q (w 0x259c23340ab8062 0xdfc399843f07b6 0xf7c25782d30a92 0x12fc03b873910a2) (w 0x120423e83d10756 0x166a0b1c00103b6 0x5a6085849b0e0e 0x60c00a81c5029e)) (q (w 0x1d4c0238303060a 0x99c3e582cb1436 0x15bc05581630056 0x110a00ac08b0062) (w 0x19c30e402b8062 0x1b9c0158375100e 0xae01880150586 0x18fa045c4410e01))) (q (q (w 0x114406082c101d6 0x110423e81510f9a 0x1a5428c40ab8002 0x30624083d70df6) (w 0x2ac47b8a4f00ed 0xc404580c10046 0x2ae09284b680ef 0x30600084b113c1)) (q (w 0x13d403384711511 0x2ac257850f07a2 0x137426f81df0402 0x1dc1ba839709ae) (w 0xc400a82c30056 0x1a3c28c86e68057 0x28430040ab8dc2 0x3dc13182110682)))))) (q (q (q (q (q (w 0xea4224844d07ea 0x11c426684c906fe 0x1c8c0ac8a67090a 0xb92050c56f0d4e) (w 0x8c05580a10482 0x1ce0a5802f00e6 0x186c03385190045 0x12bc39988070d9e)) (q (w 0x1dc039834f0146 0x5600a80310056 0xae15f81a7148d 0x402f83c90c59) (w 0xc40bc887a8063 0x1ce00080050586 0x22042be85570af5 0x1cc2a383d30612))) (q (q (w 0x1ce28384c3106a 0x15ec16a8461033d 0x1d5c44085b50afa 0x1c142f080778612) (w 0x141c26180730d2a 0x166c24d814e80e7 0xc0c18281b5038a 0x1abc1338a1b0ea6)) (q (w 0x67a050c6d90e3e 0x16d42bd868b05aa 0x1f841e983090eae 0x150408080a10a8e) (w 0x54283842d00e6 0x3042a140738986 0x28637588470dbe 0x2ae388871f088d)))) (q (q (q (w 0x118410a869909d9 0x11f42bd8a0505aa 0xc2444087570b6a 0x166a075c0ab0a8e) (w 0x90c18180cb0936 0x286c0ee82ef0d3e 0x1c7c35786d90a76 0x40426f81df0a06)) (q (w 0x30411384d709ba 0x2840758375072e 0x141c00a84c30586 0x21e4375407380e6) (w 0xd8405540a18dce 0xb0c39588f70e0a 0x281439c870c8157 0x15ea060c5470612))) (q (q (w 0x894045888105b2 0x151c18482c30002 0x1cc05080ab0182 0x1ce43e8408b802a) (w 0x22c2a38309066e 0x1cc00a80a10156 0x139407683e480e7 0x129c262814908fe)) (q (w 0x173c2e485d9092e 0x150a045c5cb0b9a 0x22c13480ab8552 0x16d41a9852d0136) (w 0x2842a3852b0a0e 0x1a3c37286eb053a 0xc4382408b8dc2 0x8ec2784031813a))))) (q (q (q (q (w 0x53c24d82e50bf6 0x29ec4ad84cd0752 0x400980310046 0x1c9c24286af0a0e) (w 0x54039808b073a 0x79427384c88063 0x30604e80228143 0x27da03bc6a300ed)) (q (w 0x13ba075c0f9105e 0x27b40838103030e 0x1dc07580230f1a 0x15ec26f8493042a) (w 0xcdc11c82d305aa 0x141c00080131102 0xd4c28240eb8612 0xb5418586cf0d16))) (q (q (w 0x118422e82cb05a6 0xc2423e833700ee 0xc42a380eb0a8e 0x54039808b0a0e) (w 0x23dc03087048063 0x291436c40778002 0x12bc403862d00ee 0xb6439140778e56)) (q (w 0x1341a9873a81d7 0x118422e821501d6 0x151c2da847d0af6 0xc2444087570392) (w 0x54045803100ee 0x85c01f401580e6 0xb5419689450a2a 0x14ca018c4af05a6)))) (q (q (q (w 0x1b7c00a86dd03f6 0x1d4a01fca1f0236 0xb8c0658169035a 0x286c02382130606) (w 0x42c34c87cb0596 0xc60188742808f 0x7ec0e84073937a 0xfe00a803f008e)) (q (w 0x1bac00a81fb01e5 0xd5c12383e4808f 0x166c3e2842b060a 0x1a2c24d83f50bca) (w 0x33416982d50896 0x28b422883ab019e 0x120423e8379058a 0x5428380f703f6))) (q (q (w 0x2740b383e480ef 0x1f14215870506ae 0x11bc36c83f50bd6 0x11441d580cf0896) (w 0x3dc240847d06f2 0x1dc357871f0a0e 0x1de01f8047020e 0x15ac0fd85230fa1)) (q (w 0x10ac1b38467082e 0xeac067844b07ea 0x11f4516837908a2 0x11c07e84350902) (w 0x1dc00a803f01ee 0x11e00a81fa807f 0x13d201fc03f029d 0x11f4240845107a2))))))) (q (q (q (q (q (q (w 0x17e02f802280ef 0x20ec08481b50939 0x1b243c287e31376 0x9aa045c0150dbe) (w 0x53417582ed018e 0x1f8416a81d10d9e 0x22c18481010eae 0x15bc00a85b5008e)) (q (w 0x1bdc158408b807e 0xdc089409d86e2 0x3342eb83cb074a 0x1254249857a8197) (w 0x25c1b886f6819b 0x25e19b82b1062a 0x1b8400a803f019e 0x11c3c286c90d1e))) (q (q (w 0x3ae02386c90fc6 0xfd424c83670855 0x1204228844b08de 0x41c3f0868b08fa) (w 0x3ac18480cd01ee 0x11e01f808b008e 0x534169809304d5 0x11c15582eb05da)) (q (w 0x220419b81c9019a 0x5401f80eb0612 0xfe13b87d6802b 0x1302023c2570d35) (w 0x13cc09d81d706d6 0x22ac560408b872e 0x3ae0fd8426819b 0xcea00ac1650029)))) (q (q (q (w 0xb2079c2c70492 0x176c3e78a750432 0x12044238394805b 0x4060c481a481fb) (w 0x19c14382c310f5 0x2c1cb87f506f6 0x40e1dc848080cf 0xe62084c3b90865)) (q (w 0x3f623e845701fa 0x11f2085c5e111e5 0x8e4116411388ae 0x18740b886dc8237) (w 0x1f1431f41258c76 0x344080413b90e2 0x1e043d887988203 0x6dc01141498ce6))) (q (q (w 0x5660ff80228297 0x8a0b1c1bd0045 0x1bc01141678372 0x1ee113807a80df) (w 0x8a0b4c2370045 0x94c011416f83fa 0x5e6119802282e3 0x8a0c4c2270f29)) (q (w 0xdbc011406980d2 0x6961138206833f 0x8a0dac82d0045 0x270c01141b7925e) (w 0x6f64cc80228373 0x8a0e2c2270789 0x1b401141c9852e 0x746113851a80db))))) (q (q (q (q (w 0x8a016c2270059 0x89c3d040bf817e 0x77611383dc83af 0x8a0f2c22710b5) (w 0x14e401141fd8d6a 0x43e113810e83ff 0x8a100c2270cd9 0xcc011416d82da)) (q (w 0x81e27580228067 0x8a0fbc1f70045 0x89c101420d8af2 0x8462af80228407) (w 0x8a10bc25b0045 0x1084011405380a6 0x87e49e80228433 0x9a119c2550045))) (q (q (w 0x89c0144027844e 0x8de19980228053 0x8a110c2210045 0x104c01140f181e2) (w 0x3e607c80228487 0x8a123c40f0045 0xe0401141998332 0x94e48f80228493)) (q (w 0x8a12ac9f70045 0x89c22d418b8316 0x95e1c78022844f 0x1a12011c0470045) (w 0x11e33d866b0a4a 0x4063df82950201 0x55212dc06f135d 0x1a02071c15701c6)))) (q (q (q (w 0xaa4131c76f0f9a 0x1e6c16e426b802a 0x1e6a011c4f30046 0x3dc16e80830a1a) (w 0x77c011827d026e 0x19cc16181c509b2 0x8e13584f3002a 0x1e6c1928949064d)) (q (w 0x7c01f84f3139a 0x54135802305ba 0xc2402383368047 0x149a01fc6730d0a) (w 0x278406f4047802a 0x27343cd83eb00ce 0x11e00a800b008e 0x153425983ad0919))) (q (q (w 0x214c2b684d1042a 0x25741848335140a 0x1dbc26180470cf2 0x5434086730d0a) (w 0x11e407f851c808f 0x291425685d707a2 0x19dc19b83350472 0xc2401f8681008e)) (q (w 0x19cc3b780230d0a 0x1b9a011c0150552 0xaa4151403f8f9a 0xaa43c2803e808f) (w 0x19e2578a44807f 0x17da06fc0750045 0xb2c3e680c300e2 0x26da07fc02300d6)))))) (q (q (q (q (q (w 0x1bc2fb41378482 0x1a405180c3042b 0x18c058426b8046 0x3a40378a8d120e) (w 0x9ac165815702e6 0x2c6011806901fe 0x1c0411382650201 0xaa401f87cd084a)) (q (w 0x11c07f80b10596 0x275412940478986 0x5cc074806309ee 0x114442f40b182ae) (w 0x151425687d70eb2 0x11c165856b0ada 0x1e3c032862c81d3 0x1e3c3d640ff8596))) (q (q (w 0x3fc3ab83c1002a 0xb2c074802301be 0x2dc25a856c81bf 0x1b8437586dd094e) (w 0x14ea07fc2cb0d1e 0x932080c2a90792 0xc0c1e48a45096a 0x1c143e583370426)) (q (w 0x11c28386af0e3e 0x3a406f80ff0596 0x37c07f82cb0eae 0x344130404781d2) (w 0xa540d882b30ea6 0x8ec11e83090e3e 0x3fc02387cb066e 0x11e06f82cb01d2)))) (q (q (q (w 0x78206fc2e706d9 0x34406f808905c2 0x15b425a87530566 0xb2c375871f0362) (w 0xc5411d83348113 0xacc049859d01ff 0x15ac25a854f0ea6 0x1b840d8856d101e)) (q (w 0x7820b9c2cb0d1e 0x1d4c15980d101be 0xb2c19a823d0362 0xb2c2b6849101bf) (w 0x2240b9830903c3 0x8c02380b101d2 0x1254247852c8047 0x226031861c808f))) (q (q (w 0xe5c112886d0081 0x2260ba80888083 0x55401e80d504a5 0xc2d840d580c6) (w 0x135406480d1021a 0x1b72074c2b105d6 0xcc40d741738f7e 0x60c42080f705d6)) (q (w 0x2f406488a1008e 0x13e2064c2670562 0x41c27e40898112 0x33c15a818307da) (w 0x23dc37f410784ce 0x1f6c12941838e46 0xa8419688a0835f 0x89613389ed0362))))) (q (q (q (q (w 0xa120c2c1850ac5 0x2b040a1841f0166 0x105c24540b388e2 0x1204522856b0756) (w 0x286c109830308fa 0x28c35387d10f96 0x1f320a1c03f0552 0x5415480b10ede)) (q (w 0x1a410a42538286 0x5412986810186 0x94e19882a0842b 0x854033871701be) (w 0x8c01f81430222 0x37e11c8760807f 0x1e140a1c03f0f96 0x191a10ac0890552))) (q (q (w 0xd1c28684ad1372 0x50c3cd801f148a 0x1514242853107ea 0xaa43b7867f081a) (w 0x99c00a8023007e 0x8e412a4261842a 0x8c3a987cb034e 0xfc10a826701ae)) (q (w 0xb120d3c2610162 0xb2c0a142158ede 0x8141c9829884ab 0x12b429083d1043a) (w 0x143427f8abb0ada 0x4443b7879b003e 0x8c15482550162 0x69e0d3803f002a)))) (q (q (q (w 0x54154876f0285 0x99c3e989ec8287 0x21f421442058cfe 0x132c3c68abb06fe) (w 0x252426f83011372 0x81420d85870b16 0x29142b584ad0a8a 0x50c4e6879b003e)) (q (w 0x19cc0f482a90ede 0x5401f81a70cfe 0xb2c16241438046 0x5d43d58172840b) (w 0x32601180c9053a 0x1674218823b0455 0xacc146809301a2 0x6c42b584b50ea6))) (q (q (w 0xb2c34786e1148a 0x44412981e082e7 0x4440a180c902e6 0xb2c0d38023040a) (w 0x78c11d87408193 0x2ae06480aa8287 0xc2408080750e09 0xfc28380ab1436)) (q (w 0x8c06480150292 0x40411280aa8203 0x8c06482a9097a 0xa442d9810c8203) (w 0x41c074895f0fbe 0xdcc0f683590612 0x14b42988abb0802 0x157409a84ff0142)))))))) (q (q (q (q (q (q (q (w 0x16c4e6879b090a 0x32408081110162 0x89405582670046 0x8c08081110156) (w 0xc4411e86bc8143 0xcdc19d82af0566 0x2840b980888157 0x22612a80230222)) (q (w 0x175c273847909a1 0x72c2b5854f049a 0x1fc52287551576 0x1dbc335867b09fe) (w 0x141c154879b00b6 0x32401f80b10222 0x22400a82550046 0x8c088808901ea))) (q (q (w 0x72c115402384aa 0xfe16681a90ada 0x5401180c10ce1 0x8c0b6407f80ea) (w 0x8c00a86708113 0x2050c02302da 0xc413740b1838e 0x109c36a84b90063)) (q (w 0x8c364868b0d9e 0x1ca060c4c300fe 0x19cc335867b0972 0xba039c0150d02) (w 0x304261807300e2 0x1ce06080b100fe 0x1b4c060c2410e9d 0x1fc01186c90daa)))) (q (q (q (w 0x30433f40c980e6 0x1fc00a86810ce6 0xbc064407380e6 0xb2039c07300e2) (w 0x184c46f868506ee 0x1fc000867300c2 0x54011867100e6 0xdfc3f381fa80e7)) (q (w 0x424083d110a2 0x19fc0f480230ce2 0x54339807f00e6 0x8bc0f381aa80e7) (w 0xc0c182808f045a 0x186c50c868d047e 0x1b24039806500d6 0x1c403f80230d9e))) (q (q (w 0x1cc038800100e6 0x1cc058842680e7 0x19430d40738046 0x1cc00a810280ff) (w 0x1cc011804e811f 0xbc02e87ec8183 0x30403980c98902 0x174017408f811e)) (q (w 0x56c003821e8183 0x109c3cd83b9005e 0x54039808f0046 0x3d61af828081d3) (w 0x109c060808f00e6 0x23e04780e90046 0x6ec00484b100a1 0x5ac00381f1011e))))) (q (q (q (q (w 0x8c338802501ba 0x1ef424b86048013 0x9644085b50612 0x8c33880090001) (w 0x5433881fb002a 0x37c19d40098046 0x23c00480519032 0x5f40284009802a)) (q (w 0x2600a808f0012 0x184c03987f30ced 0x2600a800900a3 0x144060c05f0001) (w 0x14600a80230ce2 0x168c41a846308f9 0xce416982d50476 0xc1c33d866b066e))) (q (q (w 0x1cc00a86770ce6 0x5402880090c9e 0x1462d184628013 0x5433880c10f35) (w 0xbb206fc0090046 0x8b41868331006e 0x34c2d6800303ce 0x8c45887c5012a)) (q (w 0x8c33880010026 0x1cc33b866b0ce6 0x39c00a80df0012 0x2001c00914de) (w 0x56044800980de 0xa01bc07310cd 0x1fcc3134015802a 0x97c01540898dfe)))) (q (q (q (w 0x259c16983408057 0x1b3447086570c1a 0x133402583a906fe 0xa7c36989ab12b6) (w 0x20d401286d9038a 0x1b2434586cf0d96 0x1cc161808f0046 0x34e02e8000804b)) (q (w 0x7415f82c1101d 0x42ca80e104be 0x112c1bf83f506ca 0x11f408b8451089a) (w 0x23c01680d31412 0x5401280730586 0x1fcc30e40df8006 0x198a073c0730dba))) (q (q (w 0x196a074c6270232 0xaa080c61f0232 0xc1c30682e90582 0x4043f88611090a) (w 0xae03980e903d2 0x3841d088e101ce 0x34c0398001000a 0x39e04783cf004a)) (q (w 0x2d409281170289 0x45c1f440b580e6 0x1c07080b50056 0x34c00080e7000a) (w 0x54012807301be 0x34c012402b8006 0x23c0168036816b 0x1b72016c0b50586)))))) (q (q (q (q (q (w 0x1d8201bc07308f6 0x1d3c3c68239065a 0x23e047814501ee 0x23c31f84a30c3d) (w 0x1204098803708f6 0xac05a802d0112 0xc0398015004a 0x962398604802b)) (q (w 0xae08b81450041 0x174140847b0bad 0x109c039802b0002 0xae00a80030046) (w 0x109c00180d309ed 0x5601580150046 0x1cc36581170199 0x11f2001c0030046))) (q (q (w 0x1b2c36683591146 0x1012015c02300e6 0x10d400186d906b2 0x1cc36580150056) (w 0xb4c02840038046 0xcdc23e823d0476 0x12041ea830712ce 0x1cc36586cf0d16)) (q (w 0x1b2400186570142 0x540fd40038046 0x5401180eb0006 0x293a00ac2df0007) (w 0xc22987d1103a 0x1a1c1bf8397139a 0x564161822109ba 0x17cc52740238006)))) (q (q (q (w 0x273422987d100ee 0xae00181590d0e 0x48411c89cd0671 0xbe417f83010422) (w 0x882016c00302b2 0x8c016802b04ea 0x9140c840238006 0x1b41cb83550846)) (q (w 0x5c43f6402b8006 0xcc016819d0a26 0x5a41cb80030472 0x88426e81f709be) (w 0x56416182070316 0x8c0fd80030046 0x108c161802a8047 0x1802015c003072e))) (q (q (w 0xc4c26683a9061e 0x10dc46788eb1436 0x1b5435386650e46 0xc05687d8805b) (w 0x22dc2508462806f 0x2b042f7848680a3 0xc8c1d1834508e2 0x2332039c0030242)) (q (w 0x1b4c39381cf0596 0x1a143578050811f 0x21420484930db2 0x1462e1848511d6) (w 0x1a0439584a1094d 0x1b5435387170e02 0x86c001405180a2 0x28618e8002810b))))) (q (q (q (q (w 0xa05ac1590005 0x4bc00140cd84e2 0x37e096800281a7 0xa073c1210005) (w 0x49c00140e98256 0x40617b800281d7 0xa083c1150005 0xbe4001410d8246)) (q (w 0x45e17e8002822b 0xa08cc2fb0005 0xbfc00141218646 0x49600a81f28247) (w 0x9a2093c01504d9 0x540f7412b802a 0x4be13d8002825b 0xa09ac1f50005))) (q (q (w 0x9fc001414582de 0x56613c80028293 0xa0b5c1f90005 0x1c84001416f85ea) (w 0x5ce3b8800282e3 0xa0bac3550005 0xda4001417d8d7e 0x6ee1db8002834f)) (q (w 0xa0e2c7dd0005 0x1cf4001417b82f6 0x73e40580028397 0xa0cfc19f0005) (w 0x248c00141a5834a 0x6de0db800283c3 0xa0f1c3830005 0x1a1c00141e792ae)))) (q (q (q (w 0x7b648c800283d3 0xa0cec19d0005 0x6e400141ef922e 0x6f60de80028373) (w 0xc620f8c38b0005 0xf0c00141f3802a 0x7460e8800283eb 0xa0fbcabf0005)) (q (w 0x171c00141f98412 0x2fe05f8002840f 0xa104c4070005 0x2714001420b8416) (w 0x75e0eb80028437 0xa0eec1dd0005 0x7f4001421f87c2 0x7fe0ff800283fb))) (q (q (w 0xa110c7b90005 0x8d400140a7814e 0x43e0878002844b 0xa0dfc1bf0005) (w 0x804001422b8ebe 0xce01980028403 0xa08ec11d0005 0x83400140a98152)) (q (w 0x8d61fc8002841b 0xa101c2030005 0x4cc001424d88a6 0x12602480028267) (w 0xa129c3450005 0x84400142558b4a 0x85e10b80028423 0x1672130c3ff0005))))))) (q (q (q (q (q (w 0xadc0014265802a 0x9a61f7800284cf 0xa135c4110005 0x21ac001405380a6) (w 0x8de11b800284db 0xa137c0150951 0x3c4001416182c2 0x9c6190800281e3)) (q (w 0xa08fc11f0005 0x24a400142778c32 0x9ee3f5800284f3 0xa0a3c1470005) (w 0x91c00142438486 0x6660cc8002848f 0xa124c2490005 0xec4001418b8316))) (q (q (w 0x25e00a80968007 0x2aa04ec0150139 0x10ec0a84015802a 0x140414d85908157) (w 0x94c23883911582 0x25a13fc0e70242 0x1cac3e887e3019e 0x25e36a86a70e2e)) (q (w 0x13c140c8d508b1 0x2c122868c809f 0x11f422881f10502 0x7a2140c04f0546) (w 0x64a13fc9cd04fe 0x12bc3998193945a 0x9fc213836300b6 0x9fe01182810546)))) (q (q (q (w 0xd643c980cf01b1 0x1e6c55d80e700a6 0x8c2138145139a 0xac213fc27f0502) (w 0x48c067825f0596 0x27343cd80e700a6 0x9fe140842704fe 0xa06003814507d1)) (q (w 0xea142c11f0001 0x9fc142802f00be 0xc0402681fa8077 0xcc129811900b6) (w 0x2aea026c9cd01ce 0x1340978055050a 0x9fc01d81110066 0x206c22640238046))) (q (q (w 0xf3c0d083a10b52 0xce0a280b50142 0x1e4c01dc3f51011 0x6341228808809b) (w 0x51413483f5050e 0x15605a84890546 0x16a404f85811149 0x282204fc24b0342)) (q (w 0xfd4127809f00be 0x914073816f1012 0x51402a80df031a 0x8c0cc84890546) (w 0xdc1234055816a 0x27e122803780aa 0x27c05a81010501 0x13201bc055006e))))) (q (q (q (w 0x40401b80cd048a 0xde05a814500aa 0x48c18086170421 0x4e4046404d822a) (w 0x3c202ac32b027a 0x74c02a821d08d6 0x8cc00781c502d2 0x98413b8079015a)) (q (w 0x9543e7400f83fa 0x11401d81ce80ab 0x5a40b3819500da 0x2140a48233027e) (w 0x66401b82a3009a 0x3c11b40378046 0x6e402c805f03fe 0xac4e6879b01ce))) (w 0x3e0118199016a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1499270),(1,9334876754598251790471),(4,12282224686),(5,14698537099),(6,14631444683),(7,8670956103028045103137),(8,657604719695413281),(10,20771499876439061652454516574141038624),(15,1139543211708235809),(16,1245217),(17,131956093468718),(18,247613398103517349160107237410),(19,76473450479735695974989871),(20,76473450479729094610018351),(22,4868357715826667194842201157091360),(23,16107626630),(24,4868228952531570629818105601474592),(25,42041723969692448393505756393937723438),(27,986388384555843616),(28,119860592795670),(30,10201727009),(31,30239724224553),(32,9298240006267967594703),(35,7718346802),(36,8670789457197181001843),(37,517972787127246890),(39,1080977172481687584),(40,343044507442773452209899655945649513562141),(41,711648458804830238),(42,9335137998012530639016),(44,9731924014),(45,138549069316129),(47,9731891246),(49,10671497262),(51,925751),(52,10671448110),(54,13892673582),(55,10671415342),(57,1139531116073803933),(58,13892837422),(59,129207314800672),(61,927820697337643055),(62,450585),(63,932345189094572048),(64,62263922911700351445106719),(65,76473450479735144071774323),(67,1139544861982556253),(68,1053955572166901792),(69,1139543212648259791),(71,9298240005715258138730),(75,76171181892594830451933215),(76,2028471242300489109506482273075206),(78,2312442301262332536566487898570770),(81,7583752224),(82,98416425255046),(83,1053962723153600659),(84,134704872505458),(85,819742003800834079),(87,132503030833198),(88,13893034017),(89,626463855503722754023441506419),(90,15771983918),(91,123617277192004462493057056),(92,1747451637243011144),(93,4381525416582241217224683948228744),(95,846763050601955374),(96,12282109998),(97,131952066846832),(100,1080977172548804640),(101,2150158271073016068086567589306386),(102,98415552807026),(105,14698111115),(106,720663361888829473),(107,139104395567159),(108,14160543766),(109,76170370127770295754121246),(111,14698111123),(113,6715330999843625779233),(114,8855256897377339179038),(115,14698127515),(116,14698143899),(117,10671579275),(118,37782621576590413753745425),(119,72543592777034791599390752),(121,62126098292768),(122,131955220938785),(124,12282290222),(125,1080963976328511511),(126,1135039062124118048),(127,68723235217453),(128,12013887643),(129,1080977170870042654),(130,409868250168680467),(131,10671595675),(132,76171182054774997659156510),(133,9298086817901952221234),(134,10671579283),(135,9335106444225487724591),(136,15704342561),(137,1135026966689857568),(138,12617924778),(139,12617859226),(140,12617924762),(141,11878653994),(142,1080950232634671216),(143,13893034119),(144,16980091037),(145,11946770586),(146,1342130966025822218),(147,1378164161628233746),(148,8043483057952845250592),(149,1378131176279400466),(150,1342097980676988938),(152,981897978934591520),(153,100616723816602),(154,11611234350),(155,7583752239),(157,113259898880055),(160,16443531378),(161,58827563458605),(162,11476754478),(163,10402971681),(165,100616656707630),(172,12282388627),(173,1080950777356607521),(174,98409981984790),(175,6107160601),(176,453139555692417297216544383126),(177,100616522227758),(180,96768433111086),(181,11611234443),(182,100066228879406),(183,12684976283),(184,87971601784979),(185,87421577379930),(186,120410080436338),(188,97318256042030),(189,93468824330354),(190,819742553758810166),(192,132505379938511),(193,1080992567254663200),(194,16106512419),(196,833263249386504239),(197,8670987648568080523310),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,4612194982363576680481),(203,99515601338502),(204,132503366377518),(205,8855256897383848738846),(206,100617327837352),(207,819739803905843246),(209,1139543211104665800),(210,9335106441476708581423),(211,1139534965237260402),(213,30225064163442769520640010),(215,70730241049189586343149601),(218,139104395567150),(219,8670987648019867975726),(221,851280391373021238),(222,986385086827159598),(223,120409141018783),(224,12684025888),(227,13892640801),(228,1085468126920122414),(229,12617859219),(230,1139527816330846322),(232,76473191860486407596326959),(234,68727195058258),(235,1053940179675463727),(236,1139543212648169641),(237,14630674533),(238,8633769856713981050927),(240,120409141100703),(241,139103992914035),(242,128654404575279),(243,120960977617053),(244,139102919147677),(246,12416622762),(247,120410080772243),(248,120960977100914),(249,307039355139001662269479469084),(250,14697980019),(251,87421443268753),(252,86871821565985),(253,1499250),(255,129204562903086),(256,1053945678844493871),(257,1053962723153567791),(258,16978993184),(259,87421577379868),(260,124805107114118),(261,1080951332146298992),(262,1139543212648120366),(266,1139510771886325790),(267,8892154900677513232430),(268,113811467157550),(269,103364831731869),(271,100616723710066),(272,120960977617055),(273,128648968003619),(274,986388935117963421),(275,8855256872089175842838),(277,139104060088490),(282,103365502615666),(283,8670663344861400154158),(289,1139497026381037614),(290,13892640814),(291,94018043166766),(292,846761401334513710),(294,129196374736928),(296,62129588363343),(299,581879575645941757301166964766),(300,98967926169768),(301,48060557371437226769367073),(302,7248633891),(304,819748601005752435),(305,131953610440734),(306,282280554021248159845097685010),(307,139100167594141),(309,1139510772894089331),(310,139104597278877),(311,16322417255883433553510406),(312,139104395952301),(313,1080977170870583326),(314,15235178610),(316,139098959634589),(317,120408470012063),(318,9335137998015014060238),(321,1103481976277581939),(322,1695927),(324,58830448975883),(327,14161436786),(332,119857371365409),(337,1491059),(338,9335137998014544289907),(339,9298244509315087335596),(342,819681523614875679),(348,120402764980251),(349,16443138162),(350,986399379404505203),(353,1859699),(354,16979001376),(359,86871619592222),(360,2535548812342703943442091443748889),(363,8388870169),(365,1499275),(366,1139543212646916128),(376,981897979068571678),(377,1139540462795399282),(390,647242),(397,113813010571345),(399,8634058124472252743730),(403,1085497266796888209),(404,9335115471219240435867),(414,121506639314974),(415,3689560502618242146321),(417,70730278001253119375802483),(421,1080977172480778272),(422,128653464518689),(423,1080963973643501599),(424,6107168797),(425,950345),(429,5302206471),(433,131951999451169),(438,3691372586),(441,647203),(443,1859767),(446,247615513834305568113009352727),(451,9335151511563211866284),(454,558509033540845600),(461,1080951332012187760),(463,121510666248348),(467,5302231072),(473,1053963823470960778),(474,1135039059707453552),(476,1080977170870444062),(477,76473450407667105478910067),(479,9298240005710761820210),(487,1139543211574403187),(499,1097843),(500,70730241049186286936604787),(505,8634062628074497925234),(510,8855256872087565099034),(513,1053962167357694002),(514,510086306922568617153517764640),(517,8389533775),(518,8633787859016587034654),(522,3689565013364829323295),(524,7717969942),(525,1139531664151781490),(531,12214255649),(532,8634058098081557733406),(535,1139543212648104124),(536,264949393471234821048244518918),(539,1080992561147805795),(540,4612167953620597448730),(541,100066162573335),(542,481935743771099215),(546,1382623778508455942),(551,1841990940500246534),(554,50029926801419),(556,1080963976730509342),(559,981884784525885471),(562,50033081294880),(564,819742553154920502),(566,851280394795212832),(570,1747451636638908488),(571,1837523629186318408),(577,1751918947952836614),(580,1917155),(581,3874194599632636837922),(588,1837537374155546696),(595,1837537374155431968),(597,702640715096104976),(621,117270416639026010528170016),(628,385059),(635,10470162465),(637,8670951612621752713350),(639,13892722734),(646,132503030603822),(648,7584129072),(651,121504424419388),(652,4169414546461900931103),(655,9335156015710917484658),(657,6715173351863817256992),(660,30226503153601753920045087),(666,62129386946607),(670,2609434928912873720838703623447606579534487558),(681,7584129103),(682,309515235881655209472821575712),(685,30238717501447),(686,63229099991090),(688,120398670979094),(690,76169041768540555018993696),(717,14315123789751604543522),(724,132503030800430),(730,8389042208),(733,14315123789751940145186),(736,3186987),(738,3350827),(740,3186995),(743,3350835),(744,792727003308638254),(745,14315231909132372639788),(747,655439),(752,1135020363647705166),(755,745501),(756,100066162573343),(761,925775),(772,1053922586415644778),(810,819754099772031030),(838,819735405792378934),(843,927821796849270862),(847,2751725585),(929,62126165450784),(930,1080983767806247005),(937,3691397158),(941,1139543212648317130),(945,1134987379708313724),(951,100066161795102),(960,1053929181941620766),(967,30789479956497),(969,8634062630277010899082),(973,10604380193),(974,9298244509314483323048),(980,7718215736),(984,1134993975368638494),(990,68727195009084),(994,671823),(995,129207784136843),(996,15772434571),(997,3691380768),(999,1139543212648317098),(1000,131953610063929),(1003,1139544862318485724),(1015,3691380761),(1017,5301862417),(1021,131951059410991),(1024,131955220676679),(1027,7583563793),(1028,113261912768594),(1031,8389550136),(1033,8634067138824709456076),(1040,247615513981974117185715519494),(1041,132505110052889),(1050,5302198304),(1051,1810464),(1059,8389353504),(1064,114363102478471),(1066,4698071071),(1067,15089999657227509891106),(1073,1085497266527469600),(1075,1135026966690398240),(1076,12683968544),(1082,12684034080),(1095,7718264911),(1101,50029926801437),(1103,7181393999),(1124,124806650757288),(1127,6577119273),(1130,3691249695),(1138,11476009007),(1141,63229167231018),(1147,7583948832),(1157,63228093358106),(1160,63229100097574),(1162,9298244509318241452204),(1184,117112015798416),(1191,1139544862318485692),(1193,481935743771074586),(1199,63229099819046),(1201,10470228001),(1209,824246703410593945),(1238,8043483057952845250653),(1246,62126433886240),(1254,10604478497),(1269,30239925592105),(1278,100066027577372),(1280,1135026965079048224),(1281,30239724142609),(1282,68727262109756),(1284,1135020366265188384),(1287,12215058489),(1291,100065222270992),(1292,819734301045547040),(1293,4026982432),(1296,1135039057962598461),(1308,62126098341920),(1309,1085481323140030609),(1318,1080943079433035808),(1321,8855153307995417395312),(1335,10604445729),(1351,2080555025),(1352,5302206481),(1354,824252750724522122),(1359,9298212968720438812710),(1366,138553096110112),(1373,113260301500449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2aec3c9835901b1 0x16402980cf09fe 0x3c4e6879b01ce 0x62a007c037084e) (w 0x7fc10f82170586 0x58c15f402b816a 0xcac0f681970036 0x2bc0ce811500aa)) (q (w 0xac06980df037a 0xae05a81c9044a 0xfa201bc285001d 0x51401983a103de) (w 0x4cc0b44033879e 0xce01581b50066 0x1e74153814b057d 0x5141f48159014e))) (q (q (w 0xee019802b026a 0xee01d80f902d1 0x16a40ce88690231 0x7ec01d8239015e) (w 0xfd40ea805a8077 0x143424287930066 0xec088879b00b2 0x8c015803703f6)) (q (w 0xb141534033801e 0x58c00d82bf0582 0x174409a8101048e 0xcc06f80e7139a) (w 0xde011800f0056 0x2f406e814d0679 0xd0c19d82c1057e 0x96412383bb0692)))) (q (q (q (w 0x273407b816f02f2 0xcc06f828501ce 0x2bc0ce82390056 0x8c1e780370b52) (w 0x2bc0008003001e 0x8c00780370b52 0x273401b850d1412 0x8c019828501ce)) (q (w 0xe00781fb001e 0x1b52007c283070d 0x42a011c5651436 0x7ca015c3bf11ee) (w 0x138427186d901e6 0xed4015828b030e 0x23ac24980510046 0x6ec23e4023811e))) (q (q (w 0xae1808a1b0d9a 0xce01582450491 0x27343cd805f0485 0xdc0018032806f) (w 0x14a430f40338546 0x185430d86210c46 0x924403805f0336 0x208440440378056)) (q (w 0x1154232855b106a 0x1a0438686d50e02 0xc01b86a70e2e 0xd8a01bc0330546) (w 0x44455d829904a2 0x2d40198003006e 0x4844e6802a8067 0xce01981170006))))) (q (q (q (q (w 0x25c01bc0a31401 0xc01982a308b2 0x12bc12e81928077 0x44402d836309c2) (w 0xcc05a803b084e 0x48c122818e808b 0xa8c036804502f6 0x1362a986fa808b)) (q (w 0x16c1b1840b1575 0xce02280330076 0x3dc051814f0ce1 0xb4122811c8077) (w 0x15bc05a81df0076 0x1ec406d402d8066 0xb404783b5029e 0x2d401980f70006))) (q (q (w 0x5340678522805b 0x3dc2b7845907fa 0x1a02016c02d0066 0xb401b803b87fa) (w 0xb601980f70006 0x109c13180cf02a5 0xb601980f7005a 0xac08a81cb0431)) (q (w 0x1e6a016c02d0006 0x9140fc403789fe 0x1b2a016c033005a 0x21a022c6cd0096) (w 0x142c2b4847f0a8a 0x1c02028c4df0a12 0x142025c70d0096 0x11402587cb0596)))) (q (q (q (w 0x5bc011818311d6 0xc01981df016a 0x1f1c0db4023805a 0x1463e586708097) (w 0xac0e5800f0229 0xb0c025802304d6 0x3e0018033005a 0xc007814f0211)) (q (w 0x3e016803301ee 0xec026856f0719 0xcc07b800f005a 0x3e016800301fa) (w 0x1e6c1ac885500a5 0x3c011c4271576 0x67c0db400f805a 0x340ec402b8096))) (q (q (w 0x13cc106822b1192 0x932006c0b50f9e 0x1b62016c6cd0596 0x3401688d5108e) (w 0xb6001800f0332 0x19c4342876f04ad 0x3c0cc800d005a 0xb601b800d8006)) (q (w 0x8da015c2c30055 0x1640db805f0412 0xac00689cd0f36 0x90a006c003005a) (w 0xd44366402b848a 0x235410a402d8cae 0xc151802b005a 0xd4c24c847e8057)))))) (q (q (q (q (q (w 0x151c34f80ed10ae 0x1c4431087cb1436 0x7ca019c6990e0e 0x151c149889b0d5e) (w 0x12b40e18569092a 0x8e410989150f3a 0xde16587cb1436 0xce0cc84ff0066)) (q (w 0xee33c88470d09 0x34015800f0066 0xc0158a010006 0x91405f8aac8067) (w 0xc0158a1b0602 0xc0158a010066 0x1b32015c4ff0f36 0xd6c29e4033840a))) (q (q (w 0x1b2c41a838508ca 0xfdc46a868b0da6 0xc10a88090066 0x215a019c00d0056) (w 0x286c24284a7119e 0x1a64383870b0e22 0xda025c6cd0df2 0x4b201bc04b0332)) (q (w 0x129c502820f0b8a 0x1b642a3804508aa 0xdc36786d30d96 0x233c05b40378096) (w 0x1a1433b8781094e 0xdc338866b0cf6 0xac0018033001e 0x49c3a9400f801a)))) (q (q (q (w 0x215c2e780c5035a 0x286c25385b502a2 0x1be434c87070e22 0x4141be809c806f) (w 0x1c7c3938705070a 0x286c10988470d5e 0x280401b82cb0f96 0xc019800f0076)) (q (w 0xac011800d0056 0xa1416d81b6801b 0x7ec00680030586 0xa14006400f801a) (w 0x1be43f986208047 0x2e41fd843c8057 0x414227848308ee 0x88c2328455106a))) (q (q (w 0x2240158081070a 0x30400982f103b6 0xc060879b0002 0x7ec011800f001a) (w 0x1bc11b4003801a 0x1d4001400d80d2 0x1bc0c6827a801f 0x11442258069051e)) (q (w 0x3c07483f308fa 0xa8c00180e9001a 0x55c03a81ae8047 0xc074800d0046) (w 0x704124400d8546 0xc0b682a300de 0x3ac08381288047 0x174098402b821a))))) (q (q (q (q (w 0x8c083802b0067 0x36001800f001a 0xc006815701a9 0x5cc21c8696801f) (w 0x43407580f7040e 0x434031825a8047 0x34007810701d6 0x24001400d8006)) (q (w 0x1cc0f44003801a 0x5cc4d6890a8013 0x434075810701ee 0x3e3d8840c801b) (w 0xa015c0e71399 0x4dc21340378696 0x29bc09080b28077 0x174a022c157139a))) (q (q (w 0x13340d983a90906 0x262025c23111d6 0xa2c3de857b075e 0x257a029c09b04de) (w 0xa2402981b3002e 0xd4c2968151029e 0x1560ef811a80a7 0x13cc3ad816f0651)) (q (w 0x146202cc27d0f9e 0x32a02fc2410a22 0x223c4008063818e 0x17c3808151029e) (w 0x40c2618003030a 0x1340c2851880bf 0xb4c3d4404d8006 0x4c241859b08ea)))) (q (q (q (w 0x20d421b802f0512 0x53c11d823d0122 0x1c8c20a83a702a2 0x13438b86a70e02) (w 0x4e02f80030546 0x9ca026c0530a55 0x17c009867f090a 0xb4442b83368027)) (q (w 0x14e253823b047a 0x14ba02fc1250461 0x20a034c093012a 0x1f3c02c805580aa) (w 0x92036c27d0006 0x18a012c54b0a92 0xd640a8814f111e 0x130c161806d0d5e))) (q (q (w 0x16402a827c80c7 0x4c03187050f9e 0xfa202ac0030586 0x3dc0878001000a) (w 0x942014059829e 0x69412f8047082a 0x41d38835000a 0x1640a780f709d2)) (q (w 0x8a454f40598006 0x121411d82890096 0x16438f8727082a 0x5440a784e90122) (w 0x10c202cc0030a0e 0x97c00b852d0a96 0x77c114812312be 0xa2411d823d0096))))))) (q (q (q (q (q (q (w 0x53c20a80f70122 0x1a5437f848502a2 0xa8c02a80590df6 0x5e00180130a0e) (w 0x13a404883590195 0x17a025c151029e 0x8ec2dd81ab0b82 0x9ba02ac4e9082a)) (q (w 0x123c02384a506ba 0x12c22a80550922 0x53c27480910b6a 0x130c00182a902a2) (w 0x14b424f85668097 0x1724118812b00b3 0x105402a85bb006a 0x54403485b5029e))) (q (q (w 0x1bec34a85e1006b 0xc15484c30096 0x1214026404b8ade 0xd62a384e9006a) (w 0x244414481b304dd 0x12442478713008e 0x13a404885b5006a 0x5c0258151029e)) (q (w 0x5e15182a90006 0xd600982c300d9 0x19ac11d823d0aa9 0xb542aa40478cf6) (w 0x11c19c833b062a 0x19ac01a86850b6a 0x5c00186770cf6 0xfd441b8812806b)))) (q (q (q (w 0x92023c7810a56 0x19ec3358835074e 0x4c1e780470cee 0x960018017006a) (w 0xce418088370b15 0xf3c0238545004a 0x4e0098035002e 0xd400984290619)) (q (w 0x5c34280170cee 0x4ac2e484da8027 0x16d4007852b0136 0x1e04009856f0a8e) (w 0x5c335867b006a 0xa1415182a90006 0xac022400f8546 0x5940074013801e))) (q (q (w 0x3c1dc815a802f 0x1a02012c003002e 0x5c00780030076 0xac0e3802e8057) (w 0x9b2012c00f004a 0x1a142a2802b803e 0x79a017c80f0ad6 0x4c1fa86850a2e)) (q (w 0xbc17887c5065e 0x5c01289cd0cee 0x1dbc0174013801e 0x273401280130162) (w 0x982007c017001e 0x6c03d4013831a 0x15c0e8401782aa 0x17400640258006))))) (q (q (q (q (w 0xd6472827a805f 0x26f418088e5022d 0x79201dc0c30482 0x4c130804902d6) (w 0xc01d800f0006 0x32009c071001e 0x242c386400d81d2 0xbc27b403b8e8a)) (q (w 0x1f42017c0e9020e 0x11619d80ef1472 0x4e0078013006d 0x11e0be8a390415) (w 0x1d0c02e83e3142d 0x41c02384810076 0xc00980f701d2 0x3c0648013801e))) (q (q (w 0x4e0098001023e 0x55c0aa80bd0831 0x4c007802f084e 0x55c4b980208077) (w 0x4c007802f0076 0x4ec1fa82208027 0x250405d403b88a2 0xddc26c81610312)) (q (w 0x78c041802902fe 0xc00484f3054a 0xa600781550026 0x162024c30d0c3d) (w 0x8bc01a85e104be 0xa4024823f1522 0xaf41bf8019003a 0x400380e100ba)))) (q (q (q (w 0x66151800f0006 0x174433837704f9 0x4c007801907ce 0x7d41f440138546) (w 0x4c00180198406 0xf642ae8620803b 0xc7c2eb831f0112 0x1402e81d704be)) (q (w 0x7400780030002 0xf9a000c2a30026 0x6007800100e2 0x3a408380330019) (w 0x3a009c00f0002 0x3c000800d00e2 0x5dc0b840018026 0x2a541b68426801b))) (q (q (w 0x1f24052812303be 0x55400d80030586 0x4e007800102ae 0x2f400980190071) (w 0x55c007800302aa 0x4007802f0002 0xf400680108027 0x55400d806509ee)) (q (w 0x51a006c15700d6 0x3408384f700ba 0x3c00080130023 0x3e0c681228003) (w 0x1e3c19b84ab0c59 0x182401187628027 0x7ea00cc10d01d6 0x14c36c401b8002)))))) (q (q (q (q (q (w 0x5200ec6cf0c72 0x6c419d80238476 0x14c3f740298d0a 0xb1433d866b0d0a) (w 0x18c433b86710592 0x7ec0018a6f0bd2 0x1c0ee402f8002 0xf4083805701c6)) (q (w 0x1e000800312c6 0xce00188e50245 0x5201ac021006d 0x18cc32683150362) (w 0x1f5a00ac3370c86 0x240548963106e 0xbc07480350002 0x253c4b188748073))) (q (q (w 0x9f413a814104ce 0x11f201ec02f0002 0xee01780210076 0x1a2c365801d0675) (w 0x283c01c803b084e 0xdcc245401d8006 0x44c1d584170526 0x15ac2b6847d0476)) (q (w 0xc19b833b0902 0x283c01e80210073 0x5fa00ec01d006a 0xcdc18081bf08d2) (w 0x18e416b86d90012 0xc50782030076 0x26017801d000e 0x1c00482c50071)))) (q (q (q (w 0x1e0178a0f003a 0x263a180fb044d 0x22003c01b000d 0x40fd8003141e) (w 0x7627988628013 0x1882010c2dd0ce1 0x7600e83eb02be 0x7430783eb10c5)) (q (w 0x10ec2798021151e 0x7ec004808b141e 0x117a00ec001000e 0xb3c338402f91aa) (w 0x15844118630806b 0x2421d81a70302 0x1c0fd801d0912 0xbc01a40098002))) (q (q (w 0x29bc00081fb0012 0x40fd80aa8013 0x19ac0118050803b 0x19c400080030cf6) (w 0x19c4011c6850362 0x7ec0018a0f003a 0x2653780090002 0x1040ba80710321)) (q (w 0x76000800b072e 0x40fd8a0f0589 0x283c03e8014805f 0xc017800103f6) (w 0x543c7807e802b 0x1c0fd8003141e 0x258a00ac0090002 0x2400a800d020e))))) (q (q (q (q (w 0xc6c29a4007800e 0x235436a868d095e 0xe5c005817501ca 0x260008003009e) (w 0x19ec3b780210051 0xc00088d50cd6 0xc9c30d400d8012 0xab40018239047e)) (q (w 0x400184f305e6 0x5420286d8802b 0x3433886cb06b2 0x2600484350002) (w 0x22006c76f0045 0x2600081fb00ee 0x28c34586cf0061 0x562b780030986))) (q (q (w 0x2802010c34f0d01 0x54072802991aa 0x7ec00480030042 0x20dc2c640218002) (w 0x179c27986570242 0x8400482dd0d9a 0x8400480288043 0x2400686708013)) (q (w 0x2600d80030042 0x36279801f0b19 0xd8a00fc1650011 0x2734090800d00ce) (w 0x992006c009084e 0x1d4c159809301fe 0x15b42b584b50a9e 0x19ac33d81b10ede)))) (q (q (q (w 0x109c006805b003e 0x6c00480010006 0x3644f86ca8013 0x11f418682b9029d) (w 0x1a3200fc8d50d96 0x186c22881f100c2 0x7c005833f08fa 0x446a868b0d9e)) (q (w 0x28ec32a401f8006 0x9c420d81cd0346 0x48436a845107a2 0xe3423e8481001a) (w 0x1b3419f861b005a 0x235434586cf0da6 0x2400180010ade 0x3600f8029003e))) (q (q (w 0x1dbc33880230005 0x6c006876f058a 0x98a00dc165001b 0x27342b585450056) (w 0x7e006801b0ede 0x49c0f580d10889 0x27ac01f82b30126 0x8600080030352)) (q (w 0x1d4c159809304c9 0x153c01081b10286 0x1dbc00f805b0ad6 0x109c00d866b0cf6) (w 0xc006834d0002 0x2600081fb0012 0x2e005807103b9 0x361cd805d14a5)))))))) (q (q (q (q (q (w 0x2a00dc1770435 0x2e000800301d2 0x1a5a00fc05703b9 0x7dc02e80570be6) (w 0x3a427d4021800e 0x5dc13c402381d6 0x19c0064029800e 0x1740fb806b0d1a)) (q (w 0xca015c009000e 0x18a2017c001019a 0xac00a86d51406 0x9200ac003006e) (w 0xc02e81f7008e 0x112018c009000e 0xc43fd80370016 0xc0048029002a))) (q (q (w 0x360068006802b 0xae001802b0695 0x1140838071005d 0x1fec01b801d00d6) (w 0x5400180090056 0xc51c80ee803b 0x6e00d8006805f 0xc0400d802f1441)) (q (w 0xac00a8009149a 0x2c1a540158006 0x24001801d002a 0x44010800c802b) (w 0x4407a8009002a 0x3a006c009002a 0x40118057019a 0x3e00381f700ba)))) (q (q (q (w 0x400180e9003d 0x26b44a9401580ba 0x3ac0b986090d2e 0x174014802501ee) (w 0x2400a800703ee 0x1c00c801e800f 0x1740008003001e 0x1e00480650012)) (q (w 0xb12007ca170025 0xc50c822d065a 0x77c0f08130802b 0xa450c8301002a) (w 0x5600180070012 0x2864180801b1411 0x1c0048003002a 0x1f5c28f8026802b))) (q (q (w 0x10ba00cc0010006 0x22c00c839f08da 0x5401480070006 0x162a00cc009001a) (w 0xaec00288510766 0xf440f28201046a 0x4016848101ae 0x2c50c83010006)) (q (w 0x2400180290032 0x160068015000e 0x27f418b8a030db1 0xc0400d800f0026) (w 0x2400180051432 0x5740914005800e 0x55400b80bd0086 0x109c00881070362))))) (q (w 0x1c00284f702ae 0x40fd80090006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h43 h48 h51 h55 h59 h60 h61 h71 h95 h96 h97 h112 h123
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u44 := (R u60 (R u48 (R u43 Z2229 43) 48) 60)
  have u115 := (R u51 Z2594 51)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1065,(R u43 Z2080 43),Z3817⟩,⟨(R (R Z374 u7 7) u136 136),Z1282,(R (R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64) u176 176),Z3977⟩,⟨Z628,Z1500,Z2802,Z4110⟩,⟨Z830,Z1854,Z3220,Z830⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),(R u98 Z2154 98),Z3908⟩,⟨(R u65 Z441 65),(R u82 Z1329 82),(R u51 Z2604 51),Z4004⟩,⟨Z654,Z1535,(R (R Z2910 u119 119) u128 128),Z4152⟩,⟨(R u82 Z912 82),(R Z1901 u97 97),Z3327,(R u82 Z912 82)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u32 Z1191 32),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3930⟩,⟨(R u43 Z519 43),Z1394,(R (R Z2697 u115 115) u124 124),Z4029⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R u123 Z2954 123),Z719⟩,⟨(R Z967 u115 115),Z1958,Z3517,(R Z967 u115 115)⟩⟩,⟨⟨(R u71 Z333 71),Z1236,(R u48 Z2343 48),Z3954⟩,⟨Z555,Z1452,Z2755,Z4057⟩,⟨(R u32 Z785 32),Z1779,(R u127 (R u123 Z3057 123) 127),(R u32 Z785 32)⟩,⟨Z1025,(R u48 Z2029 48),Z3661,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1074,Z2097,Z3854⟩,⟨(R u71 Z384 71),(R u18 Z1290 18),(R (R Z2537 u97 97) u115 115),Z3982⟩,⟨Z633,(R u32 Z1504 32),Z2872,Z4126⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,(R (R Z3225 u125 125) u128 128),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z184,Z1130,(R u43 Z2185 43),Z3914⟩,⟨(R u65 Z449 65),Z1341,(R (R (R (R u51 Z2619 51) u55 55) u59 59) u179 179),Z4010⟩,⟨Z659,(R Z1547 u96 96),Z2922,Z4162⟩,⟨Z922,(R u34 Z1911 34),Z3422,Z922⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1200 32),(R (R Z2323 u111 111) u125 125),Z3936⟩,⟨(R u43 Z528 43),(R u32 Z1400 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4034⟩,⟨Z723,(R u98 Z1736 98),(R u60 Z2968 60),Z723⟩,⟨(R u18 Z981 18),(R (R (R (R Z1983 u7 7) u47 47) u55 55) u167 167),Z3553,(R u18 Z981 18)⟩⟩,⟨⟨(R u71 Z340 71),Z1256,Z2361,Z3960⟩,⟨Z606,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2767,Z4062⟩,⟨(R u48 Z790 48),(R u34 Z1811 34),(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188),(R u48 Z790 48)⟩,⟨Z1038,Z2043,Z3692,Z1038⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1083 18),(R (R Z2114 u97 97) u107 107),Z3896⟩,⟨(R u1 Z417 1),(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3986⟩,⟨Z645,(R u32 Z1513 32),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4132⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R Z3229 u128 128),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z194,(R (R (R (R Z1155 u7 7) u31 31) u55 55) u151 151),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3919⟩,⟨Z478,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u51 Z2653 51),Z4016⟩,⟨Z669,(R u32 Z1620 32),(R (R (R Z2938 u59 59) u61 61) u185 185),Z669⟩,⟨(R u51 Z935 51),(R u98 Z1932 98),Z3446,(R u51 Z935 51)⟩⟩,⟨⟨Z287,Z1212,Z2329,Z3941⟩,⟨(R u43 Z532 43),(R u32 Z1406 32),Z2733,Z4043⟩,⟨(R (R (R (R Z749 u7 7) u31 31) u47 47) u143 143),(R u98 Z1742 98),(R u60 Z2981 60),(R (R (R (R Z749 u7 7) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z998 82),Z2011,Z3602,(R u82 Z998 82)⟩⟩,⟨⟨(R u71 Z344 71),Z1264,Z2365,Z3964⟩,⟨Z615,Z1478,Z2779,Z4093⟩,⟨(R u48 Z795 48),(R u98 Z1829 98),Z3194,(R u48 Z795 48)⟩,⟨Z1046,(R Z2059 u112 112),Z3704,Z1046⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u82 Z1103 82),(R u98 Z2145 98),Z3900⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),(R u98 (R u82 Z2583 82) 98),Z3997⟩,⟨Z650,Z1525,(R (R Z2906 u119 119) u128 128),Z4146⟩,⟨(R u82 Z906 82),Z1893,Z3321,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1182,Z2283,Z3923⟩,⟨Z498,Z1381,(R u60 Z2665 60),Z4022⟩,⟨Z713,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2946,Z713⟩,⟨Z949,(R u98 Z1942 98),Z3491,Z949⟩⟩,⟨⟨(R u71 Z329 71),Z1224,(R u48 Z2333 48),Z3945⟩,⟨Z543,Z1423,(R (R Z2748 u119 119) u125 125),Z4049⟩,⟨(R u32 Z780 32),(R u51 (R u43 Z1763 43) 51),Z3010,(R u32 Z780 32)⟩,⟨(R u82 Z1009 82),(R u48 Z2020 48),Z3635,(R u82 Z1009 82)⟩⟩,⟨⟨(R u71 Z348 71),Z1273,(R u48 Z2450 48),Z3971⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),Z2788,Z4104⟩,⟨Z805,(R u98 Z1840 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z805⟩,⟨Z1057,(R u43 Z2067 43),Z3774,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1069,Z2083,Z3823⟩,⟨(R u71 Z380 71),Z1285,Z2488,Z3978⟩,⟨Z630,(R u32 Z1501 32),Z2804,Z4111⟩,⟨(R u18 (R u1 Z833 1) 18),Z1855,Z3222,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1120 82),(R u98 Z2157 98),Z3910⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),(R u51 Z2610 51),Z4007⟩,⟨Z656,Z1536,(R Z2911 u128 128),Z4158⟩,⟨(R u82 Z914 82),(R Z1903 u97 97),Z3328,(R u82 Z914 82)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u32 Z1196 32),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3932⟩,⟨(R u43 Z522 43),(R u32 Z1395 32),Z2700,Z4030⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),(R Z2963 u125 125),Z720⟩,⟨Z970,Z1959,Z3521,Z970⟩⟩,⟨⟨(R u71 Z334 71),Z1242,(R u48 Z2344 48),Z3956⟩,⟨(R Z562 u107 107),Z1453,Z2757,Z4058⟩,⟨(R u48 Z786 48),(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R u123 (R (R Z3068 u107 107) u115 115) 123) u124 124),(R u48 Z786 48)⟩,⟨Z1027,(R u48 Z2031 48),Z3665,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1076,Z2100,Z3866⟩,⟨Z391,(R u18 Z1293 18),(R (R Z2538 u97 97) u115 115),Z3983⟩,⟨Z634,Z1509,Z2875,Z4128⟩,⟨(R u82 (R u65 Z859 65) 82),Z1872,(R (R Z3226 u125 125) u128 128),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z185,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59) u171 171),Z3915⟩,⟨(R u65 Z450 65),Z1344,(R (R (R (R u51 Z2620 51) u55 55) u59 59) u179 179),Z4011⟩,⟨Z660,(R Z1552 u96 96),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4164⟩,⟨(R u51 Z924 51),(R u34 Z1916 34),Z3424,(R u51 Z924 51)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1202 32),(R (R Z2325 u111 111) u125 125),Z3937⟩,⟨Z529,(R u60 (R u32 Z1401 32) 60),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4038⟩,⟨Z724,(R u98 Z1737 98),(R u60 Z2969 60),Z724⟩,⟨(R u18 Z983 18),(R (R (R (R Z1984 u7 7) u47 47) u55 55) u167 167),Z3559,(R u18 Z983 18)⟩⟩,⟨⟨(R u71 Z341 71),Z1259,Z2362,Z3961⟩,⟨Z612,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2768,Z4064⟩,⟨(R u32 Z791 32),(R u98 Z1826 98),(R (R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64) u188 188),(R u32 Z791 32)⟩,⟨Z1039,Z2047,Z3696,Z1039⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1087 18),Z2117,Z3897⟩,⟨(R u1 Z420 1),(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3991⟩,⟨Z646,(R u32 Z1514 32),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4143⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,Z3317,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1156,(R (R (R Z2270 u107 107) u112 112) u124 124),Z3920⟩,⟨Z486,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u60 (R u51 Z2655 51) 60),Z4017⟩,⟨Z670,(R u32 Z1623 32),(R u123 Z2940 123),Z670⟩,⟨(R u51 Z936 51),(R u98 Z1936 98),Z3447,(R u51 Z936 51)⟩⟩,⟨⟨Z288,Z1214,(R u48 Z2330 48),Z3942⟩,⟨Z533,(R u60 (R u32 Z1407 32) 60),Z2736,Z4045⟩,⟨(R (R (R (R Z750 u7 7) u31 31) u47 47) u143 143),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2990,(R (R (R (R Z750 u7 7) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z999 82),(R u48 Z2013 48),Z3613,(R u82 Z999 82)⟩⟩,⟨⟨(R u71 Z345 71),Z1267,Z2374,Z3965⟩,⟨Z616,Z1479,Z2781,Z4095⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1836 98),Z3195,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1048,(R Z2063 u112 112),Z3745,Z1048⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u82 Z1107 82),(R u98 Z2148 98),Z3901⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),(R u98 (R u82 Z2586 82) 98),Z3998⟩,⟨Z651,Z1532,(R (R Z2907 u119 119) u128 128),Z4147⟩,⟨(R u82 Z907 82),Z1894,Z3323,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1184 32),Z2285,Z3924⟩,⟨(R Z510 u66 66),(R u123 Z1382 123),Z2692,Z4024⟩,⟨Z715,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2948,Z715⟩,⟨Z951,(R u98 Z1943 98),Z3493,Z951⟩⟩,⟨⟨(R u71 Z330 71),Z1227,Z2339,Z3949⟩,⟨Z544,Z1428,(R (R Z2750 u119 119) u125 125),Z4051⟩,⟨(R u48 Z781 48),(R u43 Z1764 43),(R Z3013 u124 124),(R u48 Z781 48)⟩,⟨(R u82 Z1011 82),(R u48 Z2025 48),Z3637,(R u82 Z1011 82)⟩⟩,⟨⟨(R u71 Z349 71),Z1274,(R (R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64) u176 176),Z3973⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),Z2793,Z4106⟩,⟨Z808,(R u98 Z1841 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z808⟩,⟨Z1058,Z2070,Z3810,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1070,Z2089,Z3848⟩,⟨(R u71 Z382 71),Z1286,(R u51 Z2499 51),Z3980⟩,⟨Z631,(R u32 Z1502 32),Z2805,Z4113⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z3223,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z172,Z1126,(R u98 Z2160 98),Z3911⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R (R (R (R u51 Z2615 51) u55 55) u59 59) u179 179),Z4008⟩,⟨Z657,Z1545,Z2912,Z4159⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),Z3359,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u32 Z1197 32),Z2311,Z3933⟩,⟨Z524,(R u60 Z1398 60),Z2719,Z4031⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),Z2965,Z721⟩,⟨(R u18 Z971 18),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3525,(R u18 Z971 18)⟩⟩,⟨⟨(R u71 Z335 71),Z1247,(R u48 Z2345 48),Z3957⟩,⟨(R Z564 u107 107),Z1455,Z2761,Z4060⟩,⟨(R u48 (R u32 Z787 32) 48),Z1799,(R u60 Z3086 60),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1032,Z2034,Z3689,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1077 18),Z2109,Z3868⟩,⟨Z405,(R u18 Z1297 18),Z2541,Z3984⟩,⟨Z640,Z1510,Z2878,Z4129⟩,⟨(R u82 (R u65 Z862 65) 82),Z1874,(R (R Z3227 u125 125) u128 128),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z186,(R (R (R (R Z1153 u7 7) u31 31) u55 55) u151 151),(R (R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59) u171 171),Z3917⟩,⟨(R u65 Z452 65),Z1349,Z2647,Z4012⟩,⟨Z663,(R u32 Z1617 32),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4166⟩,⟨(R u51 Z926 51),(R u34 Z1917 34),Z3427,(R u51 Z926 51)⟩⟩,⟨⟨(R Z270 u2 2),Z1205,(R (R Z2326 u111 111) u125 125),Z3939⟩,⟨(R u43 Z530 43),(R u60 Z1403 60),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4040⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z1739 98),(R u60 Z2977 60),(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨(R u18 Z985 18),(R u71 Z1988 71),Z3560,(R u18 Z985 18)⟩⟩,⟨⟨(R u71 Z342 71),Z1260,Z2363,Z3962⟩,⟨Z613,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2776,Z4083⟩,⟨(R u48 Z792 48),(R u98 Z1827 98),(R (R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64) u188 188),(R u48 Z792 48)⟩,⟨Z1043,Z2053,Z3697,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1089 18),(R u34 Z2122 34),Z3898⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z3993⟩,⟨Z647,(R u32 Z1515 32),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4144⟩,⟨(R u82 Z901 82),Z1886,Z3318,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u71 Z1167 71),Z2276,Z3921⟩,⟨Z488,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u60 (R u51 Z2656 51) 60),Z4018⟩,⟨Z671,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u123 Z2941 123),Z671⟩,⟨(R u51 Z937 51),(R u98 Z1937 98),Z3488,(R u51 Z937 51)⟩⟩,⟨⟨(R Z296 u66 66),Z1215,(R u48 Z2331 48),Z3943⟩,⟨Z539,(R u60 (R u32 Z1412 32) 60),Z2745,Z4046⟩,⟨(R (R Z773 u95 95) u111 111),Z1746,Z2997,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),(R u48 Z2016 48),Z3632,(R u82 Z1000 82)⟩⟩,⟨⟨(R u71 Z346 71),Z1268,Z2375,Z3967⟩,⟨Z617,Z1481,Z2782,Z4097⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1837 98),Z3196,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1051,Z2064,Z3756,Z1051⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u82 Z1109 82),(R u98 Z2151 98),Z3902⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),(R u98 (R u82 Z2587 82) 98),Z4002⟩,⟨Z652,Z1533,(R Z2908 u119 119),Z4148⟩,⟨(R u82 Z909 82),Z1898,Z3324,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1187 32),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3926⟩,⟨Z512,(R u123 Z1383 123),(R (R Z2694 u115 115) u124 124),Z4026⟩,⟨Z717,(R u34 (R u1 Z1663 1) 34),(R u123 Z2952 123),Z717⟩,⟨Z960,(R u98 Z1948 98),Z3495,Z960⟩⟩,⟨⟨(R u71 Z331 71),(R Z1229 u96 96),(R u48 Z2341 48),Z3951⟩,⟨Z546,(R (R Z1442 u96 96) u124 124),(R (R Z2752 u119 119) u125 125),Z4053⟩,⟨(R u32 Z783 32),(R u51 Z1765 51),(R Z3015 u124 124),(R u32 Z783 32)⟩,⟨Z1021,(R u48 Z2026 48),Z3639,Z1021⟩⟩,⟨⟨(R u71 Z352 71),Z1277,(R (R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64) u176 176),Z3974⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2794,Z4107⟩,⟨Z814,Z1850,(R (R (R Z3200 u61 61) u64 64) u190 190),Z814⟩,⟨Z1063,(R u43 Z2076 43),Z3813,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1072,Z2096,Z3849⟩,⟨(R u71 Z383 71),Z1288,Z2513,Z3981⟩,⟨Z632,(R u32 Z1503 32),Z2859,Z4125⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,(R (R Z3224 u125 125) u128 128),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z175,Z1129,(R u98 Z2163 98),Z3913⟩,⟨(R u65 Z447 65),Z1337,(R (R (R (R u51 Z2616 51) u55 55) u59 59) u179 179),Z4009⟩,⟨Z658,Z1546,Z2920,Z4161⟩,⟨Z917,(R u34 Z1910 34),Z3372,Z917⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1199 32),Z2320,Z3935⟩,⟨(R u43 Z525 43),(R u32 Z1399 32),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4033⟩,⟨Z722,(R u98 Z1735 98),(R u60 Z2966 60),Z722⟩,⟨(R u18 Z972 18),(R (R (R (R Z1982 u7 7) u47 47) u55 55) u167 167),Z3546,(R u18 Z972 18)⟩⟩,⟨⟨(R u71 Z336 71),Z1248,Z2354,Z3958⟩,⟨Z565,Z1464,Z2762,Z4061⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),(R (R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64) u188 188),(R u32 Z789 32)⟩,⟨Z1037,Z2040,Z3690,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1081 18),(R (R Z2111 u97 97) u107 107),Z3895⟩,⟨Z406,(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3985⟩,⟨Z643,(R u32 Z1512 32),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4130⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R Z3228 u125 125),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R (R Z1154 u7 7) u31 31) u55 55) u151 151),(R (R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59) u171 171),Z3918⟩,⟨Z455,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u60 (R u51 Z2652 51) 60),Z4015⟩,⟨Z664,(R u32 Z1618 32),(R (R (R Z2935 u59 59) u61 61) u185 185),Z664⟩,⟨Z934,(R u34 Z1922 34),Z3445,Z934⟩⟩,⟨⟨Z275,Z1211,(R (R Z2328 u111 111) u125 125),Z3940⟩,⟨(R u43 Z531 43),(R u60 Z1404 60),Z2732,Z4042⟩,⟨(R (R (R (R Z748 u7 7) u31 31) u47 47) u143 143),(R u98 Z1740 98),(R u60 Z2978 60),(R (R (R (R Z748 u7 7) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z3561,(R u82 Z997 82)⟩⟩,⟨⟨(R u71 Z343 71),Z1262,Z2364,Z3963⟩,⟨Z614,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2778,Z4088⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1828 98),Z3177,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1044,Z2056,Z3703,Z1044⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1094 18),(R u34 Z2134 34),Z3899⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),(R u98 (R u82 Z2577 82) 98),Z3994⟩,⟨Z648,(R u32 Z1516 32),Z2898,Z4145⟩,⟨(R u82 Z903 82),Z1892,Z3319,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1177 u95 95) u119 119),Z2281,Z3922⟩,⟨Z497,(R u123 Z1371 123),(R u60 Z2664 60),Z4020⟩,⟨(R Z697 u142 142),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R u123 Z2942 123),(R Z697 u142 142)⟩,⟨Z948,(R u98 Z1938 98),Z3489,Z948⟩⟩,⟨⟨(R u71 Z328 71),Z1218,(R u48 Z2332 48),Z3944⟩,⟨Z541,(R u60 (R u32 Z1413 32) 60),(R (R Z2747 u119 119) u125 125),Z4047⟩,⟨Z777,(R u51 (R u43 Z1754 43) 51),Z2998,Z777⟩,⟨(R u82 Z1007 82),(R u48 Z2019 48),Z3633,(R u82 Z1007 82)⟩⟩,⟨⟨(R u71 Z347 71),Z1271,(R Z2377 u112 112),Z3969⟩,⟨Z618,Z1490,Z2783,Z4101⟩,⟨Z804,(R u98 Z1839 98),Z3197,Z804⟩,⟨Z1053,(R u43 Z2065 43),Z3765,Z1053⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u82 Z1113 82),(R u98 Z2152 98),Z3906⟩,⟨(R u65 Z440 65),(R u82 Z1328 82),(R u51 Z2598 51),Z4003⟩,⟨Z653,Z1534,(R (R Z2909 u119 119) u128 128),Z4151⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),Z3325,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1190 32),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3928⟩,⟨Z518,(R Z1388 u95 95),(R (R Z2695 u115 115) u124 124),Z4027⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),(R u123 Z2953 123),Z718⟩,⟨(R Z966 u115 115),Z1955,Z3496,(R Z966 u115 115)⟩⟩,⟨⟨(R u71 Z332 71),Z1235,(R u48 Z2342 48),Z3953⟩,⟨Z550,Z1447,Z2753,Z4055⟩,⟨(R u48 Z784 48),(R u51 (R u43 Z1766 43) 51),(R Z3017 u124 124),(R u48 Z784 48)⟩,⟨Z1023,(R u48 Z2028 48),Z3641,Z1023⟩⟩,⟨⟨Z353,Z1280,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3976⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),Z2795,Z4109⟩,⟨(R (R Z829 u96 96) u112 112),Z1852,(R (R (R Z3201 u61 61) u64 64) u190 190),(R (R Z829 u96 96) u112 112)⟩,⟨Z1064,(R u43 Z2077 43),Z3816,Z1064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
