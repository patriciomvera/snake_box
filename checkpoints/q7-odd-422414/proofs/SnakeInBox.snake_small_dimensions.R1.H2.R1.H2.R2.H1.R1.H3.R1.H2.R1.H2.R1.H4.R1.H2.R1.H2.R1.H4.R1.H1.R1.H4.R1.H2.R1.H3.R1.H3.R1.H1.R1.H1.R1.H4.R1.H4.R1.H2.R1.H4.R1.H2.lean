import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 90119) (lf 15637749927) (lf 133605092909203) (lf 3391803)) (node (lf 87420906365067) (lf 31339772796951) (lf 6241755165) (lf 3424627)) (node (lf 100615985504407) (lf 811075) (lf 58830516477995) (lf 133051376877596)) (node (lf 8117414157133615939732) (lf 1053962173263995018) (lf 208914994790492) (lf 117661569302606))) (node (node (lf 4764917767) (lf 11611234445) (lf 16443482325) (lf 3342663)) (node (lf 936836693155233932) (lf 66524279136281) (lf 6241787937) (lf 3383707)) (node (lf 10330428900450345598984) (lf 56630687883271) (lf 15906726061) (lf 12214255651)) (node (lf 10671546511) (lf 14832738445) (lf 3514795) (lf 15369715802))) (node (node (lf 1138699) (lf 63225610002451) (lf 16711868569) (lf 3539287)) (node (lf 14161207443) (lf 1414163272303001626) (lf 860261) (lf 14630912090)) (node (lf 50029859659795) (lf 1646665) (lf 1666395641519816754) (lf 15704809578)) (node (lf 1335331) (lf 114363102478478) (lf 3359007) (lf 136355683172466))) (node (node (lf 147339658502154) (lf 1482805) (lf 120410684874907) (lf 3457383)) (node (lf 47830836387863) (lf 499741) (lf 127558852821158) (lf 10201374744)) (node (lf 120409073885339) (lf 50033081278475) (lf 112434528969722038816768052) (lf 12482797626)) (node (lf 1876141) (lf 63227757764691) (lf 3309867) (lf 1876141)))) (node (node (node (lf 1204359) (lf 1400875) (lf 1089990970819895442) (lf 3350935)) (node (lf 113810124972175) (lf 1396146674501828630) (lf 121510666338508) (lf 3375481)) (node (lf 118209782161559) (lf 1679561) (lf 1630361895557480490) (lf 100066161770526)) (node (lf 1302559) (lf 6241755211) (lf 3129438) (lf 126457662455886))) (node (node (lf 10134610055) (lf 15906218125) (lf 1540282755446358086) (lf 3359055)) (node (lf 1812111379) (lf 11511308765289750364184) (lf 193520355377184) (lf 3506559)) (node (lf 10805780629) (lf 127007486189767) (lf 15839592656) (lf 1335363)) (node (lf 2214846493) (lf 44535523139655) (lf 3211535) (lf 136354072559706))) (node (node (lf 2885902347) (lf 92487031319405306755432466) (lf 117661972889752) (lf 3318163)) (node (lf 7748434236364146507923) (lf 12550824091) (lf 1908965) (lf 16241524850)) (node (lf 50031738707987) (lf 14027399367) (lf 134156727894226) (lf 16644333688)) (node (lf 811043) (lf 5436465229) (lf 3490079) (lf 811043))) (node (node (lf 95118293082253) (lf 4094107701) (lf 120960977551514) (lf 3211625)) (node (lf 47832446984211) (lf 1532087) (lf 66527500755017) (lf 133051108442136)) (node (lf 120409073868947) (lf 120410416455883) (lf 1103514964915290292) (lf 12483076154)) (node (lf 3691307015) (lf 63227757748243) (lf 3162419) (lf 3691307015)))) (node (node (node (lf 1335443) (lf 58827831861259) (lf 7852499029) (lf 3506497)) (node (lf 927820697673220230) (lf 12282388631) (lf 778319) (lf 3187075)) (node (lf 118208171532423) (lf 125358554317000) (lf 129758144512202) (lf 117658348077086)) (node (lf 10551960966121102983182) (lf 14027432139) (lf 3227907) (lf 119861129461846))) (node (node (lf 13355901063) (lf 319503) (lf 14430134471) (lf 3260753)) (node (lf 3422773267) (lf 136901614297241) (lf 106993846205060452603936802) (lf 10604380190)) (node (lf 6789122479188201341064) (lf 127008023109831) (lf 1900752) (lf 14362632278)) (node (lf 2214830105) (lf 12322848423588720623686) (lf 3293463) (lf 16241279077))) (node (node (lf 13624254603) (lf 133603213631667) (lf 51133398278171) (lf 3490145)) (node (lf 99516339658901) (lf 1548349) (lf 57731273482279) (lf 10200834072)) (node (lf 85232590957988797898440714) (lf 15638077641) (lf 133605831098546) (lf 117659958689846)) (node (lf 1859747) (lf 114912858316945) (lf 3227941) (lf 1859747))) (node (node (lf 2080497675) (lf 12416622771) (lf 6241869901) (lf 3391851)) (node (lf 47832446984199) (lf 499769) (lf 15638257865) (lf 100066027552796)) (node (lf 8043618172539877081226) (lf 120410282221707) (lf 1693419988130267192) (lf 136351925076026)) (node (lf 100616656707719) (lf 120410953392339) (lf 3359031) (lf 100616656707719)))) (node (node (node (lf 1543626759) (lf 129204227498123) (lf 14295916693) (lf 3260741)) (node (lf 114908697059465) (lf 3825655861) (lf 6376087583) (lf 3416479)) (node (lf 7895918115861830975622) (lf 56630687899719) (lf 1941613) (lf 126454441230366)) (node (lf 10805829783) (lf 14832771277) (lf 3326211) (lf 128657222615126))) (node (node (lf 92919001325703) (lf 63225610018867) (lf 16711868629) (lf 3342675)) (node (lf 12013707411) (lf 1531963) (lf 1053968771944571042) (lf 12483428410)) (node (lf 32437673631771) (lf 1035945575865450695) (lf 64329148555315) (lf 1876131)) (node (lf 88521357598865) (lf 114912858300615) (lf 3162395) (lf 128658296356966))) (node (node (lf 11476885643) (lf 8929061901273753084066) (lf 12765570287955624935450) (lf 3309923)) (node (lf 17044108140563) (lf 4094124085) (lf 1612345848116068390) (lf 10201096216)) (node (lf 102814874558611) (lf 15638012041) (lf 66528306159669) (lf 126456051843126)) (node (lf 1482915) (lf 14027432081) (lf 3162407) (lf 1482915))) (node (node (lf 43432789794823) (lf 12685058197) (lf 6241869853) (lf 3309933)) (node (lf 87421443301523) (lf 175925887434784) (lf 16712016041) (lf 117658213859356)) (node (lf 121508719730843) (lf 129206509461643) (lf 16712016057) (lf 15435874371)) (node (lf 819747502366670982) (lf 120410819158163) (lf 3506487) (lf 819747502366670982))))) (node (node (node (node (lf 155659) (lf 15637881001) (lf 133605361344659) (lf 3473723)) (node (lf 113809185431691) (lf 31339772698647) (lf 761885) (lf 3277173)) (node (lf 118208171548823) (lf 630857) (lf 1630362445917470794) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 1053962173398212746) (lf 208914994790460) (lf 119860592590926))) (node (node (lf 4765048839) (lf 15906218155) (lf 16443416725) (lf 3244363)) (node (lf 936836693155233928) (lf 3825639449) (lf 193520355475536) (lf 3408255)) (node (lf 84122774184073) (lf 98530627489893313900199942) (lf 130307900154029) (lf 12215148598)) (node (lf 720663361889681550) (lf 15906480269) (lf 3547567) (lf 126458467762266))) (node (node (lf 1812062219) (lf 63225878437907) (lf 16711852185) (lf 3359067)) (node (lf 12013756563) (lf 1414163272302936090) (lf 893029) (lf 1179749)) (node (lf 32437673615371) (lf 5436416071) (lf 1666395641519685682) (lf 16241279011)) (node (lf 319523) (lf 114363102445710) (lf 3408159) (lf 319523))) (node (node (lf 86321394720907) (lf 3825639475) (lf 120960977617098) (lf 3506535)) (node (lf 47832447000599) (lf 103916399665309) (lf 127558852591782) (lf 15369175064)) (node (lf 120407194820755) (lf 58829174300683) (lf 136905641320661) (lf 113262180548666)) (node (lf 1876149) (lf 63228026200147) (lf 3359023) (lf 1876149)))) (node (node (node (lf 1335431) (lf 3959775243) (lf 1744981) (lf 3375425)) (node (lf 113810124955787) (lf 1396146674501730326) (lf 121510263619740) (lf 3424633)) (node (lf 118208171532435) (lf 1745097) (lf 130307900334283) (lf 102265185058846)) (node (lf 18144022454287) (lf 6241787981) (lf 3162371) (lf 128656685744206))) (node (node (lf 11208351879) (lf 1062952877763674252) (lf 1540282755446358038) (lf 3457359)) (node (lf 1812127763) (lf 101717107974297) (lf 193520221159456) (lf 3539327)) (node (lf 10268876937) (lf 113812943986823) (lf 1933544) (lf 13825064995)) (node (lf 2214846489) (lf 44535523139599) (lf 3162391) (lf 15435874405))) (node (node (lf 5033385995) (lf 133602945179827) (lf 136353670561944) (lf 3375457)) (node (lf 46732801187861) (lf 12550758555) (lf 1941733) (lf 16644178040)) (node (lf 50031738707979) (lf 1646791) (lf 134156727894194) (lf 102266795671606)) (node (lf 1368227) (lf 5436465225) (lf 3522847) (lf 1368227))) (node (node (lf 112710479126669) (lf 7852204085) (lf 120410617757850) (lf 3309929)) (node (lf 30238650327047) (lf 1532063) (lf 1621353597059760200) (lf 136349643374616)) (node (lf 120409073868939) (lf 129206509478091) (lf 1117027413064843444) (lf 126456320278586)) (node (lf 6912663591) (lf 63228026183699) (lf 3277107) (lf 6912663591)))) (node (node (node (lf 89070240874630) (lf 10994736881380117200906) (lf 1745107) (lf 3522881)) (node (lf 927828394254614662) (lf 100617327796375) (lf 778271) (lf 3219847)) (node (lf 118209782210711) (lf 1630279) (lf 129758144512170) (lf 119857371365406)) (node (lf 10551960966121102950414) (lf 14832738507) (lf 3260675) (lf 14362124374))) (node (node (lf 13356032135) (lf 166029074677774) (lf 14430036119) (lf 3162451)) (node (lf 5570256915) (lf 136901614280857) (lf 106994141352965631956762658) (lf 1179683)) (node (lf 1269787) (lf 118211393151111) (lf 15839592656) (lf 14630469667)) (node (lf 270365) (lf 12322848423588720623630) (lf 3375385) (lf 16242221170))) (node (node (lf 10403045515) (lf 133602945163411) (lf 50033349713947) (lf 3514795)) (node (lf 117108525703317) (lf 4094124085) (lf 56631493189671) (lf 10939990040)) (node (lf 87421711769747) (lf 14027399305) (lf 2007157) (lf 119858981978166)) (node (lf 160535408967714) (lf 14027448521) (lf 3260709) (lf 160535408967714))) (node (node (lf 43432789794827) (lf 12685058227) (lf 761947) (lf 3457387)) (node (lf 84022336846697872777953286) (lf 4094107681) (lf 15638257833) (lf 102265050841116)) (node (lf 1286173) (lf 129206375243915) (lf 206716307144760) (lf 13825065027)) (node (lf 127005875314855) (lf 133605092925651) (lf 3408183) (lf 127005875314855)))) (node (node (node (lf 2617368583) (lf 129205167022219) (lf 1810645) (lf 3293509)) (node (lf 720655664502898824) (lf 66524279136309) (lf 6376054863) (lf 3441021)) (node (lf 7896026202252887867526) (lf 56630687948871) (lf 7315742797) (lf 128653464518686)) (node (lf 10805829775) (lf 15906513101) (lf 3350935) (lf 133055269191766))) (node (node (lf 92919001391241) (lf 63225878454323) (lf 14430150809) (lf 3359063)) (node (lf 14161191059) (lf 33539064487963) (lf 1089997568963535010) (lf 1179715)) (node (lf 50029859676187) (lf 963883583378350214) (lf 64329148424243) (lf 15435874339)) (node (lf 88521223381137) (lf 113813078204559) (lf 3244315) (lf 136354877866086))) (node (node (lf 13624369291) (lf 8929043885775664726162) (lf 12765570287405265141786) (lf 3342691)) (node (lf 30238247673875) (lf 4094124061) (lf 1612345298024710182) (lf 113259898847256)) (node (lf 120407060603027) (lf 1663051) (lf 7852679221) (lf 128655075131446)) (node (lf 1417385) (lf 14027399313) (lf 3211559) (lf 1417385))) (node (node (lf 5301723143) (lf 16443220149) (lf 761941) (lf 3285391)) (node (lf 100615582834835) (lf 581699) (lf 15638012073) (lf 119857237147676)) (node (lf 103914654638221) (lf 129207314768011) (lf 136905574121656) (lf 15704342595)) (node (lf 1035927981128999074) (lf 133604958691475) (lf 3522871) (lf 1035927981128999074))))) (node (node (node (node (lf 9518817198302440800262) (lf 15637749897) (lf 981902380739747986) (lf 3506491)) (node (lf 87420906365063) (lf 30239992635415) (lf 121510733455517) (lf 3342709)) (node (lf 100615582834823) (lf 827477) (lf 1630362445917470762) (lf 10603487262)) (node (lf 8117414155484147122316) (lf 1679437) (lf 208914994659388) (lf 13825253454))) (node (node (lf 11208302727) (lf 12684992653) (lf 1761367) (lf 3293515)) (node (lf 936836693155217544) (lf 8120639541) (lf 193520355475488) (lf 3441023)) (node (lf 10268893321) (lf 98531217785703672605851654) (lf 15906480301) (lf 12482723875)) (node (lf 1318945) (lf 8707854109071898132620) (lf 3383707) (lf 128657491050586))) (node (node (lf 2885804043) (lf 92484965266054652776169490) (lf 16711753881) (lf 3391835)) (node (lf 14161240211) (lf 1414162721943142426) (lf 958565) (lf 15436218470)) (node (lf 50029859659787) (lf 7047028807) (lf 1666395090623021106) (lf 16241680498)) (node (lf 352291) (lf 113813011087502) (lf 3440927) (lf 352291))) (node (node (lf 95117487743115) (lf 4094074931) (lf 990912328639266970) (lf 3539303)) (node (lf 30238650327059) (lf 103916399599773) (lf 127008761233574) (lf 126454038577176)) (node (lf 120407194820747) (lf 99740291179273090748661770) (lf 136905641320629) (lf 117660227125306)) (node (lf 1026919682631073954) (lf 63228026216531) (lf 3457327) (lf 1026919682631073954)))) (node (node (node (lf 1204363) (lf 7181131819) (lf 6241820755) (lf 3408193)) (node (lf 113810124955783) (lf 1396146124410372118) (lf 778331) (lf 3449251)) (node (lf 118209782145171) (lf 1876169) (lf 130307900334251) (lf 10603749406)) (node (lf 17044242358287) (lf 7315529805) (lf 3187075) (lf 133054732320846))) (node (node (lf 13355835527) (lf 352295) (lf 1540282755446259734) (lf 3490127)) (node (lf 3422740499) (lf 136901614297269) (lf 1859683) (lf 10201727000)) (node (lf 12416393365) (lf 127008023060679) (lf 15839592656) (lf 13825761358)) (node (lf 270367) (lf 44535523106831) (lf 3211543) (lf 15436914790))) (node (node (lf 9597722763) (lf 133603213615283) (lf 1794139) (lf 3408225)) (node (lf 86321931657363) (lf 102816351084699) (lf 2007269) (lf 85772107743256)) (node (lf 85231410240267290920763402) (lf 15638012103) (lf 134156727763122) (lf 12214362166)) (node (lf 1400995) (lf 1513254010252525640) (lf 3178789) (lf 1400995))) (node (node (lf 112711552966797) (lf 4094074901) (lf 1810525) (lf 3342697)) (node (lf 47830836371463) (lf 1499295) (lf 1621361843598295112) (lf 86871887822876)) (node (lf 6862900449933387776138) (lf 113813212455051) (lf 2039929) (lf 128655343566906)) (node (lf 6912532487) (lf 102157552558725185994768402) (lf 3309875) (lf 6912532487)))) (node (node (node (lf 1105927) (lf 102815948431499) (lf 14832804051) (lf 3547567)) (node (lf 79724190736521) (lf 828762948696850582) (lf 6376087639) (lf 3375485)) (node (lf 118209782145159) (lf 47834058006599) (lf 129758144315562) (lf 10604027934)) (node (lf 10551960965571011592206) (lf 15906480331) (lf 3285391) (lf 15369683030))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 118211661586583) (lf 3277139)) (node (lf 5570453523) (lf 136901614182553) (lf 106994141370980030466244642) (lf 1335440)) (node (lf 17044376608787) (lf 127007486173319) (lf 1990771) (lf 14631067738)) (node (lf 270361) (lf 12322848423588720590862) (lf 3490073) (lf 16643981413))) (node (node (lf 11476787339) (lf 133603213598867) (lf 12765570287955625001034) (lf 3539297)) (node (lf 954862087250813074) (lf 4094124061) (lf 1612345848116297798) (lf 100065759117336)) (node (lf 87421711769739) (lf 1908937) (lf 8121131123) (lf 12214640694)) (node (lf 1384611) (lf 114912858284177) (lf 3309861) (lf 1384611))) (node (node (lf 5301723147) (lf 16443154611) (lf 6241869853) (lf 3539307)) (node (lf 84023517438318590189256710) (lf 499745) (lf 136904835915945) (lf 10469531676)) (node (lf 85837127663781805736230924) (lf 129207314800843) (lf 206716307046456) (lf 14362001475)) (node (lf 127004935774343) (lf 118211795902611) (lf 3424567) (lf 127004935774343)))) (node (node (node (lf 4764852231) (lf 837764100167843978) (lf 2007253) (lf 3342661)) (node (lf 7674566190327676371080) (lf 3825655833) (lf 6376054815) (lf 3506557)) (node (lf 1253401) (lf 47834057990151) (lf 1639370194860933196) (lf 133051511095326)) (node (lf 10671579287) (lf 14027432077) (lf 3449251) (lf 136353804124246))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 16711868617) (lf 3424599)) (node (lf 10403111059) (lf 32439015923739) (lf 1089999767986790562) (lf 13825605710)) (node (lf 50031738724379) (lf 1035941177416278150) (lf 63228563054643) (lf 15436374118)) (node (lf 88521290514584) (lf 114363102478534) (lf 3293467) (lf 133056611369066))) (node (node (lf 13624500363) (lf 8929061900174174208146) (lf 121510733439179) (lf 3359079)) (node (lf 17044108140551) (lf 4094074909) (lf 128108608643271) (lf 117657945423896)) (node (lf 102814874558603) (lf 50033081294923) (lf 8121131093) (lf 133053121708086)) (node (lf 1482921) (lf 1728595) (lf 3309863) (lf 1482921))) (node (node (lf 5301854223) (lf 1499191) (lf 6241820701) (lf 3482023)) (node (lf 118207768879251) (lf 614467) (lf 9150634525732254580904) (lf 126454307012636)) (node (lf 6936696433977169445004) (lf 981897982156300426) (lf 7852630109) (lf 16241279043)) (node (lf 1035920284480454790) (lf 133605361377491) (lf 3211577) (lf 1035920284480454790))))) (node (node (node (node (lf 1138823) (lf 1044936279962468488) (lf 1089988771796639890) (lf 3522875)) (node (lf 113809185431687) (lf 1396146674501828646) (lf 121510733389981) (lf 3252619)) (node (lf 118207768879239) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 10940039198)) (node (lf 8117414157133615890572) (lf 5436448843) (lf 208914457788476) (lf 15369617486))) (node (node (lf 13355786375) (lf 15906349229) (lf 47834326425623) (lf 3342667)) (node (lf 1204243) (lf 8120639513) (lf 1585318752055590944) (lf 3473791)) (node (lf 12416393367) (lf 118211393167559) (lf 1067481769849749676) (lf 12483584058)) (node (lf 2214846493) (lf 1695823) (lf 3178765) (lf 133055537627226))) (node (node (lf 5033287691) (lf 92487031301390908245950482) (lf 136353804878024) (lf 3490139)) (node (lf 14161436819) (lf 12550824107) (lf 1876195) (lf 15704653930)) (node (lf 50031738740763) (lf 7047094345) (lf 134706483585203) (lf 16643981347)) (node (lf 417827) (lf 1712209) (lf 3473695) (lf 417827))) (node (node (lf 112709673787531) (lf 7852171315) (lf 120960977617050) (lf 3178857)) (node (lf 47830836371475) (lf 103916332548268) (lf 1908841) (lf 128653061865496)) (node (lf 120409073901723) (lf 99740291233316286277107722) (lf 134706483601589) (lf 119859250413626)) (node (lf 1368103) (lf 50033618214931) (lf 3522863) (lf 1368103)))) (node (node (node (lf 1335435) (lf 7181000715) (lf 7852433491) (lf 3440961)) (node (lf 711647915559436422) (lf 12416639155) (lf 778327) (lf 3539321)) (node (lf 100615985488007) (lf 1745101) (lf 130307900137643) (lf 113260301500446)) (node (lf 10551960966121102983190) (lf 7315628109) (lf 3195139) (lf 136353267253326))) (node (node (lf 11208417415) (lf 352271) (lf 12617996332616565440534) (lf 3539279)) (node (lf 5570224147) (lf 101717107875993) (lf 63229100089443) (lf 10470162460)) (node (lf 10805780617) (lf 127007083520135) (lf 1933520) (lf 14362001443)) (node (lf 2214830105) (lf 43435743043599) (lf 3277079) (lf 15704342629))) (node (node (lf 10403029131) (lf 133602810945683) (lf 51133398278219) (lf 3440993)) (node (lf 117108525670547) (lf 846779546229620890) (lf 1892455) (lf 86871619387416)) (node (lf 85232590831888008332066826) (lf 1712329) (lf 1099011914909499570) (lf 113261912113206)) (node (lf 1466531) (lf 14027448525) (lf 3195173) (lf 1466531))) (node (node (lf 1171471) (lf 7852236853) (lf 6241869909) (lf 3359083)) (node (lf 47832447049751) (lf 12483739806) (lf 16712016103) (lf 10940022812)) (node (lf 8043618171440365453450) (lf 129207314784459) (lf 206716307144808) (lf 133053390143546)) (node (lf 10847144912192639614982) (lf 102158438020455122562727954) (lf 3326259) (lf 10847144912192639614982)))) (node (node (node (lf 1006706695) (lf 129205167038635) (lf 16443416787) (lf 3178821)) (node (lf 114908697059469) (lf 1515577) (lf 6376087631) (lf 3391869)) (node (lf 6715326495144419672198) (lf 56630151028807) (lf 129207784521898) (lf 15369224222)) (node (lf 10805829787) (lf 13758980237) (lf 3293443) (lf 126458199326806))) (node (node (lf 84122371432583) (lf 32439284441139) (lf 118211594469526) (lf 3293523)) (node (lf 10403094675) (lf 833265998702641304) (lf 133606435250403) (lf 12214992950)) (node (lf 17044376608779) (lf 127008023044231) (lf 64329148555347) (lf 1335397)) (node (lf 88521357631633) (lf 12322848423038629232654) (lf 3522841) (lf 16644874360))) (node (node (lf 13624270987) (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 3162467)) (node (lf 1237015) (lf 499771) (lf 1612345848116297766) (lf 102264782405656)) (node (lf 120407194837147) (lf 1646729) (lf 66528306159701) (lf 15369420854)) (node (lf 1417379) (lf 14027448465) (lf 3326245) (lf 1417379))) (node (node (lf 2080497671) (lf 12685090997) (lf 6241869909) (lf 3244397)) (node (lf 84023517546404981246148614) (lf 466977) (lf 16712016073) (lf 113260167282716)) (node (lf 86322065875085) (lf 120410416439435) (lf 16712114409) (lf 14630469699)) (node (lf 127005875298439) (lf 133605361361107) (lf 3473719) (lf 127005875298439)))) (node (node (node (lf 2617434119) (lf 12684992683) (lf 1745045) (lf 3211591)) (node (lf 936828446616682632) (lf 8120639543) (lf 6375989279) (lf 3359103)) (node (lf 10330428900450345598996) (lf 56630151012359) (lf 15906726093) (lf 136350046027806)) (node (lf 10671579279) (lf 15906611405) (lf 3482023) (lf 14630559834))) (node (node (lf 900812294652502150) (lf 63225878470707) (lf 14430052505) (lf 3490135)) (node (lf 12013723795) (lf 1414163272303001642) (lf 827491) (lf 14362476630)) (node (lf 32437673615379) (lf 1035945575462789254) (lf 1666395641519816786) (lf 15704342563)) (node (lf 88521290481808) (lf 936862535504150670) (lf 3490077) (lf 136355146301546))) (node (node (lf 7453250302387237781643) (lf 8929061901273685835922) (lf 121510733373595) (lf 3424615)) (node (lf 30238650343447) (lf 499765) (lf 127558852821190) (lf 119856968712216)) (node (lf 120407060603019) (lf 58829979639883) (lf 8121131061) (lf 136351656640566)) (node (lf 1482925) (lf 50033618231379) (lf 3162411) (lf 1482925))) (node (node (lf 9961593097067773902854) (lf 31339772796967) (lf 761933) (lf 3391859)) (node (lf 87421443301511) (lf 680003) (lf 1925227) (lf 128653330300956)) (node (lf 8117288054694580748428) (lf 1053955576194228362) (lf 7852630077) (lf 16643981379)) (node (lf 11342766217) (lf 120410953375891) (lf 3359035) (lf 11342766217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13523e1c4910761 0x135a3e2c2fb0602 0xc423e3c1c30392 0xd241e047c9869e) (w 0x1a8432e47cb878a 0x170635085c08cbb 0xf441e047cd8c16 0x184e2d186128f9f)) (q (w 0x183c3e8c68d0d15 0x1f5625b84de8fa7 0x178a3ebc43f0621 0x1a3432745e38d42) (w 0x15cc254868b8d16 0x6b424984a88fb3 0x1f762e0864a8fb7 0x16843efc6a90b11))) (q (q (w 0x1f8e0c987e18b92 0x1f962d2869f0b11 0x1a8434447e78d12 0x192c350869e8fd3) (w 0x1fae254869f8b12 0x192c2ffc6a10bfd 0x186c32485d48fdb 0x15ca3f7c30703a6)) (q (w 0x167c33047f18fce 0x15c23fac4db0fe7 0x1fa42f847f78d12 0x1fe61ba84628fd3) (w 0xf0c3e4c3910f91 0xf441ea83108ff7 0x1ffe1b683108ffb 0x1aaa2e5c5a30b95)))) (q (q (q (w 0xf0a400c5890b46 0x123c3c848038626 0x51c0c84805891a 0x1fee3fd83c4900f) (w 0x202624684930e25 0x202e0e782550025 0x17342f4c6910bd1 0xa1a406c1d3048e)) (q (w 0xe6c295480f853e 0xf3c18848118a62 0x95a409c349067a 0x17fc305427184e2) (w 0xb5c17c82bf102b 0x104c3e44817835a 0x1a5c34c864c9033 0x207639880129037))) (q (q (w 0x194240fc2af0261 0x208e30888218ca6 0x18b2315c67d0c55 0x16742fa462d8ca6) (w 0x56c0af80128b3b 0x190e35086428beb 0x168430248258c96 0x20a634c8600904f)) (q (w 0x1d9a413c8270c8d 0x4a2fac7270bea 0x5640ae87358e6a 0x4a2fac5f502c2) (w 0x54c0aa87278e4e 0x20b619883bc9057 0x17ea352c6a50b11 0x10ec3eb48019002))))) (q (q (q (q (w 0x20be2cf85e48faf 0x20c6387849d0f01 0x20c424f849b0e21 0x1ce639c80129063) (w 0x17c23d0c48d0f41 0x1f4c2b948338d42 0x20de419860a906b 0x8d416048398516)) (q (w 0xa2c2d085f89077 0x1a3431e483d8b92 0x18ea41fc5c50c7b 0x1c8c009463b8d42) (w 0x179433e86a68e47 0x168c2f345e58b12 0x210614f879c8bcf 0x1a6434b48438ea2))) (q (q (w 0x16862d085c8908b 0x74c2fe86930b9d 0x9242ca85ea8b93 0x1cc40f245958ba6) (w 0x185c18345fd8f2a 0x74c2cd85d68e63 0x175e06084668b37 0x1d92423c4350789)) (q (w 0x12dc2894849891e 0x192c35086289097 0x191634c86448c53 0x1e5a426c62b0b8d) (w 0xddc231484f89de 0x214e1f287a290a3 0xaa63da85c90551 0x1c422e4c72d0025)))) (q (q (q (w 0x1c62396c48f0926 0x12bc38d48558926 0x2166249871d10af 0x1c1a42dc4930e2d) (w 0x13342a4485d8926 0x72c0fe485f898e 0x2186100853083fb 0x15ea354c6530d51)) (q (w 0x14c2431c4c9099a 0x219e1a7886586aa 0x21a602d85150979 0xf0a337c6a10cdd) (w 0x83416146a1866a 0x1a34340486b85b6 0x11ac1c9837e8d03 0x224360486d88ce))) (q (q (w 0x1244246878310df 0x19fc34c85f290e3 0x12ae34584aa90e7 0x149a43ac3c70785) (w 0x205416048778996 0x1a442c5481585f2 0x74c00285cd10f3 0x1ae243ec20f10f7)) (q (w 0x21fe3b1870b0112 0x19fa440c5550e3d 0x21cc144467f8d32 0x83411948738a82) (w 0x22161ad85029107 0x162e2c6858b0009 0xa222c6c349067d 0x1a2411a85a50be2)))))) (q (q (q (q (q (w 0x17c601883c28b4b 0xf02443c5550a85 0xbe22c6c3c50b1a 0xa7c375488985a2) (w 0x72c0fd488b853a 0x2236106877083f7 0x1d3a447c4910f19 0x12443c748918922)) (q (w 0x22560b384669127 0x225e24684910f05 0x181a44cc3d30621 0x14642c345a38b46) (w 0x226e2aa85848c0f 0x227624182db0b09 0x15ca44fc29d0db9 0x12ae25588a18542))) (q (q (w 0x12ea451c1eb09b5 0x17da25dc1d1098e 0x16c28b459f8b3e 0xdd41e248a580b2) (w 0x15402b8516914f 0x22ae24787809153 0x22b6248880506ea 0x22be24884930e1d)) (q (w 0x2052458c80906ea 0x22ce11f881585aa 0x1c2245ac4930d9d 0x8fc2a248b78926) (w 0x22ae24888aa9173 0x22ee0b483ff08d5 0xa2242ec85d0025 0x119a41bc2f9106e)))) (q (q (q (w 0x124c38d48bd82d2 0x19ce33e8672917f 0x167c330467d8c06 0xb022cfc4db050e) (w 0x19f41614661847e 0x19c233ec20d0a0e 0x14242f986718d32 0x230e24885c89183)) (q (w 0x1afa462c3d30785 0x168c15f48c78372 0x232e24687669193 0x1e22466c48d0f45) (w 0x1a4431948cf8922 0x234627384d48c67 0xcf2469c37508d5 0x11aa46ac4370696))) (q (q (w 0x1a3432f48d787fa 0x1a3619883c48cbf 0x10da46cc0530781 0xc4246dc02f0066) (w 0xe641a788dd8836 0x238619383bc91bf 0x10da471c39308cd 0x106c23348e58666)) (q (w 0xc42474c31111cf 0x105418848eb8696 0x23be339850691db 0x185a369c6d30025) (w 0x185e183800510f2 0x21e611b823d10f5 0x152a0eac1d50025 0x131c25c48f1895a))))) (q (q (q (q (w 0x23ce21085488973 0xef247ac3f708ce 0xd2c21b48f786ea 0x16562ca81d291f3) (w 0x1fc2471c8e308d5 0x1a7c25248fb8aaa 0x23fe32286a291fb 0x11cc480c58908aa)) (q (w 0xd8430b4903891a 0xd24271490586ba 0x12dc2a4490786a2 0x118c02d837e9213) (w 0xb8417c490b88ce 0x20d641a82f8921b 0x14c2293c39f0a4d 0xf7c30b490f89de))) (q (q (w 0x1a9c2c4491187ce 0x244e27385308d4f 0xc4248ac2a70aea 0x245e433852b0a4a) (w 0x10da48cc7dd0951 0x11cc22c491b8662 0x236602d88d8923b 0x189a351c6a30b11)) (q (w 0x141b285990c12 0x2006400828886cb 0x247e25486290761 0x63a3f0c7e1031d) (w 0x13cc27049199232 0x248e1e584a89243 0x18fa492c46d11f9 0x10b4354c5890d52)))) (q (q (q (w 0x24a624188fc924f 0x1a5c34cc6990d45 0x23f2495c5810d2f 0x1874183492d88e6) (w 0x7940fa89208c3b 0x18fe329863e83eb 0x202a490c0ef124d 0x168c35549278436)) (q (w 0x2432162c589058a 0x17ea497c6550c26 0x6d447e45fb8c2a 0xf0401683bc9263) (w 0xccc01483c49267 0x1a742c3493591ca 0x118a328c6510ca6 0x24cc19f469d8836))) (q (q (w 0x3bc0c74937877a 0x24ee35484289273 0x24f6327863d0855 0x24fe27a81f309c1) (w 0x25062b2824b0a95 0xcea4a1c4130809 0x137c4a2c4e10066 0x252619a84e4928f)) (q (w 0xb0c300c6990c01 0x252e01583c28d33 0x15324a6c36b126d 0x11624a7c5650496) (w 0x186c1834951828e 0x154413a856a8c37 0x13b426a49538a92 0x255e1e7852e92ab))))))) (q (q (q (q (q (q (w 0x11aa323c6530c8d 0x1804160495982d6 0x24be49784a48c03 0x144c288805d06f9) (w 0x1a7e34f84a692b7 0x23fe2c488ff08ad 0x12e24aec4ef0a51 0x73c12e44b983a2)) (q (w 0x7e60e581f884bb 0x12f22b4c4cd0ad1 0x73c12d44bd83a2 0x8760e6821c84b7) (w 0x96212fc1cf04bd 0x73c12b4259839e 0x1336266856a84af 0x9c227ec4c909f9))) (q (q (w 0x13042754271839e 0xd9e17e836689d7 0x13b2109c1c50425 0x13142b044ed8982) (w 0x9260e382488ac3 0x912123c1c7048d 0x130c28e4245838e 0xfbe17f83ee8a3b)) (q (w 0x7ba1f6c2ff07d9 0xbec19241ef8386 0xc8e17d8322864b 0x12c2259c1c90965) (w 0x72425a44b18392 0x15ae246891c896b 0xaa2406c1c71019 0xbf41b242a98e8e)))) (q (q (q (w 0x21a60e8886886cb 0x21f2438c8711011 0xbf4482487d838a 0x2476248891e920b) (w 0x244248fc48d1259 0x124c48c491185fe 0x7d600581f49233 0x122cbc5970009)) (q (w 0x163c00245998b32 0x16462c880048b1f 0x74a002c5930009 0x173c0e945938b9a) (w 0x173e2e881d28b9b 0x74a2e8c5d303a5 0x186418341d38baa 0x16263558588860f))) (q (q (w 0x16fa2dac6530b69 0x18542db45bf8ca6 0x174e34886568b6f 0x16e22d5c6910b55) (w 0x1a442ec45b98d22 0x176634885de8bab 0x17322c7c6930b1d 0x1a1c2c845cd8d26)) (q (w 0x173e34385ce8b23 0x122efc67b0c61 0x19ec2e840058cf6 0xc1e33d83068ba3) (w 0x16f22d8c6490b61 0x192431245bd8c92 0x186632486368c2b 0x186a2cbc6490b2d))))) (q (q (q (q (w 0x18242f7461b8c92 0x166630485988bdf 0x4a0e5c1cb0025 0x74400941d983b2) (w 0x7060e0801283a3 0x4a0e6c1cd0025 0x75c00941cf839e 0x1826394801283af)) (q (w 0x4a312c7370025 0x1cf400946318e0e 0x19263a280128c6f 0x4a329c6ef0025) (w 0x1d0400946578e92 0x4e35a80128cf7 0x792005c00b03c9 0x440f2400f801e))) (q (q (w 0x79618084b28023 0x12d2258c3010961 0x12fc0f244b38602 0x12c625f84b083cb) (w 0x12f2259c4bf0965 0x127449c44b5898e 0x1a1e02c8868897b 0x7d2348c49d1241)) (q (w 0xc4c1de41f58996 0x1aae0fb82568d27 0x31c0e783370809 0x76c27e85308d6b) (w 0x2c0e746ef90ee 0xb5417c4707801e 0x1cde1cf852e8e53 0x182a39ec4e90fdd)))) (q (q (q (w 0x165c2f647418fca 0x1d2616b82c08e8b 0xa22434c369126d 0x105447949218bf6) (w 0x152c20b855091e7 0xedc4268190882f 0xef402b8380925b 0x39c2cc49398786)) (q (w 0x15324afc19301da 0x8d4478496187ba 0x258e19b843691e3 0x16121f5c3eb1209) (w 0x1d0417c49658d2e 0x1f363e682f892cf 0x10aa4b4c53b0b09 0x186c33c496b81c6))) (q (q (w 0x19a427546798a3a 0xdd4234496d8b9a 0x25c6016843692df 0xbe2480c35f1201) (w 0x19dc28e4973836a 0x19de27884de8a3b 0xd242944975865a 0xd442954977869a)) (q (w 0x12dc4a943518a5e 0x10b400c83b692f3 0x12dc288431d863a 0xe2c1c483b092f7) (w 0x11c00c859892fb 0xfba4bfc3b50762 0x2606214842d015e 0x2bc1f7897f0c71)))))) (q (q (q (q (q (w 0x11a24bfc429085a 0x55c233498382ae 0x261e275856e930b 0xfb24c4c2810489) (w 0x262e2a0853f016a 0x263628f836f0a21 0x258a4c7c3970139 0x166c3364963822a)) (q (w 0x161440d84a49323 0x26560af88d69327 0x152a4cbc03b040d 0xd3427049998aa6) (w 0x24f4252499b89ca 0x267606680c8927b 0x267e23480c5080d 0x119c2a681331075))) (q (q (w 0x268e1a587d49343 0x26961be800d0809 0x10a2299c5190a65 0xf7421449a78636) (w 0x14ce27385329353 0x11a24d5c4f10a61 0x12b44cc49ad86b6 0x26be22183109333)) (q (w 0x26c624384850621 0x161414b85530af5 0x1934309884505f2 0x243c1e384a70caa) (w 0x15f428149b389de 0xb6c32884a6936b 0xcc0fc46518906 0x14a24dbc4e109be)))) (q (q (q (w 0x10ba4dcc51f07b2 0x14424ddc3e901ce 0x13dc18849bd8a3e 0x10f421c8310937f) (w 0x148c02c821c9383 0x251a291c5110a2e 0x26ba4e1c4df0696 0x267c23149af888a)) (q (w 0x271616b82f8933f 0x262a4e3c15b08cd 0x255418d83a9136a 0x1a94340853e936b) (w 0x272e27384d89393 0x14c21f1c3e307d5 0xf944d343eb878e 0x100c2a846a98d52))) (q (q (w 0x26ce16b89b2934f 0x118a4d5c34f1355 0xc424e6c39f072a 0x1a404d49cf8732) (w 0x274e2e9859293a3 0x10a422a835b0d25 0xc42349c63b0c86 0xcc426f49d58a3e)) (q (w 0xef41a5893693af 0x276e20987f893b3 0xd9431083030649 0x8402580ab0b32) (w 0x10ac214845508ae 0xd96111821c864b 0x18860c8813712bd 0x15024eec9b108d1))))) (q (q (q (q (w 0xc924efc55b0472 0x1541e0432587ca 0x276e20d89da80ab 0x118a4dec36b1379) (w 0x1a2c25249e18772 0x278e07781928d17 0x2032349c3e50d25 0xac0fc49e584c6)) (q (w 0x27a61c988dc93cf 0x15224f5c3790781 0x27be1f989ed8ac6 0x27c6201816908d5) (w 0x14a23e7c36b0f9d 0xf3c277882d072a 0x27d61b583bc93e7 0xf3c44c49f7879e))) (q (q (w 0x27e627b85309133 0x23824fdc31107a6 0xc244a648e187a6 0x27f61fb8548929b) (w 0x27fe184830f088d 0x24e2500c355088d 0xe543774a03864e 0x154c2a646ef8a5e)) (q (w 0x23b61c988ec940b 0xc923f3c7e70ae9 0x1294325863b0c86 0x18ee2f58244864b) (w 0xf0c189891309a9 0x10dc1dd8464940f 0xf4c4ed83109413 0xfe42334a0b879e)))) (q (q (q (w 0x8461088508941b 0x138a4a4c1f71291 0x100c4e34a0f83ee 0x7dc19a84e2938f) (w 0x102620984089423 0x284e06280bd1235 0xef250ac39b0621 0xf942154a17872a)) (q (w 0x286e0a981a29433 0x20d250ec3e50851 0x209c16148358aaa 0xc441cf8528904f) (w 0x28862bb8528943f 0x15ec2b4c41d0ad1 0x289609e84569447 0x289e01780c10395))) (q (q (w 0x24ba514c1530e45 0x15343ae492f8906 0x10dc1dd846a9457 0xa9c3af4a2d87fe) (w 0x28c625b8516945f 0x28ce1e283d10701 0xf1251ac2db0b0d 0x28de472833308c2)) (q (w 0x239419984130ff5 0x28a60aa8a289473 0x28ae2a985551455 0x20c51dc3d70781) (w 0x28fe058880c947b 0x290609f81430b31 0x290e15282df05f1 0xb7c17c826b0b09)))))))) (q (q (q (q (q (q (q (w 0x5040a28596948b 0xb4c15182f8948f 0x4400787229493 0x1522525c00b0eae) (w 0x12dc526c41d0826 0x294626e8528949f 0x294e23480c508c5 0xeda41ac2d71069)) (q (w 0x209422a4a5586b6 0x1d5c5254825894a 0x295e1aa83109497 0x296625b8a4f1386) (w 0x296e391880b134d 0x297612685650a95 0x297e09981b11165 0x239406b888110e5))) (q (q (w 0x297c376815b10ba 0xa842308377047e 0x1f5c45a89c10e3e 0x1cb440488af06d2) (w 0x22fc257849310b6 0x21d425548739162 0x6c438f88810906 0x217419988e50052)) (q (w 0x1c2c0b088bd0dda 0x118422f837710e6 0xda43eb88b51382 0x216c3968809115e) (w 0x35c49044ab8926 0x217445088e50d1e 0x152411a80c30aa6 0x12e4255871d0aa2)))) (q (q (q (w 0x11841bb88b1099e 0x22d44e0871f0542 0x202445783690fae 0x12ae249885b0e5a) (w 0x10742ba85a50a99 0x138c3fd84b509ce 0x217446d802909ca 0x246c509833101ae)) (q (w 0x22d415084ab0e32 0x11844e087d70e3e 0x216c458836906ee 0x124c40488af0e5a) (w 0x10dc46f89e08543 0xc441f8869c8957 0x169642d872d1012 0xa8442e8115116d))) (q (q (w 0xddc46f8467017a 0xfc445784ab0b4a 0x2024396885b0622 0xa8645783d107aa) (w 0xf021eac2db0dd9 0x12ae15088af0106 0x16961998087077d 0x14b234ec46b1011)) (q (w 0x216426a887389ce 0x12e430185510fe6 0x215642a84ff10d6 0x154c2ff86951139) (w 0x12ec104854d0586 0x215445f85230a2a 0x118c20d8311073e 0x56c38586ed05b6))))) (q (q (q (q (w 0x1a7409981690186 0xffc1de8313064e 0x22bc416880910b6 0x2172291c72d0542) (w 0x1cb42d285230956 0xf0a255c2a1115e 0x1bba291c333010e 0xc9c45883311382)) (q (w 0xa8442d83690786 0x22bc40484ab0e5a 0x21941b488e88d3b 0xeec21b885b017a) (w 0x148c42e83ff0d3a 0x12ac1bb872d0542 0xa8635888af1012 0xf1446f805308c9))) (q (q (w 0xef21ddc377077a 0x124c15044ab87a6 0x1a7611685048543 0x73a396c29d106d) (w 0x10544e74809817e 0x95a41bc46b08d2 0x21562a8854904ea 0xbe240cc8190785)) (q (w 0x20e616a829d1072 0x154242cc3ff11a9 0x9d42a8485b87fa 0x154213ac3fd0a92) (w 0x9d61fe827504ae 0xa840b281631185 0x238c474485d912e 0x444085873490d7)))) (q (q (q (w 0x139410081f8913b 0x21bc3fd48a189be 0x1e84150891b0826 0x22be40288970662) (w 0x74c11e81e90b2d 0x17ec52482890516 0x83428486750c26 0xa741ad83790f4a)) (q (w 0x1041e284ad036a 0x22740d088a10dbe 0x22bc06b81110206 0xbb417587530ece) (w 0x201444b82a10662 0x22be3bb87330f3e 0xf0c458c3d70d81 0x22de22086de916b))) (q (q (w 0xf02437c86f1169 0x204c29788b5872a 0x13f410280a29027 0x13f645885310d82) (w 0x1b041e083970141 0x21c427e89c11162 0x1e84150886f064e 0x13f64578805112e)) (q (w 0x2392437c1b50dbd 0x123427e48718826 0x22be256850889fb 0x1a8245ec23f0e59) (w 0x23e443548bf811a 0x74c10585969187 0x8dc2d188db8586 0x136c2cf8665047a)))))) (q (q (q (q (q (w 0xd94288459f83d6 0x67c15043658a2e 0xa8404286bc8ccb 0x110436d48e98922) (w 0x20435e48939126 0x23a446183ff0b92 0x1e043c384fd0542 0x684332848f0922)) (q (w 0x42c36946658542 0xcc427248e98dba 0x6860d082a09243 0x4a4e7c4410cad) (w 0xa84045808d0112 0x20dc1de49e18cca 0x1afa524c30906d2 0x13f44f08163145a))) (q (q (w 0xa843328089091e 0x273c36941a18342 0x22ca332c29d053e 0x9d432486650366) (w 0x1c8c393865303a2 0xcdc2cf88ce8ccb 0x9d421b84ad0626 0x54459888f07fa)) (q (w 0x224a2cfc2d51122 0x6cc2cf829d053e 0x1cac44887630dee 0x199451b87850ee6) (w 0x4cc17582ed0922 0x13f40d1816502ae 0x21a22cfc2a10342 0xcd419589af079e)))) (q (q (q (w 0xf141c889ae8ccb 0x210c44f86650786 0x59440e87951156 0x123c3a884fd0346) (w 0x236a332c2a105da 0x8dc11e860b0bfe 0xb54332881505f2 0x212437c80150366)) (q (w 0x1dd43c9881d0ea2 0x55c0b2859f0e5e 0x68c17682eb0266 0x68424784fd0542) (w 0x139433788ae8b3f 0x7ac17c87970c16 0x2124106883905aa 0xd6c0d882a105d6))) (q (q (w 0x13f41e283750f32 0x6c60d0848f1156 0x22f2332c48f113d 0xfdc0c0879b05a2) (w 0x26c418884670832 0x292442481b507a6 0x1be40ab82eb0786 0xc436e86650362)) (q (w 0x13f415080ff005e 0x1e5445580d70342 0xd2441b4031891e 0x5940d8c3c50782) (w 0xc43a8441986ee 0x1e5420c881d021e 0x123c27e82a11156 0x2302018c59f0342))))) (q (q (q (q (w 0x834324828b095e 0xbac3938275053a 0x19ec39181eb03a2 0x13941ad83750c6e) (w 0x10640e581d1078a 0x20e44d88652821f 0x6743938467036a 0x10d431b81eb05d6)) (q (w 0x35c0878331064e 0x1c8c247810311d2 0x43e08884190226 0xddc0b2884708d5) (w 0x106439c810e8833 0x27435e410f8222 0x14420d831106ae 0x11ac23388e311be))) (q (q (w 0x44442e85c90f0e 0x13f40d0810f0922 0x10662cf82a10062 0x1062332c2d70e59) (w 0x199411f888f07fa 0x1b6c1758763036a 0x44c081810f1122 0xa842cf80d70062)) (q (w 0xc60d0849109fa 0xf0c14581e7120d 0xc4433a83290bf6 0x12b425c84210a12) (w 0x1992087c5510a9a 0x834087879b047e 0xa741ad83750f32 0x11ac23388e3036a)))) (q (q (q (w 0x22ac3ca87510dba 0x3e405f80c11092 0x68c17580d70216 0x684018816305da) (w 0xc624784fd0542 0x145a060c3311141 0x7b443d410f86ea 0xc40cb82a08343)) (q (w 0x13f60cc80308833 0x19fc2a1459f8542 0x19d611f82868ccb 0x131c26489d70f59) (w 0x205624687528e5b 0xcc434688191235 0x104c21887fa9033 0x211e1ca852e9073))) (q (q (w 0x206451c88130621 0x1e8441c88f9086e 0x153c24687a69027 0x136c11a823f095a) (w 0x7ac419865d050e 0x153c30589c48a9f 0x10ec21c841d1116 0x20e421b83131026)) (q (w 0xbb440a8031034a 0x206446682eb1196 0x21ea2a7c7a10542 0x153a3d0c301097e) (w 0x66615080310332 0x153e39c88391185 0x1ce626484cb0a51 0xee621b88c30772))))))) (q (q (q (q (q (q (w 0x204e26484cb0a55 0xee423548159472 0x217640981b08773 0xffc2a7889386ee) (w 0x6642cf88150772 0x12443c341998832 0x219439b83108773 0x153e11682be8833)) (q (w 0x182c41985ff050e 0x1bdc14e82d505f2 0x1af40dc81b70db6 0x12443b1823f034a) (w 0x223c176889105d6 0x65c1dc88c307fa 0x66444b82a10062 0x13920ccc2a109fa))) (q (q (w 0x21aa016c02b005a 0x280a1dcc437065a 0xc4227ec309069e 0x66c0cc459f90ce) (w 0x11a20ccc0310542 0x21ae4ac8407082a 0x46e003800d0235 0x201445588ad0361)) (q (w 0x1054203488f8332 0x2104427852a9123 0x141c17c84af0a32 0x17fc339860b0a12) (w 0x8fc0d282bf0c06 0x227a301c79b05ae 0xc40d282f9118e 0x66415082ed0ea2)))) (q (q (q (w 0x207419588c49083 0x154447a84030622 0xafc2848235095a 0x210430585ff0cde) (w 0x223c3cc820d0c06 0x6c41ad836906ee 0xbb43a8819b0f2a 0x22ac0cb82eb1092)) (q (w 0xa840188199100a 0xa84175884905ae 0x1382018c48f0332 0xb6415f419789de) (w 0x219c4ea4199846e 0xa861a6833e8337 0x14a219fc34b067d 0x295c2bd460389ee))) (q (q (w 0x78e12b827103c6 0x132c18887c910c9 0x78c16385130a2e 0x29342a58549018e) (w 0x144c1ca851683c7 0x14441b9821c900b 0xb1c12b81df0a3e 0x152406381e3100a)) (q (w 0x1f435841e38a96 0xc6c1da42c78d7a 0x17962f282329083 0x1bda424c07d0fc5) (w 0x21963b1870f0272 0x144a447c4830949 0x23242c448978a42 0x1922455c2d7113f))))) (q (q (q (q (w 0x22b63d9800f0016 0x1c5c005800f0c61 0x21da459c7170022 0x14ac29888bd8736) (w 0x1a2e34585729183 0xcea462c3350069 0x12dc27248c79336 0x232e25b84e09193)) (q (w 0x79232ec65d09ad 0x2352466c59b0cb6 0x120c37d48cf8802 0x15543c648db88e6) (w 0x273e2578758920f 0x27861b0835d1221 0x22ca4b0c55312c1 0x57c2344a038446))) (q (q (w 0x20c0438630945b 0x137c1a48860946f 0x26221a4c4fb09c2 0x14aa27dc263015a) (w 0xc434f498989de 0x292601887ea8d3f 0x11d447e4a5f878e 0x298602d816c88eb)) (q (w 0x24c2531c6810a89 0x13e429849318062 0x1d06018874094cb 0xc42533c35f08b1) (w 0x5842334a6987b6 0x31c4e0894294d7 0x29b628583950a96 0x1c4a537c20d0a09)))) (q (q (q (w 0xd544d14a7188e6 0x95c00683649347 0xc449d4a7383e6 0x293c4de831094eb) (w 0x29de19484b70e2e 0x29e637682d10309 0x22cc2798a7309c1 0x25ec28b8223124e)) (q (w 0x17410e4a73896e 0xdf4187895294f7 0x26dc1a6833b0772 0x30c05f8a7b03b6) (w 0x1c5c00480c704a6 0x29f602e8a77096e 0x14ba53fc1db0439 0x174287837d0722))) (q (q (w 0x6141ea4a8194ee 0xb144148133057e 0x22cc110821f0d46 0x15242b3842314fe) (w 0xdbc18888f307ee 0xcdc19788311502 0x1c5c3858a7d0c62 0x1741048a77096e)) (q (w 0x23d418843d5846a 0x20c625b871706de 0xdf418786b512a5 0x202c166832f1062) (w 0x29dc25b871707aa 0x2420242cd80ba 0x100431843d58676 0xdbc1ea46b5866e)))))) (q (q (q (q (q (w 0x100c31848318622 0x20c4184832f12b6 0xb342a884170d6a 0x12dc38b850f00ba) (w 0xdec31842cd94ee 0x254c4d2c9a50806 0x1c5c185832d065e 0x12dc166880514ee)) (q (w 0x2fc1dc833a94fb 0x7d21dcc0090186 0x159c1dc8631112e 0x29dc1bd83f70a92) (w 0x29f418884170a26 0x12dc38b82cd100a 0x160c23c8a788773 0x108c3f286950b02))) (q (q (w 0xcec1f985490aa6 0x125c003805100b6 0x23cc1dc871306fa 0x201428c8a7d0622) (w 0x12dc38b82cd0a26 0x29ca166ca770e1e 0x105c1f985490ace 0x10c44a943b9896e)) (q (w 0x1c5c003833b0772 0x108e25b82cd14ee 0xcdc35a83b912a5 0xee616684b70e2e) (w 0x293c25b83d512a5 0x29dc38b84230772 0x15242b381f487ab 0x263418841f587ee)))) (q (q (q (w 0x29dc38b833b03ea 0xb3428b897b0446 0xee20fac3d5096e 0xf540fa88d700b2) (w 0xd2c25b82cd0a2e 0x25ec27a8a0283eb 0xc444188947100a 0x12dc38b86b50696)) (q (w 0x7d42b2856314ee 0xcc493821c859b 0x12dc45984f509c2 0x94c31843b983ea) (w 0x15dc27089b70066 0xc4440283b903b6 0x7d42b285630e2e 0xb341a584b70aa2))) (q (q (w 0xd945278830859b 0x78a1dcc4b70a92 0x18c419783b904a2 0x15242a586b5018e) (w 0x29dc25b8717059a 0x29b42a4425183ea 0x144c28b837b0e2e 0x12dc0fa82510432)) (q (w 0xb342b188ea859b 0x24fc4598219100a 0x7d412887170496 0x201447542cd896e) (w 0x158c2b28257124e 0x3400384b70e2e 0x78c16681f504a2 0x7d60fa84b7059a))))) (q (q (q (q (w 0x2014188832d1349 0x1c53b87170a2e 0x7d420b855104a2 0x66c4bd42cd896e) (w 0x7d420b82cd00ba 0x7d625b871704a2 0x94628f84f10621 0x2284459824b082e)) (q (w 0x1c02e821912f6 0x12dc27282010e2e 0x872125c1f50faa 0x93410e42cd94ba) (w 0xba410e432d8a96 0xee60568594865f 0x17ec1eac28b050e 0x1c1414f85710d1e))) (q (q (w 0x14d410e82b90e2a 0x9840f387d509ce 0xcbc384871f0aa6 0x92c0ef82cd065a) (w 0xb3625b81f509ca 0x31c196c6ab0c61 0x105c2bb84cc865f 0x85c125832f0a96)) (q (w 0x139410082cd1166 0xcbe0fa87d5096e 0xcb400482531141 0xcbc2a8432d89ca) (w 0xb344598217065a 0x12dc27282010496 0x942125c1f50faa 0x7d43ea8717149e)))) (q (q (q (w 0x7d625b824b0a26 0x1a9a125c3750781 0x1c72128c4af0fea 0x10740cd42cd83ea) (w 0x23020cdc8c10af6 0x6b4358432d89f2 0xe441cd8514865f 0x138603e874e8847)) (q (w 0x13d607c80ff0e45 0x28da293c4cb0a4d 0x40427a46ab8112 0x1ad624c895089eb) (w 0x180a383c0110e0d 0x125450c43d387a6 0x1a1e26386868c07 0x26ea24cc499100d))) (q (q (w 0x12744f147f5893a 0x20c624987de900f 0x254a3d0c1c90f41 0x125c35448eb90be) (w 0xcb60ed832c8d53 0xc7248bc1e1122d 0xc24434431d8936 0x6860e181a090d3)) (q (w 0x257a39ec4c10e79 0x12341924927893a 0x123e247896a864b 0x24024a3c4951439) (w 0x12543494901892e 0x16c22f8380892b 0x105c266854a88bf 0x1a4e0148970899b))))))))) (q (q (q (q (q (q (q (q (w 0x5b6003800902d9 0x25124a8c46d08cd 0x135a4a2c7d5096e 0xdd40d84953895e) (w 0x25ae18d84d892bf 0x25c62898a7b0a21 0x195a13dc27b0af5 0x1edc005800f0022)) (q (w 0x231e46384e48f6f 0x269600383790b19 0x14224ddc5550f35 0xd6401f49e386be) (w 0x280e1f2853e86b3 0x2c007801103a1 0x440e54a19898e 0x28de2aa875e943b))) (q (q (w 0x1662536c3fd0a91 0x166209ac137026a 0x5842344a7381ba 0x28c01d88b294ef) (w 0x163c2d680f294f3 0x25661bd895894f7 0x2372030c06102e9 0x25420bac4370696)) (q (w 0x1a5c44d495187ba 0x115c4b085848d2f 0x129440d889a92c3 0x150e4a885429037) (w 0x25fa53ec31b0e1d 0xdd449b497f8636 0x1c740fa871a94ff 0x231c1a481f883eb)))) (q (q (q (w 0x23a219dc8a10676 0x7321a4c4250222 0x1722474c0110016 0x1e1c008800f0016) (w 0x1e240f5874e8f0f 0x2a0e09c86fa9503 0x26da542c1910932 0x51c5414a8789de)) (q (w 0x3bc06f86dc9507 0x1d2c106875a9513 0x2a3601888fc9517 0x2a3e09e81470dd9) (w 0x1b5c38580e10ec9 0x1b5407087509523 0x37c3724a899512 0x2c31b4a9383d6))) (q (q (w 0x1eb63d6800f0022 0x1eea456c0111159 0x14c254ac75f03d6 0xff44614a9787ae) (w 0x235c1aa89e89533 0x24b24f4c3fd08ce 0x3bc145492d893e 0x135c2a988f09537)) (q (w 0x167432f8571101e 0x8f414648f18fa2 0x1a1254fc0ab153b 0x99c12385610bde) (w 0x2a8600682568d0b 0x282413c82708b1 0x11ec30d4aa38452 0x2a9e16f859a954b))))) (q (q (q (q (w 0x2aa623f847b0c39 0x11fc5524aab91fa 0x15542af88cc954b 0x2ab61a3856e919b) (w 0x207214dc29b0b35 0x5844b74aaf82b2 0x2ac61ee853e92df 0x1be2559c0870d41)) (q (w 0x11cc2418791138e 0x19cc2824ab588da 0x2ae61ba8a52956f 0x2aaa55dc9331039) (w 0x290c4918aab8b36 0x1f9430587e50c96 0x2afe1ba8932957b 0x2b0604183770781))) (q (q (w 0x15ea561c1430b15 0x173c28e4ac589de 0x124c0d689668a3b 0x1e440a3856a8927) (w 0x2aea2e7c35b06ea 0x11b455a846902be 0x145255dc4730f22 0x17f2563c51f06d6)) (q (w 0xdbc28a4ac98a42 0xf1c3ed4acb8a3e 0xddc40e4acd921e 0x105c2024acf9566) (w 0x19144b044058aa2 0x3ac2c54961908a 0x2b4e14b849295a3 0x4cc0a384690f21)))) (q (q (q (w 0x2b5e20f818695ab 0x1e0256cc23f0c01 0x107448b4adb86be 0x213c4c48ac50336) (w 0x6c256ec7970f2a 0xdd41b281651152 0x136c10684b295bf 0x3d400c80210466)) (q (w 0x8f42c985d30b56 0xa1c1458675046e 0x23ec3cd423783d6 0x146423985868b57) (w 0xf5c56f852f0f22 0x240c3c84adf8f2a 0x68c1ad83dd02ae 0x21407f836510aa))) (q (q (w 0x2b7c19d80070012 0x1f9434a85ab096e 0x1be436e81a50d7e 0x8dc3cb82f90366) (w 0x197c16b861312e6 0x16242f385fb0d4a 0x1e4c39781890062 0x1d44177879d1086)) (q (w 0xf5c56d433b8eca 0x1464025852f029e 0x16e40f28a6f0a12 0x8fc11e85930ba6) (w 0x83445581990586 0x6cc11b833b0f32 0x19c417c89730d7e 0x179c2fd85a30cbe)))))) (q (q (q (q (q (w 0x162435286a30c26 0x1d4439787931086 0xbbc0c4876505ae 0xdd44c1433b8062) (w 0x11cc24187910df2 0xf2c27645ab88da 0x8de17b82369307 0x14a44e5c3131395)) (q (w 0x1afc04483d70786 0xb5c2d585870a32 0x1a9432f87e50d2a 0x136c1a284ec8b57) (w 0xc7c52a4adb89ae 0x82c117858b0a2e 0x19844558a9f0412 0x2b6c25684b3047e))) (q (q (w 0x164c2cd85d30cda 0x7ac16b82f90532 0x17ec30987df0c5a 0x1a9432f85890b46) (w 0x2a7c3004a5589fe 0x2a7e2c485fb047a 0x1e0452a81b5046d 0x1cbc3c987750b56)) (q (w 0x179c0f5856d0312 0x1a9432f85890bf6 0x139c54b42378f2e 0x1ec00e878109b2) (w 0x164c02186bf0b16 0x8340cc82c30466 0x197c54f82370f32 0x162435285e70b46)))) (q (q (q (w 0x1e4c3ba879703d6 0x2b7211bc2d70e5e 0x184c16b82f9052e 0xf644ae45ab8b12) (w 0xacc5644a558a3e 0x1b7456e8989056a 0x8dc26785ab036a 0x79428c8a6e8567)) (q (w 0x8fc2c985d31312 0x1e6410688ab0332 0x1a8c2d186710566 0x133c39787930b12) (w 0x1d94018833b046e 0x296211bc2ef0ea2 0x160a159c4b7131a 0x2b0a15aca6f1332))) (q (q (w 0x394568433b827e 0x19b42598ada8b57 0x83444f49998cb6 0x296628c8988913f) (w 0x19d254fc20d0a0a 0xbc41434ac385e2 0x12c42ac85409593 0x165a568c65903a6)) (q (w 0xc4256fc07700e2 0x2a2438849a39346 0x106620d841895c3 0x2586239814712c1) (w 0x2b8e3b282d70925 0x1c44572c2ed046d 0x12dc4634ae395c6 0x22a402c81b0918f))))) (q (q (q (q (w 0x2af43c04ae78a2e 0x2aec53f86ee957b 0x1afc55283d70682 0x1cbc3c9877503a6) (w 0x11cc3c884830df2 0x2aea1a0c03111fa 0x1be435f83d7159e 0x2ad423987910906)) (q (w 0xc447e82a50682 0x2b8c3ce8711035a 0x29fe55281d28683 0x1e4c3ba83411579) (w 0x1c440d680310e5e 0xd0611b82ed0f3a 0x166c5548aad0fd5 0xb5c34b87e50d12))) (q (q (w 0x1cbc3c98775035a 0x1e6c3ce87650062 0x2ad61768710955b 0xa941a089bb155a) (w 0xd0611b879d15c6 0x20ee0a3883b12c1 0xc442fe83f7129d 0x148428f84f909ee)) (q (w 0x253e3ca852f0a62 0xd6c34a86430d69 0x13dc28c89370b0e 0x1afc1eb8a970a5e) (w 0xb5c01884731366 0xf5c35f4961835a 0x2262556c237129e 0x4cc25c852f11ea)))) (q (q (q (w 0xad41618acd0a32 0x17fc33788451042 0x182c3068611046a 0xb5c3ca82f9102e) (w 0x8344b08791035a 0x158c4fe42b58f32 0x21a427b83110bff 0x12e435f83d7152e)) (q (w 0xad414b8add099e 0x1e544b08791155a 0xad638883410eca 0x161420780b50d09) (w 0x191442282c108ae 0x51c24c85c31052 0x1fb44d0460d88e6 0x158c1fb841b0952))) (q (q (w 0xf1c1ec83db0622 0x1e443ca894f0d7e 0xad43c0807d0c1a 0x15b429a8711035a) (w 0x9f401882d70682 0x1c4215ac765046e 0x18363b282d715a6 0x14bc2988525137d)) (q (w 0x19be1ec8a688a4b 0x17f452687ed8a4a 0x2b7426784b91282 0xd043ca832d0c1a) (w 0xad615a86bf046e 0x2792306c20d057d 0x205e16182bf0162 0xad611b82ed0569))))))) (q (q (q (q (q (q (w 0xd9c18b83cb0761 0x259a1d8c6270c3a 0x1d9416b8031052e 0x253e03480a08c4f) (w 0x1d941eb85cf13b1 0x290418f83b68b9f 0x50c56a83b106b6 0x173c3c0807d0322)) (q (w 0x11b4239847f08f6 0x18b432388fd0d7e 0x133c2c487df0b96 0x1e4c3ba862715ba) (w 0xd043b280310e5e 0x2b521d8c4ff0e22 0xb0c284846d06b6 0x1a8c2d1867111fa))) (q (q (w 0x189c56e84af0b12 0x1e6c1a082d70062 0x1d943cc820d056a 0xad657287110762) (w 0x8dc15a81ad1569 0xd0640b82f8856b 0x12bc35186710a11 0x173e3368ada8763)) (q (w 0x275429746278b36 0x258603e84988ecb 0x14aa4dfcadf03a5 0x1554380419b8336) (w 0x279614f86f093ab 0x1ea2124c7450491 0x16ec0a8474588e6 0x13e452541518b22)))) (q (q (q (w 0xbec17f842e93fb 0x2ab62d0883094d3 0x9260e380b10491 0x228a55ac4730b09) (w 0xa642c94abb8636 0x1cc03c8150957b 0x2b3e1138988959b 0x29924b2c47312c9)) (q (w 0x13843844a6587ae 0x222c51786d489c3 0x5463998150945f 0x109454480e30d9d) (w 0x2b5603e819295a7 0x10aa474c00f11d1 0x23f43f0863f08a2 0x1ecc45644518fbe))) (q (q (w 0x1b2c14f86b6915b 0xa7c4b34add85f2 0x2b961af856a95c7 0x84a574c4730d81) (w 0x11f430e4aeb8092 0x2b8c38f447d8902 0x2cc2c544818e12 0x1d41d5845908aa)) (q (w 0xd0c4c043ab80f6 0x1684117849895c7 0x51c16b87df0d32 0x1314260856e95db) (w 0x2ab6556896095df 0x41404381f71189 0x57455741f7806e 0x2abe1e380a4918b))))) (q (q (q (q (w 0x2bc60698867088d 0x2bce003800902e1 0x1d2a57ac3d7129d 0x34c0bf4af7828e) (w 0x3440984af9890a 0x57c0ad85c895f7 0x223644687be95fb 0x3da57fc0b115bd)) (q (w 0x17540f740f78b5a 0x18c04e45ad8b26 0x16442dd814c9603 0x16ee0d986ae829b) (w 0x18c2581c4ad09b5 0xf2c2514b0581f6 0x11641f18456960f 0x25ae0f5896a87c7))) (q (q (w 0x136a584c29f0ae9 0x237c0bf4b0b8636 0x2c3e17185fc961b 0x1e3a4f2c9e50e05) (w 0x1eda588c74f053e 0x1faa3dbca4b053e 0x6cc37b4b138796 0x8fc1f28544962b)) (q (w 0x1ccc3bb87ee962f 0x1bc0504b198f3e 0x2c7623987a49637 0x2c7e173822502fd) (w 0x24461e483cb1221 0x29ea590c3e10c2d 0x29ee2168429015e 0x1aba591c1eb12a5)))) (q (q (q (w 0x1c2a592c6b10352 0x1b3a593c76300fa 0x1142594c1ad036a 0x120c37b445181c2) (w 0x2cb61ba83649657 0x742597ca4d11d5 0x1192598c10d022a 0x86c28b4b3382be)) (q (w 0x3c0058a1c966b 0x2c9c0a38782943b 0x2cde0c9818f00fa 0x2ce621b834b0895) (w 0x7f259dc3310ff5 0x73428b40338066 0x59442f8a98967b 0xd4c01f485f87fa))) (q (q (w 0x117a01fc09b0142 0x8141ac43538726 0xd260818348840b 0x2b4a1acc4c913d1) (w 0x126c420439384fa 0x2106248892288bf 0x233233cc4c30cf1 0x130c28e48cd8392)) (q (w 0x5463bb81508a3b 0x149243cc1c710f1 0x7843f6452583c2 0x127e24f884883c3) (w 0x66a24ec49d0c41 0x125c1d5419b9026 0x1886246883a8757 0x2c1a23ac48d08e9)))))) (q (q (q (q (q (w 0x125c53344918922 0x20ee26288cc8fdb 0x259220cc8130831 0x6cc497448d891a) (w 0xf8e24b83e29093 0x23a224bc49b12fd 0x8ec39e42238446 0x27242a0851b07c2)) (q (w 0x19cc2aa84af14de 0x126e35286810d4e 0x18ea466ca7d0e31 0x120c4ea463b800a) (w 0x1bca474c5870b06 0xff423149239252 0x229e03788a6925f 0x25965478a830e25))) (q (q (w 0x27a0ffc1ff03f9 0x1b5a0bdc0a302f6 0x20c4d2497f836a 0x27a60af89dc93ab) (w 0x24f2080c1011609 0x11ac23483dd08da 0x27ae04189ea927b 0x299e06681bb0261)) (q (w 0x1bb253ec1bb02f9 0x1c3a547c1b3035a 0x6b438c4ad3835a 0x2c1e0d68630960b) (w 0x269a59fca8f02b2 0x17402a49a784a6 0x15bc2748aaa80ab 0x1a943e885551486)))) (q (q (q (w 0x1c925a0c7e50c16 0x2d0e0e281c7058a 0x7440ec81cf0999 0x255e28f8956968b) (w 0x1ddc3cf87331681 0x2d1e48f87a70f46 0x74c555861915c5 0x1fac47e847b1486)) (q (w 0x1f7c31f87e50c16 0x2c641a184d89557 0x8b439987770e7a 0x290c23d82f9102e) (w 0x1f94305879f05ae 0x16242d186a50cbe 0x9f447e87eb0716 0x2b8e3b387a30a6a))) (q (q (w 0x2c66174891f168e 0x7043048b410c91 0x1bba5a4c6250c6e 0x1fac1e384070616) (w 0x14c42648a56880f 0x341b8840707e2 0x101e3f583c71632 0x132644381c71681)) (q (w 0x1bbe39d8a4314fd 0x1bbc26487431555 0xad421482fb0686 0x18fc30587eb11fa) (w 0x2bbc35286810fbe 0x2d2252bc7e50d12 0xf742038a5707fe 0x23f4236846708d2))))) (q (q (q (q (w 0x101e58c82e9089a 0x1bbc18d84c90f19 0xdd421482fb0686 0x2bbc233846907ba) (w 0x1a2431f868108da 0x1a9447e87eb0c16 0x132615a87e50fbe 0x11a41ff837b1691)) (q (w 0x101c264892508ce 0x7f2203cb1905d2 0xc6c37744c990c2 0x2aaa377c2fb056a) (w 0x2aaa430c2fb0e56 0x1bbc43083770382 0x2bbc21482fb0686 0x1fac30586890c7e))) (q (q (w 0x11343f287df11fa 0x100c1fe82e9056a 0x14d4233846907ba 0x7064928b19080e) (w 0x1e9a203c8990779 0x2bbc3bb87a31682 0x2d0c3f28689123e 0x21860e0813305d2)) (q (w 0x192417084830d2d 0x5840b4816b0ca6 0x83449486fe94af 0x2c6649182d70d32) (w 0x2c625a0c13302be 0x4cc5a08b4902b6 0x21860e0886114ae 0x132614b84c90529)))) (q (q (q (w 0xbe4131851d11d1 0x1a541c582d70c02 0x23f43f589230c16 0x56c27f8b430fca) (w 0x12ec45281331692 0x70443082e9168e 0x23a61af878890c3 0x248e02d80530b19)) (q (w 0x295e06180c50aa1 0x2184174891f15c5 0x18943048aaa95c7 0x11340998b411686) (w 0x14d457182e9056a 0x118a312c1c110c2 0x216c0e7805b124a 0x2b8c52b862507fa))) (q (q (w 0x18960e088610972 0x1fac3f883c70991 0x3142a68553017a 0x1bbc4d444c98186) (w 0x2cac57784631626 0x1f4431e861308da 0xad4352858911fa 0xa442a646ef934a)) (q (w 0x118c24581750842 0x131c28f86ef07fa 0x1640af88a50a2a 0xba45a2805b00a6) (w 0x2b8c43086250382 0x70643081c10992 0x1c3a148c1b50d59 0x1232210c71b0fda)))))))) (q (q (q (q (q (q (q (w 0x1c74385888105ae 0x14ba263c1ad0e26 0xba426344c987ae 0x2cfa263c1c105da) (w 0x1a62312ca8f02ba 0x2bbc106889f147e 0x1ab616b87e50d12 0x275438784910cf1)) (q (w 0x15741c686ad0e36 0xb5c24685870abe 0x1a543258a710946 0x1c2c38687130fca) (w 0xcbc29a827d035a 0xf7451e88d48d5b 0x11cc2b5845706b6 0x1fae1eb89ea8ddf))) (q (q (w 0x1fb616b880d113d 0x7b418f8b030a21 0x124422a890506b6 0x1fac46a870f07ba) (w 0x157428c87ed0e36 0x12342c381490abe 0x14d453882d70dde 0x197c3f286950c96)) (q (w 0x1c4c35186450d4a 0x6b438587050e2a 0x9f458386ad0212 0x526582832f1652) (w 0x116a248c1c105da 0xef4002835b0296 0x3cc38785af07ae 0x6b438987050e16)))) (q (q (q (w 0xbec18983210636 0x100415a84290856 0x3ec06680c907ba 0x191424880a704a6) (w 0xba435286a30c7a 0xcbc5478b05023a 0x70413e82ed1652 0x18940a44321898e)) (q (w 0x28142b941498382 0x7fc0984491852e 0x2dc0628491052a 0x1a240a480c3017a) (w 0xc841768b290fca 0x2de0e081a5098e 0x27720a4c1b30ca5 0x7fe21f87d706e2))) (q (q (w 0x1c3c1eb83770779 0x15ca190c3130636 0x7b426d82f70a6e 0x104190842914f6) (w 0xef60d687050e1a 0x197c1de81ff0569 0x1f9435286890c7a 0xba40d687170e3a)) (q (w 0x2a3c197827d160e 0xbb45828b29023a 0x19e20ffc1c1016e 0x1a5c2c1847b08fe) (w 0x15bc16b84e90936 0x1a24382870d1102 0xef638587e50d2a 0x11b446a836908c9))))) (q (q (q (q (w 0xad434b83ff0fae 0x1c7438583bd05ae 0x3ec17481ad0e2e 0xbb45828b2903fe) (w 0x23aa0ffc1c1016e 0xef6235837b0972 0xad40d683211275 0x2be41de83dd07fa)) (q (w 0xcbc59481a500c6 0x2672190cb05151e 0x2c1c201825301f6 0x2ca40ff82e90642) (w 0x70405b82ed151e 0xc860ad8b0683ff 0x2a3c0ff83bd82be 0x2de0e080b705da))) (q (q (w 0x2c820e0c1ad0e2d 0xf5c56041ff87d2 0x12460868a9887d3 0x154224dc0570785) (w 0x21aa263c2530802 0x118a29bc00d02d6 0x58c506462586e2 0x1ab608688588ca7)) (q (w 0x221a312c6251215 0xddc29b46ef87ba 0x1c5e18988a28a6f 0x203a3f6c39315c1) (w 0xfdc48548598472 0x22c0d14861861e 0x12e445f81d090d7 0x23f627789c2910f)))) (q (q (q (w 0x2a1a482c73913f5 0xc43f2432d865a 0x120601884808fcb 0x1c4c38789010e35) (w 0x24ee0d68712924b 0x209a4d2c1ad0e35 0x209e018813d05b6 0x17924d4c1b50dcd)) (q (w 0x22ca2f2c03103d6 0x14c429784f90a42 0x1cde1cc87369387 0x1222310c8290c41) (w 0x2ad2244c41b0e6e 0xa942c949eb8d2a 0x28360d986fa940b 0x259a20cc8df0831))) (q (q (w 0x7ac35b49678062 0x11b45464a3d8d8a 0x2a1e2208b2894f7 0x1c62478c29f11e1) (w 0x1a92555c1eb1526 0x8d42a846a58062 0xc441e8ad49583 0x2b8621f8b28907b)) (q (w 0x1c22571c1ad0e3d 0xc447f4b03835a 0x241e483878e91ff 0x63a345c0310d15) (w 0xc40c9418f8062 0x10a601884288327 0x1292254c0310951 0xc40c844a58062)))))) (q (q (q (q (q (w 0x65601881948323 0x115a22cc03108b1 0xc422a44578062 0x129e01884a688ab) (w 0x10b2251c0310945 0xc4217442d8062 0x10ae018842a885f 0xeca22dc03108b5)) (q (w 0xc41da43b38062 0xede01883b6876b 0x23ea3f1c0310fc5 0xc440048fb8062) (w 0x1fc601887f09003 0x1a8a2c4c0310b11 0xc43ef46a38062 0x1a9e01886a68fbf))) (q (q (w 0x2602162c0310589 0xc43f049818062 0x25f6018897c8fc3 0x19424d9c0311365) (w 0xc445546518062 0x28960188a249157 0x2722128c03104a1 0xc43ec49c98062)) (q (w 0x24ae018892a8fb3 0x1a5a542c0311509 0xc430046978062 0x227e018889e8c03) (w 0x21221d8c0310761 0xc434c48498062 0x29a60188a688d33 0x1142576c03115d9)))) (q (q (q (w 0xc456c44518062 0x223e018888e95b3 0x2cda3f3c0310fcd 0xc44944b138062) (w 0x206e018881a9253 0x264a05bc031016d 0xc456a49938062 0x24f6018893c95ab)) (q (w 0x2b12018c0311049 0x18fc21645698ad2 0x2a243f68708904b 0xa3e14782708fdb) (w 0x14ba23cc479104d 0x20fc21748278a42 0x2c6639b83109513 0x5fa590c3691059))) (q (q (w 0x1f41da4b2b80c6 0xf2423884a6966f 0x2d0609c8190967f 0xecc554804b0b31) (w 0x2cc30b4b43894e 0xffc48d4617881a 0x13cc1578996968f 0x18a425341f383e6)) (q (w 0x47c054818e8c53 0x9dc53340a981b2 0x604034809505ce 0x23724cbc0cd02fe) (w 0x68c43389970e6e 0x1b2417587b302a6 0x6d437481b30e02 0x23760d6871d034a))))) (q (q (q (q (w 0x265e04280810c91 0x128c5a4c7e50c95 0x2d3605183c71697 0x2d325a7c66f0139) (w 0x19243d3803708e6 0x265c0d1815502ae 0x6cc38086c911ba 0x6b438e81b50dd2)) (q (w 0x34c5a748dd834a 0x49404e4b4d8246 0x106c3d9866f169f 0x18c0aa8b4d02fe) (w 0x3e407f89970c92 0x1ba438086c911ba 0x6b40da81b30e3a 0x29246ec1a50f66))) (q (q (w 0x172c2c4499791be 0x2d4642286a2969b 0x2d4e0bf812b0149 0x5540bf4b5580d6) (w 0x172c0c94b5780c6 0xb1610682c496b3 0x2a6a23ac1b308e9 0x23da2e2c5c50b3a)) (q (w 0x116a5adc34f0696 0xf9447f4b5d8c8a 0x2d86544819496bf 0x1efa5b1c2250149) (w 0x172c0c84b65895e 0x25744a6462f8c5e 0x25361e988990622 0x68a41fc83f0855)))) (q (q (q (w 0xbac15a40918122 0x2da6006837c96cf 0x10ba317c62f0765 0xe444ad4b6b87ca) (w 0x11b4253495b8a22 0x2dbe32286a296db 0x20025b8c67f0d45 0x18fc2174b73847e)) (q (w 0x65421383b696eb 0x19943514b778c5a 0x6541d7842e8ccb 0x18ac3534b7988b6) (w 0xad4175871096f7 0x23bc3534b7d835a 0xe4082881e91df 0x207e23984a48073))) (q (q (w 0x17045bfc64b16fa 0x2e0615a81610f22 0x165c5c1ca4503a5 0x19340238613108a) (w 0x207c239856b0caa 0x63c0728b7f0c86 0x1cbc3c98b810322 0x2d9c3888b7d0eea)) (q (w 0x23143a880150266 0x190e15a81610f22 0x2c3a462c821103d 0x25c5864b0f85ca) (w 0x4c40698446961b 0x2925bfc20306aa 0x19ba5c0c06b07b2 0x2e160dd8b0d01a6))))))) (q (q (q (q (q (q (w 0x15d406b8b590d1d 0x2e1429884e716fe 0x2e044d7879d1086 0xec0dd8b7d0f2a) (w 0x1a3e388806f0c86 0x22225acc0cd02fd 0x237c4d781811086 0x19543098b7d0f2a)) (q (w 0xf1c33787db01a6 0x6ec3ca8b810146 0x1a3c38886430076 0x11b4252468f96ce) (w 0x2df453d81809113 0x8dc3478b0f0376 0x2dfe5be869e96cf 0x2dfc557803d1631))) (q (q (w 0x17f4034818308da 0x190c5b380d301a2 0x1e540dd868f161e 0x9dc13d4643846e) (w 0x1a3e33986a684f7 0x135c58cc7f30d4d 0x2dfe132859496cf 0x15b442187e50fed)) (q (w 0x259a5c2c4e70fef 0x2df43ec4b87853e 0xf1c4dd8751053e 0x2e2652f890e8fb3) (w 0x26ec3ec8b850a61 0x297c29847d98f3a 0x12ec5c487d8970b 0x2df452447d996fa)))) (q (q (q (w 0x26c44b74b8b878e 0x1fde4dd87f692df 0x35c36e80370069 0x2074143828d053a) (w 0x1afc3d080a70482 0x135c037807500f6 0x179419c81fb04c2 0x13bc27b85fd03d6)) (q (w 0x1fdc3ce84f9109e 0x17ec3cd875109ce 0x1e0435387f30b12 0x86c10b853103f7) (w 0xce65c582370412 0x1e7404f89af0409 0x1fdc00388a900a2 0x14c435f84e703f6))) (q (q (w 0x145c44b8b8b0f2a 0x7ee3ec8339100a 0x24ac2c385391591 0x74c1d9861b0716) (w 0x17ec3f28695045e 0xc5c3ef862d0b12 0x98426c84d70816 0x13dc2fe81eb0622)) (q (w 0x1fdc3ce84f9109e 0x1dd4397879309ce 0x1fcc3cd87950ea2 0x1e040fd85310d4e) (w 0xd6c40288971716 0xce428985190a2e 0x213c3ce41fb8fb2 0x1d4427387f71646))))) (q (q (q (q (w 0x14c435387f30f36 0x7ee5c581fb0f32 0x1fda19ccb8b0a61 0xce4277879d09ce) (w 0x1e6458c8b228a73 0x2241e147818f36 0x179457581908f33 0x291c072818e8fb3)) (q (w 0x1c443ec807715be 0x74c2c985d90f32 0x1afc29085fd04c2 0x1fdc3ce84f90a5e) (w 0x2df43ba872f0f26 0x172c27f82370572 0x136418988f70f22 0x16240fd86a70fe6))) (q (q (w 0x7ac19c84e70f02 0x2e2c29c87970ea2 0x14e61af88ee83f7 0x119a3c0c84312cd) (w 0x1e02164c5470592 0x24322a3cb7d09f2 0x1be23a0cb7d0e82 0x2df42a38b0f1252)) (q (w 0x223a2a3c2d1046e 0x190c35f478196fa 0x2002321c7410df2 0x74c3f087e315fe) (w 0x157c12447419486 0xa2c2b880430036 0x1f440c781930512 0x182c30785c11066)))) (q (q (q (w 0x1c4432187ed0e82 0x1dd4397879305d6 0x14d415c875116fa 0x1e74273823703f6) (w 0x2d340c8460f9086 0xf560f583d48c87 0x225c30584ad0cb9 0xb7c2fe82f9042e)) (q (w 0x12ca32ecb7d04c2 0x17dc3f984d713a6 0x1cbc3c9865d07aa 0xf5627f81eb0572) (w 0x1be439b836f14ed 0x8dc3ca8781135e 0x247c33187911042 0x2df40f184ad09ae))) (q (q (w 0xf5414e86dd03d6 0x139c30784f9109e 0x8dc3a881fb0a6a 0x14941ce822a87ab) (w 0x17f418882170a42 0xf543ca85650ac6 0x13e42a3823703f6 0x60a115c60f09ee)) (q (w 0x26c403681850252 0x1be418886dd02c2 0x1e042098943053a 0x152411a8255050e) (w 0x151c3ca87510a96 0x8dc52e85fd09ee 0x1afa036c4f903f6 0x158c27c85fd03c2)))))) (q (q (q (q (q (w 0x162432585fb00da 0x8ac25c87e514ba 0x8dc0fd875103d6 0xce4307884f09de) (w 0x4a61af845a80db 0x24520fdcb510b0d 0x120c34f422b8d12 0xce641287de846f)) (q (w 0x9b443d43d58636 0x484054811f002e 0xb5c0fd40178326 0x47e2aa892a8153) (w 0x48625981ed09b5 0x7ee2318a6108cd 0xbe20d3c1a70e51 0x1a3c2844017802e))) (q (q (w 0x148614f877084db 0x1bb437d86b50de5 0x1c7446e88068a4b 0x89c29345478eba) (w 0x17f6106826c8a4f 0xbf418085030ef5 0x197628c852e8c1f 0x244c26c46638a0e)) (q (w 0x1ad633787648d1f 0x2e1235fc51f1299 0x237437cc7e709ce 0x1bee176875d053e) (w 0x2a42c184110ac1 0x15863f2869505ae 0x146429784430cdd 0x1ba42e886830ac2)))) (q (q (q (w 0x1b244e2829d0532 0x1d0c3d887e50c16 0xbb43ae88dd0f66 0xbac37d87c10ede) (w 0x1c74576876e8ac3 0x2a5a2e8c8dd0ac2 0x2cb447b84bb09ba 0xd02341c3e907ae)) (q (w 0x7c19d859305a6 0x8343f182330322 0x172c2f387e50c16 0x132237dc5890b46) (w 0xd6c283872f8a32 0x19c437d806f0782 0x1a0c3de820d0d46 0xbbc13e85d10f4e))) (q (q (w 0x1d0c3d8877d07ae 0x1dbc2b0871d11ba 0x1a0e13e86fa8ba3 0x16ac16082d30b25) (w 0xcec55e4741831a 0x21e43a087e11002 0x1b223a0c5890b46 0x104c23345d18ba2)) (q (w 0x1c0443386b51362 0x1e9c09981390d92 0x16242e589610322 0x1c7446e87b300fa) (w 0xbba35ac78d0ac2 0x211a341c07d0d06 0x1ef23a8c4690722 0x17443c686b50d06))))) (q (q (q (q (w 0x23743a187b10efa 0x17463b785610e3a 0x263a341c37515cd 0x2f42eb46b58722) (w 0x1d960ac817c8baf 0xa2a3c0c07d076d 0x2a244034791853a 0x2544215479581de)) (q (w 0x1e5e352863d151a 0x4623cec31b16d5 0x1e0208cc9c1135e 0x2caa3eccad5109a) (w 0x694547832f02ba 0x1c032803e8fef 0x2b1422182b6807f 0x76c0ef81e10ac6))) (q (q (w 0xab42b28ac480cb 0x10744338448855b 0x2b7c3f142b7958a 0x109415b444983a6) (w 0x112215bc297023a 0x98c0e382b70f6a 0xade15380e114d2 0xf0a224c0071245)) (q (w 0x252a2b2c3c50722 0x1492019c1fd0066 0x20a432282c105b6 0x14965418a850b86) (w 0x10da40ec3dd0851 0x20961988401021a 0x210e0b4816b0c91 0x88a40ec31b1039)))) (q (q (q (w 0x41408042238996 0x85e10b88968203 0x2d5a265c0090d59 0x214431246ad836e) (w 0x213618487d68c4b 0xfa20cc8130831 0x624589403f83b6 0x219e260896c909f)) (q (w 0x185a0d5c1ab08a1 0x6ec5aa445185fe 0x7fe17f81fe8c2f 0x213205bc56d016d) (w 0x77c2b4430d861a 0x243c03288bc8ad3 0xa7c38440659312 0x3040168b3a909b))) (q (q (w 0x1f2c50a83c090f7 0x22a607086de8f97 0x22f628f895b0a5d 0x23be36f80df0ea5) (w 0x1d8a48acb1f0301 0x248e3878783028e 0x872094c1470251 0x9542a8492b9542)) (q (w 0x14c0b842558802 0x250e131824882e3 0x2a3a4a5c0df093d 0x1c7a4a6c1a50306) (w 0x14843a54951909a 0x256e14f89c48a43 0x3f406449618f52 0xb5c17086f292db)))))))))) (q (q (q (q (q (w 0x263e239878285c3 0x10a24ddc73d10cd 0x1ac0c149d38636 0x11a4448846a942b) (w 0x1a9432f84da9123 0x1444111851694c3 0x27a61bb89e88a23 0x287a534c2ed065d)) (q (w 0x1b9250fc41b11be 0x274c215875901c6 0x26561bd899481c7 0x129425483cb1551) (w 0x2a0e522859294ef 0x2a1636782a70e3d 0xc9c44c849b11c1 0xc00080f28937))) (q (q (w 0xe41d85048003 0x1ac2282c0cd0ec9 0x12e42a847658d56 0x20961298401104a) (w 0x13bc50f47658eca 0x2b1616a86f69543 0x1a62564c5a116ed 0x2bdc3a94ae7841a)) (q (w 0x1f7c5648b5c95d7 0x2b2603e835f0d46 0xb541ee8ac10c01 0x1f7c323813d144a) (w 0x233e00488ce944b 0x2b0610580750bc9 0x243a54ec0e91539 0x1afa57bc9890736)))) (q (q (q (w 0x12dc52b46bf861e 0x1bac445897295ff 0x2c3e4c688bc92e7 0x6d4589c1b30d99) (w 0x1db4257876a963f 0x273e4e7875a969b 0x2d564ed8b5b0621 0x2aea5abc66d09d9)) (q (w 0x179435285010cbe 0x140618d8b7b076e 0x190a2f0c5e10425 0xff43494b5b8266) (w 0x268e52789a28d27 0x68a5a5c4731695 0x60a5aec08501fe 0x3403180d504f2))) (q (q (w 0x2dde0a3845a96d7 0x1e7c3d88a030f25 0x1d9a3c9c4c5097e 0x2d8c1734a03923e) (w 0xf3c423893296c7 0x211e1588863135e 0x5a431c4ef1421 0x2a4438587e300e2)) (q (w 0x1da436b87610e4a 0xa5c4e285890c26 0x1f7c2d085b5108e 0x284617485890c26) (w 0x24125c2c2ed1651 0x2e2e431890590d2 0x14ba014c0290be1 0x2412e81df10ee))))) (q (w 0x24cc1ba886905d2 0x12e414a85ff10c6 0x13e40198b8b0052 0x218c49983750a62) (w 0xbb44238b851422 0x4bb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10256632915856673923083),(1,109412251314170315234132010),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80274013634694),(11,3568508561317665513105349144517811958295216138),(20,114363102060679),(22,127008760782983),(24,414381199000682528),(25,1035942277397414055),(28,6752269527285920596103),(31,6383294109016499798155),(42,114363102224523),(48,5760867891106229390697611940495370),(50,9187573052075171823761),(54,14362787926),(72,510079659085119510680716787846),(84,7248511035),(91,126456119214201),(96,8523413693780991590534),(113,103371643899063401735405647),(123,118477903405421912725274630),(128,824242854582894622),(135,1058470171944542378),(140,75264044905129473217806470),(141,963870386017198219),(143,66528171884636),(144,108211921663782136048041991),(148,104576031409769848825667615),(154,123615100178952994481725446),(164,702641815480746017),(166,1338782645162543749576811622776838),(168,539769060099315557196938428422),(182,837756402579759239),(184,8043618172539877081231),(186,8412710711340798935190),(189,7674696801314141225096),(199,1288047087694594070),(200,1288047087694594062),(201,1288047087694561294),(202,1288046537603203086),(203,136904701657254),(204,1414162722278776874),(205,136904768422060),(208,31133529501157608485175306),(211,1441184320109928477),(213,50033617788953),(216,8412701699742960402574),(224,15369224225),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,222108060123170),(234,92918531571846),(235,95117554827398),(236,99515601338502),(240,136903426154641),(241,9187577560622870315190),(242,194621209362531),(247,1324114369164140550),(249,1040432130579177617),(250,1040418382992457758),(251,8523328107792261324935),(252,100066833784966),(253,66499000698567076326113426),(254,126455112851590),(255,2332724718724998253256490438705158),(258,128103306305670),(264,13355924648406880313355),(265,1342130966965346314),(267,129207784399021),(270,102266125508746),(273,130304208887976),(277,226513354956825),(283,5368971293),(290,11289668611578937106450),(291,11289920813158069854226),(292,282270278373146871828672757766),(293,1058466322915647630),(296,517972787932479526),(298,1094498968694907027),(299,837769598330101906),(300,1089973376620331187),(301,1089971177462849682),(302,75263712908799634268676231),(303,1089973376620322962),(310,58830449360938),(312,837771247731761298),(314,73450582456316567458594962),(317,136904768463029),(327,102266997989522),(328,10201727009),(333,15089981642828732096546),(336,1049465171377447046),(340,9150125523854927757336),(342,1121529913381675189),(345,73450914551760238799405262),(346,14362820694),(347,6937156039043260865820726036471826),(354,58827831918618),(355,113260302041103),(356,9039999091788108751027),(358,1058472916629209118),(368,12483526717),(387,14794739153262386675778),(390,14430052505),(398,12619077196526933065735),(400,66194518502178602443915297),(401,12027664488512367419398),(402,19109802627393729415825154918708428832),(406,1121524965579702454),(407,10604380193),(412,5839044630),(413,117570471193471488694116358),(415,126458200121478),(416,6491148533971281232555847310458912),(420,968361341193633816),(424,1933513),(425,128657693171867),(428,1094502817254269082),(434,1058470170803519626),(435,12175328519691929477130),(457,711652309847171095),(469,7890714018136336801458602056630287),(472,517972787932512298),(473,1504246261309063182),(474,1504246261309030414),(475,1504245711217672206),(476,34458075469069042502090775),(477,8412701701392563749003),(478,8080385559347973898273),(489,136905037045961),(490,56630687948822),(497,57491443542417847953778846112267059206),(500,120410415964299),(501,1900625),(502,12470404365078758055954),(503,12470512453668838203410),(514,8966135553199758000274),(515,1026937277166207174),(516,133055538421906),(523,133605831123122),(524,221),(528,856725236946700783730016108570),(529,129206643695786),(532,188022327492678),(533,188022327492630),(534,188022327394326),(535,1540278906820018198),(548,1035945575932190859),(552,2028471242300489109506482273075206),(554,1558296054712647754),(555,1558296054712647706),(556,1558296054712582170),(557,1558295504352788506),(559,12322888959833724805134),(570,745501),(572,409868251980709917),(574,15052993575241854238749),(576,9150404802557564420126),(580,1810650),(582,7785373756),(583,1540278906819895321),(584,73450656243292862095245459),(585,4026990623),(586,124829265653053476420935767),(587,465561775529117575924014466722377843097634),(588,10551947470165694996494),(589,8412683688093565919371),(590,8296213655892576140887563882962958),(591,43432857034774),(593,23623073872),(594,23623073824),(595,193520221159456),(596,23622975520),(597,113813011112134),(600,194620672491619),(601,194621209395299),(602,16242262243),(604,15705358563),(605,16242229475),(606,10551929453568162258970),(611,1094498968694874259),(612,15839387793),(613,8486488680436113793171),(614,1117026313418735794),(624,927841589400092687),(629,197919140266056),(630,197920146923592),(634,716156463526002742),(637,1378133375638200343),(638,1053962174002225353),(640,3948067150369521065998),(642,56826413324833400894414988),(648,1058470170803470504),(654,490950638600355874),(656,1116994974383554617),(657,968388282986668167),(658,296757131710967321911352871823335613521934),(659,130307833176253),(665,13959536745),(667,8929210537655454359691),(668,486447589735653418),(673,111833718681875605451677746),(675,86447125146319662665621518),(679,1414163272303001639),(688,16241647730),(690,113813212414094),(692,1121529363625869485),(693,190221619118106),(708,432),(709,14351864145614343323654),(710,8486466158039661658246),(711,14499438098204019736582),(712,14647012050793696149510),(713,213311967100962),(714,34458075469069042502090770),(715,14942159955973048975366),(716,15089733908562725388294),(717,224856839192610),(718,3449143),(719,15302557900),(720,3514655),(721,3547451),(722,7933036814230610911367),(725,117570471175457090184601610),(726,30831297992210755663183878),(728,3318039),(730,3514649),(731,3547417),(732,3186971),(733,10470162465),(734,3318043),(735,3514653),(736,3383583),(738,10588822942266880737311),(740,927821796849270862),(741,3547423),(742,216060746170402),(743,15054155518791203438630),(744,16241868914),(745,3187043),(746,3186983),(747,120960977133715),(748,3186987),(751,3285329),(752,1819512527466618890),(753,3383599),(754,56628540162062),(755,3547439),(756,3186995),(759,3350835),(762,707150362641645626),(765,3547447),(766,58830449360955),(768,32989308665882),(769,1540294300586926102),(771,208923114831932),(772,80273610948675),(774,1414189110893436978),(775,199027308986435),(777,3547457),(778,3318091),(779,66498594847663513392062609),(780,3318099),(781,14942313105852063088706),(782,15052993570294320398402),(784,15385678982215023157279),(786,1053963273782313099),(787,886401339703400408729478545442),(788,184174372323360),(789,3481935),(790,3514703),(791,24181431311140196295327758),(792,711649014735487006),(793,3187027),(795,1035908187906162790),(797,1338782651207984607975840436797446),(798,3449175),(799,3514711),(801,17594266632206),(802,3416411),(803,3514715),(804,1089951383434608754),(808,486432744180809757),(809,990912328840241299),(811,1116972981198831736),(814,1704045),(815,3449191),(816,11585073225236054728730),(817,1630417421498662954),(818,63779392602162),(823,125358554357905),(824,3416427),(825,3481963),(826,11437499272096421175334),(827,127008761258182),(828,4021867635813772755010),(829,1053922586415644778),(830,3984978645767349035034),(831,3416435),(832,3449203),(833,8670996659618042208395),(834,36272091640008663909163026),(835,1090000867430719627),(837,544999332760715296),(838,1040449725315760270),(839,1612403022720712742),(840,47833453879327),(841,1094495120403849351),(843,66528171753532),(844,32989308600346),(846,1630362445917470759),(847,6174670880),(848,1040445877024571527),(849,416),(850,420),(851,424),(852,517970588104056911),(853,932325396946477086),(854,8117283551094550700171),(858,7564079388915934544008),(863,9187537019978477330637),(873,684627416971264024),(887,1666447868724928562),(892,8120631328),(893,18943669405370599227673323097540517902),(899,1026919683100868776),(907,1612398074918617143),(913,819735405792378934),(915,837749804301860922),(916,1441184320109936669),(918,125908511481958),(919,13892722797),(920,14315123807345938333762),(922,981864992377716826),(923,1810637),(924,1876176),(926,299613227610234533880162320418),(928,16616688732438838041762871605100363782),(930,136354072559709),(932,172627285393434),(936,120960977576090),(946,601709589186174566841585885214),(960,1504245711217672223),(963,927840490828922958),(968,1396146123604959254),(969,1666464917665529957),(970,26297162157928485549760526),(971,986372986628210710),(972,936862535235395729),(974,103367400792108542871592982),(976,445884951620042758),(982,1035926881885814886),(987,9150404814659709632569),(993,1504246261309063238),(994,196819561537603),(995,196819561537571),(996,125358554357963),(997,8744783628215493673102),(998,157783945576480),(999,1058459725644046478),(1000,3449209),(1001,3088705),(1002,1094503917638443206),(1003,125358755643545),(1004,2914918868503589281814),(1005,23622975519),(1006,2892063),(1007,428),(1008,17594266632214),(1009,17594266599438),(1010,413),(1011,8121024568),(1012,3088695),(1013,129206508986507),(1014,963870386419859479),(1015,30226244885683271100694562),(1016,8121122872),(1017,3481959),(1018,12618090908207934595091),(1019,8117409652433872838689),(1020,1058466873409683663),(1021,1026937277166174350),(1022,1026937277300465809),(1023,8412670174545636294795),(1024,30790016974870),(1025,114363101986887),(1026,129207784546474),(1027,10551929453568162258958),(1028,98416425255046),(1029,1094477525801844870),(1030,4206308038458818846738),(1031,1396182408629731366),(1032,1900749),(1033,229),(1034,968387729405624455),(1035,777460802746696892727100358698),(1036,8523422700980246069390),(1037,544998783004934176),(1038,1540347077950365775),(1039,23623065632),(1040,3514721),(1041,2892097),(1042,8966171580347039801491),(1043,15772287149),(1044,3416379),(1045,6862904954082770862138),(1046,1040449725382910154),(1047,3481903),(1048,3506207),(1049,3383607),(1050,544998780790308896),(1051,8412701700842472407194),(1052,1026938926702125198),(1053,66528306053219),(1054,23878351220444054044270614),(1055,157785757728790),(1056,193519348686880),(1057,8929210522808557289586),(1058,3416445),(1059,1121510118950903943),(1060,458781),(1061,1094504467595583658),(1062,819742001720664094),(1063,86446239810705903323439126),(1064,990912328639307915),(1065,8486484121853924925523),(1066,8966135548799832473746),(1067,8633787858466026315806),(1068,11437526324480443850790),(1069,1094498968963571890),(1070,986402131404865678),(1071,8966104026349407748235),(1072,8966171583096624423118),(1073,1121523314701295751),(1074,7600896314770914394139),(1075,472934040799182882),(1077,7637672709877644050571),(1078,8634062630277010899082),(1079,119856968712225),(1080,968391031765778567),(1081,15839395945),(1082,113812742193233),(1084,30225580726326077035724806),(1085,69823878815974173909311670),(1086,32342455320772237928316934),(1087,837748151007264798),(1088,1116979576859156510),(1089,1360145915297710094),(1090,1630414672786972770),(1091,70730536206127803474788490),(1092,23624130592),(1093,136349642858551),(1094,1117021362931564587),(1095,23622582301),(1096,8929210537655118545042),(1097,986402128183541899),(1098,990912328639144095),(1099,129207784284330),(1100,125358554357967),(1101,1711434386572542012),(1102,8043748777478558138458),(1103,58827899101234),(1104,1040455772025569414),(1105,1612345298024710199),(1106,129207784136843),(1107,1058466322848464911),(1108,8043465012764586795031),(1109,3959832618),(1110,1089970077414260850),(1111,1630427866859126826),(1112,119860794875994),(1113,810742502202261534),(1114,1067467474789310606),(1115,1121516168411824152),(1116,13651108582383788974135),(1117,986406529451647123),(1118,1058470171877425357),(1119,1040445877024710791),(1120,15705374892),(1121,8412701704141543784598),(1122,28790448160),(1123,73450914551752541345202310),(1124,1094503917571063974),(1125,1094503917638443174),(1126,8486430102296889712670),(1127,8966153565948462940307),(1128,1612416766616289350),(1129,1058466323049865370),(1130,8486470663288824971398),(1131,1094495120404332698),(1132,114363102093451),(1133,14631010397),(1134,16241279009),(1135,15302631633),(1136,118211393175753),(1137,120410617782426),(1138,968389382498336903),(1139,120410819149978),(1140,8486430074260350001227),(1141,1117026313418997970),(1142,1026942225236975816),(1143,8043600154838469697559),(1144,127248408177052279909048358),(1145,133605831188693),(1146,1094498968963555482),(1147,1058466322915647686),(1148,118211594494102),(1149,8121114680),(1150,1121523315976618190),(1151,50583642456090),(1152,481935743771099215),(1153,6107578442),(1154,75264118759690552886296783),(1155,1117025762320228430),(1156,1099011915513651410),(1157,8634067138824709456076),(1158,175925618802717),(1159,16711999696),(1160,2028466291749516082574179912728582),(1161,1704041),(1162,66497783078335928956305556),(1163,15570993325),(1164,360305564456271894),(1165,1040449725517127830),(1166,360331405865566240),(1167,745504),(1168,1040455773166624934),(1169,8043708259925788049435),(1170,70730204155700334916419614),(1171,8296213655892576140887563882840074),(1172,262173),(1173,6863008549520195027115),(1174,23879015370781403396653070),(1175,1094495670428688586),(1176,753689),(1177,114363102478471),(1178,968389382498762887),(1179,8486466158589753508040),(1180,8634058125577939419334),(1181,119857371365409),(1182,8080583716077746520086),(1183,1121523315976364201),(1184,1121529913046130869),(1185,282270278373169389826809610246),(1186,73450914556265487358607560),(1187,1540294300586926150),(1188,1040455772629557383),(1189,355814609279770649),(1190,8117414156033902870561),(1191,7674624745370176069774),(1192,1116992773749678110),(1193,13208386729564038815782),(1194,891425031574011810672575840326),(1195,15772278989),(1196,1058466323049701515),(1197,1441218405171912736),(1198,136905037242576),(1199,8670996655768945770638),(1200,96723216136065094663987232),(1201,1040449725516931207),(1202,981871590654828571),(1203,4026990624),(1204,14020043460559512240179),(1205,13208337187767973437495),(1206,64987511238522682488291475),(1207,71032804604059206840443037),(1208,1062978719843827884),(1209,11807033183452638183479),(1210,127008761372873),(1211,15839338695),(1212,74962366992199753001500882),(1213,1094504467595583690),(1214,1504253408134668358),(1215,102264782405665),(1216,103375628089504463476916294),(1217,1621361843598139471),(1218,990912328638914717),(1219,13873572905823675138120),(1220,16712040679),(1221,916177787583101432530488442964),(1222,129207784661197),(1223,119860592615502),(1224,198468560125986),(1225,63777848918048),(1226,8966176086146227085451),(1227,8412710681099866570888),(1228,123323642009943586420613158),(1229,127008761258150),(1230,63475173277808086433841299),(1231,8929215044004330766538),(1232,777500098112323837167787278395),(1233,1094503917571309772),(1234,128653464518689),(1235,1094498968963309715),(1236,128653061865505),(1237,1892553),(1238,120960977158219),(1239,136904500150425),(1240,1026942225773822109),(1241,1121523306982760480),(1242,152227352245898735853383168924944594676844371489284072748893200456),(1243,1044962122311057576),(1244,129208187199633),(1245,299613226909222228083157139490),(1246,129207784562893),(1247,30225580694789333429927951),(1248,136904500240588),(1249,9187537008981078949918),(1250,175925820325920),(1251,1094495670428213395),(1252,63779392733266),(1253,1612416773058781222),(1254,130306826453197),(1255,8634112154473641828406),(1256,6383294111765278867592),(1257,1540287703248683087),(1258,8671005660219421368459),(1259,1044962122311327951),(1260,1035945575999725770),(1261,129207314849999),(1262,8412701696994047139994),(1263,1666395090622799925),(1264,2028466291749516073564784185065478),(1265,13355924648408021327914),(1266,1116992773615460380),(1267,100066833784975),(1268,8412701699742826209419),(1269,226507180695612),(1270,1121529913046376658),(1271,1121529913046393045),(1272,1094495119531794579),(1273,1121523315238363341),(1274,1058460275534569670),(1275,129206509478086),(1276,16711811273),(1277,1121521665769595084),(1278,9187527987488173162550),(1279,16644751565),(1280,136355079962836),(1281,119859250151456),(1282,1747463182584586274),(1283,13208805619307515797602),(1284,544759813907237043329574289551),(1285,1058471271456186575),(1286,119857237147681),(1287,1044962120432017543),(1288,616558824733254072623346802720),(1289,1040449725315375251),(1290,66498484090639526938230929),(1291,1067467474789310662),(1292,124806650757288),(1293,5903674262249538740366),(1294,1026919682631073959),(1295,127558651453640),(1296,136905641263312),(1297,1121529363692978356),(1298,8966135483922270085149),(1299,116009685147786),(1300,6715331001493094449206),(1301,7748452263954849112118),(1302,990912328102027403),(1303,136351656902713),(1304,1094503917571096746),(1305,579421832554398342737652990090),(1306,1711427238203187229),(1307,1116992770998689846),(1308,8412683685340961161351),(1309,113813010653326),(1310,126456052187175),(1311,4206308038458818846747),(1312,123615100291544634567647238),(1313,175929981050912),(1314,1711543786435682336),(1315,122407096840658888262115334),(1316,655392),(1317,819754099772031030),(1318,16309305557),(1319,133606435250389),(1320,1062976520887861447),(1321,120960977551507),(1322,1121525515335344273),(1323,133605830647955),(1324,16711999597),(1325,601707171482019217629267410998),(1326,1121529913046163637),(1327,1712160),(1328,56631426072614),(1329,1896078671618916402),(1330,136903090577553),(1331,55616380669045303061651592),(1332,12282101793),(1333,990912328639144093),(1334,1099011914909573335),(1335,1630362445917470779),(1336,119857371389982),(1337,1012654900665982928595003260938),(1338,5839142982),(1339,15054128486196712063008),(1340,4219186907963404098265497017106462),(1341,1810464),(1342,56825306493165181198278796),(1343,3689767689094103990306),(1344,1035941176207327271),(1345,117279825469321911719968800),(1346,1116979579207491614),(1347,136903627358241),(1348,1292580927314640918),(1349,1053944579600334891),(1350,753696),(1351,10604478497),(1352,7896044219949998620695),(1353,8486186851288941322263),(1354,1117019163639873575),(1355,15570952337),(1356,8966144560948835467414),(1357,11437373169657520111647),(1358,11437373171306787553299),(1359,13356564232673705082939),(1360,1121523316110893256),(1361,8744693534779314937998),(1362,1824012830908153922),(1363,224856839266338),(1364,1837523629790265410),(1365,8486213926214093299735),(1366,409871000759697439),(1367,720655664368648273),(1368,1666447868389384290),(1369,1040445877024596103),(1370,208914994651196),(1371,1914089222441812010),(1372,1058466873409659027),(1373,13208332681419566997559),(1374,1747451634826797090),(1375,1058466322915647623),(1376,463914196288331787),(1377,11437499273196134129702),(1378,927827290380279867),(1379,129206509478058),(1380,3948013107173992423450),(1381,129207314784426),(1382,14955417426364607916704153666395979791),(1383,136904701354157),(1384,8195009592078595304595242908794914),(1385,113260301500449),(1386,1288072926284996630),(1387,8117526762517664342156),(1388,517946946456313882),(1389,13283268087715086483494),(1390,11807033199946923212832),(1391,14942159955973921456143),(1392,118210990161953),(1393,136350046027809),(1394,1558304301049831450),(1395,58827899101210),(1396,14630912093),(1397,8043618185727237677083),(1398,50031738748959),(1399,25233924197),(1400,1117010365869400213),(1401,981886983952621703),(1402,7637731257222756966542),(1403,16711999693),(1404,66196547657538609962229900),(1405,55617266144289887205113992),(1406,8080601732130087682126),(1407,1094503917570711699),(1408,62870046285209169762017416),(1409,100066161770529),(1410,126454441230369),(1411,711649014735487009),(1412,206716307046455),(1413,13208332681419566997542),(1414,564563830191873523129261367439),(1415,129207784554701),(1416,1117005969499996217),(1417,85772107784216),(1418,113260167282721),(1419,111829881506892948957519927),(1420,359),(1421,936836693155217423),(1422,128657491050589),(1423,10470228001),(1424,8523382168583667310797),(1425,13208386729564038815799),(1426,86871888756769),(1427,927843788423381007),(1428,10604445729),(1429,66496823744058005491163275),(1430,8670987648569691291786),(1431,136355751149778),(1432,1022435325195247754),(1433,8117553796212875042955),(1434,1058470170803527819),(1435,1504246261309030431),(1436,9150553451042148909206),(1437,8523422700980582080654),(1438,8670987639219748421766),(1439,1585317101915709472),(1440,10551803340134145040398),(1441,32156760381854259465367579331458244371956751253510),(1442,1117026308049682566),(1443,8523382168583599734931),(1444,353),(1445,745552),(1446,8634112156672665083962),(1447,62870046267198069988769932),(1448,381),(1449,544756487331852535073917247628),(1450,1058471271456170188),(1451,224308425990216),(1452,66496823744058005826723980),(1453,85214298890254),(1454,5903674260600472608903),(1455,517964540790104090),(1456,26297162157915291007500302),(1457,62871116326989076771250312),(1458,9150638968851158327395),(1459,57181517660198),(1460,981897982156300435),(1461,4462655047742850250367179798225035),(1462,193528878202912),(1463,347),(1464,371),(1465,517946396499173398),(1466,1932092074401251350),(1467,12765556771658043711519),(1468,57496048109911269118111202800784588822),(1469,335),(1470,14362001441),(1471,34458075482583139919085586),(1472,923325895078453384),(1473,122115528747780428418793504),(1474,12282167329),(1475,66524480462880),(1476,16711999520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c638c8aed0f45 0xbb44238b851421 0x1c2c0d587668bff 0xcec30048698dae) (w 0x131413582350b26 0x2a42c1829514e2 0x14643e287c70066 0x14c429784e709f2)) (q (w 0x1a9c4b386950fe6 0x21a416b85f10fca 0x97417685ff0052 0xba415a8847170a) (w 0x1d92019c863002a 0x8d446d86b90a4a 0x2bcc06a829502fe 0x14a417489410af2))) (q (q (w 0xe5c5c284090972 0xd6c1b489f5072a 0x1bc046802b037e 0x2704220843d11da) (w 0x21c451c85231266 0xcc08a833311ca 0xce43180090e72 0xca046c8131381)) (q (w 0xce4238b8514be 0x1f5c3fe86b50b49 0xbb40e08037010e 0x3560828871034a) (w 0x111a0dfc2ab15f5 0xe401a80d30656 0x6fc4e8800b03e2 0x3541768a8f0382)))) (q (q (q (w 0x6945348087006e 0x239201ac1050066 0xd45c240d5822a 0xde402a8514806b) (w 0x19c02a805e8383 0x15604188d906da 0x19e0aa80810345 0x27120f8c0891031)) (q (w 0x2bdc4e0425d9046 0x28640cb426b9026 0xbc51c42ab943a 0x30649080c113ce) (w 0x872195c5650621 0xdb61e78ac7104e 0xcaa033c1b700cd 0x10da195c3310e5a))) (q (q (w 0x15242a684dd017e 0x1cfa292c577088f 0x15260e281c913c6 0x11de23b83df1201) (w 0x166c55382a312cd 0x2cb22bbc7b10e86 0xd1c4dd45798d06 0x1fc43f3826f0822)) (q (w 0x1294254838b12ce 0x6d43be87431692 0x1ba22d2c6e9054e 0x238c4e045ff9262) (w 0x192442183ff0d6b 0x1ecc1eb83e90a46 0x15862b0871c8e5b 0x29da2e8c2b90ba1))))) (q (q (q (q (w 0x6d43d8877d0aee 0x1e6c247875c8aef 0x15dc3c6872d05d2 0x24a43808a6b07ba) (w 0x208431f87c108da 0x17443b781b50fbe 0x123e2d286e90bfe 0x1ba43d384731261)) (q (w 0xf2c30e448f891e 0x2cfc5468a4908de 0x1b222bbc7df1042 0x2bc22d448f891e) (w 0x1f7c32381410fc2 0x1c04535876e8b4b 0x14038849d0df6 0x92c31a86390f7a))) (q (q (w 0x1df43a187a707de 0x11cc1ee88dd0f62 0x10a407380ed081a 0x18fc2d08691085a) (w 0x129423683c30626 0xfbe46e87df1042 0x1e9c1b4843b0621 0xfbc3cd832708e6)) (q (w 0x208446e87b3094a 0x123c1e183c10fbe 0x237444743ef87ae 0x124c14b8a66881b) (w 0x6040bf82d1012a 0x103438081bb019a 0x35c09984a508da 0x20c3f181910c92)))) (q (q (q (w 0x123c1f7806f010e 0x1f7c41085a111ba 0x81c0698a00810f 0x1a44568039055e) (w 0xdc01580a5037e 0x2d4a103c48f0376 0x81c05142af8376 0x6ec066812b0c92)) (q (w 0x102c1884207891e 0x4c40e9803d0c36 0xb442498297054a 0xabc03182070302) (w 0x26bc3cd87c10a8e 0x6243d986170fae 0x1d0c3be849f01ae 0x1f40c881330f62))) (q (q (w 0xf1c24781bb0b42 0x1e3452483cb0792 0x2084252846d010e 0x182103c8dd0fbe) (w 0x74c2d380cb05ba 0x165c2c5861d08fa 0xd0c01083c9026a 0x2ac03e87810766)) (q (w 0x29ec2344061826e 0x1e9c030835b0197 0x4cc10387010276 0x1e3403e849f0322) (w 0x16fc2d0862d010e 0x1ec43be87430fbe 0x18a41d9406191ba 0x11ac233835b08da)))))) (q (q (q (q (q (w 0x192c5b68462810f 0x64431785c106b6 0x1b22043c0870266 0xd6c2b5406180c2) (w 0x1860308560826b 0x2de209dc44f0f85 0x2e1a103c3e701ce 0xd1c43342af954e)) (q (w 0xfbe19484aa85bb 0x26820cac1470329 0x23ec46e855307fa 0x168c30989c50fe2) (w 0x126a205c2d70b12 0x2324030440d8616 0x2c2427786ea891f 0x1b9424dc4e309ce))) (q (q (w 0x12ae17a8698893b 0x138e23784710e61 0x278209dc13b0945 0xeac1db835f0242) (w 0xf2425087310ba6 0x20843f9813b0796 0xf943ef86a70c8e 0x1f7c316831b07be)) (q (w 0x48637086d90da2 0x128442a83e300c1 0x136c09d84ad0796 0x4cc21b81eb0626) (w 0xbb417581a30daa 0x1b440048111010a 0xeae1ee81a50dc2 0xa3455e80b50b15)))) (q (q (q (w 0x35c0f58ac10516 0xbb446a897f0daa 0x1b8436c86d105d6 0x17ec26783a707ba) (w 0x1b741d58b290b12 0x2084323862d0242 0x2ca435387f30fbe 0x181c28a41218522)) (q (w 0x113c17a82090dce 0xedc119835b06be 0x48403d81ed063e 0x1f9431685e70d2a) (w 0x2daa090c7df0b12 0xeae0aa86ad083e 0x18c1d588df0141 0xa4458986e30102))) (q (q (w 0x18021efcb29034a 0x18b41db82f508a6 0xd921f1c23f0fbe 0xd6c1af86e7096e) (w 0x107e3ef862d076e 0x68c03783e300c2 0xc4c19b86d302a6 0x1b541ef8349086e)) (q (w 0x2c4c17582ed12fe 0x1b941ee81a51652 0x46c03343df8242 0x1d4488813a8237) (w 0x1b84368841f00f6 0x1f9432583e500c2 0xa2a09dc7df0c5a 0x126c0f383e385ee))))) (q (q (q (q (w 0xbac09d8313084e 0x16242fd81210dca 0x1b7436a87e50d12 0x2ca458983df0236) (w 0x52c25541218522 0xea4251413b8416 0xc542c584e308aa 0x191c21584290042)) (q (w 0x1f7c09d864b0c7e 0x66428e413b8fca 0x1b9c28c85150412 0x2a42d1835b06ba) (w 0x1b442c489031202 0x484175897f08e6 0x48659482ed0daa 0x52e1e8806b0141))) (q (q (w 0x1ff418883270f31 0xd2450d86d2862b 0x22429180a100c6 0xe0451d435d87ae) (w 0xf5c3cc43d1896e 0x7ac26d83df8626 0x2c5c03083d10dca 0x1b6c044844d095a)) (q (w 0x1a9434086a70fe6 0x146423980a887a3 0xf0410e83810a26 0x52c22683d715ea) (w 0xd7436e811b07a2 0x1b54175897f0296 0xbb409086db0112 0x6941488b291626)))) (q (q (q (w 0xc444d886528243 0x1e64014834d0da6 0x141c28c83d70a52 0x8341ad86a70ce6) (w 0x1b9c0d8814b12fe 0x2244af81a305d6 0x48436f81570dc6 0x2ca458982ed0236)) (q (w 0x1272014c1a50522 0x289c21783130636 0x52e06b86db07ba 0x26c405483db0cb9) (w 0x18fc0a5846708da 0x1b8c3f287df0d12 0x2ca417686d502ae 0x8fc2a786748297))) (q (q (w 0x87628c80a88363 0x271c23689b106a2 0xbd417b81b100c2 0x168c0d180850da6) (w 0x1b8c2c4814b0bf6 0x2ca417686d502ae 0x1b7c175897f034a 0xbb436e811b0242)) (q (w 0xa41488b291626 0xffc04286d28053 0x1b8c1a488c30346 0x82411f88aa8237) (w 0x26541bd805f00c2 0x26c10288c080bf 0x18c02f8007007e 0xbac4bf811b0102))))))) (q (q (q (q (q (q (w 0x48436f81570052 0x2ca458982ed0daa 0x182014c1a50522 0x1884030403f90b6) (w 0x46e2a8806080bf 0x46a0a5c879057d 0xd361ee84ad0a7a 0x1820cac07d0329)) (q (w 0x1a544b44351919e 0xd763f2860111fe 0x27221e8c07d0c85 0x1d221edc3e50aaa) (w 0xd8422d441f828e 0x5041034427828a 0x25e42b38908840f 0xddc4d88b32889f))) (q (q (w 0x1156425806088a7 0x1821fec3fd00c1 0x93c030424d849a 0x126e2a58060849f) (w 0x18224ec54d00c1 0x202c03044b7896e 0x12d629a84b489c7 0x18212dc53504b5)) (q (w 0xfdc03043f387e6 0xfee1fd806087ef 0x182201c40300c1 0x14d412f44018802) (w 0x96629a825884bf 0x182283c56300c1 0x14d4343425384a6 0x14a646b80608a27)))) (q (q (q (w 0x18225dc5350975 0x23ac030454791ea 0x15364bc80608a97 0x1822a7c7d500c1) (w 0x105c030455191e6 0x15864f78060882f 0x267a2b1c97b00c1 0x27c403045678a6a)) (q (w 0x16fe52680608b4f 0x1822e8ca4f00c1 0x9d403045ff938e 0x78e0f1806084eb) (w 0x182303ca5d00c1 0x1334030462194b6 0x18a64a28060899b 0x182317ca6d00c1))) (q (q (w 0xd64030463990aa 0x190e54c806086b3 0x182324c94100c1 0x28c40304405880a) (w 0x1a1e48480608ca7 0x182356c85f00c1 0x269c03044c7898e 0x1b665a280608d93)) (q (w 0x14da248c49100c1 0x295c03045378a6a 0x1b8e43080608dbb 0x182374c92f00c1) (w 0x14d448346fb91e2 0x15a629a85688e03 0x18238ec8cb00c1 0xab403042c98592))))) (q (q (q (q (w 0x1960328060855b 0x1022396c5351445 0x27b403044098a6a 0x1d0e29a88908e73) (w 0x1823aec99500c1 0x9540304765904a 0x1dbe512806084ab 0x1823becaff00c1)) (q (w 0x268c0304447888e 0x14d629a87928f1b 0x1823c9cb2f00c1 0x1a4c03045258a4a) (w 0x1e6e46380608d27 0x182159c2b300c1 0xff44364061889e 0x1e9e14e8966889f))) (q (q (w 0x1ec635384af156d 0x19223d9c2d70b05 0x21d23dec2ad0972 0x6d409047c180de) (w 0x1f1614e8b728243 0x23ea162c23f0589 0x6cc49447c7945e 0x104c2b347d58de2)) (q (w 0x1f1c3af446388c6 0x202e439856e8f8f 0x29ea411c12b0139 0x15ba412c709035a) (w 0x1f94344875f0aaa 0x155c2ac87ee9087 0x1c843aa8a7e908f 0x211c3f882a50e9a)))) (q (q (q (w 0x2a341c58843068e 0x1f9432581ad0fb6 0x1d3439087550ebe 0x6d436a47db8e12) (w 0x212e0d986f09087 0x4c609884f51605 0x2d7458144f5834a 0x6940bb80cd0e46)) (q (w 0x694098884b00c6 0x69404d884b00c6 0x20404287228263 0x14c412817e82ef) (w 0x69427a808100c6 0x2c0a27ac1311096 0x212c27a80cd02ee 0x9dc5b141318262))) (q (q (w 0x54c0d18a7d161a 0x13d6096812705d6 0x2c0a412c0c30939 0x212c0d2875709ea) (w 0x5dc04d44f58262 0x13d60d284f51606 0x322138c2711455 0x54c48a818104e6)) (q (w 0x4b420d841304e2 0x212c09382eb034a 0x2c0c3af87f10b3e 0x1d5c27a806b135e) (w 0x49e09882971096 0x28a4066841902fd 0x212c0d28b0302ee 0x4b60938095006e)))))) (q (q (q (q (q (w 0x2c0c51481250345 0x49c01b884b034a 0x1272093c6b7025a 0x49c421412d846a) (w 0x4c616b8966824f 0x22220bbc4730d3d 0x6cc37942718c96 0x19de4bb867689eb)) (q (w 0x1b2421c0ef0fc1 0x4f43d4484b8882 0x15c43e982f8827b 0x4f438147d3853e) (w 0x215603480a4827b 0x27242dc2ed024d 0xbd40d8435786ae 0x21860da802890bf))) (q (q (w 0x64a37ec1b30df9 0x2fc321483f907e 0x2fe13a803f0dba 0x2fc01f82c90c5d) (w 0xff435a42758eae 0x6f404e42c98eae 0x1bc21b80270d6e 0x49c0c7819101ae)) (q (w 0x192c0b385c10e12 0xe641d08441094a 0x5840b5848b0c42 0x49c2a582c90266) (w 0x11b43ab80bf07fa 0x112a0b3c2750aa2 0xcdc21b810712ba 0x27341b783910972)))) (q (q (q (w 0x1ba40b38309061e 0xf1c48c41bd87fa 0x4cc25b890b0d42 0x192c447427588ce) (w 0xdd43a78ad50b82 0x49c06b82750972 0x1bc434986e902ce 0xff444a870914d6)) (q (w 0x138449641bd837a 0x10dc47283130e9e 0x49c44a8709037a 0x119c09986e906b6) (w 0x28bc20541bd87fa 0xdbc4e087d70ebe 0x1d5c21b83370972 0x1d2c374816707fa))) (q (q (w 0x1f8438441bd837a 0x6f406b81270222 0x6f61fe84670266 0x27341b48a510679) (w 0xd2c20e87c90622 0x2f40618437093a 0x119c02d81bd0e46 0x59c1fe87570dd2)) (q (w 0x4b62a9812c82cf 0x1c8a0b3c41902cd 0x24cc3ab89e914a6 0xc242438369079e) (w 0x1f5c3e341bd8faa 0x29aa13ac7571382 0x140c545857d1562 0x9d44ec835b0762))))) (q (q (q (q (w 0x1a8c23686810ce2 0x1d644e78a8d0d4a 0x2d543ad87d5024e 0x261a13ac757037a) (w 0xd1c30d82c98cd6 0x11ec3e8833d8ade 0x2a343528a490716 0x133c196875f146e)) (q (w 0x12d4093874d0eaa 0xd2c52f82748697 0x1d5c09381bd16aa 0x9d60938a5e837b) (w 0x247c3a981bd0e9d 0x26143f6440b824e 0x1d6407183d507ba 0x247c3a9840b121e))) (q (q (w 0x2a3423682750faa 0x1b4352863d024e 0x38e3ab89af1382 0x9d61f084111391) (w 0x15042b782630e79 0x273c13a8a3711f6 0xe2c3a687210eb2 0x1f440938a49151a)) (q (w 0x9d63af86a50d02 0x1d5423d8a370679 0xcf63af838b0e9a 0x49c5248a8d099e) (w 0xf8607186a50fa2 0x1b44a383430fdd 0x1d5451782a50fae 0x29243ab874d0e42)))) (q (q (q (w 0x1a9431e847108de 0x49c54680e30ebe 0xd1c423440b8ea6 0x1d5420587e70fe2) (w 0x11c4524874d0e42 0x49c54680e30ebe 0x38c3ed440b8ea6 0xf845aa82748823)) (q (w 0x9d6071840b0eae 0xf843ac881d08cd 0x1f5c03682750e9e 0x49c546846d0eae) (w 0x1f540ab86a50c7a 0x38c3e3840b0822 0x262c257833c81c7 0x15bc1a383070c6a))) (q (q (w 0x1d54524875f0fa2 0x1a94340874d070a 0x247c51b8a8d08f6 0x38c4ff8425024e) (w 0x9d44c6875a84eb 0xc1c31a898b095a 0x1f44340856f068e 0x1a94524875308f6)) (q (w 0x28dc212891f151a 0x1d343aa875f13fe 0x9d60718385024e 0x12b44c6834b139d) (w 0x49c48f875301c6 0xd2c4da8758867b 0x197c13a856d0eb6 0x1a8c33886a50d02)))))))) (q (q (q (q (q (q (q (w 0x18d4552866b067a 0x6f43a783cb060e 0x1d54524891f0ea6 0xe140938a8d08f6) (w 0xe920dec74d01c6 0x6f41b782758a3e 0x11b41e386b700d6 0x247c5468a490ea6)) (q (w 0x38e07187d5024e 0xbe20dec27304b1 0x2dd43ef4259853e 0xcbc0418b06860f) (w 0x1a9431e842a8107 0x10343ff8406867b 0x16c0bf434b9026 0xf74183438580a2))) (q (q (w 0x102e0dd8b2a87c3 0x2a3a206cae9094d 0x298a1c2c1a5070a 0x1c9c25786a5047e) (w 0x2284208c67b0c6e 0x74439182eb0936 0x10cc21d87fa88df 0x26f458744339026)) (q (w 0xc3c1b7856688e3 0xc4640983108a07 0x237a2b3c8130fad 0x204c2a6457d9026) (w 0x4640980108a9b 0x2a007c813001d 0x204c4fd400b9026 0x1a8640989b08c43)))) (q (q (q (w 0x230a35ac813135d 0x204c1dd473d9026 0x1d5e40988188777 0x1c1a3e3c813106d) (w 0x204c41c47079026 0x1f5640988988f93 0x190a0bac81302e9 0x204c59d46439026)) (q (w 0x1f6e40989dc8faf 0x1242203c813080d 0x204c33744919026 0x1fbe40989968cdf) (w 0x1ff23fdc81312dd 0x204c58647fd9026 0x1a0e40986828fff 0x46240cc81310f5))) (q (q (w 0x204c3e541199026 0x20764098a1e8f97 0x282a35fc8130d7d 0x204c4af48379026) (w 0x211e4098aa09073 0x3023c6c8130f19 0x204c15540c19026 0x7c640981f08557)) (q (w 0x2d522bcc8130af1 0x204c2cf48639026 0x18640980608b3f 0x114a18ac8130629) (w 0x204c15944539026 0x2fe40980be8567 0x10b2409caa705f1 0x11644f083a901e2))))) (q (q (q (q (w 0x18fc25083cb11fe 0x1d321d4c7df0c8e 0xbf42fe486985d2 0x1c322fec7610602) (w 0x27cc046486d85d6 0x19c452c860e90e3 0x1f9a439c4ff0d46 0x1dfc14f852b09ce)) (q (w 0x19c4307851910e6 0xc1a295c4ff0d46 0xc0445c460f81de 0x26f43c6477f85fe) (w 0x276c2034873896e 0x1dea43ac33106ea 0x1e0243bc52b10e6 0x21dc3b9887b96f6))) (q (q (w 0x2dda43bc2fd05f6 0x1dfa447c2ff05fa 0x21de43b877f96e2 0x1a843ca81a90de9) (w 0x101c41683290eea 0x11a403784150faa 0xbec1ba883911a6 0x6a6295877b05fe)) (q (w 0x105625b898d0f19 0x1e5617e82fb10f5 0x3bc19a88a716c1 0x21d40b487750c12) (w 0x1dcc0d4813302d6 0x1dec17f82fb0f2a 0x6a643b87610a56 0x183e17f82fb0c1d)))) (q (q (q (w 0x159c59484730061 0xcc44fb82ff05fa 0x14ac3bd860f0eea 0xc60d487770312) (w 0xc40d4c7950ee5 0x1bd2307c86d0063 0x151c0c2877708f2 0x95c05c80c30aa2)) (q (w 0x88423884cd0622 0x25c410481df043e 0xbf422a86771312 0x183c3b084b704fa) (w 0x1e3205cc52b0ef6 0x14ac3bd80b90a3e 0xbac3b040b98efe 0xc6018870d0172))) (q (q (w 0x223a05ccb7b076d 0x29820c2c70d16de 0x1de418082fb03d6 0xbec53a40318062) (w 0x206210fc77505fe 0x17f2110c4b70b7e 0x1dec018874d05d2 0xc06018886885ff)) (q (w 0x2144294857d11b1 0x24b223cc3fd06ee 0xbec099852b80fa 0x154638681ad05fa) (w 0x154432180d70fb1 0xbf417d870d035a 0x1ab223cc4790ee6 0xc43a684790226)))))) (q (q (q (q (q (w 0xf1c285852e8227 0x1dcc046891d0f26 0xbf417d837506de 0x1ba438681ad07fa) (w 0xe5c04f86ba85f7 0x10dc1bf80270722 0x1d34349811501aa 0xff437481130062)) (q (w 0xe4452842fd85f6 0x132c1bf8437139a 0x18243b2810d0d92 0x1d3437482fb05fa) (w 0x106408983fd0062 0x44e018874d05da 0xbee01882ed0e99 0xaca089c113043d))) (q (q (w 0xbb4386421f90e6 0x44c3bb8761111e 0x191c17480310e9a 0x44e018874d0fbe) (w 0xc43a682ed0309 0x1dcc2bc8776830b 0x17f43ca888f0ef6 0x1a8c32282e90ec2)) (q (w 0xbec38681130976 0x1aea018c0310e9a 0x44e037824b07ae 0x1f6c2428329080d) (w 0x64437a813308d2 0x20c42d081131682 0xc417d870d035a 0x1d840c2877706ea)))) (q (q (q (w 0xc0417d870d0352 0x5140c8403185fe 0x364539411380e6 0x19bc29740d98062) (w 0x6a628c8538830b 0x239a159c7cd031d 0xffc39e42fb87e2 0xbfe1f8831085fb)) (q (w 0x14a2180c45d02e9 0xf5c291437f86ea 0xe5e20d8b388723 0x250a17fc2ff02e9) (w 0x201c1468a9b0086 0xc42e585fb097a 0xcc4348806c88bb 0x4345a344798626))) (q (q (w 0x133625b84cc8997 0x22f20d7c1af0e51 0x1f5c21b83fd096e 0xcdc01685d10f1a) (w 0x16fc2a6402d896e 0x158a291c4b70802 0x148c0e6805d0a3e 0x12dc3c68805005a)) (q (w 0x24fc324800e80bb 0x10c431c4523896e 0x86410d85231142 0x1e34402802d001a) (w 0x24aa10cc05d096e 0x1c7412781f903b6 0x95426385250236 0x17410c81cd0802))))) (q (q (q (q (w 0x12dc3c68805005a 0x1ec03a858a80bb 0x1242d541db8062 0x1d5a0fcc03107a2) (w 0x286a10cc06d01ae 0x8c422e424f836e 0x3bc3f1858900ee 0x148e274856e898f)) (q (w 0x70c0e48b0b0e75 0xbc19b848e8a4b 0x2dec59b402d805a 0x14e61178b40805f) (w 0x218c3fc83990495 0x2f401f83510972 0xd0205ec0c50186 0x13aa061c6130b46))) (q (q (w 0x1ac53e43418cda 0xce41d68a488aa3 0x3bc3f143ad8fc6 0x20bc4df88828ac7) (w 0x5d22dfc0310d4e 0xbdc42f417581fa 0x6e404481a28ba3 0x1826085805c8bfb)) (q (w 0x25b2307c22f0d31 0xc443e46778802 0x164601885908d5b 0x165a002c0310009) (w 0xc42cc45978062 0x1aee01889268b33 0x1cc230dc0310c35 0xc430e46f58062)))) (q (q (q (w 0x162e018858a8c3b 0x291a2c7c0310b1d 0xc4192470d8062 0x1ca60188a40864b) (w 0x19e20d0c0310341 0xc455246798062 0x125e01884968e63 0x2b7a3a6c0311551)) (q (w 0xc42d547618062 0x1d9601888788b57 0x11f219dc0310675 0xc4124447d8062) (w 0x1dce0188acc8493 0x2d0a0a6c0310299 0xc43a047758062 0x5e01880168e83))) (q (q (w 0x15da3bbc03114ed 0xc431d45778062 0x4ee018813a8c77 0x2002018c0310295) (w 0x10a2096c7f1025a 0xf741bb83c50626 0x1a9431e8053056a 0xad20a5c3fd05d2)) (q (w 0xf7429482e914ea 0x11ac1fb84070626 0x15f41e0440786ee 0x57c029814b03f6) (w 0x3417482ed080e 0xfa435c414b86ee 0xad41f0845283f7 0x266c3578023003e))))))) (q (q (q (q (q (q (w 0x79c09c85971242 0x22c44186b103a6 0x1b0c359804100de 0x21742c485e707d2) (w 0x2b9c11d82430266 0xfa436382d7113e 0x7ec1bb814b096a 0xd2c20983ba8047)) (q (w 0x14dc01141fb8662 0x1d0a011c14b03f6 0xddc00684250892 0x1cdc17f43bb8296) (w 0xcbc0c980d708d2 0x22c3ef85a10d62 0x23841f4806f00a6 0xddc01183bb056a))) (q (q (w 0x114c2dd8a4885ff 0xf041e387d507e2 0xeec15a88e107d2 0xba417f83770046) (w 0x1ae432886ae8047 0x144c59283c70a32 0x14dc3a1815f11b2 0x1a0c17684bb03f6)) (q (w 0xddc00683e90046 0x4e434c40238296 0x3bc54484bc8297 0x1db44ad87be83f7) (w 0x1c04142ff8eb6 0x2a34449808b001a 0x20e1bb846908da 0xddc28a89db0f95)))) (q (q (q (w 0x22e041805300b2 0x1b1211bc2370dd9 0x2fc3638a3d04a2 0xfa41e2858d0626) (w 0x14c0118377000e 0x22c25c808302d6 0xeee0af8a8e8117 0xeea1f0c2410519)) (q (w 0x19421ddc08302ca 0xb1438d85150a32 0xf041e380590266 0xddc01187090776) (w 0x1c2c0af86ed00a6 0xb16041816b02ca 0xb140fa82d515cd 0x57c09986ed0e16))) (q (q (w 0x20c045816502d6 0x1d2c16d8698858b 0x4cc4218a8b0de2 0xb141dd816b02be) (w 0xddc045868d00da 0x8e011808300a6 0xf04011842310c5 0xddc041805900a6)) (q (w 0x8c55c8b3c8047 0x14e529802303a2 0x124c1e5826f10cd 0x6b452487f10fce) (w 0x22e1fe84668107 0x283a137c2350191 0x2c644a942c5866e 0x147c0e0836c85b7))))) (q (q (q (q (w 0xe2c22841c1879e 0x14ec144436d8686 0x2052144c29f0ae6 0xd8c1084377822a) (w 0xafc02482c08423 0x180414087e086c7 0xfa62c585928777 0x14e55f837500a5)) (q (w 0x93a1f8c4b70c71 0x6b4385440781f2 0x108e50c85108827 0x1c144a888fb092d) (w 0x1f7c348862d0c7e 0x2e2224c31b1696 0x110436740b98636 0x13bc2b4819a88a7))) (q (q (w 0x11ae27c87868337 0x1f8403c81410b31 0x1d542bb80d90fc6 0x1f7c2d081130e42) (w 0xecc1c4869e8227 0xe263ef862d0792 0x3da1d9c26505f1 0x147c18840f78b1e)) (q (w 0x162c2628592892f 0x71411f820b0a82 0x1a64105876489f3 0x144e2c485a30582) (w 0x1d5a29bc58f0c3d 0xdc43ed44338866 0x15a620088248a77 0x5417a85130d71)))) (q (q (q (w 0x49c3f2868915de 0x139c40845778d96 0x49c365829f0fce 0x21422082ed0ace) (w 0x102620484368c3f 0xa3e1478afb04ad 0xbac17684410aed 0x44430f81a30266)) (q (w 0xe7404d4577834a 0xdc2b381a50146 0x26e430861f0aee 0x1a822bbc4b90a95) (w 0xc34350461f95c2 0x69401b80a4861b 0xcbc547856700d6 0x18e604d8b290136))) (q (q (w 0x2ca4197843b0cdd 0x26e04d86390ca3 0x11961ff815b08c9 0x26c2328a2d160d) (w 0x1196547861f151e 0xdc659483710acd 0xc340c082731229 0x2c1c06683ff12da)) (q (w 0x2ca404d81a506e2 0x2a3c23283bd151e 0x58c17e42738136 0x263423742fd8216) (w 0x7441db83130ace 0x266c208430d85da 0xc341ad87db06ca 0x1f7c332862d0aa6)))))) (q (q (q (q (q (w 0x172403783dd0396 0x8fc2fe81a30e7a 0x97c00980290692 0xbb40da80bf024e) (w 0xbf404d81d10e4e 0x1f6a12fc273034a 0x40c0d18057087e 0x35c3e2430d834a)) (q (w 0xd26014829100ce 0x22c350834f06ad 0x20403181270692 0xc34148897f05da) (w 0x97e13981a504be 0x40c0d180810291 0x26c12f8b1f0b76 0x97e13981a505fa))) (q (q (w 0x97c0b281570291 0x97e04d827305fa 0x1c0a139c3eb0769 0x49c0d989e5025a) (w 0x1d400285af01ea 0x152426e827300f6 0x314053877d0dba 0x1f7c3168313141a)) (q (w 0x2b6207ac6a70ce6 0x235407a812d85c2 0x97c04d8425162a 0x49c099811d09ea) (w 0x3d60628437163e 0x1f3c25c812d0db9 0xc4422080f503e2 0xbb409388f90876)))) (q (q (q (w 0x16ec27a8189033e 0x3140998b1f0206 0x1bfa062c25f02de 0x13741af84a10ede) (w 0xc4c13983b7076a 0x10041a884370c12 0x17ec2e840f5941a 0x18b407a812d8b46)) (q (w 0x1bc0a487df0b12 0x17f40d18127162a 0x26c0d280c505da 0x40c2dd84f504be) (w 0x11d437f40c5963e 0xe6c28a82e115ce 0x10ec050834f0622 0x4cc27a825f141a))) (q (q (w 0x68c02c804f00b6 0x40c2dd80c50102 0x21ba027c1a5163e 0x97c21d80598242) (w 0x40c090889c818b 0x8343e7867a81eb 0x4cc41584ab062a 0x69403381a3049e)) (q (w 0xc52090c0890136 0x48407a87fd00aa 0x40c43040f584be 0x16612f80588243) (w 0x6a20a4c15316b1 0xe0c33d83a5041a 0x73439385c9100a 0x6940a4873503a2))))) (q (q (q (q (w 0x19c07a825f0136 0x4b42c440f580d6 0x16424480f482df 0x13c12f80c50242) (w 0xc42062c0c50cde 0x159c43040f591f2 0x55443540c5818a 0x10ec39b859e8243)) (q (w 0x54c048419f8522 0x26c009809b034a 0x23ea048c2910206 0x89c17341a9853e) (w 0x1340bf818304f2 0x67c14881030346 0x694062809102aa 0x2ba42514183809e))) (q (q (w 0xe941e387e50c96 0x68c02680570306 0xa4408181a502aa 0x97c027819f0122) (w 0x3141488567018a 0xe8c1ce852e809b 0x4842b380130292 0xa44081819f009a)) (q (w 0x26c0d2804f018a 0x13e4b28ad8809b 0x24656c82f316e5 0x1272062c04d0ca1) (w 0x26c05b41218a0e 0x20120aac04d15c6 0x179426d8209095a 0x1f3c4fa806f0626)))) (q (q (q (w 0x60e0f586a50cbe 0x60c4d28b1b1105 0x179c0aa812703d6 0x2c1420981a50b12) (w 0x10fc21d831100d6 0x13454780c5065e 0x1eca0aac04d1652 0x31440541838aaa)) (q (w 0x1a540c185190aaa 0x104c3f2868915c6 0x166c30e419f809a 0x7c607e8350839b) (w 0x185a139c37304e9 0x26941af845b0266 0x1f7c323856704e6 0x23541ee832f00c6))) (q (q (w 0x97c49d8489018a 0x1640f88b0715a6 0x67c547809b02aa 0x48c0524273809a) (w 0x5c45a7412380c6 0x18c139812302fe 0x26c0d2832f160e 0x12240268a8f018a)) (q (w 0x1640cf81f104be 0x134543405982aa 0x97c244405980b2 0x69404980a08247) (w 0x1ac0bf8a130136 0x69421f83110246 0x10ec00680c5009a 0x13419780cd00b2))))))))) (q (q (q (q (q (q (q (q (w 0x208a049c04d151e 0x6944a6818702e2 0x314244832f151e 0x24c583806304be) (w 0x1341978a8f0136 0x185c236889a8247 0xcbc54786a3108a 0x5c4244861682ab)) (q (w 0x10fc188825f018a 0xcbc54780930876 0x146433e4171809a 0x269409983a506be) (w 0x122402e840b070a 0xcbc54780631276 0x2d440c1419f95a6 0xe141d241838a32))) (q (q (w 0x9ce1978a8f00c6 0x60c139817902a9 0x274092812b033e 0x48c16881710656) (w 0x2c1c1888ae300c6 0x1104547832f0826 0x694049843b087e 0x314026825f0136)) (q (w 0x1345948059099e 0xd3c02b8b00809b 0x5d43508b07007a 0xff4045852911c6) (w 0x2ca404d81a502c2 0x15e026832f151e 0x138c0ac80cd0ced 0x2ca4026809b160e)))) (q (q (q (w 0x19bc0524059951e 0xb8c069800f0076 0x12244a687f705ca 0x57402b8b29034a) (w 0x2a3c02c8063009a 0xb8c0be4057865e 0x96c167405981a2 0x57410a82e90127)) (q (w 0x1a41728505160e 0x13404d81a503be 0x15c1978a8f1652 0x6945c0856680af) (w 0x2ca402b800f0076 0x57402c8a8f065e 0x6940268b29151e 0x4401d87ee813b))) (q (q (w 0x564066805902fe 0x26c0d2809d160e 0xcbc5478b29009a 0x1ac2b3403b80ae) (w 0x2ca4547832f0076 0x1eda01dc04d05d6 0x1c8c14e86d30882 0x75c3f2860b138a)) (q (w 0xec39381d903aa 0x4c2026c2eb05da 0xbc428940578076 0x7ac26b84bf00b3) (w 0x16204dc6a50cbe 0x4cc00a809b0982 0x6dc08881a300ae 0x1d4a02bc04d010a))))) (q (q (q (q (w 0xec02b8059923e 0x4440d1815705da 0x15e0268085036e 0x116c58e835f131d) (w 0x1f7c323813308ae 0x6dc0d18157102a 0xcdc21b83dd010a 0xb5c573409b8222)) (q (w 0x55c099809b0f4a 0x2140db81110346 0x27648f87a28137 0x68c0ab803b0136) (w 0x26e0888085036e 0x172052c03b0139 0x26c05283370812 0x6dc0d1815700ae))) (q (q (w 0x15e0268111010a 0x55c3b3803b123d 0x2140db81110346 0x136175804d00ae) (w 0xc44035839f02fd 0x19bc0c2853106aa 0x26e1fa80bb00af 0x54c0db800911aa)) (q (w 0x296085824f0112 0x1340a981b70135 0x2ce4337890e8137 0x14c205dc0cd019e) (w 0x10740c081bd088e 0x3243ff80570836 0xbac17681b70176 0x26c0858153049e)))) (q (q (q (w 0xeaa026c04d014a 0x6dc05081b70afa 0x19c08180630102 0x1f2421b404d809a) (w 0x16c230838080af 0xea458e84a280c7 0x1e943ad87af0e7e 0xbb43ef88210f16)) (q (w 0x20601d89a516fa 0x221c04dc3351465 0x1c20284b90102 0xbb4175828f010a) (w 0xec5ae81570266 0xdc0d986ff034a 0x26a44d280ff0d8e 0x1c04d8ab28103))) (q (q (w 0x17ec17986748137 0x1ee40f5858915b2 0x244074813a8143 0xf94050809b0f16) (w 0x4cc0ab87a50102 0x1ebc39f808516ba 0xbac3b682ed0eb6 0x26a436381b30dfe)) (q (w 0x26940d2803b16fa 0xa2c0f487648103 0x16242fd82f71002 0x1db4176875b0f5e) (w 0x19c06b804105d6 0x269436381b30dfe 0x167a020c0810cf6 0x29f40c083a10836)))))) (q (q (q (q (q (w 0x42033c153019a 0x299c29882770406 0x2061128095012e 0x1fbc29380990a5d) (w 0x101c03380810292 0x6cc37f804101f2 0x6944d289a90d8e 0x164431183668083)) (q (w 0x10b41a184a880cf 0x19ac27540818e9a 0x5043f040858c36 0x6c00e82508123) (w 0x124025826c812b 0x26611f828c812f 0x1e8a04dc4ad11a1 0xb5c3d340a187aa))) (q (q (w 0xa3411a834c814b 0x2b5205dc1eb1576 0x97440f40c58b96 0x33e15386f88193) (w 0x167431e82890855 0x1cac1b640d38fa2 0xeb45468a490f0a 0x1f843f18043003a)) (q (w 0xce43ef863f0856 0x3e61fb8738803b 0x16d42d0860b002d 0x1c3c354871281ff) (w 0x1bd2085c7110e32 0x11ec1e589810c66 0x292431e862b12fa 0x44635286a7151a)))) (q (q (q (w 0x784567841b15ad 0x12c05c412380d2 0x274c0ff80730322 0x18f4315897d0796) (w 0x2a3452480ed0b96 0xf542c486a50d4e 0x165c2ee40738636 0x15d43f48674824b)) (q (w 0x1c94039412b89ce 0x26209dc7630ed2 0x3bc1d6409981de 0xad409d870a8293) (w 0x197c29280728277 0x70c11941538d4a 0xb5c2404155838a 0x2aba0b8c70b02bb))) (q (q (w 0x11b435084a7007a 0x56c4ce41758376 0x5e6201825301f6 0x5f63a787550221) (w 0x16220c1c5c5100d 0x6f6106819f8186 0x70e13282bb0491 0x75e25985990cb5)) (q (w 0x1ed2101ca430b25 0xa9c0d7421595de 0x148437c8770835f 0x196c25883da844b) (w 0x4a421380ed0b32 0x2b8c1f28207032a 0x247c01d8b7d0826 0x6243518645099e))))) (q (q (q (q (w 0x5543ef863f0b42 0x4a62c485e700fa 0x155c16987d303dd 0x18742c985db09d6) (w 0x16642c5858f0cda 0x843c04195803e 0x2b4430a859706ce 0x6544418233057a)) (q (w 0xf444278143027e 0x1d9c3d488410712 0x554094879f1276 0x18b441085e700fa) (w 0x1f7c2c4867f0b42 0xe9c26781890d46 0x81e572876c8253 0x1014329880516d1))) (q (q (w 0x107c34c82350412 0x2b244d284b705ae 0x104c0a386a31052 0x62448f803b16fa) (w 0x74a094c129074e 0x2104521824f8e62 0x16244108613151a 0x24ec3d4825b8fbe)) (q (w 0x62409487330f3e 0x1d7c16b86608253 0x97e3b081d284bb 0x1d8c3c7895b0e9d) (w 0x1dc429088fa84e7 0x9de3b085ec84eb 0xbba13cc1cb1241 0x1bc44142898312)))) (q (q (q (w 0xa3e27283c303ce 0x1a6c3e889130add 0xb5c29785190b06 0x22c43b387a90aaa) (w 0x21cc0de87a48523 0x1e7c13e82d70522 0x247c3b381290f06 0x275c0f3812a8253)) (q (w 0x4a4144412b9242 0x6f60c48ad28253 0x129a094c1ad0251 0x1dda148c3c908fe) (w 0x19ba15dc2a30b36 0x6ec034894f15f2 0xa8e15181d280d3 0x271430888210eed))) (q (q (w 0x37406c85970546 0x37615d82a881b3 0x74c28e8731023d 0x210459383891486) (w 0x1da439287630ee2 0x162430984ff0312 0x2912151c7e50c96 0xaa42ad823b0a86)) (q (w 0x4fc24f89c501b2 0x1e3c1e881330286 0x184c13e87b50e8e 0x19fc3f286950b12) (w 0x11fc28e42e58d46 0x290c34b82e78b06 0x184c0aa82d70aaa 0x1f9434a85890bce))))))) (q (q (q (q (q (q (w 0x1cac19d820285e7 0x80e03e80770f0a 0xbce2c4861305e6 0x64417ec2d70c1d) (w 0x172c15182e505e6 0xa8e27f81290b12 0x9d2179c2f307a1 0x7e455e430d8546)) (q (w 0xb5c24f89671156 0x1d1c3c7875f047e 0x13fc17943158f6a 0xcde151830d062a) (w 0xc5419b8b111069 0x93a151c2a3061a 0x20c54683cb054a 0x2812186c4cf1492))) (q (q (w 0x8540aa80830676 0x162407686890bce 0x1f41d683d10fca 0xa8c20a81288107) (w 0x1cc41a189808547 0x11ec2c981d30c66 0x20c454682a50c7e 0xc5616b8a490926)) (q (w 0x202438e88a506b1 0x174016803f0526 0x3bc0694293896e 0x29ec52f805281a7) (w 0x87a151c1290546 0x1df41f842938526 0xcde25b854707ee 0x11b41a4c2d71135)))) (q (q (q (w 0xa8e0d682a2869b 0xf5c1f786a100a5 0x5243af434f86ea 0x2a3439882c88293) (w 0x1a242aa8769099e 0x208442087710fca 0x3da164c7631062 0xaec4e24355803e)) (q (w 0x220c06c835486af 0x50c09f807d093e 0x1d1c3c787bf07a2 0x16242f3827d0f6a) (w 0x4940f740d9884a 0x50c09f8155003e 0xf4403e849f1106 0x179c13e84cf05e6))) (q (q (w 0x7c3f141258b12 0x80c19d85bf05e7 0x22ac34c85930486 0x1e2c10682d71486) (w 0x182c09287850e56 0xa8c06c81258fca 0x63435d877681b3 0x1e3c1e883ad0286)) (q (w 0x1f9432587b50e8e 0xad409287df0b42 0x36615182c901b2 0x49611f82d7113d) (w 0x182c17f87710ebe 0x80e06c82a30fca 0x131425f83051315 0x4fc00281950c6a))))) (q (q (q (q (w 0x5541c4801f0286 0x1f424f888307a2 0x1a043f2864b1082 0x10942c485e70d4a) (w 0x9cc17f820304ea 0x182c094844d099e 0x7e15180d90fca 0x9cc101808304e9)) (q (w 0x1f94305801f056a 0x19e200fc4cf01b2 0x6b400f40d988f6 0x8ec15b82a8803f) (w 0x18fc16b89c5113e 0xad43f287df0c16 0x252432b80a70996 0x4a401184b504fa))) (q (q (w 0x65615187bf0ee2 0x3064eb84f30181 0x201c0a1801b0e81 0x30415a8099097a) (w 0x1f7c35285a10b3a 0x1d1c3b881950ebe 0x6e15184b50f6a 0x11ec2b783470109)) (q (w 0x2a34524838b0aaa 0x1f9434484cf0ed2 0x248426581ca810b 0x19e204cc9490046) (w 0x11ec2b78583068e 0x1a5434482d70aaa 0x16fa0cac38b0fca 0x22aa101c2a50b5a)))) (q (q (q (w 0x2714101c203038e 0xc4c3fa833901da 0xf1c0ca828f041a 0x133c52484a5042a) (w 0x192c2c485e70c26 0x1f7c31f87e50d12 0xad400d808504fa 0xa8c25a801f0132)) (q (w 0x156416e40858252 0x148452487f10fce 0x4aa0cac4cf0e4a 0x38a095c0e3053e) (w 0x12d409582b501a6 0x6c04281950d4a 0x1e5a00dc01f0546 0x3bc25e801f8266))) (q (q (w 0x2163ef85a10ebe 0xc4444f83f904dd 0x5fc19482d100d6 0x179c1a6828f0302) (w 0x3ec3f285890d2a 0x269420981a5096a 0x2c1c0ad8b29019a 0x8c19783d71566)) (q (w 0x6b400d40cd951e 0xb5c446819e8037 0x34e13e87710f6a 0x34a095c06b0749) (w 0xa8c00d818915c6 0x264598891a81a7 0x69a04cc02307fa 0x182c09c82d50776)))))) (q (q (q (q (q (w 0x1440ba417f8fca 0x4cc294808b089e 0xb5c4e283bb12e6 0x1f94325860b0d96) (w 0xad2028c17f0e06 0x6c09480510292 0x1d7c3b8818915c6 0x146151878f01a6)) (q (w 0x1f8423681330115 0xff448d80d7151a 0x1f820bac1290293 0x606077801f803e) (w 0x4a43af8175056a 0x62457180d300a2 0x24a437940518036 0x1294062865481a7))) (q (q (w 0x1da41868050818b 0x152a0bac7630e4a 0x1b8c2ff862503a2 0x23e406b80c4832b) (w 0x258c0ca846d0d42 0x42436640c587fa 0x4cc09c82a70c86 0x4a417083d112ce)) (q (w 0x4260ba80510036 0x1e2c4328ac515cd 0x5d415181890212 0x1f94138808a8213) (w 0xa8c08480c515fa 0x6c09483fd12c6 0x1e143958314818b 0x113426780830213)))) (q (q (q (w 0xad40ba801b0252 0x20e0d68051018a 0x64a062c8670fcd 0x20c144417581d6) (w 0x1c9c0fb86b88107 0x34c06785ff0dae 0x34e0118a8d08da 0x80a0cac73f0629)) (q (w 0x9f42678195041a 0x7c07380ed138a 0x1f943058689042a 0xad415180d3089a) (w 0x14404181290132 0x5e458340518036 0x1445948a8f006a 0x20c011801b0312))) (q (q (w 0xa3200dc2890252 0xcec2c94051857a 0x2660c881550107 0x2da069c2d50295) (w 0x12ec2bc412986ee 0x5e612181a08297 0x1ea20a9c1530569 0x14742c14195923e)) (q (w 0xa4416b8a43034f 0x182c55687330aaa 0x7de3f286950c96 0x6540fb898f0691) (w 0x7de3f286951406 0x2ac23382450ddd 0xc0424f83d10266 0x2dc003811506ca))))) (q (q (q (q (w 0x1d2a003c4bb04fa 0x290c2f78007055e 0x1dac3b1813b0eee 0x6243b487250ee2) (w 0x1a043f2864b0c16 0x166a003c01b0d4a 0x3642c1413b9486 0x155414882d70b0a)) (q (w 0x1a5432584ff1082 0xb9c2c240d98fca 0x1cac38082d71486 0x182c27f82e501b2) (w 0x164a06cc7e50d2a 0xa64455849f03f2 0x1d1c3af89c5047e 0x7e63f2860b0f6a))) (q (q (w 0x290c2c187210a39 0x15544ad829105ae 0x1c06c827303f2 0x1f9434a864b0c16) (w 0x12ec27f81f7131a 0x51c1ae40078036 0xb5c2bc87a90e8a 0x52c3b340d98ee2)) (q (w 0x1ccc28e414b923e 0x2a342c1848d08fe 0x182c2aa82d71486 0x52c2bc87e50d2a) (w 0x6c27f84bb01b2 0x146c1e64007800e 0x1cc43bb811f0d3e 0x17ac2f685ef0bbe)))) (q (q (q (w 0x47e13e827481b3 0x150405a80d9048a 0x1a243408a430a46 0x1f9435286131042) (w 0x16242aa87df1392 0x1dc43b6876b169a 0x38404040d98ed2 0x16fa0fbc59b056a)) (q (w 0x50c09f823b0342 0x1d1c3da8ae7113e 0x36416b87bb0f7e 0x69a0fcc01b000e) (w 0x259c34a847f054a 0x69e16b87e5151a 0x71c1f442038e7e 0x2b9c44f8143027e))) (q (q (w 0xa942c184c30406 0x543f289670d2a 0x732101c2d7016e 0x1d643aa87210a46) (w 0x11fc23d829f054a 0x1f9454689670d12 0x1554101855505ae 0x6c00380d903f2)) (q (w 0x168429c80d2800f 0x1f541e140d38fbe 0x2e40c683d481b3 0x190c08a80b6839b) (w 0x2f406a872683f3 0xfa05ec02307fa 0x8c1fe80d5039e 0xf1c02941cf8d92)))))))) (q (q (q (q (q (q (w 0x1294254846d00a7 0x1d7c1dd89668407 0x17c326881e8487 0x1dc416b80070f52) (w 0x1ddc00a859880bf 0x504137c64b016e 0x1c943b387e5028a 0x1f9413741418ed2)) (q (w 0x50c09f87330f3e 0x3da0a0c141028e 0x1bc0c980b7002a 0xa9c13e84250252) (w 0x1ccc3ef89670b42 0xb5c0a38143027e 0x6240a089231406 0x98c3cf880c8253))) (q (q (w 0x18044b38aed015a 0xb5c094827d0fc2 0x1c02f801b1406 0x2bac4ad8a028253) (w 0xf440a0c7e50c16 0x5da137c12900be 0xc441b583c1078e 0x1d2c06f86d70876)) (q (w 0x35c02b83270ece 0x2b402280f682ef 0x180434c82a70e42 0x5dc16b89c512b6) (w 0x1bc00c826f04e6 0x16840a087e10322 0x4a43f287df0c16 0xc52022c05f084a)))) (q (q (q (w 0x280c0a387330f3e 0x1c02282b500be 0x64417e8a02808b 0x1163ef85a1008a) (w 0xa9405b801507d1 0x1ea4399879f12ce 0xb5c0a38143027e 0x91c13b819080bf)) (q (w 0x16840e380ad04c6 0x1f7c4b387e10c02 0x6c50182d700be 0x258202fc00704fa) (w 0xb5c5738aeb028e 0x1f9430582ff1406 0x1dc2022c05f008a 0xc64127405f83f2))) (q (q (w 0x119c07bc3dd0852 0x1c943b484a508da 0x1f7c31f864b0ed6 0x1dc43f2860b1486) (w 0x2a0a094c2b50266 0x3b4234858b08da 0xf541ad804b0156 0x1f9434a860b039a)) (q (w 0x17c09441418266 0x6c00380450266 0x190c05e8b2680bf 0x290c12f40bd80de) (w 0x39c094c7e50c16 0x64406b80bd056a 0x1f7c2d0805f0fc2 0x1da40c48045000e))))) (q (q (q (q (w 0x17e00d87710e4a 0xedc1c3804b00cd 0xdec2bb406788be 0x7e43818657090a) (w 0x190c294808b022a 0x2f609983fd0922 0xc6c0c680ed00cd 0x1f7c316878f003a)) (q (w 0x32a0a3c7bb0e8e 0x113427f814706ea 0x30a065c13f0266 0xad413e80cb111a) (w 0xb5c09c80bd0b12 0x13140d340cb8f6a 0x74076859703a6 0xa94352865f0a4a))) (q (q (w 0x80c08482d712ce 0x4fc0a1844d09fe 0x262084c7e50c96 0xcf40c680ed042a) (w 0x12e42a3854b07ba 0x1a2415a81330212 0x179c3ef85a10fca 0x259c06582a50b12)) (q (w 0x2f616b8139017a 0x32e26284c30b05 0x114003801b0179 0x98c06e40bd80be) (w 0x1704414864b0582 0xb5c0c782b30b86 0x14aa06ec7470f6a 0x1a8418986e906b6)))) (q (q (q (w 0x235447c843702da 0xe9c06e80d70c86 0x3761fe818904fa 0x15a423685531325) (w 0x12e432b837f0ff2 0x1e3c01181cf01aa 0x3561fe82d701ba 0x2b406ec0cb1019)) (q (w 0x1f843008695054a 0x9f406a87e512ce 0x98c06e40d585ae 0x1f84300869501ce) (w 0x35415a87e512ce 0x9f402f82d7017a 0x17e02280070036 0x20043f180b10ee5))) (q (q (w 0x1d2c392848b02e6 0xdfc17d876301ae 0x190c04588e30972 0x113400d83fd017e) (w 0x17c2908007008a 0x2c45bf408b8266 0xad407789671002 0x1c943b480070116)) (q (w 0x22e02f85210e96 0x121c37940bd8fc2 0x159c1b788490dd2 0x12e405e80df0dae) (w 0x114003801b017e 0x2f602f85210e96 0x22c05e88430569 0x195a045c05f0e96)))))) (q (q (q (q (q (w 0x1d74321810701fa 0xeec25c89e50266 0x59c05f817f12b6 0x1f9430582d712ce) (w 0x2f404282b4817b 0x22c16b8967145e 0x1c022801b00be 0x1d341a18428810b)) (q (w 0x63423386bb07ba 0x1294524879708da 0x50c042895b0e42 0x1684325860b0266) (w 0x1a5406587df0c7e 0x28bc05e82b50fca 0x17c04582d712ce 0x6e00d8007008a))) (q (q (w 0x1f8415280ad1019 0x6c12183bb0c02 0x1f944b386950196 0x1c02f808b05ae) (w 0x63c099893c800f 0x1e0d680068037 0x1a022c51f0119 0x11c43c6405f9712)) (q (w 0x2bdc1884085896e 0x1e40ba408b9356 0x1ccc15d88b680f3 0x192c3c180bd8f3e) (w 0x1f943058767138a 0x1e0c3d1879f02a6 0x35648f805f000e 0x682022c0450a5d)))) (q (q (q (w 0x1b0206ec143027e 0x10e4084c0450cde 0xf4431680668273 0xc6c07380ed0fbe) (w 0x1f409c82b50142 0x1e0c39987a309fe 0x286086835080cf 0x220c0f687290eed)) (q (w 0x182c2e085e30322 0x30c32a80bd138a 0x1e8c13e807d041a 0xb5c3c1879f0e66) (w 0x35403387a50ece 0x19e48f800700be 0x19c15a831b0221 0x1e8c3cf878301aa))) (q (q (w 0x17e144805f123e 0x232033c43d108d 0x19e033846906de 0x120c37982c50be9) (w 0x6442e0864b094a 0x13bc22680670266 0xac40cd4067800e 0x624033849f1522)) (q (w 0x6245938293000e 0xfac04340678ec6 0x12d426f84ef0862 0x12d459388fd09de) (w 0x19c00387630312 0x13bc2be8530817b 0x1b8c48b88c081ab 0x13bc03380bd01aa))))) (q (w 0x66a033c05f000e 0x1f9430589c5052e 0x3560338007017b 0x1924288836f0f19) (w 0x14ea086c4b7127e 0x1b8c045413982be 0x35408689b308da 0x19e02f800700ce))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(1,109412251314170315234132010),(2,1805962143481282566),(3,16644522015),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,80274013634694),(11,435608955238972837932116600709331397296138),(13,86446276686125226407485462),(14,927789354141868054),(15,986336149297684502),(17,14698537099),(20,10200817688),(22,1058472920454586482),(23,43985767284767),(24,777456570030584209828567138310),(25,136903090692231),(26,113811735502881),(28,6752269527285920596103),(29,1761313),(31,1017933926738837618),(32,15704342561),(34,136904970002640),(38,118208171581585),(39,65892287042749350055206967),(40,93693927983656080322551830),(41,1058466873409658961),(42,936862535705043083),(43,968387732626915470),(44,119858981683232),(46,1058472920454709362),(47,981897980946939935),(48,9150643533480057020530),(49,1053958324973297819),(50,9187532518025969410162),(51,8523323605843913736223),(52,66195071904500264981373070),(54,14362787926),(57,284757342565233211270530072607),(60,10551893424771143294983),(64,1010265470147019749198259290134),(65,30225322440372301496279046),(66,15772475506),(67,66196436616743308373516302),(70,16711868620),(72,409845160357314579),(73,465521978768795551508016021619),(74,517972787932028935),(75,58830448975883),(76,6125995832230598145920514171977734),(77,1612416774937829446),(78,126458467762208),(80,8486470661088258187378),(82,32439284269081),(84,7248511035),(91,126456119214201),(92,463918595677175822),(93,886458763679773548575596142614),(94,1121523308526264352),(95,8338914727845095194738),(96,1040455773166624950),(97,1072090532096617398152890499104),(98,4464571472585880404002),(100,50031738945568),(101,25502195772),(102,38884604655607538799478946815156314145),(103,8120434713),(105,32437740757021),(108,116562125701262),(110,31133529469632411093688347),(113,12214755382),(122,968390482211733654),(123,846814761508664470000000991266),(124,1121520566727778418),(127,71288207874327752245754708907767545866),(128,824242854582894622),(132,9187537014480986341466),(133,69521278372140895469199390),(135,1058470171944542378),(136,34458075613203473910775840),(137,55009482455701102111481881),(140,9187397369902893514886),(141,124258908258418),(143,1116994969887260727),(144,1121513419297931378),(145,9187518975339773796497),(146,63229099728951),(147,12214255649),(148,36573695545297256042348559),(149,71334740861516989502562449),(150,1950121864529895457),(152,3959881760),(154,190229135450138),(156,986401031759044747),(157,15090877870702336426016),(158,9150566931048664883227),(160,4442102749074164190818696488542235),(164,69823546725036846611693599),(165,71032878336980755572801568),(166,143611321533501596293037899782),(168,539769060099315557196938428422),(170,20267163662),(174,9150404802557497311262),(179,986406528108871734),(182,837756402579759239),(183,63225878470689),(184,9150422830156790104094),(188,284757342565107095638697631754),(189,7674696801314141225096),(190,510086306516632159491583295520),(192,986336150841196575),(193,26296202859673312393682958),(194,15839428753),(199,1288047087694594070),(200,1288047087694594062),(201,1288047087694561294),(202,136354072559648),(203,136904701657254),(204,1414162722278776874),(207,34458075478080090248921120),(208,3800479667736824397834),(212,8121114679),(213,50033617788953),(215,1441218405171699737),(216,94912114339021036592758839),(222,113254932422687),(223,55315034689386229911437448),(224,129206509478074),(225,4206132396422405898246),(229,91819019944070),(231,8338914727846504489074),(232,124804368777350),(233,222108060123170),(234,92918531571846),(235,34458297014635613919461382),(236,99515601338502),(237,1751943688038268943),(240,136903426154641),(241,9187577556224219463794),(242,194621209362531),(247,1324114369164140550),(248,8486470661086244921458),(249,1040432130579177617),(250,1040418382992457758),(251,479174401462397360812646536172044688810009),(253,26297162157928485549760538),(254,126455112851590),(255,2332724718724998253256490438705158),(257,1585396276149215264),(258,128103306305670),(259,104580717310611483454291994),(264,13355924648407215857675),(265,1342130966965346314),(267,129207784399021),(268,8523328107241766830103),(270,15905554491),(271,1058472920723669106),(272,8671010164368804855922),(273,130304208887976),(274,1116994974383554592),(277,226513354956825),(283,711654508400476190),(290,11289668611578937106450),(292,34456525915544701768908806),(293,1058466322915647630),(294,102816485367922),(295,450411094860005410),(296,517972787932479526),(297,100617327632498),(298,1017931725836279922),(299,837769598330101906),(300,1441218405239021600),(301,544990535795097632),(302,94909827244530060749135898),(303,3689583020616311783439),(309,16711999703),(310,58830449360938),(313,96723216082074683948253216),(314,1116994974384021562),(316,69823804979453880693768326),(317,136904768463029),(324,12483739679),(327,747785607533317614725862613051),(328,193519348719648),(333,15089981642828732096546),(336,1049465171377447046),(337,1117021915707818015),(341,1121523312889266344),(342,1121523313090666610),(343,15089981642828597706784),(346,14362820694),(349,106389161830717818210091033),(355,113260302041103),(358,1058472916629209118),(365,517972787999858726),(366,472934041403162658),(377,175657979733983239),(383,96723216208175473514856480),(387,47834259308566),(392,14228750536),(398,12619077196526933065735),(400,66194518502178602443915297),(401,12027664488512367419398),(402,2332739578539273610330219106025504),(405,69823399137573463825432678),(406,1121524965579702454),(407,10604380193),(411,71032915284526946693070962),(412,5839044630),(413,14351832620417824284678),(414,5839142934),(415,126458200121478),(416,224307419332680),(421,968390482010357899),(423,8671010166567827906705),(425,128657693171867),(427,871606505412181515413307523097),(433,1414163272303001611),(434,1058470170803519626),(456,118211392708743),(457,711652309847171095),(459,9150580474289180573846),(472,517972787932512298),(473,1441182670641324064),(474,1504246261309030414),(475,1504245711217672206),(476,34458075469069042502090775),(488,43432857034778),(489,136905037045961),(490,56630687948822),(495,113810124972103),(496,11437499269896189689875),(497,1396146123605024790),(500,3689583020615439302662),(502,12470404365078758055954),(503,127007486197961),(505,118211795902578),(507,120410819158130),(509,117112149532786),(510,120410953375858),(512,118211661160562),(513,120410684416114),(514,8338910223695174844530),(515,5866771764703640297614),(518,1585386925266173984),(521,102265185058849),(522,129208120205426),(523,124259109585010),(524,221),(528,856725236946700783730016108570),(529,1058456975187476648),(533,188022327492630),(534,188022327394326),(535,1540278906820018198),(537,1040449725315358862),(548,41209759659105882884679825205689442359),(552,2028471242300489109506482273075206),(553,1121514515318685720),(554,1062978720179241074),(556,1558296054712582170),(558,71946777681972486200700469567958466566),(559,12322888959833724805134),(561,990912328907702387),(565,9187528000682312695886),(568,15772434637),(571,481935193746874447),(572,8523328116590299766815),(574,1837523629790265373),(576,9150404802557564420126),(582,7785373756),(583,1058472919313989746),(586,124829265653053476420935767),(587,130307900211400),(588,10551947470165694996494),(589,134155586650226),(590,134154512908402),(591,43432857034774),(593,23623073872),(594,23623073824),(600,194620672491619),(601,194621209395299),(602,15705333875),(603,129208120270962),(604,15705358563),(605,15436898419),(606,10551929453568162258970),(611,4206249493862887456799),(612,15839387793),(614,9150643533478043730034),(624,927841589400092687),(625,842271545871089778),(630,197920146923592),(634,102265050841121),(636,7504776309181013238409391975317510),(637,1378133375638200343),(638,1053962174002225353),(640,3948067150369521065998),(641,8670960626972396986483),(643,136905641074802),(649,3689619063158836772870),(654,490950638600355874),(657,1693419988130259017),(658,1612415116274950179),(665,13959536745),(666,1666451723256750181),(667,1472695771055865862),(677,1117016966630621298),(678,9150643533480191475826),(679,1058473471284658290),(680,61964384938171274156474513),(688,1121520566459342962),(689,391843406298734606),(690,113813212414094),(691,14430077081),(693,190221619118106),(700,1058470171944542394),(702,1810641),(708,432),(709,1751918947952836614),(710,8486466158039661658246),(711,1769933346462318598),(713,213311967100962),(714,34458075469069042502090770),(715,1823976541990764550),(716,1841990940500246534),(717,224856839192610),(718,3449143),(720,3514655),(721,3547451),(722,409868250168680467),(723,986399381619105906),(725,14351814606019314769930),(728,3318039),(731,3547417),(732,3186971),(734,3318043),(735,264949393729511753329133477906),(736,3383583),(741,3547423),(742,216060746170402),(743,15054155518791203438630),(745,3187043),(746,3186983),(747,120960977133715),(748,3186987),(752,1819512527466618890),(754,56628540162062),(755,3547439),(756,3186995),(760,8486484145493424693280),(765,3547447),(766,7637668203529170501777),(769,1540294300586926102),(771,1121520564580032626),(774,1414189110893436978),(777,3547457),(780,3318099),(784,136903426433228),(787,886401339703400408729478545442),(788,71032952232058840738758770),(789,3481935),(790,3514703),(791,1099002568590942322),(792,711649014735487006),(795,1035908187906162790),(797,143617366974359995321851920390),(798,3449175),(799,3514711),(801,986406526230118514),(802,3416411),(803,3514715),(814,1704045),(815,3449191),(817,1630417421498662954),(818,63779392602162),(823,14228791441),(824,3416427),(825,3481963),(828,490950639137423432),(829,1053922586415644778),(832,3449203),(834,36272091640008663909163026),(835,1099007517198532722),(837,544999332760715296),(839,1612403022720712742),(841,986406525491798130),(843,66528171753532),(844,32989308600346),(846,1630362445917470759),(848,121510733349021),(849,416),(850,420),(851,424),(852,517970588104056911),(853,932325396946477086),(854,3948053620326769246214),(858,16711778457),(861,1012721393541430119660534218762),(863,1121525514194510029),(868,1017933924591100018),(876,1116972981198831730),(881,8634067138824910782578),(884,990912328974811250),(892,8120631328),(893,127243907139973097386860582),(894,126454307012641),(899,98968060395688),(902,14942272545964605792262),(907,1612398074918617143),(910,1058473471284396146),(913,819735405792378934),(915,837749804301860922),(916,15089702383366206349318),(918,1121523862913581171),(919,13892722797),(923,1810637),(929,8080637785666051260531),(932,172627285393434),(934,224307083714632),(936,120960977576090),(944,1823976542863245327),(954,3925385788800568782393502155759018305137000454),(955,1837662168725184544),(960,1504245711217672223),(966,129208120082546),(968,1396146123604959254),(969,136354610167922),(972,936862535235395729),(973,71032915262005098922950770),(974,103367400792108542871592982),(976,445884951620042758),(979,32989040082969),(982,1035926881885814886),(984,517973337956999210),(990,1121524962358108274),(992,113812741693455),(993,1504246261309063238),(995,986403230916870298),(1000,3449209),(1002,14228791503),(1006,2892063),(1007,428),(1008,17594266632214),(1009,17594266599438),(1010,413),(1011,8121024568),(1013,129206508986507),(1014,963870386419859479),(1016,8121122872),(1017,3481959),(1018,12618090908207934595091),(1020,1058466873409683663),(1021,8670956116774760177821),(1022,116562259992721),(1024,30790016974870),(1025,114363101986887),(1026,129207784546474),(1027,10551929453568162258958),(1030,4206308038458818846738),(1031,1396182408629731366),(1033,15090877859154511544352),(1035,777460802746696892727100358698),(1037,544998783004934176),(1038,15571067080),(1039,23623065632),(1040,3514721),(1043,15772287149),(1044,3416379),(1046,1040449725382910154),(1047,3481903),(1049,3383607),(1051,129207314817231),(1052,1058466322848104590),(1053,66528306053219),(1054,23878351220444054044270614),(1055,3210102781589172961294),(1056,193519348686880),(1058,3416445),(1059,136904701616328),(1061,136901412724822),(1062,819742001720664094),(1065,8486484121853924925523),(1066,7674624745370176069768),(1067,8633787858466026315806),(1068,11437526324480443850790),(1069,10670751777),(1073,129207314800844),(1075,472934040799182882),(1080,136904701567183),(1081,129208120107122),(1082,1058472920723677391),(1087,837748151007264798),(1088,1116979576859156510),(1089,1360145915297710094),(1090,1630414672786972770),(1092,23624130592),(1093,136349642858551),(1094,1117021362931564587),(1099,129207784284330),(1101,1711434386572542012),(1103,58827899101234),(1104,1040455772025569414),(1105,1612345298024710199),(1106,129207784136843),(1108,8043465012764586795031),(1109,3959832618),(1111,1630427866859126826),(1113,810742502202261534),(1114,1067467474789310606),(1117,986406529451647123),(1119,1040445877024710791),(1120,15705374892),(1122,28790448160),(1126,8486430102296889712670),(1129,1058466323049865370),(1130,8486470663288824971398),(1133,14631010397),(1137,120410617782426),(1140,8486430074260350001227),(1143,8043600154838469697559),(1147,1058466322915647686),(1149,8121114680),(1150,1121523315976618190),(1152,481935743771099215),(1153,6107578442),(1154,75264118759690552886296783),(1157,8634067138824709456076),(1158,175925618802717),(1159,16711999696),(1165,1040449725517127830),(1167,745504),(1170,70730204155700334916419614),(1172,262173),(1177,114363102478471),(1178,968389382498762887),(1179,8486466158589753508040),(1180,8634058125577939419334),(1181,119857371365409),(1187,1540294300586926150),(1189,355814609279770649),(1190,8117414156033902870561),(1192,1116992773749678110),(1194,891425031574011810672575840326),(1195,15772278989),(1196,1058466323049701515),(1197,1441218405171912736),(1198,136905037242576),(1203,4026990624),(1205,13208337187767973437495),(1208,1062978719843827884),(1209,11807033183452638183479),(1210,127008761372873),(1215,102264782405665),(1216,103375628089504463476916294),(1217,1621361843598139471),(1219,13873572905823675138120),(1220,16712040679),(1222,129207784661197),(1223,119860592615502),(1224,198468560125986),(1228,123323642009943586420613158),(1230,63475173277808086433841299),(1234,128653464518689),(1238,120960977158219),(1241,1121523306982760480),(1243,1044962122311057576),(1244,129208187199633),(1246,129207784562893),(1249,9187537008981078949918),(1250,175925820325920),(1253,1612416773058781222),(1254,130306826453197),(1255,8634112154473641828406),(1257,1540287703248683087),(1258,8671005660219421368459),(1263,1666395090622799925),(1269,226507180695612),(1274,1058460275534569670),(1276,16711811273),(1278,9187527987488173162550),(1279,16644751565),(1281,119859250151456),(1283,13208805619307515797602),(1284,544759813907237043329574289551),(1290,66498484090639526938230929),(1291,1067467474789310662),(1296,136905641263312),(1300,6715331001493094449206),(1303,136351656902713),(1306,1711427238203187229),(1307,1116992770998689846),(1311,4206308038458818846747),(1313,175929981050912),(1316,655392),(1317,819754099772031030),(1322,1121525515335344273),(1327,1712160),(1330,136903090577553),(1331,55616380669045303061651592),(1333,990912328639144093),(1335,1630362445917470779),(1336,119857371389982),(1340,4219186907963404098265497017106462),(1341,1810464),(1344,1035941176207327271),(1346,1116979579207491614),(1349,1053944579600334891),(1350,753696),(1351,10604478497),(1353,8486186851288941322263),(1354,1117019163639873575),(1355,15570952337),(1357,11437373169657520111647),(1358,11437373171306787553299),(1359,13356564232673705082939),(1361,8744693534779314937998),(1363,224856839266338),(1365,8486213926214093299735),(1370,208914994651196),(1373,13208332681419566997559),(1374,1747451634826797090),(1375,1058466322915647623),(1376,463914196288331787),(1377,11437499273196134129702),(1381,129207314784426),(1385,113260301500449),(1386,1288072926284996630),(1388,517946946456313882),(1389,13283268087715086483494),(1390,11807033199946923212832),(1393,136350046027809),(1395,58827899101210),(1396,14630912093),(1398,50031738748959),(1400,1117010365869400213),(1403,16711999693),(1410,126454441230369),(1411,711649014735487009),(1412,206716307046455),(1416,1117005969499996217),(1424,8523382168583667310797),(1425,13208386729564038815799),(1428,10604445729),(1434,1058470170803527819),(1445,745552),(1446,8634112156672665083962),(1451,224308425990216),(1453,85214298890254),(1454,5903674260600472608903),(1455,517964540790104090),(1458,9150638968851158327395),(1459,57181517660198),(1470,14362001441),(1471,34458075482583139919085586),(1472,923325895078453384),(1473,122115528747780428418793504),(1476,16711999520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232039c0730569 0x18ea045c4bb131a 0x15143c0855b063e 0x11a41ee835b0a7e) (w 0x1db45a6809708ce 0x4cc05588890116 0x1c9413e83d1093e 0x1a9434087df0c5a)) (q (w 0x1cc3b587e50c96 0x1c3b487250ed6 0x4cc39b875080e7 0x10f421c831107a2) (w 0x1dda06ac05f000e 0x26b405c410d8f56 0x4fe546810d08da 0xf4409981430d76))) (q (q (w 0x168432f852500fa 0x1f943ef86a50c96 0x17c03980d5056a 0x8ec06e407380ce) (w 0xb5c3c5889f1106 0x16843b181910116 0x1e242c485e70fbe 0x20a045c0070f0a)) (q (w 0x8bc45586990476 0x22c041c07705ae 0x22e39587630f0a 0x19bc44b846b0a61) (w 0xafc221878b0412 0x98411d82d30c1a 0x3b407080990db6 0x1f7c2d087630fc6)))) (q (q (q (w 0x1af42c485a30bce 0xad404180070f0a 0x1e1425d805f0116 0x19c03987630e56) (w 0x238c08a811880e7 0x22e1fe80838c86 0x1ba448583951441 0x170432584a508da)) (q (w 0x18bc04581330322 0x21c1e380450972 0x2660c483fd0142 0xad406ac14107a1) (w 0x1da4392876b0132 0x624041409980fa 0xf1c022408387fa 0x46c11a874881bb))) (q (q (w 0x20a41fe80dd0972 0x20c09981910b86 0x1f41fe80a1010e 0x27e435040838132) (w 0x1494394813e810f 0x192c32f813301da 0x1f9435283d1093e 0x1f404c8083056a)) (q (w 0x17c0398067000e 0x22e050808a8107 0xb0c10680450f15 0x1163b185c31052) (w 0x5b4013806b013d 0x1bc46a843701ea 0x1140c7819101ae 0x22c09986bd0cde))))) (q (q (q (q (w 0x10e43b1818905ae 0x2662022c00707fa 0x82c117822d0d76 0x15b416b80c3041a) (w 0x1cac3b1878504fa 0x197c3ef85a10b12 0x1cc02282b50d4a 0x19c041878900be)) (q (w 0x110436b4045800e 0x116022828880bf 0x2922033c1d104f1 0x1ce23c87e30f82) (w 0xcaa00dc7dd0035 0x80a041c4cf0872 0x19a00dc3750036 0x1e32033c0fd020e))) (q (q (w 0x1afc431408b93fe 0x2634188409990ea 0x24e2050c4b7066e 0x3761eb84c9142e) (w 0x15142a0840f07d9 0x127c540828c81c3 0x4560e481d681fb 0x62c0f580510bc9)) (q (w 0x14601d8b7d01de 0x46611d82d9113d 0xc8a09fc4f7092d 0x3bc07580e50a6e) (w 0xa2c13182488283 0x10c0f58077051a 0x1242cb85e08287 0x394075818d0bca)))) (q (q (q (w 0x63c0a18192828f 0x1d8a0a1c5cb0bf6 0x54e3b587670f3a 0x1aac20184bb06c9) (w 0x8c1ba88d31072 0x1fc2c785a882bf 0xf94481407f8032 0x5d640f876682db)) (q (w 0x2c841b483990dd1 0x5941bd874282ef 0x2ec183400d801a 0x2b0454e811501e2) (w 0x13fc0f5831b1576 0x1a9432f85890bf6 0x44648f8110822b 0x28d2041c43d0105))) (q (q (w 0x14c46d41658906 0x20842528a4908da 0xec5be40538fbe 0x28c01382a082ff) (w 0x28e0038170804f 0xf5c0af8abf0641 0x8c0518a8f065e 0xe3433c40a3800e)) (q (w 0x1f9c054855d09d2 0x29c416b848d1696 0x1c7c27f80a30e26 0x1c38589510e32) (w 0x128410e852c8147 0x1fc42078449078e 0x5fc58489d309ce 0x1f7c4b386890c7e)))))) (q (q (q (q (q (w 0xb5c051870f0fca 0x1c2c38f871912a2 0x165a051c00704fa 0x92c0ba415f81e2) (w 0x21fc3f283d70c96 0x4c41d380070d72 0xabc3bb4171853e 0x1da43b187e50c96)) (q (w 0x5c414f81310e4a 0x68c03785e48263 0xa2a0b8c133057a 0x17ec2af880f0772) (w 0x7ac2c488fb0fe2 0xa7c39287690ed6 0x3c40b8851282eb 0x203c145817181ae))) (q (q (w 0xa7c2c485fb03d6 0x18645a589808317 0x219c0e98345068e 0x15742af818b0e76) (w 0x23ec3f8863f0982 0xb5c14f87df0fce 0x5fc0d281750317 0x26720c7c0a30262)) (q (w 0x260c1da419b8806 0x17f4010878f09b2 0x2ac11780d70f42 0x22ac14683630266) (w 0x2b6c259823f15b2 0x2af42e985cd0cd2 0x9f44b38add0532 0x182c16b87b50e8e)))) (q (q (q (w 0x16242d185fb0fca 0x1a9432f87df0c5a 0xa2c0b88286834f 0xbdc0b8c5890bf6) (w 0x69c0d2817f039b 0x2a543f2860b12e6 0x1dc43da87bb05ae 0x13fc13e80a3031e)) (q (w 0x63e13e82ee8147 0x69e26284bf0a81 0xa20ebc1eb16cd 0x17f20fcc1b50d6a) (w 0x12b438b42158266 0x6940f581cc843b 0x247c0a741cd82fe 0x2ac0b985b90b56))) (q (q (w 0xd8c0e2828d0b26 0x7ac14c8ad9009e 0x17c44e282d71156 0x52c11f81a70af2) (w 0x168c2fd87e50c16 0x12ec35286810b12 0x247c494814e809f 0xa342dc80ab0477)) (q (w 0x71411682438b26 0x22ac14c8ad906c6 0x8fc0d389c505ae 0x182c02781890296) (w 0x16242d185fb0fca 0x23da027c6a50d02 0x197c41b8579043a 0x8763b58a030d4a))))) (q (q (q (q (w 0x1b9427384ad03ad 0x141c22181e30af6 0x2944e282970c42 0x182c02781c1043a) (w 0x13e051827d0fca 0x18120ebc6b50dbd 0x5b43b3421d918a 0x13c0e081f882db)) (q (w 0x263435a404f8146 0x91e48f871283f3 0x139c124c9b90d69 0x9c62cc877684df) (w 0x274a13bca9d01e2 0x1ec03a83cb03fe 0xc6c05c82910f86 0x1c943b4876b0ec6))) (q (q (w 0x18fc31687e50c96 0x57c14641ff8fbe 0x82c11681d3153a 0x27144558299038a) (w 0x1f94305823f034e 0x1a9434085890bf6 0x341b2835b03fe 0x9f44c6808d00da)) (q (w 0x63c25d804f0146 0x8b41218ad882bf 0xb5c14c81c50416 0x8fc0d389c51156) (w 0x17ec3f2860b1406 0x62435286810b12 0x7fe078806c838b 0x57e0c7815f0389)))) (q (q (q (w 0x1c9c1db806f080d 0x55c1b28b5d06b6 0x1d8c35c800d0636 0x12ec209876b09ea) (w 0x4b40bf803b034a 0xa43ef862d0b12 0x360af804f036a 0x3c4074814d16bd)) (q (w 0x5b40a9847306c2 0x4b439287630ece 0x16240d981ad001a 0x57c0bf87df0c7e) (w 0x674471400d809e 0x228c1898437011a 0x197c05f83fd095a 0x4b613e82ef0d4a))) (q (q (w 0x1dac05284410dc9 0x247c084412d825a 0x28c006812d0872 0x1d8c18d81108213) (w 0x612096c7690ed6 0x1af435a84430a3e 0x166c08641538db6 0x32c0a981150a4a)) (q (w 0x2944e282d70532 0x1a54325860b025a 0x13c352865f0fca 0x424036800d0146) (w 0x2aec3b1410984fa 0x19bc298410d8ed6 0x139c0f18507022b 0x4344b584ad0d72))))))) (q (q (q (q (q (q (w 0x1a9432f876b0ec6 0x4240bf827d0146 0x14c2006c04f001a 0x13e3378185027e) (w 0xdbc24383d90255 0x128a095c6b50a3e 0x2a428c852f078e 0x1bf409587a308e6)) (q (w 0x6d401481cd0d8a 0x1a5416b80cb0c96 0xbbc084800d0fca 0x20e2006c0a304fa) (w 0x168c0d8402982c6 0x256a051c2d70bf6 0x47c054c7e50c16 0x4f456585668213))) (q (q (w 0x7fc27c412b809a 0x196c055812b0962 0x824116859b051a 0x22ac36589730532) (w 0x1d1c12e82d7138a 0x1a040d381090e3e 0x1a9430585fb0b46 0x47c11f87e50b12)) (q (w 0xa8c26784ff04fa 0x5bc13a4109801a 0x1332084c10904fa 0x100c4db81dd04ae) (w 0xcdc050854d09e2 0x4c40ca40a1896e 0x9f400681090142 0x28401d808a8143)))) (q (q (q (w 0x2ca2045c00d0212 0x23403640a18d6a 0x26404688fc8213 0x4ae4c6800d0116) (w 0x4b600689890115 0x4b4285841908c5 0x2bdc095808b011a 0x26ca095c00d0116)) (q (w 0x2f4501412d88e6 0x4ae095808b001a 0x25fc35a8a550d71 0x22c006812b02de) (w 0x2202006c00d010a 0x7ac561408b800e 0x1ca095c23f113e 0x7a4145407381de))) (q (q (w 0x9c3cc413181e2 0xc42013ca9707ae 0x11f4546413d8652 0x9e0448026827f) (w 0x8f413f81db1105 0x16242f3889f0b26 0xf7c35c41538532 0x1dac5a688a3021a)) (q (w 0x57e4c884ec821b 0x2a742c582f106c5 0x2af4220806d01e2 0x4ac146873f0dce) (w 0x168c2fd827d03d6 0x1a0411f81a70b12 0x47a078c29d0d4a 0x182c13e82ff024a))))) (q (q (q (q (w 0x189a08fc00d0fca 0x1f9430582f905be 0x189a095c6a50cbe 0x1dac0f5812b0532) (w 0x197c3928769169a 0x28a095c00d0d4a 0x4ac09287b901e2 0x342c4811f0ada)) (q (w 0x5fc08684128147 0x34352865f0146 0x340518041024a 0x37c02f806c8147) (w 0x9f4003814301de 0x17e3b585890146 0xee2078c1750ee1 0xbe4143828b05be))) (q (q (w 0x16242fd87e50c16 0x132404488b4821b 0x4943bb8762824b 0x166c32586b90cde) (w 0x1b5c35a84430532 0x1dac0f5810d053a 0x3c405187250ed2 0x17e3f2805f0e16)) (q (w 0x1f5406c83130d1d 0x9f4003815c81b3 0xe542208936824b 0x1ad418483cf0a5e) (w 0x6e401382728257 0x2b743a386eb02a6 0x32c4ad80a5138a 0x28c25c80bf05ae)))) (q (q (q (w 0x182c17f818f0d2a 0x17c13e800d0fca 0x5744ad819482bb 0x57602f87e50c16) (w 0x2a320b6c7d51209 0x7ac56082770102 0x1cfc3dc878b0b36 0x18fc2c485fb0c96)) (q (w 0x1a5416b80cb0fbe 0x1f9430589c50532 0x154c040858482eb 0x8d4140859b0936) (w 0x5b40ba889f038e 0x9f405f80f900da 0x1f7c31f864b0972 0xb5c06580a302ba))) (q (q (w 0x182c4e282990d2a 0x2fe02f800d0fca 0x8ea095c12b0dcd 0x164c44185b90086) (w 0x227c0e3823d04fe 0x16242f3812b15ce 0x29434a82d70196 0x1f9430589c50532)) (q (w 0x4ae48f87a4814b 0x54c0bac91f0f05 0x294095889f038e 0xb5c06589c5017e) (w 0x1f9434a860b02ba 0x63c0c4805f001a 0x64021858a80bf 0x2b9c11e85930516)))))) (q (q (q (q (q (w 0x22ac0cc81eb0bca 0x2544382871505ae 0x168c2fd827d160a 0x5c200cc20d0b12) (w 0x2960bf81a503d6 0xbdc052818b0f75 0x3c400c82d70196 0x6943f28695000e)) (q (w 0x17c006804102fe 0x36418786b48033 0x1dac352865f0112 0x3c607c8114817f) (w 0x81c48080af0299 0x3c43b3847307aa 0x25ac03a807b09ce 0x1ae405f87630a02))) (q (q (w 0x25fc0f581ad0366 0x12e4392876b0826 0x197c3ef86470146 0x34020817f0d4a) (w 0x1fa00cc01900be 0x144021828b03b6 0xbdc0e3823d0b26 0x6640f585e515ce)) (q (w 0x2c1416b80cb1156 0x168c2fd87e50d2a 0x53a021c20d0b12 0x9c04b826d11d2) (w 0x16e436281e50366 0x8f42c980a50ba6 0x66457382f7038e 0x62416b80cb1156)))) (q (q (q (w 0x10400c820d0086 0x168c3f286950146 0xec0d2800d0b12 0x3e40b6401980be) (w 0x1c092870a8087 0x17e13e822480a3 0x7941e0835b04d9 0x9cc2e983d70112)) (q (w 0x66456e81530b26 0x1ed43a382d7138a 0x17c106811f0152 0x16242d18019099e) (w 0x343f2860b05fe 0x2602028c05104fa 0x74c4338619068a 0x1fe553834080bf))) (q (q (w 0x18fc02fc44d00bd 0x15742af8b090fbe 0x1f94344829f0ae6 0x29616e8b4a8147) (w 0x15cc2af80a30ece 0x1c943b48b0904ea 0x1a2400c84cf04fa 0xa7c028817f0fca)) (q (w 0x25c09880308147 0x166c32d803183ca 0x66457380cb038e 0x8340b782d71156) (w 0x64267829f0146 0x168c2fd87e50d2a 0x34020817f0b12 0x174c01840a380a2))))) (q (q (q (q (w 0x5bc2c982f715ce 0x1d1c44682d70332 0x10405187710f6a 0x168c2fd8019099e) (w 0x1440bf800d0b12 0xc45c480188063 0x12d403286b880a3 0xc413e8019065a)) (q (w 0x1a8c3388a9f001a 0xcb425680510082 0xc400c800d04fa 0x7440e58196801b) (w 0xc61fb84668033 0x2822020c00d01c5 0x22a2028c3ff14f6 0x482051c1930932))) (q (q (w 0xd405b40a987f6 0x8c01481d0817f 0x2fc38f40298af2 0x80c53840bf800e) (w 0x1c3ef8821094a 0x24cc1ad866281e3 0x19c408aca49078e 0x1c2438f80b70d46)) (q (w 0x3c438d820d001a 0x1ada08fc0070e16 0x3451481a3036e 0x47c01480588243) (w 0x85436a4029801a 0xb540d78ae715ba 0x1d7c3a581210de2 0x4863f2860b001a)))) (q (q (q (w 0x1b54216810300d9 0xf1c1e1822b0626 0x18fc3f2875f1492 0x1d6c09080d70fbe) (w 0xa6006811f0052 0x47c01480890d6d 0x6dc0134029801a 0x13635b8053009a)) (q (w 0x13454581150eb5 0x3435180290ce2 0xa608f82ed023e 0x3401480bf024d) (w 0x134006885a809b 0xd6c45740298052 0x834198882d051e 0x204000814e809b))) (q (q (w 0x2c42cd85b10b7a 0x24a45218ae703a6 0xb5c06788ab103e 0x19c41e3804d056a) (w 0x18fc410860b0bce 0x16243518a8d1492 0x1c5438287df0fca 0x1c2c078871b041a)) (q (w 0x1c38f8029001a 0xb5c24a89ea8003 0xd3c3898a710116 0x1c2c547832f07ae) (w 0xa4166800102fe 0xc4c147404d800e 0x33438984b5128e 0x1f7c31f817f0e16)))))))) (q (q (q (q (q (q (q (w 0x13438d85890bce 0xcbc1eb800d0e12 0x1c38f80290002 0x18c4080819a80a7) (w 0x99c40640818046 0x14c0408713091a 0x2b9c11a81330162 0x2a3c01a82d71156)) (q (w 0x1c2c10687151652 0x1c24000804d0e36 0xbb4000c007001a 0x100c0b18466806b) (w 0x22fc02c80230e46 0x2a34524846d078e 0xa4020800d0002 0x34000885b006a))) (q (q (w 0x1ff44fa83108003 0x299c221803d067e 0xcc4ea8b0701f6 0xac41978a8f0076) (w 0x156c0fb40299652 0x161c2c1808d03ae 0x1b0426485190a3e 0x18fc41087330f3e)) (q (w 0x1a8c3ef8aed108a 0x15e40a582d70002 0x221449b40358976 0x132402884f70a32) (w 0x64406b8133152e 0xf5c503806f0fc6 0x1dac5a687270d72 0x8c17780330eda)))) (q (q (q (w 0x1f7c2d086a30ce2 0xd400086a50cbe 0xa540638466807b 0x7f4043815b0bae) (w 0xa5c1eb8a650dfe 0x19ec4e286c701a6 0x182c01182ef0066 0x1632026c0010fca)) (q (w 0xf5c1e7808f011a 0xec436240518066 0x8341eb805106b6 0x4c39787b080a3) (w 0x1ec2009c20d0c6e 0xcea029c20d0cba 0x164c573876105e6 0x46416b81d30b7e))) (q (q (w 0x29c029873b0f56 0xf402680510026 0xd400082ef0066 0x1cbc36040138046) (w 0x8342f88aed0f62 0xd40098a030256 0x2f454b86b88027 0x4e009800109de)) (q (w 0xd60e088631405 0x10e411780a30569 0x32c31080c30d6a 0x162442285a105ae) (w 0x400686a30fbe 0x4c0e08863006a 0x12e40e78042806b 0x41778a03007b))))) (q (q (q (q (w 0x30a021c0350026 0x211410682d70196 0x3435185890256 0xbbc0098035007a) (w 0x2572009c0430002 0x141c31087d5139a 0x641298403093a 0x4a00cc0330046)) (q (w 0x91a009c0011712 0xd600981c110c6 0x91c01180510a5d 0x417787b10a32) (w 0xd438d820d0e32 0x91a021c0130e16 0xbbc01a8043007a 0x1c4a01ac0130002))) (q (q (w 0x2f400c803d825a 0x4009870b006a 0xb5c0cf401385de 0xd6c1e989368033) (w 0xd63d883b10a32 0x1540f08011160d 0xd435a84430f7a 0x2c1401489a5041a)) (q (w 0xf5c594803b0066 0xf5c487832f14ca 0x4177832f0826 0x59437840118026) (w 0x13240138519036e 0x4e3f286950d6e 0x9e09680990ea5 0x9c00981c10119)))) (q (q (q (w 0x343a580010022 0x32410e8816804f 0x1d5407181670ea6 0x55c018402985ae) (w 0x120c3a986210de2 0x26cc0968af708da 0x2a2c014801301c6 0x44006874b004e)) (q (w 0x216c00882ed0002 0x102000c00d0022 0x35c1ea401185da 0x93c44d4013852a) (w 0x2bc2013ca4305ae 0x215445980390ace 0x4140df8b8114be 0x1c2438f80b7006e))) (q (q (w 0x9a014c00d000e 0x208430586951082 0x1c2c38f87df0fca 0x438787150e0a) (w 0x3400c4027800e 0x83400387150e16 0xa4385802703ea 0x1be438f4027800e)) (q (w 0x1c0138029950a 0x9c0dd8028804f 0x1c3584027800e 0x210409f4027804e) (w 0x259c41082a50b36 0x1c54382871f0fbe 0x1c387870b05aa 0x1c01386ed0002)))))) (q (q (q (q (q (w 0xbd40258698804f 0x1410580750172 0x274c05780f30b5e 0x343ef83d50c7e) (w 0x1c7c05b801502fe 0x1c14385800d0e12 0x1c6401380010e1e 0x9c594811d000e)) (q (w 0x1c47d871e802b 0x99c51f402985ee 0x1fc417a889f15ce 0x3401481f505ee) (w 0x1c38a870b0e3e 0x112003c015004e 0x182c1ab40158002 0x1c2c3ef87e51042))) (q (q (w 0x438787150e0a 0x9e003801508a6 0x227c128821102f1 0x1c6c014c8570232) (w 0x1c4c15d86cf03f2 0x12ec48f82d7138a 0x182c38a87050e16 0x1a8c33887e50c96)) (q (w 0x43878007119a 0x5401382b50e32 0x233438787150222 0x400a8027056a) (w 0x1c2c00380bd004f 0x1b8c01e4031802a 0x1ac4487866f0836 0x543858031059a)))) (q (q (q (w 0x560038001004e 0x12bc537853309a9 0x1a013c413134a 0x1aa449d403183f2) (w 0x117c1e380270062 0x12ec5948b050636 0x1a8c33887df0c5a 0x1f40bf86a70fe6)) (q (w 0x9e0008015037a 0x5459484bb0061 0x401d810a8063 0xc401489a48067) (w 0x1c5438582d70066 0x19c446687190e1e 0x5fc00080270d46 0x1ac0c34027802a))) (q (q (w 0x211c35a827b01a2 0x2a3c15884450e5a 0x5409381a51652 0x1c01384ef001a) (w 0x48c0f982aa804f 0x26c4b84029855a 0x1ad428f81e11372 0x1a9c3f9831b0886)) (q (w 0xa4582800115a6 0x2a3c00681271652 0x694003832f004e 0x5ea018c01502fe) (w 0x253458380250056 0x4e424386c90026 0x49c59482b102fe 0x2a3c0358309001a))))) (q (q (q (q (w 0x4569832f07b2 0x2ad423b86848027 0x8d405880131276 0x12e4573889f0266) (w 0xb5c34a8031134a 0x1ad40148b050fca 0x2a3c5698b290826 0x5fc093832f004e)) (q (w 0x1c2b68015034a 0x44003c001001a 0x4e49486f68023 0x563ac831b02f9) (w 0x43a78127043e 0x340b382b5089a 0x1d5400c40018022 0x440008a8b024e))) (q (q (w 0x247a000c00d0e96 0x43a9800d024e 0x600382ed001a 0x93400040078572) (w 0x461718000801b 0x200cc21b0001 0x5ac000402589c6 0xa60b48000804f)) (q (w 0x2015c1610001 0xb3c000403182b2 0xd600382128067 0x201bc0070489) (w 0xbac000403985d2 0x1061658000807b 0x2021c5a70001 0x1c27d40458c0e)))) (q (q (q (w 0x1465358000809b 0x542029c9590001 0x1c0a64055800e 0x20659a800080d7) (w 0x1652043c7fb0001 0x85c0004089800e 0x23e12a80008117 0x204dc0070c75)) (q (w 0x1c22e40a39176 0x2f600384c6816f 0x51a000c0930001 0x1c5bf4093800e) (w 0x30e0038142817f 0x1512003c0070219 0x39405680af139e 0x31e1fe8792815f))) (q (q (w 0x3264e78a370a7d 0x2552065cb650f75 0x3362d581410cce 0x2c42067c4af140d) (w 0x17ec54d80b700f2 0x2434376407981de 0x18da05bc71f109a 0x2002013c029004e)) (q (w 0x1a942ce82871556 0x1f8c04981908053 0xb4411a80328127 0x8e414c828681a7) (w 0x3ce1eb83c281e3 0x3bc07dc84b0dc9 0x29943c4849f1296 0x24a080c7ad0d8a))))))) (q (q (q (q (q (q (w 0x20bc3ef85a102aa 0x72409440938d4e 0xc4c26c84db0982 0x1fcc06b80e500ae) (w 0xa2c03781eb0d4e 0x7ac27f8093053e 0xa2a02bc6a50b3a 0x1cac07885930b56)) (q (w 0x1a942ce8b110f0a 0x2a6a081c07100fa 0x40c02b806d053e 0x24c0f586a50b3a) (w 0x1e8426d405789fe 0xf0c1ad83130b4a 0x20e41eb87a90782 0x15c3c786cb01e2))) (q (q (w 0x1bc03b807d00e2 0x1fcc27f81eb0126 0x15e352859d0d4e 0x15c082c1a90f75) (w 0xa7c344857280af 0x2a5c0ed870e821b 0x45601982090bca 0x203c27382350482)) (q (w 0x1a242ce85930ae2 0x1a9435882d105be 0x21340f589670fca 0x1c5438c88810e3e) (w 0x2c4202bc0570e0a 0x15c43a9878111a6 0x1344269870d0096 0x1d5439081ed0342)))) (q (q (q (w 0x12401a41198ebe 0xf7408c80358466 0x17a401b86650a82 0x2ac0e985930bb2) (w 0x1c8427f87e30322 0x1f7c31685a10eaa 0x1a9c41787e50d12 0x169201bc6a50d02)) (q (w 0xf5c3a983c106b6 0x1bc27081291072 0x182c35b8a43006e 0x1c243af8a370fca) (w 0x15c39087550eb2 0x165c26081d28093 0x2bc075820f1646 0x1f8c0aa85e50126))) (q (q (w 0x1a0435387f3105e 0x1a942ce81eb10b2 0x83c2cc85ce80af 0x1f8c2f280af01d6) (w 0x1fcc0f586a50d02 0x1ab411941198d4e 0x4a42608570823b 0x1f9434480af053e)) (q (w 0x15c2aa86a50d02 0x47e1eb880280af 0xa2c14381c700ad 0x7ac352859d053e) (w 0x1f4079878e80af 0x464365831300de 0x1d1c06587bf1146 0x15e35387f300ae))))) (q (q (q (q (w 0x1eec065c5550219 0xfa2079c7e500ae 0x17941368095008e 0x844a8828a808f) (w 0x216412080470d5a 0x215c0f588a30a82 0x1c64440871f0e36 0x1fcc07987050e2a)) (q (w 0x1a94340859d0d4e 0x160c1c78450812b 0x2d404d82650d2e 0x7b4010825081e7) (w 0x1f8c0c8809701e6 0x150434a87df0b42 0x1a2429186a50d02 0x1d3434b40f38fca))) (q (q (w 0x1c404d859904ca 0x148c05a80f300ee 0x1d7c51b875b0a82 0x1d6438480c9139e) (w 0x1a0404a87210eaa 0x1243f286a50d12 0x26e07781088093 0x1a942ce81eb051a)) (q (w 0x4860f58ada816b 0x48e1e383d70819 0xf0a084c3070211 0x1bc41c81238246) (w 0x48425f8592824b 0x15b43b0858b0cd6 0x13fc049807100ee 0x1fcc05a82390482)))) (q (q (q (w 0x4ae05a81c70d4e 0x1f8c40380df01f5 0x1b1207dc7df0b42 0x4b603e878914ca) (w 0x11c4045812b0201 0x270a080c4bb0092 0x406024810114be 0x55404984af0231)) (q (w 0x42208cc6a7105e 0x12bc29e86c7023e 0x9043b0866b0242 0xc3c04d80b5038e) (w 0x1a9c3f9856d01b2 0x11a06cc06f03d6 0xa3405882630d5a 0xd1406687e10516))) (q (q (w 0x1cac2578b2304a2 0x1c406c878b0f0a 0x7ac08c807700fa 0x167435387f30ada) (w 0x2c607d80478d4a 0x27c004812f0409 0x88c1148aa30002 0xf5c298852f044e)) (q (w 0x4b43c486c50f5a 0x11c058806f00fa 0xd144ef815e8003 0x1c6c42b8b231146) (w 0x438287150e32 0x1a9c35287f30d02 0x6024856d0202 0xbc18b80210ee9)))))) (q (q (q (q (q (w 0x6440558531078e 0x208431685a10fc6 0x138439087550fbe 0x27f435b8a650e9e) (w 0xbe384808b1496 0x156c2a0804d0765 0x1f9430587550342 0x142f586a50d02)) (q (w 0x2d5a002c72103da 0xb6c01083450b32 0x25c002804d84a2 0x15b43f18191015e) (w 0x1a043ef85a10e42 0x1d6c4e787590d4a 0x1adc1eb80ce800b 0x1404fc06f09c2))) (q (q (w 0x1a9c3f9802f0eb6 0x12400087590e12 0x16741f140018976 0x7ac0bf80ef0d4a) (w 0x2c140008005824e 0x14582402f8002 0x12642688fa800b 0x11c405040b18e3e)) (q (w 0x57a050c4bb0162 0x9441a2804901e2 0x1674050871b1646 0x7ac35386a50fe6) (w 0xbc38287150e32 0x382000c001024e 0x64407282850e1a 0x7a411887e3100e)))) (q (q (q (w 0x1a043ef85a10c32 0x16ac1f0402f8d4a 0xbc11980710ec2 0x1a9c352882f0b3a) (w 0x74c2c985d30962 0x1cec27f800104c2 0x1f8a017c7190f56 0x1ad437280df045e)) (q (w 0x12ec0178209100a 0x492017c1050e32 0x228a024ca971396 0x2d418982410f42) (w 0x98425d89bd024a 0x24c03880770002 0x208435387f309fe 0x3f2050c02f0fbe))) (q (q (w 0x164c3b085ab0482 0x284395878503a6 0x1a942ce800104c2 0xbc049807100fa) (w 0x3941f040a189fe 0xc4c0928102816b 0x28405a87a109b6 0x984049807700e2)) (q (w 0x20840f584ff0002 0x167435387f30fbe 0xa2050c02f0d4a 0x1b3c14e87a701a6) (w 0xa625d88050d6a 0x13241eb850f0781 0x36c229806c819b 0x76c120828d01d2))))) (q (q (q (q (w 0x179403780cd0e1e 0x164c35880290412 0x16740f5800104c2 0x1c54382802f0d4a) (w 0x139c08a40298142 0x164c11a82410d62 0x220440780110ae2 0xa438f8951016e)) (q (w 0x98405087050e2a 0x1a2430581eb0002 0xbc352859d0fca 0x188418580868053) (w 0x23405c806c805f 0x1bc44c6802f0e9e 0x1c3409b804b0ea6 0x1c8425d81ed0342))) (q (q (w 0x2ac01a87590eaa 0x168427f87e30322 0xbe353882f0fbe 0x12201ac9cb152d) (w 0x176401784e10462 0x9840e985930d6e 0x1c243aa87210002 0x1a9c3f987df1042)) (q (w 0x1d4a017c0290eb2 0x1bc270891f1072 0x28dc3848261006e 0xa43ac8001005e) (w 0x8c405a87608053 0x98404a81d301f6 0x1cec352859d0002 0xbe01487190f56)))) (q (q (q (w 0x1e8426b84e71181 0x2d408c807700e2 0x1a9c3f9826103be 0xde0f586a50b3a) (w 0x1c1438a88570c4d 0x98404a856d006e 0xa435387f30002 0x27a017c02f03d6)) (q (w 0xde3ad86a70fe6 0x9842b681a10099 0x3ca024c7550e42 0x1243af80c9146e) (w 0x1f8c0c880af012e 0x1a043ef85a1006e 0x1d643aa87210d4a 0xbc3ad89cf0e12))) (q (q (w 0x14014c0010052 0x1c7c2a886b4800b 0x2a3c47d801101a2 0x1ac42ce828b0fda) (w 0x1c640f582f70d4a 0x49c01d8001000a 0x165ad80018052 0x97a008c85303f5)) (q (w 0x1b41c88637014e 0x92c1e183130022 0x1403786c507ae 0x1cec25d88a504c2) (w 0x4cc1e887890f56 0x4b408240058002 0x22c00287ad16b6 0x1b2a002c0010976))))))))) (q (q (q (q (q (q (q (w 0x4635986c30252 0x12fc094856b0f51 0xc4c1ad88a30392 0xf5c12583c30782) (w 0x1bc4de809b0022 0x1f7c32384ff0126 0x1f8407286a70fe6 0x4a4220878e8023)) (q (w 0x443c286db0e56 0x3bc06f80e500da 0xf4400280930fc2 0x12ec27f80010266) (w 0x1c4c5388458800b 0x4cc28b810f06b6 0x1ac2008c4bb0002 0x8242f2806f019a))) (q (q (w 0x2da008c7190022 0x2e4015806d011a 0x201428b835b06fa 0x445285e50412) (w 0x1c3c3f2860b0976 0x1c643ef86470022 0x2ec2174029800a 0x1c140748270805f)) (q (w 0x233401780378e2a 0x232017c70f0e32 0x12625d8041100a 0x74c14382410b2d) (w 0xbc036804912a2 0x1c3c014807500f6 0x1fcc2ce80f10022 0x1a9431f86471042)))) (q (q (q (w 0x1c640f587df0d4e 0x400287050e2a 0xf0409a8752800b 0xf5c0c8806f0496) (w 0x1d3c35b85a10c8e 0x1438483d10fbe 0x272002c0010266 0x1e243628391004e)) (q (w 0x15a013c13307a2 0x12f40368027008e 0x1409987df0b42 0x90435640278002) (w 0x17940af85550a82 0xd14352868113be 0x1fcc59181eb04a2 0x14411b40298d4e))) (q (q (w 0x16c1a980630702 0x84145402f878e 0x16740af8029109a 0x1a044ef87150e0a) (w 0x7ac12883450d4a 0x8635387f31646 0xf142b2802f0785 0xebc11785088053)) (q (w 0x8403780290e1e 0xc4c35388570ce6 0x1c640f5871b04a2 0x38c0028001004e) (w 0x1f8425e8218800b 0x40a010c5890b96 0x8c414540278462 0xbe2b1806c8053))))) (q (q (q (q (w 0x1624023c5fb0051 0x12c44ef40499116 0x12e386865903a6 0x1ad4222881d0a05) (w 0x15e135802e809b 0xf7411982850a89 0x2b2c47184ad0412 0x1a042c485e7131a)) (q (w 0x23ec375405b8d4a 0x16e02d85671116 0x32c3da804b0f51 0x6440aa813300b6) (w 0x3ac2d085e70d02 0x16243f286a501be 0x13fc26787e30fbe 0xbe0028057005e))) (q (q (w 0xca025c26b0009 0x8d44c4802b0a1a 0x243440082d10dda 0x1624309829d0f4e) (w 0x13bc12486b08067 0xcc02686ce80af 0x180c389403389de 0x1c443ef863f0066)) (q (w 0xcc02b83928067 0x14025871111fa 0x6a438f404d805e 0x136017804d00af) (w 0x1427789b90119 0x3bc00e405b858e 0x9c026805b00da 0xdc019401d809a)))) (q (q (q (w 0x1d4025871111fa 0x1c3c3ef882100f6 0x15c026801d000a 0xa64486401d803a) (w 0x1a8450a40338b26 0x243416887030376 0xde2c4861312ce 0x12e14c82830239)) (q (w 0x1c343d480370acd 0x12c4b382df03a6 0x1efc3da86eb0d96 0x3ac06f80e502aa) (w 0x1f7c2d081910266 0x32c2c485e70fc6 0x1b44ba832d0fca 0x12d43ef85a1100e))) (q (q (w 0x12d4002832d004e 0xcb402b4027803a 0x7425a8005006f 0x10cc024401d804e) (w 0x1bc002801d0106 0x1542c58032804f 0x1fd421783e50e66 0x9c189853500da)) (q (w 0x4cc0c681251072 0x18fc41086130d02 0x1f7c2c486a50042 0x1c40378005003a) (w 0x1b2010c02f00ee 0x604036402780e6 0x12d40608026805f 0x86002801d0042)))))) (q (q (q (q (q (w 0x14743368303130d 0x1a2c2c082690536 0x120c42287d11036 0x80c376864d0c9e) (w 0xfbc440871f010e 0x7426783750132 0x8400287150e0a 0x2544345402789fe)) (q (w 0x21c453888810e3e 0x9c010801d000a 0x133c53883248067 0x14382801d074e) (w 0x1c4c019871109fe 0xda00ec021004e 0x14010801d096a 0x1624309813a800b))) (q (q (w 0x14071401d8eee 0x259c5538776800b 0x863ef88210576 0x9e3bb82bb1025) (w 0x472019c60b0c96 0xde2c985d503de 0x12024c3790101 0x1360d680058072)) (q (w 0x13bc47e82490969 0x15e01c800080ab 0x42a02dc3d7121d 0x2a3c02b803b0056) (w 0x23ec01c884c80af 0x15601d80550e3e 0x2ca402a805b0161 0xe40268005065e)))) (q (q (q (w 0x14026805700ab 0x1c6c35580ce80af 0x49c00080110062 0x1f7c3238a8f0072) (w 0x15438c86a50cbe 0xcbc02b83d7009a 0x1e4436d4001800a 0xf400040059502)) (q (w 0x461ba80a28003 0x12dc02e808f022d 0x1e427081928063 0xc4c21686410b96) (w 0xb343cd88a103ce 0x1360368001096e 0x1d3a018c02d0061 0x23f202ac6db053a))) (q (q (w 0x15e0008031096e 0xc2c00584f30c51 0x12dc045854b00c2 0x1cac00b86da8017) (w 0x184c2e585b70f0a 0x20fc320807100fa 0x13400583dd0856 0xb345948057145e)) (q (w 0x401887ed00da 0x1b3c14e87088017 0x1b943d580268063 0x192c305883d03d6) (w 0x1b52026cad50b82 0x134013c755004e 0x20bc305864b02aa 0x1f456a85c70b82))))) (q (q (q (q (w 0x15e04986e4809b 0x44c477405b81be 0x402d86d502ce 0x1ada02dc04d00fa) (w 0x13fc02d404f809e 0x18e061858880b7 0x1b6c3a7878901be 0xca02dc00100b6)) (q (w 0x82019c28b1066 0x1b3c38787150e0a 0x2b2a02dc05b0043 0xff432180f50082) (w 0x15e14e805680f3 0x23bc02b81130da9 0x13fc24f80d700f2 0x10e4018807d0002))) (q (q (w 0x2ca402d8a2f00aa 0x2f43a740578016 0x136000804d00b7 0x1c2438c81eb0065) (w 0x1c1438a86cf0e1e 0x127c0184033809a 0x1b43f6803300aa 0x2e0058b2900ae)) (q (w 0x2a018c1eb000d 0x127c02d400b8072 0x51437082708067 0x9c47780df01d6) (w 0x2ac06b81550c86 0x208430985e70266 0x1f7c2c483d1093e 0x1f8a013c00100fa)))) (q (q (q (w 0x1d3c06f80070462 0x9c3c2872b0db6 0x2ca4000826b145e 0x1fb40008032804f) (w 0x9e594802700da 0x16242f3804b000d 0x2a4c37086d10dce 0x127c07280df01d6)) (q (w 0x1d4a019c07d0002 0xcc36a81670226 0x15400340338002 0x1e14395874f1502) (w 0x2ca400580010066 0x1fb424f400b804e 0x20cc03880fe8067 0x15400281830bf2))) (q (q (w 0x1cac36d874f1502 0x1b43f680330f0a 0x8459480270016 0x1601e80391652) (w 0x2f2005c0010291 0x6ac3a940218002 0x2a5c35b40278daa 0x13bc0008039017a)) (q (w 0xce01c887100da 0x21cc01980650d61 0xce00080050072 0x1ba2025c3fd1269) (w 0x1a4c1b483bf0afa 0xfc012808d0666 0x108a01fc0230002 0x10c55f81d903aa))))))) (q (q (q (q (q (q (w 0x8c1ba8837104e 0xfc0b6404d8002 0x402684b901f2 0x1b9201fc033000a) (w 0x1c40e1404d80c6 0x1f8c3f0880100ee 0x134000829d0f4e 0x247c477404d8002)) (q (w 0x13601c804d00ab 0x1142b081e11495 0x2a402740578002 0x12e43f58723004a) (w 0x1adc1c88a6500ae 0xfc0008039009a 0xc2026c0050066 0x1c24027c719053a))) (q (q (w 0x13438287150d9e 0x13600080390066 0xe402bc0bd00d9 0x13c367405b8002) (w 0x402d87050e2a 0x13c0138708809f 0xcc01f804d00da 0x2c00240278072)) (q (w 0x259c1a2807e8017 0x1d543af87e70672 0x1b43f680210e42 0xe40138a2f0016) (w 0x1bc091400b899e 0x13f41f9844a8067 0xcc3f180d71236 0x88419887e50c96)))) (q (q (q (w 0x4f2019c0010072 0xe401288a1082e 0x80438340258002 0x10142a7848f001a) (w 0x260128009066a 0x16cc2e58071002d 0x1c843aa86d50c16 0x2f43f285890fc6)) (q (w 0x2c019806d0fda 0x1401c8027145e 0x20ec34e400b8002 0x43433880070afe) (w 0x1c7c24087e50d46 0x1c1438a870903ea 0x9c51784cf0016 0x1b62005c0010072))) (q (q (w 0x8c1ba80110096 0x46002800d8002 0x5e2c480470fc5 0x1d7c3f180910251) (w 0x5c39087550ea6 0xe40138a2f0022 0xff41cb87f88023 0x9c008805501ae)) (q (w 0x1600080050072 0x1f8c118828b00b1 0x15401c85890bf6 0x28bc00284b9018e) (w 0x401c80270016 0xcf40598128800b 0x1d543af87e30fc2 0x1b43f680210e42))))) (q (q (q (q (w 0x1601c8027000a 0x438a8705000d 0x1c640f580078e12 0x2c00287090023) (w 0x2ca401c8027145e 0x30c3c44005807a 0x2e0008589093e 0x1200bc00100c5)) (q (w 0x420a40218882 0x1f1c0208514804b 0x1435a84450736 0x1ad428f836f0a5e) (w 0x3bc00d4027800a 0x10ec03c401b80da 0x7c402986d9020e 0xce002800107fa))) (q (q (w 0xfe03680ef0015 0x10601280270066 0x1c544a880310e31 0x9c00080410e0a) (w 0x543a74031804a 0x4019806d0062 0x560138025089a 0x42006c00d0035)) (q (w 0x54012800d12a2 0xf5c35b400d804e 0x10c00687231266 0x400a83750046) (w 0x4042400d8072 0x54010803e802b 0x1ad200ac00d00b2 0x14010801b8d7e)))) (q (q (q (w 0x560068247002a 0x21143c0898f0b01 0xa342fb85f30c56 0x1464279871d03ce) (w 0xd6c2a9800f046a 0x1a1c030811b08aa 0xc4c21a80190102 0x23c06b88a10db2)) (q (w 0x12dc045805d005a 0x127c0ba400f8002 0x34007806d01de 0x3e0068059002a) (w 0x3044de80490011 0x425b808b001e 0x743c44009801a 0x2fa007c7ab0e76))) (q (q (w 0x1bec40784c1038e 0x394007801983d6 0x2c4b388210b3a 0x65414f87df0d4a) (w 0x96c3a7400b8002 0x2c39087550ebe 0x2e00a8009001a 0x2c00289570acd)) (q (w 0x3bc00b809c8017 0x24005806d00b2 0xb340084009801a 0x54004870912a2) (w 0x6b4004c0390002 0x14137896a8017 0x3600082cd0e32 0x197c006801b0e1d)))))) (q (q (q (q (q (w 0xcbc01d80050d4a 0x2c004817f024e 0xa2c0568088801b 0x16742af800f901e) (w 0x2b8c4a886a50fe2 0xb3438c81eb001a 0x49c00587050e2a 0x2601c80090002)) (q (w 0x35c077864300d9 0x36010802e8017 0x1adc008c00100c9 0x5b406a874e802b) (w 0x5425c875901f2 0x1c843aa816700da 0x360048001001a 0x164000802100ad))) (q (q (w 0x44358400d801a 0x1c3a00ac009001a 0x1b40b688cd0222 0x91c00087150042) (w 0x1400680150886 0x1f8c5888028801b 0x56352859d093e 0x4cc01583d10025)) (q (w 0x3400080150016 0x2c0bb85668017 0x402b80050002 0x290c09480368017) (w 0x182c41780ed01ce 0x1b43f286a7003e 0x1d543ad875f02ce 0x24000800b0e42)))) (q (q (q (w 0x312005c4cf001a 0x192c30588411486 0x20bc0aa829f0fca 0x1c345c140138d4e) (w 0x4c3c1898f0f0a 0x1f9430581550322 0x4e07586a7105e 0x654009807d02e9)) (q (w 0x1f7c42285a1002a 0x2c267800d0d46 0xe445748a8c8027 0x19c48d84010db2) (w 0x4c198843b0696 0x2c000800d000a 0x3bc03980148027 0x164006801300da))) (q (q (w 0x3dc028400b8016 0x182c23686f11486 0x1f9454689290c7e 0x1d543af87590fbe) (w 0x31c03681810e42 0x2c00484b90002 0xa43f14013801a 0x16740008018802b)) (q (w 0x96400a80e5013a 0x1f943058195053e 0x2c00986a50b3a 0x2e0098059001a) (w 0x19c4086857f0005 0x1a8c3f281eb045a 0x254438480070902 0x2c004871b0e3e))))) (q (q (q (w 0x6b4001c039001a 0x24008832e800f 0x1a453c400b8006 0x19bc569850100de) (w 0x2c1402280f902da 0x14015800b0972 0x4547803b034a 0x49c003832f134a)) (q (w 0x16004800302fe 0xf9c18e807500d5 0x2494210835f0a02 0x2a3c0b989a515a6) (w 0x18f435186450e0a 0x5fc353862b0d4a 0x29c4001893b0012 0x3401a80dc801b))) (q (q (w 0x140058b0503d6 0xcbc00386a50cbe 0x1600181270012 0x18f43f3800100bd) (w 0x1fc42af855d0d4a 0x24052893a8013 0x1fc42af87e70e2a 0x2b8c003870512a2)) (q (w 0x26001817f000a 0x157c00481eb001d 0x254435287f10b3a 0x2b8c00387050e2a) (w 0xc0008127000a 0x3d0072 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h24 h32 h48 h55 h59 h61 h62 h95 h96 h97 h108 h112 h120
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1000 82),Z2106,Z3591⟩,⟨Z328,Z1344,(R u48 Z2344 48),Z3837⟩,⟨Z544,(R u34 (R u1 Z1669 1) 34),Z2719,Z3958⟩,⟨Z720,(R Z1903 u97 97),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4103⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1108 82),(R u98 Z2160 98),Z3651⟩,⟨(R Z403 u88 88),Z1404,(R u48 Z2450 48),Z3881⟩,⟨(R Z590 u44 44),Z1766,(R u120 Z2783 120),Z3983⟩,⟨(R u95 Z767 95),(R u98 Z1949 98),Z3337,Z4126⟩⟩,⟨⟨Z194,Z1251,(R u108 Z2259 108),Z3724⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),(R Z3908 u8 8)⟩,⟨Z631,Z1799,(R (R Z2934 u59 59) u61 61),Z4008⟩,⟨Z830,(R (R Z2008 u111 111) u119 119),Z3460,Z4165⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),Z1288,Z2320,Z3789⟩,⟨Z519,(R u62 (R u32 Z1516 32) 62),(R (R Z2642 u119 119) u123 123),Z3932⟩,⟨Z654,Z1867,Z2989,Z4051⟩,⟨(R u82 Z912 82),Z2067,Z3524,(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1023,(R Z2115 u97 97),Z3613⟩,⟨Z335,(R (R Z1364 u31 31) u59 59),(R (R Z2376 u112 112) u126 126),Z3858⟩,⟨Z548,(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3964⟩,⟨Z724,(R u34 Z1910 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4108⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1121 82),(R (R Z2191 u44 44) u59 59),Z3680⟩,⟨(R u1 Z411 1),(R Z1418 u20 20),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3885⟩,⟨(R u108 Z604 108),Z1778,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3991⟩,⟨(R u48 Z781 48),Z1959,Z3384,Z4131⟩⟩,⟨⟨(R u1 Z211 1),Z1260,(R (R u108 Z2271 108) u112 112),Z3756⟩,⟨Z455,(R u95 Z1485 95),(R u98 (R u82 Z2583 82) 98),(R Z3915 u8 8)⟩,⟨Z637,(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z4014⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2013 48),Z3465,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z287,(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3794⟩,⟨Z528,(R u127 (R u95 Z1592 95) 127),Z2655,Z3937⟩,⟨Z663,Z1880,(R Z3016 u126 126),Z4057⟩,⟨(R u23 Z934 23),Z2080,Z3553,(R u23 Z934 23)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1043,(R u34 Z2134 34),Z3618⟩,⟨(R Z349 u87 87),(R u95 Z1379 95),(R u63 (R u48 Z2390 48) 63),Z3866⟩,⟨Z556,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2747 u119 119) u125 125),Z3970⟩,⟨(R Z748 u31 31),(R u98 Z1932 98),Z3321,Z4114⟩⟩,⟨⟨(R u65 Z129 65),(R u24 (R u23 Z1135 23) 24),(R u108 Z2198 108),Z3692⟩,⟨(R u1 Z423 1),Z1430,Z2511,(R Z3897 u8 8)⟩,⟨Z612,Z1789,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z3996⟩,⟨(R u48 Z790 48),(R Z1979 u55 55),Z3428,Z4147⟩⟩,⟨⟨(R u65 Z227 65),Z1274,Z2283,Z3762⟩,⟨Z497,Z1500,Z2598,Z3920⟩,⟨Z643,(R u98 Z1837 98),(R (R Z2964 u123 123) u125 125),Z4039⟩,⟨(R u82 (R u65 Z866 65) 82),Z2041,Z3491,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u23 Z314 23),(R u82 Z1316 82),(R u48 Z2331 48),Z3803⟩,⟨Z532,(R u32 (R u24 Z1617 24) 32),(R u120 Z2679 120),Z3944⟩,⟨Z670,Z1887,(R (R Z3093 u59 59) u64 64),Z4063⟩,⟨Z951,Z2091,Z3572,Z951⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1059,(R u98 Z2152 98),Z3637⟩,⟨Z386,(R u32 Z1395 32),(R u63 Z2398 63),Z3875⟩,⟨Z560,Z1754,Z2753,Z3975⟩,⟨(R u95 Z756 95),(R u98 Z1942 98),Z3327,Z4119⟩⟩,⟨⟨Z175,Z1239,(R u108 Z2252 108),Z3706⟩,⟨(R u65 Z440 65),Z1447,(R Z2537 u97 97),(R Z3902 u8 8)⟩,⟨Z621,(R Z1793 u97 97),Z2921,Z4004⟩,⟨Z808,Z1985,Z3441,Z4153⟩⟩,⟨⟨(R u65 Z237 65),Z1283,(R Z2300 u61 61),Z3773⟩,⟨Z513,(R u62 Z1507 62),(R (R Z2619 u55 55) u59 59),Z3926⟩,⟨Z650,(R u98 Z1841 98),Z2969,Z4044⟩,⟨(R u82 Z903 82),(R u120 Z2053 120),Z3498,(R u82 Z903 82)⟩⟩,⟨⟨Z318,(R u82 Z1331 82),(R u62 Z2339 62),Z3816⟩,⟨Z539,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u120 Z2691 120),Z3950⟩,⟨Z707,Z1894,(R u108 Z3117 108),Z4091⟩,⟨(R Z964 u87 87),Z2097,Z3578,(R Z964 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1011 82),Z2109,Z3594⟩,⟨Z330,Z1349,(R u62 (R u48 Z2345 48) 62),Z3847⟩,⟨Z545,(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3959⟩,⟨Z721,(R Z1904 u97 97),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4104⟩⟩,⟨⟨(R u1 Z104 1),(R u82 Z1109 82),(R u98 Z2163 98),Z3665⟩,⟨(R Z404 u88 88),(R u32 Z1406 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3882⟩,⟨Z593,Z1768,Z2789,Z3984⟩,⟨(R Z772 u111 111),(R u98 Z1950 98),Z3339,Z4127⟩⟩,⟨⟨(R u1 Z205 1),Z1254,(R u108 Z2265 108),Z3733⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),(R Z3910 u8 8)⟩,⟨Z632,(R u34 Z1800 34),(R (R Z2935 u59 59) u61 61),Z4011⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2009 u111 111) u119 119),Z3462,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z275,(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3791⟩,⟨Z522,Z1532,(R (R Z2645 u119 119) u123 123),Z3933⟩,⟨Z657,Z1868,Z2994,Z4053⟩,⟨(R u82 Z914 82),Z2070,Z3536,(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u23 Z1037 23),Z2117,Z3614⟩,⟨Z341,(R (R Z1366 u31 31) u59 59),(R (R Z2381 u112 112) u126 126),Z3860⟩,⟨Z551,(R u98 Z1736 98),Z2732,Z3965⟩,⟨Z726,(R u34 Z1916 34),Z3317,Z4109⟩⟩,⟨⟨(R u65 Z126 65),(R Z1126 u88 88),(R (R Z2193 u44 44) u59 59),Z3684⟩,⟨(R u1 Z417 1),Z1423,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3886⟩,⟨(R u108 Z606 108),Z1779,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z3993⟩,⟨(R u48 Z784 48),Z1962,Z3422,Z4141⟩⟩,⟨⟨(R u1 Z212 1),Z1265,(R (R u108 Z2275 108) u112 112),Z3758⟩,⟨Z478,(R u95 Z1487 95),(R u98 (R u82 Z2586 82) 98),(R Z3916 u8 8)⟩,⟨Z638,(R u108 (R u98 Z1827 98) 108),(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2016 48),Z3467,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z288,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3799⟩,⟨Z529,(R u127 (R u95 Z1595 95) 127),(R (R Z2670 u20 20) u56 56),Z3938⟩,⟨Z664,Z1881,(R Z3017 u126 126),Z4059⟩,⟨(R u23 Z935 23),Z2083,Z3559,(R u23 Z935 23)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1048 u22 22),(R u108 (R u98 Z2145 98) 108),Z3619⟩,⟨(R Z352 u87 87),Z1381,(R u63 (R u48 Z2392 48) 63),Z3868⟩,⟨Z557,Z1746,(R (R Z2748 u119 119) u125 125),Z3971⟩,⟨(R Z749 u31 31),(R u98 Z1936 98),Z3323,Z4116⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u108 Z2205 108),Z3697⟩,⟨(R u1 Z424 1),Z1436,Z2512,(R Z3898 u8 8)⟩,⟨Z618,Z1790,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3997⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1982 u55 55),Z3432,Z4148⟩⟩,⟨⟨(R u65 Z231 65),Z1277,Z2294,Z3763⟩,⟨Z498,(R u32 Z1501 32),Z2610,Z3921⟩,⟨Z645,(R u98 Z1838 98),Z2965,Z4040⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u120 Z2043 120),Z3493,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨Z315,(R u82 Z1319 82),(R u62 (R u48 Z2332 48) 62),Z3806⟩,⟨Z533,(R u32 Z1618 32),(R u120 Z2680 120),Z3945⟩,⟨Z671,Z1888,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4079⟩,⟨Z952,Z2093,Z3574,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1069,(R u108 (R u98 Z2154 98) 108),Z3639⟩,⟨(R Z400 u88 88),Z1398,(R u63 Z2399 63),Z3876⟩,⟨Z562,Z1763,(R u62 Z2761 62),Z3976⟩,⟨(R u95 Z758 95),(R u98 Z1943 98),Z3328,Z4121⟩⟩,⟨⟨Z184,Z1242,(R u108 Z2253 108),Z3716⟩,⟨(R u65 Z441 65),Z1453,(R Z2538 u97 97),(R Z3904 u8 8)⟩,⟨Z622,(R Z1794 u97 97),Z2922,Z4005⟩,⟨Z814,Z1997,Z3445,Z4156⟩⟩,⟨⟨(R u65 Z238 65),Z1285,(R Z2302 u61 61),Z3774⟩,⟨Z515,(R u62 Z1510 62),(R (R Z2620 u55 55) u59 59),Z3928⟩,⟨Z651,Z1852,(R u62 Z2972 62),Z4045⟩,⟨(R u82 Z906 82),(R u120 Z2056 120),Z3500,(R u82 Z906 82)⟩⟩,⟨⟨(R u23 Z319 23),(R u82 Z1332 82),(R u62 (R u48 Z2341 48) 62),Z3823⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),(R u120 Z2692 120),Z3951⟩,⟨Z711,Z1898,(R (R Z3119 u123 123) u128 128),Z4093⟩,⟨(R Z965 u87 87),Z2100,Z3579,(R Z965 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1012 82),(R Z2112 u97 97),Z3595⟩,⟨Z331,Z1355,Z2362,Z3849⟩,⟨Z546,(R u34 Z1726 34),(R (R Z2722 u55 55) u61 61),Z3961⟩,⟨Z722,Z1905,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4106⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1119 82),Z2170,Z3668⟩,⟨(R Z405 u88 88),(R u32 Z1407 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3883⟩,⟨(R u108 Z600 108),Z1769,(R u120 Z2795 120),Z3985⟩,⟨Z777,Z1955,Z3341,Z4128⟩⟩,⟨⟨(R u1 Z206 1),Z1256,(R u108 Z2269 108),Z3735⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),(R Z3912 u8 8)⟩,⟨Z633,(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),Z4012⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),Z3463,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z276,(R u18 Z1293 18),(R Z2324 u111 111),Z3792⟩,⟨Z524,Z1534,(R (R Z2646 u119 119) u123 123),Z3934⟩,⟨Z659,Z1875,Z2995,Z4054⟩,⟨(R u82 (R Z916 u66 66) 82),Z2076,Z3540,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u23 Z1038 23),(R u34 Z2122 34),Z3615⟩,⟨Z344,(R (R Z1367 u31 31) u59 59),(R u63 (R u48 Z2385 48) 63),Z3861⟩,⟨Z554,(R u98 Z1737 98),Z2733,Z3967⟩,⟨Z735,(R u34 Z1917 34),Z3318,Z4111⟩⟩,⟨⟨(R u65 Z127 65),(R u24 (R u23 Z1130 23) 24),(R (R Z2195 u44 44) u59 59),Z3686⟩,⟨(R u1 Z420 1),Z1424,Z2488,(R Z3895 u8 8)⟩,⟨(R u108 Z607 108),Z1780,(R u120 (R (R Z2908 u88 88) u119 119) 120),Z3994⟩,⟨(R u48 (R u32 Z787 32) 48),Z1965,Z3424,Z4142⟩⟩,⟨⟨(R u65 Z221 65),Z1268,Z2276,Z3759⟩,⟨Z486,Z1490,(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨Z639,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2034 u8 8) u56 56),Z3488,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z293,(R u18 Z1305 18),Z2329,Z3800⟩,⟨Z530,(R u127 (R u95 Z1598 95) 127),(R (R Z2673 u20 20) u56 56),Z3940⟩,⟨Z665,Z1882,Z3071,Z4060⟩,⟨(R u23 Z936 23),Z2086,Z3560,(R u23 Z936 23)⟩⟩⟩,⟨⟨⟨Z88,Z1057,(R u98 Z2148 98),Z3620⟩,⟨Z380,(R Z1391 u123 123),(R u63 Z2394 63),Z3873⟩,⟨Z558,Z1751,(R (R Z2750 u119 119) u125 125),Z3973⟩,⟨(R Z750 u31 31),(R u98 Z1937 98),Z3324,Z4117⟩⟩,⟨⟨Z139,Z1235,Z2211,Z3703⟩,⟨(R u1 Z426 1),Z1440,Z2513,(R Z3899 u8 8)⟩,⟨Z619,Z1791,Z2912,Z3998⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z1983 u55 55),Z3437,Z4149⟩⟩,⟨⟨(R u65 Z232 65),Z1280,(R Z2297 u61 61),Z3764⟩,⟨(R Z509 u66 66),(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),Z3923⟩,⟨Z646,(R u108 (R u98 Z1839 98) 108),(R u62 Z2966 62),Z4042⟩,⟨(R u82 Z901 82),Z2044,Z3495,(R u82 Z901 82)⟩⟩,⟨⟨(R u23 Z316 23),(R u82 Z1323 82),(R u48 Z2333 48),Z3809⟩,⟨Z534,(R u32 (R u24 Z1620 24) 32),Z2682,Z3947⟩,⟨Z697,Z1892,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4081⟩,⟨Z953,Z2094,Z3575,Z953⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1070 u87 87),(R u108 (R u98 Z2157 98) 108),Z3641⟩,⟨Z401,(R u32 Z1400 32),(R u63 Z2401 63),Z3878⟩,⟨Z565,Z1764,(R (R Z2776 u22 22) u56 56),Z3978⟩,⟨(R u95 Z762 95),(R u98 Z1944 98),Z3333,Z4122⟩⟩,⟨⟨Z185,Z1247,(R u108 Z2257 108),Z3719⟩,⟨(R u65 Z443 65),Z1464,(R Z2539 u97 97),(R Z3906 u8 8)⟩,⟨Z628,(R Z1795 u97 97),Z2932,Z4006⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2005 u111 111) u119 119),Z3447,Z4159⟩⟩,⟨⟨(R u65 Z239 65),Z1286,Z2307,Z3784⟩,⟨Z517,(R u32 Z1512 32),Z2623,Z3929⟩,⟨Z652,Z1854,(R u62 Z2977 62),Z4047⟩,⟨(R u82 Z907 82),Z2064,Z3505,(R u82 Z907 82)⟩⟩,⟨⟨(R u23 Z320 23),Z1341,(R u48 Z2342 48),Z3830⟩,⟨Z542,(R u34 (R u1 Z1666 1) 34),Z2697,Z3955⟩,⟨Z718,(R Z1900 u97 97),(R u62 Z3194 62),Z4097⟩,⟨(R Z966 u87 87),Z2102,Z3582,(R Z966 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1021 u88 88),(R Z2114 u97 97),Z3596⟩,⟨Z333,(R (R Z1363 u31 31) u59 59),Z2364,Z3854⟩,⟨Z547,(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3962⟩,⟨Z723,(R u34 Z1906 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4107⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1120 82),Z2185,Z3670⟩,⟨Z406,(R u32 Z1413 32),(R (R u48 Z2459 48) u64 64),Z3884⟩,⟨(R u108 Z601 108),Z1777,(R Z2804 u126 126),Z3986⟩,⟨(R u32 Z780 32),Z1958,Z3372,Z4130⟩⟩,⟨⟨(R u1 Z207 1),Z1259,(R (R u108 Z2270 108) u112 112),Z3739⟩,⟨(R u65 Z452 65),(R u95 Z1484 95),(R u98 (R u82 Z2577 82) 98),(R Z3913 u8 8)⟩,⟨Z634,(R u34 Z1811 34),Z2948,Z4013⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z3464,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z277,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3793⟩,⟨Z525,(R (R Z1548 u96 96) u126 126),Z2647,Z3935⟩,⟨Z660,Z1877,Z3001,Z4055⟩,⟨Z917,Z2077,Z3543,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u23 Z1039 23),(R u34 Z2125 34),Z3616⟩,⟨(R Z347 u87 87),(R u95 Z1368 95),(R u63 (R u48 Z2388 48) 63),Z3864⟩,⟨Z555,(R u98 Z1739 98),Z2736,Z3969⟩,⟨(R Z747 u31 31),(R u34 Z1922 34),Z3319,Z4112⟩⟩,⟨⟨(R u65 Z128 65),(R u24 (R u23 Z1132 23) 24),(R Z2196 u59 59),Z3688⟩,⟨(R u1 Z421 1),Z1428,Z2499,(R Z3896 u8 8)⟩,⟨(R u108 Z609 108),Z1782,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z3995⟩,⟨(R u32 Z789 32),Z1971,Z3427,Z4143⟩⟩,⟨⟨(R u65 Z225 65),Z1271,Z2281,Z3760⟩,⟨Z492,(R Z1498 u125 125),Z2594,Z3919⟩,⟨Z640,(R u108 (R u98 Z1836 98) 108),(R Z2963 u125 125),Z4038⟩,⟨(R u82 (R u65 Z864 65) 82),(R u120 Z2040 120),Z3489,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R u48 Z2330 48),Z3801⟩,⟨Z531,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u120 Z2678 120),Z3942⟩,⟨Z669,Z1886,(R (R (R Z3092 u44 44) u59 59) u64 64),Z4062⟩,⟨(R Z941 u20 20),Z2089,Z3561,(R Z941 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1058,(R u98 Z2151 98),Z3632⟩,⟨Z383,Z1394,(R u63 Z2396 63),Z3874⟩,⟨Z559,Z1752,(R (R Z2752 u119 119) u125 125),Z3974⟩,⟨(R u95 Z753 95),(R u98 Z1938 98),Z3325,Z4118⟩⟩,⟨⟨Z172,Z1236,(R (R Z2222 u111 111) u123 123),Z3704⟩,⟨(R u65 Z437 65),(R Z1441 u96 96),Z2525,(R Z3901 u8 8)⟩,⟨Z620,Z1792,Z2920,Z4003⟩,⟨Z805,(R Z1984 u55 55),Z3439,Z4150⟩⟩,⟨⟨(R u65 Z233 65),Z1282,(R Z2299 u61 61),Z3765⟩,⟨Z512,(R u62 (R u32 Z1504 32) 62),(R (R Z2616 u55 55) u59 59),Z3924⟩,⟨Z648,(R u108 (R u98 Z1840 98) 108),Z2968,Z4043⟩,⟨(R u82 Z902 82),(R u120 Z2047 120),Z3496,(R u82 Z902 82)⟩⟩,⟨⟨(R u23 Z317 23),(R u82 Z1325 82),(R u62 Z2335 62),Z3813⟩,⟨Z536,(R u32 (R u24 Z1623 24) 32),(R u120 Z2690 120),Z3949⟩,⟨Z702,Z1893,(R u108 Z3111 108),Z4083⟩,⟨Z963,Z2096,Z3577,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1107 82),(R u108 (R u98 Z2158 98) 108),Z3644⟩,⟨(R Z402 u88 88),(R u32 Z1401 32),(R u63 Z2402 63),Z3880⟩,⟨(R Z588 u44 44),Z1765,(R u120 Z2782 120),Z3979⟩,⟨(R u95 Z764 95),(R u98 Z1948 98),Z3335,Z4125⟩⟩,⟨⟨(R Z191 u66 66),Z1248,(R u108 Z2258 108),Z3722⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),(R Z3907 u8 8)⟩,⟨Z630,(R Z1796 u97 97),(R (R Z2933 u59 59) u61 61),Z4007⟩,⟨(R (R Z828 u96 96) u112 112),(R Z2006 u111 111),Z3456,Z4160⟩⟩,⟨⟨Z244,Z1287,Z2311,Z3787⟩,⟨Z518,(R u62 (R u32 Z1513 32) 62),(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨Z653,Z1866,(R u62 Z2978 62),Z4048⟩,⟨(R u82 Z910 82),Z2065,Z3517,(R u82 Z910 82)⟩⟩,⟨⟨(R Z322 u8 8),Z1343,(R u62 (R u48 Z2343 48) 62),Z3835⟩,⟨Z543,(R u34 (R u1 Z1668 1) 34),Z2700,Z3956⟩,⟨Z719,(R Z1901 u97 97),(R u62 Z3195 62),Z4099⟩,⟨(R u82 Z999 82),Z2103,Z3589,(R u82 Z999 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
