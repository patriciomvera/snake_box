import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2568013 : Store4 := (node (node (node (node (node (lf 155659) (lf 30239992635415) (lf 53332555817045) (lf 3375457)) (node (lf 12282175639) (lf 175926021685280) (lf 2007269) (lf 113259361976336)) (node (lf 123705863905425) (lf 761933) (lf 133605831098546) (lf 128654538260526)) (node (lf 11879686315) (lf 16443416725) (lf 3309863) (lf 138553498501216))) (node (node (lf 1812062219) (lf 101717040857256) (lf 123709890977949) (lf 3441003)) (node (lf 32437539397651) (lf 1876181) (lf 7047274569) (lf 113259898847256)) (node (lf 56628003282983) (lf 52232104501263) (lf 25233883240) (lf 113262180548666)) (node (lf 96768768688294) (lf 119311441649815) (lf 3424567) (lf 96768768688294))) (node (node (lf 11745239183) (lf 103366643826842) (lf 6510338127) (lf 3277173)) (node (lf 85837127663781805736280084) (lf 14430101703) (lf 129758144315562) (lf 117658213859356)) (node (lf 7046766601) (lf 598033) (lf 778303) (lf 15435874371)) (node (lf 97318524493969) (lf 5973286937) (lf 3547567) (lf 97318524493969))) (node (node (lf 5570224147) (lf 139100906021045) (lf 63229100089443) (lf 3473789)) (node (lf 2214830105) (lf 58829979623499) (lf 892977) (lf 15033172003)) (node (lf 58827831861259) (lf 133055269994707) (lf 3383707) (lf 15369683030)) (node (lf 133053122248883) (lf 51133398278171) (lf 3195219) (lf 133053122248883)))) (node (node (node (lf 1237129) (lf 11437260579116744491030) (lf 68725718605909) (lf 3539297)) (node (lf 1761431) (lf 581699) (lf 1612345848116297766) (lf 9664503824)) (node (lf 417827) (lf 15906480331) (lf 7852679221) (lf 12214362166)) (node (lf 12685025453) (lf 52232775721031) (lf 3244331) (lf 15705350250))) (node (node (lf 5033517067) (lf 1531963) (lf 121510733389981) (lf 3244397)) (node (lf 50031738707979) (lf 56630151028807) (lf 128108407095464) (lf 10201374744)) (node (lf 10847144907794660253730) (lf 13893157006) (lf 68727329366109) (lf 12483076154)) (node (lf 1450033) (lf 118761685827734) (lf 3391803) (lf 1450033))) (node (node (lf 113811198713999) (lf 4094124085) (lf 12913153249393756520526) (lf 3375481)) (node (lf 8117414157133615939724) (lf 598087) (lf 7315742797) (lf 15369207836)) (node (lf 15637749927) (lf 50033618231379) (lf 3162371) (lf 117661569302606)) (node (lf 63225610018867) (lf 123709622509769) (lf 3260741) (lf 63225610018867))) (node (node (lf 15944596496403) (lf 1135011022429913260) (lf 133606435250403) (lf 3408255)) (node (lf 2214797329) (lf 99739700883462732043010058) (lf 64329148555347) (lf 16241279011)) (node (lf 102816082665643) (lf 6241820755) (lf 3244315) (lf 138552827412566)) (node (lf 7852236853) (lf 12765570287955624935450) (lf 3424599) (lf 7852236853)))) (node (node (node (lf 1368207) (lf 101167352135846) (lf 68725987057741) (lf 3359079)) (node (lf 48930482233367) (lf 598083) (lf 127558852821190) (lf 133050571571216)) (node (lf 1482921) (lf 1062970472097464460) (lf 112434676543674628493180980) (lf 123157516910646)) (node (lf 26941189349415) (lf 47834326425623) (lf 3408175) (lf 16913309820))) (node (node (lf 94568470151309) (lf 11584834534455804051482) (lf 139103322218701) (lf 3441009)) (node (lf 14698127515) (lf 12027736546106405347394) (lf 1630362445917470762) (lf 133051108442136)) (node (lf 127005875314855) (lf 6510207049) (lf 1711436585663037500) (lf 133053390143546)) (node (lf 3288719377) (lf 6510288983) (lf 3277117) (lf 3288719377))) (node (node (lf 13892968591) (lf 68723570860085) (lf 6510321697) (lf 3506553)) (node (lf 10805764239) (lf 14564270279) (lf 8389500973) (lf 138548935098396)) (node (lf 15637749897) (lf 63228026183699) (lf 3260675) (lf 15369617486)) (node (lf 63225610002451) (lf 123709622395033) (lf 3342663) (lf 63225610002451))) (node (node (lf 116560313417877) (lf 516143) (lf 1876069) (lf 3539327)) (node (lf 10805813401) (lf 129207314800843) (lf 1666395641519816754) (lf 11677491246)) (node (lf 102266259734699) (lf 7852499029) (lf 3244321) (lf 128657491050586)) (node (lf 12148170901) (lf 121510733373595) (lf 3391835) (lf 12148170901)))) (node (node (node (lf 1630375) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3506535)) (node (lf 7969822190145161576596) (lf 1745097) (lf 127008761233574) (lf 95667712540696)) (node (lf 1876149) (lf 5302214671) (lf 1103514964915290292) (lf 128655075131446)) (node (lf 11142112670088899641358) (lf 12617996333166656798742) (lf 3162419) (lf 133056611369066))) (node (node (lf 43433863553039) (lf 103916399648939) (lf 9298167940976811278492) (lf 3359091)) (node (lf 1286173) (lf 127008023060679) (lf 130307900137643) (lf 100066027552796)) (node (lf 15503581351) (lf 647185) (lf 16980549821) (lf 14630469699)) (node (lf 3288670225) (lf 6510288981) (lf 3440961) (lf 3288670225))) (node (node (lf 720655664502898824) (lf 4094009373) (lf 15101304993) (lf 3375485)) (node (lf 10738647182) (lf 14564270217) (lf 130307900154029) (lf 548899)) (node (lf 58827831877675) (lf 133605092925651) (lf 3416479) (lf 138552290541646)) (node (lf 133602945179827) (lf 1008925627771322520) (lf 3457359) (lf 133602945179827))) (node (node (lf 47832446984211) (lf 4228358193) (lf 958565) (lf 95667175669776)) (node (lf 15100813465) (lf 1679437) (lf 133605898215603) (lf 123156980039726)) (node (lf 1417261) (lf 14295916693) (lf 3260709) (lf 15369764960)) (node (lf 16443187381) (lf 120960977551514) (lf 3539291) (lf 16443187381))))) (node (node (node (node (lf 548875) (lf 1396149973036711974) (lf 53332555817037) (lf 3440993)) (node (lf 14429659287) (lf 1441185969645944864) (lf 1892455) (lf 117657408552976)) (node (lf 1008894837687255184) (lf 893005) (lf 2007157) (lf 133052584837166)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 3326247) (lf 15435874405))) (node (node (lf 2885804043) (lf 101717040857240) (lf 139103053766869) (lf 3457387)) (node (lf 50029725442067) (lf 125358554317000) (lf 7047274537) (lf 117657945423896)) (node (lf 56628540153895) (lf 12322848423038629232654) (lf 25233883224) (lf 117660227125306)) (node (lf 96768768688270) (lf 118211661586583) (lf 3473719) (lf 96768768688270))) (node (node (lf 13892722831) (lf 103366643761306) (lf 6376087639) (lf 3309941)) (node (lf 85837127663781805736280076) (lf 15503843527) (lf 129207784521898) (lf 119857237147676)) (node (lf 10920940892388331929608) (lf 794641) (lf 25636356158) (lf 15704342595)) (node (lf 97318323159184) (lf 103971162662587912732344344) (lf 3178821) (lf 97318323159184))) (node (node (lf 3422773267) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3539325)) (node (lf 53328528777241) (lf 58829979639883) (lf 860209) (lf 1876003)) (node (lf 90067113590792198824411146) (lf 133055538430163) (lf 3211529) (lf 126458199326806)) (node (lf 133053390684339) (lf 52232909905995) (lf 3277139) (lf 133053390684339)))) (node (node (node (lf 1368201) (lf 101717107957927) (lf 68725718605901) (lf 3162467)) (node (lf 14429905047) (lf 614467) (lf 1612345848116068390) (lf 15369109520)) (node (lf 811043) (lf 13758980237) (lf 68727329415221) (lf 113261912113206)) (node (lf 11879686285) (lf 52232775720983) (lf 3309867) (lf 16241279077))) (node (node (lf 15944059559947) (lf 33539064487963) (lf 139103053766813) (lf 3285391)) (node (lf 10404224881745549475850) (lf 56630687899719) (lf 1925227) (lf 15369175064)) (node (lf 11745435815) (lf 113813011087502) (lf 68727329366077) (lf 15369453626)) (node (lf 3288719405) (lf 118211594469526) (lf 3440955) (lf 3288719405))) (node (node (lf 1433743) (lf 4094124077) (lf 1843297) (lf 3408249)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 7315742765) (lf 126454307012636)) (node (lf 12416589993) (lf 63228026200147) (lf 3187075) (lf 119860592590926)) (node (lf 63225878454323) (lf 123709622509721) (lf 3293509) (lf 63225878454323))) (node (node (lf 29139004497941) (lf 1135011022027194524) (lf 128658297356515) (lf 3441023)) (node (lf 6509830169) (lf 120410416455883) (lf 64329148555315) (lf 16912449571)) (node (lf 129204361732267) (lf 7852433491) (lf 3277083) (lf 123159932829786)) (node (lf 11363716799950764785684) (lf 12765570287405265141786) (lf 3490135) (lf 11363716799950764785684)))) (node (node (node (lf 1630351) (lf 101167352135830) (lf 68725987057693) (lf 3408231)) (node (lf 10330573015638421454856) (lf 630851) (lf 127558852821158) (lf 138548129792016)) (node (lf 1876137) (lf 1695823) (lf 139104664576213) (lf 12214640694)) (node (lf 25841409253391) (lf 52232641372183) (lf 3440943) (lf 128658296356966))) (node (node (lf 112161729937549) (lf 11584834534455803985946) (lf 123709890863261) (lf 3457393)) (node (lf 120409073885339) (lf 118211393167559) (lf 1630362445917274154) (lf 138548666662936)) (node (lf 15503532199) (lf 647241) (lf 1711436585662906428) (lf 138550948364346)) (node (lf 401455) (lf 53332287348761) (lf 3350935) (lf 401455))) (node (node (lf 1187857) (lf 68723570860061) (lf 6510288929) (lf 3539321)) (node (lf 10403111055) (lf 15638012103) (lf 110016824868412175078228012) (lf 11677319203)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 3293443) (lf 126457662455886)) (node (lf 63225878437907) (lf 1008925627905638600) (lf 3162443) (lf 63225878437907))) (node (node (lf 1237015) (lf 4228341815) (lf 827491) (lf 83572547584016)) (node (lf 10805813393) (lf 119860593524939) (lf 1666395641519685682) (lf 113261375242286)) (node (lf 128654538801323) (lf 14564368595) (lf 3178789) (lf 133055537627226)) (node (lf 16443154611) (lf 120410684874907) (lf 3440987) (lf 16443154611)))) (node (node (node (lf 891803995751956616) (lf 101717107974297) (lf 123709890978005) (lf 3539303)) (node (lf 7969822186296669536392) (lf 1876169) (lf 1908841) (lf 100065759117336)) (node (lf 125356406571176) (lf 6375989319) (lf 1135041811574325428) (lf 133053121708086)) (node (lf 11142112669538808283150) (lf 12617996332616565440534) (lf 3391797) (lf 138554169589866))) (node (node (lf 43433863536651) (lf 103916399648923) (lf 9298154428528259072156) (lf 3391859)) (node (lf 33537319477275) (lf 14430052551) (lf 129207851638955) (lf 102265050841116)) (node (lf 15503646887) (lf 794701) (lf 16980484285) (lf 15033172035)) (node (lf 401449) (lf 5973385241) (lf 3473729) (lf 401449))) (node (node (lf 792721505079378056) (lf 8389107757) (lf 15101272225) (lf 3391869)) (node (lf 10335993998) (lf 15638012041) (lf 1135037413527748780) (lf 13825064995)) (node (lf 32438747488267) (lf 133605361361107) (lf 3449251) (lf 119861129461846)) (node (lf 133603213615283) (lf 1794139) (lf 3490127) (lf 133603213615283))) (node (node (lf 1253527) (lf 4094042145) (lf 1876195) (lf 100065222246416)) (node (lf 15100813457) (lf 630859) (lf 134156727894226) (lf 11677769774)) (node (lf 3288703019) (lf 14832836821) (lf 3309861) (lf 126458870415456)) (node (lf 16443220149) (lf 990912328639266970) (lf 3244381) (lf 16443220149))))) (node (node (node (node (lf 1161964990027153418) (lf 1396149973036711958) (lf 68725987057755) (lf 3490145)) (node (lf 118209782161559) (lf 175926021586976) (lf 57731273252903) (lf 119856431841296)) (node (lf 319523) (lf 7315628109) (lf 8389566579) (lf 138550143057966)) (node (lf 11611234445) (lf 1761367) (lf 3424553) (lf 15436914790))) (node (node (lf 5033287691) (lf 101717040758936) (lf 121510733455517) (lf 3506539)) (node (lf 50031738724379) (lf 1630279) (lf 860233) (lf 119856968712216)) (node (lf 56628540203047) (lf 13893189830) (lf 25233784920) (lf 119859250413626)) (node (lf 96768768655502) (lf 118761685926086) (lf 3522871) (lf 96768768655502))) (node (node (lf 11745239183) (lf 102816283967642) (lf 6376087631) (lf 3342709)) (node (lf 121506840682651) (lf 15503909063) (lf 1941613) (lf 123155772080156)) (node (lf 11879653543) (lf 12396644405983100600336) (lf 2072801) (lf 16241279043)) (node (lf 1466419) (lf 123709622509781) (lf 3195205) (lf 1466419))) (node (node (lf 5570256915) (lf 139100906021037) (lf 106994141352965631956762658) (lf 3359103)) (node (lf 2214830097) (lf 50033081278475) (lf 202317388120112) (lf 15435874339)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 3211535) (lf 128657222615126)) (node (lf 1482805) (lf 12765570287955625001034) (lf 3359063) (lf 1482805)))) (node (node (node (lf 1630345) (lf 101717107957911) (lf 68725718605853) (lf 3309923)) (node (lf 14429905047) (lf 680003) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 8389566549) (lf 117659958689846)) (node (lf 15906250925) (lf 48934106488855) (lf 3326251) (lf 16242221170))) (node (node (lf 24740957921293) (lf 33539064422427) (lf 139103322218709) (lf 3375473)) (node (lf 10404368996933625331722) (lf 56630687948871) (lf 59930565173323) (lf 126454038577176)) (node (lf 127005338443943) (lf 6510207053) (lf 68727329235005) (lf 126456320278586)) (node (lf 3288719401) (lf 1777753) (lf 3473723) (lf 3288719401))) (node (node (lf 1695887) (lf 4094124061) (lf 6510321753) (lf 3424633)) (node (lf 10805797015) (lf 729161) (lf 68726792478765) (lf 128653330300956)) (node (lf 15637815465) (lf 63228026216531) (lf 3195139) (lf 123159127523406)) (node (lf 32439284424723) (lf 119311441666201) (lf 3342661) (lf 32439284424723))) (node (node (lf 117108525703317) (lf 516155) (lf 133056343867619) (lf 3473791)) (node (lf 6509830161) (lf 129206509478091) (lf 64329148424243) (lf 100067235512366)) (node (lf 129205167038635) (lf 6241853525) (lf 3522845) (lf 15369715802)) (node (lf 12416622771) (lf 121510733439179) (lf 3342681) (lf 12416622771)))) (node (node (node (lf 1368215) (lf 828762948696850582) (lf 68725718556701) (lf 3424615)) (node (lf 119309428072601) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 1482925) (lf 5302214727) (lf 139104664576181) (lf 15369420854)) (node (lf 11142112670088899674150) (lf 12617996333166656897094) (lf 3457327) (lf 133056342933606))) (node (node (lf 112161730035853) (lf 11584825526706189451290) (lf 139103322218653) (lf 3482023)) (node (lf 14698373275) (lf 127007486189767) (lf 1630361895557480490) (lf 10469269532)) (node (lf 12282355879) (lf 794703) (lf 1711436585126035516) (lf 13825065027)) (node (lf 3288719377) (lf 5973401673) (lf 3375425) (lf 3288719377))) (node (node (lf 2214731791) (lf 4094074909) (lf 12986944728738600517664) (lf 3187075)) (node (lf 10738679958) (lf 13490512009) (lf 139104127639757) (lf 12214255651)) (node (lf 32438747504683) (lf 102158438020455122562727954) (lf 3326211) (lf 128656685744206)) (node (lf 92487031301390908245950482) (lf 977398781112287384) (lf 3244363) (lf 92487031301390908245950482))) (node (node (lf 47830433718291) (lf 4228341807) (lf 860261) (lf 85771570872336)) (node (lf 15100813469) (lf 128656686547147) (lf 1666395090623021106) (lf 117659421818926)) (node (lf 128655344107691) (lf 14832804051) (lf 3195173) (lf 138553095848026)) (node (lf 12685090997) (lf 120960977617098) (lf 3473755) (lf 12685090997)))) (node (node (node (lf 22541666230281) (lf 101717107875993) (lf 123709890977997) (lf 3359083)) (node (lf 7969822190145161576584) (lf 1745101) (lf 860263) (lf 102264782405656)) (node (lf 1368103) (lf 52232104534087) (lf 7852597337) (lf 138550679928886)) (node (lf 97318524510375) (lf 119311441748167) (lf 3359031) (lf 138554706460786))) (node (node (lf 1216014781417381898) (lf 102816351084699) (lf 6510338139) (lf 3424627)) (node (lf 51129505521691) (lf 15503794375) (lf 129758144512202) (lf 10469531676)) (node (lf 1384489) (lf 630801) (lf 139104664395965) (lf 827459)) (node (lf 401425) (lf 6510288969) (lf 3506497) (lf 401425))) (node (node (lf 1812127763) (lf 8389107741) (lf 123709823844512) (lf 3416479)) (node (lf 1318945) (lf 1663051) (lf 893033) (lf 14362001443)) (node (lf 58827831894059) (lf 133605361377491) (lf 3482023) (lf 123159664394326)) (node (lf 133603213631667) (lf 52233044189267) (lf 3244369) (lf 133603213631667))) (node (node (lf 12282175639) (lf 1441185969645944864) (lf 1908965) (lf 102264245534736)) (node (lf 123705863938201) (lf 6241755211) (lf 134156727894194) (lf 15369355310)) (node (lf 4094009387) (lf 16443449557) (lf 3326245) (lf 128657893703776)) (node (lf 16443154581) (lf 120410617757850) (lf 3211615) (lf 16443154581))))) (node (node (node (node (lf 1171593) (lf 1396149973036613654) (lf 53332555816989) (lf 3514795)) (node (lf 1499287) (lf 175925887369248) (lf 1612345848116297798) (lf 123154966773776)) (node (lf 352291) (lf 14832738507) (lf 7852679253) (lf 102266795671606)) (node (lf 15906218155) (lf 52232775721043) (lf 3162411) (lf 15704342629))) (node (node (lf 2885902347) (lf 101716906541208) (lf 139103053766861) (lf 3178861)) (node (lf 50031738707987) (lf 47834058006599) (lf 860201) (lf 123155503644696)) (node (lf 10846928735012546469922) (lf 13893189774) (lf 2072701) (lf 123157785346106)) (node (lf 96218677297294) (lf 118761685926038) (lf 3359035) (lf 96218677297294))) (node (node (lf 13892722831) (lf 1548349) (lf 6376054863) (lf 3252619)) (node (lf 8117414157133615939732) (lf 1646665) (lf 8389501035) (lf 10469810204)) (node (lf 12416524455) (lf 1728595) (lf 2064608) (lf 16912449603)) (node (lf 32439284441139) (lf 119311441764505) (lf 3227973) (lf 32439284441139))) (node (node (lf 5570453523) (lf 139100906021021) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 6509830173) (lf 58829174300683) (lf 1990771) (lf 15704342563)) (node (lf 90068884532266470469812234) (lf 5973385299) (lf 3424537) (lf 133055269191766)) (node (lf 7852171315) (lf 12765570287955625000986) (lf 3408215) (lf 7852171315)))) (node (node (node (lf 1237135) (lf 828762948696850582) (lf 68725987057749) (lf 3342691)) (node (lf 48929945346069) (lf 811075) (lf 127008828350631) (lf 128652524994576)) (node (lf 1417385) (lf 15906480269) (lf 8389566517) (lf 119858981978166)) (node (lf 1433647) (lf 52232641470487) (lf 3359023) (lf 16912449637))) (node (node (lf 112710479126669) (lf 11584834534455804051498) (lf 123709890928797) (lf 3408241)) (node (lf 12550643867) (lf 12027664488512367419458) (lf 1630362445917470794) (lf 128653061865496)) (node (lf 12282306727) (lf 647245) (lf 1711436585663037532) (lf 128655343566906)) (node (lf 3288719401) (lf 5973401685) (lf 3522875) (lf 3288719401))) (node (node (lf 13892968591) (lf 8389107771) (lf 53332555800609) (lf 3449251)) (node (lf 10805797007) (lf 860233) (lf 8389501005) (lf 133051376877596)) (node (lf 15637881001) (lf 50033618214931) (lf 3227907) (lf 13825253454)) (node (lf 63225878470707) (lf 123709622493337) (lf 3211591) (lf 63225878470707))) (node (node (lf 116560313385109) (lf 516151) (lf 133056612303075) (lf 3506559)) (node (lf 10625756950164750401552) (lf 129207314784459) (lf 1666395641519816786) (lf 102266258800686)) (node (lf 129205167055019) (lf 7852466261) (lf 3178785) (lf 126458467762266)) (node (lf 12685058227) (lf 121510733439131) (lf 3359067) (lf 12685058227)))) (node (node (node (lf 1630359) (lf 101167352037526) (lf 68725718491165) (lf 3457383)) (node (lf 7969714099905612644488) (lf 1679561) (lf 127558852591782) (lf 10200834072)) (node (lf 1876141) (lf 6375989323) (lf 134706483601589) (lf 126456051843126)) (node (lf 11142112670088899674126) (lf 12617996333166656897046) (lf 3522863) (lf 138553901154406))) (node (node (lf 1171471) (lf 11584834533905444192282) (lf 8265136760400524181660) (lf 3539313)) (node (lf 119859250954395) (lf 13893181639) (lf 130307900334283) (lf 95667980976156)) (node (lf 127005875364007) (lf 6510206993) (lf 14020088509751603462204) (lf 14362001475)) (node (lf 401453) (lf 5973401625) (lf 3408193) (lf 401453))) (node (node (lf 3288473615) (lf 8389107765) (lf 15101305049) (lf 3219847)) (node (lf 10738679950) (lf 15638143177) (lf 139104127639725) (lf 12482723875)) (node (lf 58827026571307) (lf 120410953392339) (lf 3350935) (lf 133054732320846)) (node (lf 102816619602099) (lf 1008925627905540248) (lf 3408207) (lf 102816619602099))) (node (node (lf 47832447000599) (lf 4228309039) (lf 893029) (lf 9663963152)) (node (lf 10805780625) (lf 128657491853515) (lf 134706483585203) (lf 119858445107246)) (node (lf 128655344124075) (lf 16443416787) (lf 3227941) (lf 15033213024)) (node (lf 12416622741) (lf 120960977617050) (lf 3490139) (lf 12416622741)))) (node (node (node (lf 1188989886728896521) (lf 833265998702641304) (lf 139103322218715) (lf 3391851)) (node (lf 1269787) (lf 1876173) (lf 7047274537) (lf 10201096216)) (node (lf 30239724216359) (lf 52232104534031) (lf 206715971502168) (lf 12482797626)) (node (lf 792729753094504590) (lf 119311441748119) (lf 3408183) (lf 792729753094504590))) (node (node (lf 1187983) (lf 103366643826858) (lf 6510338135) (lf 3506547)) (node (lf 51131384602653) (lf 127008023109831) (lf 129758144512170) (lf 113260167282716)) (node (lf 3288670247) (lf 794697) (lf 1139544861982818492) (lf 1876035)) (node (lf 97318524526737) (lf 6510288921) (lf 3522881) (lf 97318524526737))) (node (node (lf 3422740499) (lf 95509714816837451367415836) (lf 1859683) (lf 3441021)) (node (lf 18143888220177) (lf 50033081294923) (lf 7315726385) (lf 14630469667)) (node (lf 58827026554891) (lf 119861130461395) (lf 3547567) (lf 14362124374)) (node (lf 102266796671155) (lf 52233044189259) (lf 3162451) (lf 102266796671155))) (node (node (lf 14429659287) (lf 175926021685296) (lf 1941733) (lf 9664225296)) (node (lf 123705863938193) (lf 7315497035) (lf 134156727763122) (lf 126455514972206)) (node (lf 7315365933) (lf 16443482325) (lf 3162407) (lf 133055940280416)) (node (lf 1499191) (lf 1810525) (lf 3318163) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a3cfc35d0749 0x6cc33c44d388ee 0x199c30847a1837a 0x164a3d2c5b50f47) (w 0x1ea630a87a78c9e 0x16d23d5c49d0ef5 0x12419347ad8cce 0x16fe2af85be8f5f)) (q (w 0x19323d8c09f0481 0x1ed62dc87b38c9e 0x1ede326864f0c61 0xea43dcc00f0651) (w 0x1ef61d687bb8582 0x12423dfc1bd0509 0x3c1d447c188d2 0x1be40b787268f87))) (q (q (w 0xa8a3e2c27104da 0x199c2c743cd879a 0x9c413786ec8f8f 0x1f2e02683288f93) (w 0x19343e6c64f0c05 0x1f4624e851e8f9f 0x150a3e9c66f0a85 0x1f5e2b087d58cca)) (q (w 0x199c32447d98c92 0x156c32685228fb7 0x1f7e33386008fbb 0x150c30086670cc9) (w 0x1f8e3d186488fc3 0x1f9624e87d1090e 0x15ea3f3c6670b4d 0xa5408685cb0bfe)))) (q (q (q (w 0x1fae3ec85228fd3 0x1f2a3f6c55d0c2d 0x4419447ef8582 0x1f643e847f18932) (w 0x1fd632485208fe7 0x16722c7c7ad0b1d 0x15843fa47db8fb6 0x1fe62a187f78cca)) (q (w 0xcaa3fdc49d0a41 0xbc41fa47fd801e 0x200615283248fff 0x12a2401c2bf0649) (w 0xd741fa48058292 0xc940098326900f 0x158413687d49013 0x202e02183288fab))) (q (q (w 0x4d4406c16f034d 0x20460928194901f 0x8fa409c135042d 0x6cc142481583ba) (w 0x20661528328902f 0x86240dc2a50729 0x9bc383481d823a 0x10fc3ad481f84da)) (q (w 0x110c3b54821887a 0x842410c8210eba 0x5740cb4823829e 0x9c413686ee904b) (w 0x20a607d80d8904f 0x7542b986550b31 0x22c06d41d5821a 0xe9c1be84fa8b33))))) (q (q (q (q (w 0x93c13f482b86b2 0x20be0fc851a905b 0x20c628782510a61 0x6be0d784a709c9) (w 0x14943dbc7b709c9 0x20d6263849d1067 0x16d23d8c2470f61 0x191c2e348378fce)) (q (w 0x106414a85fb1073 0x17ee09b84928833 0xa0a41dc5610cb1 0x181c302483d84da) (w 0x176631a85d88c0b 0x16822edc6070bb5 0x19742db483f8ab6 0x210e14188418cb6))) (q (q (w 0x1804422c6670bdd 0x212632e85a8908f 0x150a425c8450cb1 0x10b4151484d8cd6) (w 0xf1c1e644318862 0x1bdc028874a878f 0x1114223875a879b 0x1104223875c909f)) (q (w 0x1bd421f86f890a3 0x1c34221870e90a7 0x215e333859c90ab 0x16d242cc7b50a45) (w 0x2176103885b90ae 0x179242fc64f0bd1 0x18d433648618cce 0x6642a1859510c7)))) (q (q (q (w 0x165e2af85968b2b 0xa8a432c1370431 0xec43864867884e 0x197432d48698e22) (w 0x21b62a2871c90d7 0xa52437c7610235 0x1e4408d48718b86 0x4342ab857c90e7)) (q (w 0x15f624084fc8aaf 0x2d406d487588f6 0x1c9c21f872290ef 0x21ee0b784c090f3) (w 0x36a43ec26f0e21 0x21242cf487f80a2 0x220623484be9093 0x179c441c65d0be1))) (q (q (w 0xafc19445e787ce 0x156c30a848a910b 0x1c4442e827c910f 0x16863d385a084fb) (w 0x1dba3d3c137034d 0x1b42444c795069a 0x1992445c24f049a 0x1eb62a182830f5a)) (q (w 0x934365488d84ba 0x974382488f8e5a 0x9743cd48918d6e 0x11843be48938d9a) (w 0x225e0f88070912b 0x226623d848109f5 0x1bd244dc55d0c65 0x10343b5489d8762)))))) (q (q (q (q (q (w 0x187244fc6c50f02 0x228e32488a18cce 0x8ca452c2c30651 0x88a453c25302ba) (w 0xa12111c2250222 0x193c31e42258362 0x22a633386388c7b 0xca2455c2c10651)) (q (w 0x22be16088ad809e 0x22c603f80f101a9 0x22ce08781150441 0x14cc45ac8410501) (w 0x12bc4508658916f 0x22ee0e2823e9173 0x20ec31c48bd82a6 0x22fe32485249077))) (q (q (w 0x1934299855b0cbd 0x230e00b83289183 0x23160f681f50481 0x14bc325c86b0c95) (w 0x2d406b48c78a42 0x232e41b82309193 0x11143b548cd8502 0x19542a448cf8e9a)) (q (w 0x434002857311a3 0x55e0ab815f11a7 0x57e39080470cf9 0x81246ac65d0c75) (w 0x19242cf85230716 0x18e431d85610ab2 0x1f6c291459f8a82 0x13cc1c78387040a)))) (q (q (q (w 0x184a2cfc5410b3e 0x123431cc63b0cba 0xe3c1c9863b89ea 0x65c2c78282871f) (w 0x152c2a480048727 0x158430e84b08a93 0x187600c83288a97 0x36a46bc50509e5)) (q (w 0x212410448d99186 0x81c3ed852491b7 0x23760c081748fb7 0x237e2d4865d0b21) (w 0x8ca470c61d034d 0x239614088e3906e 0x239e3bf84410ead 0x23a638884410e15))) (q (q (w 0x23ae3ac84410f01 0x233c21e84410e95 0x15040e78236919f 0x157e2af85ae91db) (w 0x49424648ef91da 0x11b623d846c91e3 0x362479c7e70cb1 0x15742d148f5809a)) (q (w 0x23e626284be91ef 0x69c2d381530465 0xbc419345a78ac2 0x167e282859e91f7) (w 0x23f63a6843f0e91 0x23fe428882105e2 0x1492480c3430d01 0x15742dd4903893a))))) (q (q (q (q (w 0x24160a981a68abb 0x2332483c0190349 0x68a466c541049a 0x1574319490982de) (w 0x2124101455d850a 0x21260e788cc8c67 0x13d2485c0cf064d 0x108c433490d839e)) (q (w 0x214447e442387ea 0xa0442d820490cf 0x243e31a862291fb 0x23b425a89118b5a) (w 0x60c0c481a29227 0x23de47b8616922b 0x245e2a0848d0406 0x8ca48cc1cf0461))) (q (q (w 0x187a48dc4b31222 0x2444258491d8cba 0x157c11749118466 0x24860238102923f) (w 0x1d4a491c04d119d 0x177a492c77b0882 0x249e2e185df8caa 0x148a494c29506a6)) (q (w 0x19542e9492b8a06 0x174e14a82e90b86 0x1492496c5050eb1 0x15043df492f8936) (w 0x24c626385348f7f 0x36a499c7a109c9 0x123249ac04d002a 0x187c30a84b5063a)))) (q (q (q (w 0x16442c985590ab6 0x1504230815d0336 0xc7622d80d88337 0x3522acc64f0c29) (w 0x10741fc455b88b6 0x187e20e82a28b23 0xeaa49bc41d07e9 0xc9a49cc0150032)) (q (w 0x641d4493b80a2 0x24fe08a81c2927b 0xa8a489c4611225 0xeaa4a0c3c50792) (w 0x16840ca49438582 0x251608782268b43 0x187a4a3c3750545 0x116406a461f8836))) (q (q (w 0x252e1db85229293 0x35a488c5411221 0x23dc103494d88b2 0x140c29048f78916) (w 0x22e645c8534929f 0x1db24a8c0510655 0x14d24a9c751088a 0x170a2b0c5610cb2)) (q (w 0x234614a800511a2 0x25560e381cd11a5 0x14f629e81fb0a35 0x255e38784450e15) (w 0x256635084450d49 0x1a124adc45f09f9 0x77410c495d8672 0x1d2c221874892bf))))))) (q (q (q (q (q (q (w 0x111c3a84961909e 0x111c3b249638ec2 0x111c34049658eaa 0x111c37a49678d06) (w 0x110c39249698de6 0x1684104496b8e46 0x110c3b745a18a82 0x4942d0496d8ec6)) (q (w 0x1bd422186f68b43 0x1a8c22186a492df 0x25ce2a0820492e3 0x11aa4bac0fb01ad) (w 0x11043be446b88f6 0x110437c49778eaa 0xd741d349798de6 0x109c17783f892f7))) (q (q (w 0x25f61bf84fa884f 0x20f24bfc35b07ee 0x260612688cb9196 0x1bcc4c1c2f10649) (w 0xa9423486ff055a 0x81442d8284930b 0x6a40d187a090b7 0xff418383f6930f)) (q (w 0x262e0ee85009313 0x1faa4c6c48f08d9 0x1f8422a498f8a0a 0x264644186688fc3) (w 0x23424c9c54307ca 0xfd24cac2df05ca 0x974140499785ea 0x7cc27b85189333)))) (q (q (q (w 0x146642c828089ef 0x150a42cc0b50481 0x15842f7499b8f92 0x140c28f456187ca) (w 0x267624884fb0936 0x2d41fe84bb0489 0x268626384ae933f 0xd1414a88390bb9)) (q (w 0xd16166836708a6 0x17761a7834911a1 0x19bc27282790a85 0x17dc33386070c5a) (w 0x17be1f285610bde 0x188e31186350be9 0x19be0f981fb047d 0x20e6151835705e5))) (q (q (w 0x9aa468c40507d1 0x211c22a49a38a8a 0xec429249a587ce 0x26a61d68524934f) (w 0x3624d5c2a51015 0x26be02389ad81ee 0x26ba4d8c3430cf1 0xbac19349af80f6)) (q (w 0x26d60dd84e49367 0x17fc2bd810d093e 0x7a412d82950b96 0x1964297853506de) (w 0x77427e49b78c5a 0x1c0c3e488271373 0x95c281850b0502 0x35a4ddc2570a62))))) (q (q (q (q (w 0x26f602380f3015e 0x35a4dac4a71369 0xcd437c49bf8162 0x270e19b86789383) (w 0x1f362f487cd08a9 0x1f824e2c6690a85 0x197433449c7880a 0x27262a1865b8cb6)) (q (w 0x173414a49cb8a5e 0x2736097811a8b9b 0x124a4e7c6590a61 0x274e24889d18032) (w 0x136c4eac10f0952 0xa7423484fb0a26 0x276622f84c293af 0x121c2a188630c2d))) (q (q (w 0x61c4ec4863893a 0x276637e84db0fca 0x127424387e30a49 0x1f7c2ce49db8dfe) (w 0x14d22cec20508aa 0x19b42a147df9082 0x218e43186fe93bb 0x3524efc5450e09)) (q (w 0x181c2f549e181ba 0x150c32d853493c7 0x279e20686b693cb 0xa74281851313b1) (w 0x276a4ecc6f3055a 0x276427d89e988be 0x276637f86f3055a 0x18443338649129d)))) (q (q (q (w 0x61c261845f090e 0xa7437e84db093a 0x26dc38249eb8a26 0x40422e83ff085a) (w 0x199c19c832f0cf2 0x1bc424e84870c22 0x27b61d686fb0da6 0x150c11b855f0ce1)) (q (w 0x27be2df8998846f 0x16924f8c3350de5 0x81433889f38b82 0x27de03b89f58a86) (w 0xe9a4fcc0dd01b1 0x27c24fdc3a5002e 0x250437c80891286 0x27f64fd829d0dfa))) (q (q (w 0x27ae37982ad13d5 0x27624ffc80913e1 0x27664fe86f51012 0x27aa500c9fd1139) (w 0x27b434c49eb9012 0x1bcc15683b7076a 0x27ac27d845f1012 0x1bfc4fe86f5098a)) (q (w 0x27664ec8a010df2 0x1ff64a182c10ff9 0x1be24e0c9c10de5 0x9e429849eb93fe) (w 0x18c432f854309ca 0x1f44326864f0cd6 0x1c1428186ff093a 0x1fdc4cd42798a26)))))) (q (q (q (q (q (w 0x150c32d853093fb 0x1bbc413824f0cb7 0x27fe24e89fd03ba 0x144c4fd870512de) (w 0x13ec280850306fa 0x1bfc26289d9096e 0x1c144b489fe9403 0x140c1be851313f6)) (q (w 0x12dc17884fb0a02 0x1bfc2628a0113b2 0x276600b80da896f 0x1bba4ffc23d02e1) (w 0x275c25b4a01847e 0xeb41d244b78dfa 0x280e0f9851a93af 0xe9c37a4a058dfa))) (q (q (w 0x149424383ad055a 0x199c32786490c2a 0x27d4332866b00e6 0x127437687c91336) (w 0x1adc07980c8940f 0x8c43d0840d013e 0x19642d784e50a6a 0x19c433385c10c5a)) (q (w 0x9b412785430cca 0x7640ee86ef04d2 0x13ec22f849d140e 0x1bfc18781c5140a) (w 0x202437984450e0a 0xc2426a830d09b2 0x131425b86fd0546 0x127428189fc8193)))) (q (q (q (w 0x84400a821284d3 0x13fc4178269061f 0x202437984450192 0xa8c26a86ff0612) (w 0x1bda064c6fd096e 0xc3418480c907ea 0x32637e84b70546 0x9a627d8a030a01)) (q (w 0x135406489fd88d2 0x32637e84b70546 0x12de123824f1401 0x27c05d80c70d6d) (w 0x209a500c0dd048e 0x119c4ed4a0383ba 0x17fc194860d054a 0xa5433c85cb0086))) (q (q (w 0x1bc419f83430676 0xcd437986fb0da6 0xd9425584e7113a 0x1bf418482a306b2) (w 0x281637c89eb0192 0x1934327866b1335 0xce433c4a078a4a 0x362505c1011413)) (q (w 0x13943d08a0d807e 0x1494326864f0c62 0x283e1d6839f08b6 0x862508c1010d31) (w 0x209c0ee808b127a 0x279a509c5431336 0xb343d089b701fe 0x199c31688bf09ca))))) (q (q (q (q (w 0x283c22e8a130cca 0x1bdc40486f3088a 0x1bec36986f106ba 0x279e17c86ff093a) (w 0xa5430586550b85 0xccc2868467141f 0x192430c87d1090e 0x17942f586670c0e)) (q (w 0x17ae156849d072a 0xedc22e8a0b0d31 0x25a42f58a0b875a 0x279c37a88090de6) (w 0xc2426a830d0e0a 0x1bec36986f105f2 0xd1c26284ab09ce 0x17ae37f8a050192))) (q (q (w 0x17bc20680f50d6d 0x25bc24e880905ba 0x13141a386ff06b2 0xd6c37b870508ba) (w 0xa8c1b983750a8a 0x1bf42f58a050192 0x279e43088be8bdf 0xb742b04a13872a)) (q (w 0x1adc44884c3081a 0x1a644f680fd08be 0xab450983b5076e 0x136c0c385ef0de6) (w 0x127422e85450e0a 0x1bdc1ac896f0dea 0xa8c1b9837506b6 0x1bfc50285eb0dfa)))) (q (q (q (w 0x17ae26280c9068e 0x19e22f7c49d090d 0x52c10b49ed8202 0x130c4ff83f8940b) (w 0xa8c184830d09b2 0xa524ffc46906b6 0xb0c24845c78b8e 0x126c4e94a138952)) (q (w 0x285e1618498942b 0x27c4509ca130266 0x286637e85eb08d2 0x201624888050931) (w 0x16a62d4865d1389 0xd7c0644a1b8466 0x11a440282c507b6 0x136a50ec5eb0dfa))) (q (q (w 0x287414e89d50a8a 0x1bf42348a190df2 0x12a44e84a198bd6 0x135427e851b0222) (w 0x1bdc1ad82a313fe 0x32437e88051432 0x2022064c5eb08d2 0xbb43fe45eb85ba)) (q (w 0x27fe176880893a3 0x27fc1514a1993e2 0x24de1778936943b 0x27441514a1f8dee) (w 0x172c14a4a218dfa 0x1be451089f09447 0x140c22f84fa9443 0x149c4f48268944b)))))))) (q (q (q (q (q (q (q (w 0x22c50349e98dfa 0x11144f482a50756 0xeb450f86ff093a 0x28844e886f313f6) (w 0xc3a4e8c6fd0546 0x209c0ee84ff105e 0x18d433685430f92 0x1bcc15684870c2e)) (q (w 0x1bfc24e8443143a 0x1bf4293826908be 0x27aa30bc9d10dea 0x1bdc17783f5083a) (w 0x185e37e82a30c2e 0x1be231ac0e10501 0x1c1450c866d8a8a 0x185e37e82a30c2e))) (q (q (w 0x19e44e8c0891419 0xa524f4c0dd01da 0x17da1aac355124e 0x280c3e445f78c0e) (w 0x8f411b86ee8c0f 0x27ae3f986fe924f 0x25a4501c3c513f5 0x181c4314a0792f2)) (q (w 0x1bd437f82ad1433 0x8141c68524943f 0x21c06a4a218dda 0x1adc514c0f5144f) (w 0x93c118809f014a 0x16bc51081dd0dde 0x199c2e086490b4a 0x181c2a186650ce2)))) (q (q (q (w 0x71437f8a19093a 0x16be03d88f48b4b 0x36a510c69901e2 0x21c02680d9018a) (w 0x1dc075859c818b 0x10e406286ed1442 0x1bcc29381c50dea 0x271a062c6070df2)) (q (w 0x10e630386b701ce 0x1a642cec0eb138d 0x3141c1843900da 0x1be4202889d0c0e) (w 0x185c14e8a1f0b4a 0x117c27f86f507b6 0x26ac4ed406d89f6 0x1bcc2a286f91362))) (q (q (w 0x1be444e80c5866a 0x117c03687050a8a 0xbcc25e406d89f6 0x133c205852e8707) (w 0x195432c85c3052a 0xed4332860b0cce 0x16944f5854308ce 0x1bec36986f10c0e)) (q (w 0x36221cc4ab09ce 0x26ae10c85c38022 0x26c63e480f900fa 0x49c108813d044d) (w 0x17fc2448581023a 0xa5433385cb0c22 0x1f9426786490556 0x1a641db82790a3e))))) (q (q (q (q (w 0x150c4cd826f1362 0x10e4280845f0fee 0x1bec36986f1093a 0x145c28186ff06ca) (w 0x84630b85130e0a 0x11544688a010a65 0x101430185f30cbe 0x27c43ee85eb04f3)) (q (w 0x1c1410886f9113a 0x140c289838106fe 0x1b637a861700da 0x26bc33c80ed138d) (w 0x169437c83d70c0e 0xeb437a8a1f0de6 0xaae2d482308423 0x1c142a280c50df1))) (q (q (w 0x13ec27f845f0422 0x185c03683ad06fa 0x13fc22f8a1880db 0x22c3e440c589f6) (w 0xf5e50186168423 0xf1c34c86070b39 0x1bf427f89fb075a 0xf5c37c8617053a)) (q (w 0xdf44fd43d780da 0xf5e036861707ae 0xa0228bc9fb00d9 0x91c07585250f6a) (w 0xdec1e3853f0d32 0x12743038517075a 0x144c2a284ff0df2 0x1bf403683d70e0a)))) (q (q (q (w 0x1bfc30b829d0192 0x1bcc15680c480db 0x31637f841b0ffe 0x1bcc1e3c2f11011) (w 0x1284196835487af 0xe641ca848700c2 0x19ac32785e90c2a 0x1bec3788543055a)) (q (w 0xf5c1aac36509ce 0x31437c889d0c0e 0x185c27d84ff08be 0x1bd403686f70dfe) (w 0xce44f6845c87af 0x145e07d86788943 0x209a2c0c33908ba 0xd5430b459d816a))) (q (q (w 0x1b437b859d0dfe 0x7140a989268b4b 0x169422f8501097e 0x160437c889d0b3a) (w 0xfdc3ff809f0de6 0x185c06483d706fe 0xf5e37a806d0dee 0x1be4379859d06a9)) (q (w 0x3141fb87ff08be 0xeb41be837b09f6 0x185c37f86f507ae 0x2702062c06d0dee) (w 0xd5630b80c51406 0xd541ebc2f10ff9 0x1b6062806d0dee 0x10fc3ff841b0df1)))))) (q (q (q (q (q (w 0x280c062c6f512de 0xf5c37b4355940e 0x3141aa86f9087a 0x1b630b806d140e) (w 0xd562a1899107cd 0x5c21ebc4bb0655 0xbcc1fb823d13aa 0xa741bf88050586)) (q (w 0x5c22d2c50109f6 0x16922d4c2390306 0x151413445a58dfa 0x11a425e86fd0b4a) (w 0x1696064806d1102 0x274c44e849b0a3d 0x16ac12782348b97 0x27ec2e5864d0c9e))) (q (q (w 0x25fc04f823d0dde 0x14040e2850302a6 0x13ec289870506fa 0x8d637c829d05e6) (w 0x193c32682c31339 0x13ec281889d04f2 0xafc1d24279887a 0xbc437b82790b97)) (q (w 0xe041bf8705046a 0x13ec440837d0a26 0x32423484bd05ba 0x8d62d286f900da) (w 0x8d415182ed13e1 0x12f437e85a50df2 0x1b6064806d08d2 0xe5c24480731039)))) (q (q (q (w 0x192433385e50c22 0x26c434c83b70a4a 0x13f422f849d0f92 0xddc37f83470c0e) (w 0x8d603686fd0546 0x14a406380ff1265 0x103404f84390d6e 0x18b42f883e507d6)) (q (w 0x199433486670cba 0x14fc382849d0a86 0x12fc25e82dd0b52 0x1bfc1a380c909f2) (w 0xddc1bc83650dee 0x1b437e82a306ea 0xab443140c7846a 0x12dc14042798dfe))) (q (q (w 0x117425d80dd06cb 0x199433385b51012 0x1bd413c86f30a86 0xa8c1ba837312de) (w 0x1514382845f0dfa 0xddc11a80c709fa 0x1bd403686fd0546 0x120441740c792de)) (q (w 0xde6240851a846b 0x136a1c0c47d0951 0x120427b443988fe 0x12de1bf853c8953) (w 0x14420b2c10702c9 0xa2c17444db88f2 0x59e083816685d3 0xd4a093c105024d))))) (q (q (q (q (w 0x41c0b14353851a 0x4a6082812882c7 0xaba158c2890561 0x42c23242af8512) (w 0x118e085846288cb 0x20b2233c10b08cd 0x9bc10144f784da 0x75608481d48a23)) (q (w 0x55a1a2c28d0689 0xa2c4ca4157820e 0x14f614685dc8a37 0x9f22d2c43d1349) (w 0x154c002427d90fa 0x15562aa80048aa7 0x122a6c54d0009 0x1544002454f8a9e))) (q (q (w 0x15462b9810c800b 0x4322b9c5750219 0x15e408645758aee 0x4362bd810c8aef) (w 0x7aa0a1c5850285 0x171414a41eb8b36 0xa562e482948af3 0x150a224c5fd0891)) (q (w 0x19740f545438ce2 0x159e327856683d7 0x15b20a1c64f0285 0x1954305456d8b82) (w 0x15fe32a857e8af7 0x17822c2c6550b0d 0x195c2a645878cae 0x15ce32b85728a9b)))) (q (q (q (w 0x153a2bcc6570af1 0x191c2ba454f8c8e 0x166e32385c68aeb 0x15da002c62b0009) (w 0x18ac14a45778c56 0x154e2ff8552852b 0x160a2e0c5ff1445 0x16cc2c645838b66)) (q (w 0x15562d985548b1b 0x118a232c28f08c9 0xa3c2334463851e 0x1196239846488cf) (w 0x119a231c47308c5 0x11ec237446788e6 0x12a61bb84a888df 0x229a25bc481096d))) (q (q (w 0xd6c063427584ea 0x1bf403682a306b2 0x4418e83a8818f 0xd7c10882190032) (w 0xfe22d9c6070f92 0x16cc20e82ef0b3a 0xebc2e045c5853a 0x27fc37945c7876a)) (q (w 0x7c403745c9888a 0x27c35b80fd0196 0xfac2d4845d081a 0xb74185830707ca) (w 0xd1c27c84bd097e 0x146a0f8c5c9053a 0xf941f386b70146 0x1b4c37d83ff0866))))))) (q (q (q (q (q (q (w 0x14ac29689b68147 0x28c22e80dd0502 0xaa4292852106de 0x7c427e845f10c6) (w 0xd1c36986f10df6 0x220c3eb849d05f2 0x1ecc2a185bf138a 0x1bfc2e485c5109a)) (q (w 0xbb440088628147 0x28c27e86f308be 0x21343d989a903e2 0x1bfc4e28883093a) (w 0x1ecc4a785c90b8a 0x1514382849d109a 0x172406485c50dfe 0x28e37b80c700da))) (q (q (w 0x12f40f8c45f10c5 0x12f44c2896905de 0xd7417786f5143a 0x32437e85c50146) (w 0x28e063829d00da 0xa8c1ad8a1305e5 0xaa6162835e818f 0x31c14e82ef100a)) (q (w 0x11a425e806d0dfa 0x25ca051c0a30192 0x1484376865313e6 0x25bc41580730116) (w 0x140c303849d0ff2 0x11ac28084fb038a 0x28c37e82a30dfe 0xedc50887a0818f)))) (q (q (q (w 0x117444d88bf09ca 0x131c24e89dd0fae 0x151427e87050c0e 0xdcc1bb86f512de) (w 0x11ac063837506b2 0xa8c05187010dfe 0x23cc29840c78dfa 0x2c4377888b0462)) (q (w 0x1c142638607016a 0x27c0e285030a26 0xd6c4bf850109f6 0x11ac37e82a3018e) (w 0x862063c0a30e02 0x934140430b8022 0x8fc08a81728b53 0x12de21884b706f2))) (q (q (w 0x9042e2c18302e5 0x1f5c2da45c9848a 0x14cc3d883e68bbb 0x1f5c4e286591106) (w 0x8b611684b28bc3 0x155c2e682cd0a49 0x143427281b70376 0x1fe431686490a1e)) (q (w 0x1b4c37886fb0fae 0x1fbc37945e5893a 0x16cc2f2844512de 0x15143828269098e) (w 0x1bfc23586fd0dee 0xbe414e80a30e02 0x172441345b3818e 0x4322f2c59d0c0e))))) (q (q (q (q (w 0x13942e381b70376 0x1fe431688bf0a1e 0x1b4c37886fb0fae 0x17c617588088bd3) (w 0x17942f889690bd1 0x131c1ae849d0dea 0x16cc2a2870504d2 0x1bf4063829d05f2)) (q (w 0x28c38086ff08d6 0xbe61ba897c818f 0xdde27e83770a01 0x1bca2d9c2f70649) (w 0x243c4ee45cb8b96 0x1bda2f4c7011342 0x25a42228359132e 0xb8c45c45fd8de6))) (q (q (w 0xbe437b889108be 0x131c1ff841b085e 0x2bc12045ff8e0a 0x140c29882471122) (w 0x181c413866109fe 0x131c4d085e9121e 0x1fe2305c7010e0a 0x274c30385030936)) (q (w 0x182c22f837709f6 0x17fc4cb86f705c6 0x1bf415185450de6 0x18460518701018e) (w 0x91435b826302e5 0xf9404f840d0482 0x189441385f707d6 0x117c27c89a10bd2)))) (q (q (q (w 0x261a131c3470e02 0x18b40b984e51052 0x126c1c087d7021e 0x274c3038013002e) (w 0xb8c1318377100a 0x131c37e835b0dee 0x31c2a286f30e0a 0xa8c30880a30e02)) (q (w 0x181c4e446118dfa 0xdfc44884ff0a6a 0xdfe38283ff085e 0xc9c24780d10431) (w 0x182c16e845d064a 0x181c3e4850108be 0x185612d8556891f 0x140c3fc8531094e))) (q (q (w 0x119427d89bb0c1e 0x139c36986fb08be 0x185e3eb86590b6a 0x37430b85eb0c15) (w 0xdfc241848f08ba 0x15143808705098e 0xb8429e83948bd7 0x1bdc15284a50052)) (q (w 0xfd419285250962 0xb74324885f121e 0x182c3eb884d13ba 0x13ec27f845f0c0e) (w 0xeb41e2837d0dea 0x1b4c37d837f0bd6 0x1c042a28705098e 0x98c16e832685c3)))))) (q (q (q (q (q (w 0x1c143038377009a 0xb841ad86f70a8a 0x12c40a9836484c7 0x16d4263845f09f2) (w 0x1c044ee890f0fae 0x2244141436581ba 0x40407e837f8f42 0xe541db86990bd7)) (q (w 0x3741b28805054a 0x21342da885f08ba 0xdcc37a82630fae 0xb841a3837506b2) (w 0x1bf415180c70c22 0x98e05185450e0a 0x1c0437985ff0bf9 0xd9602688a485c3))) (q (q (w 0x151413182e1018e 0x98e37e82a30146 0xb8625384a50fd1 0x224427f83470ac1) (w 0x1bf41ff8433096e 0x149c131829d0146 0x209c30382e30b02 0x12de0518701098e)) (q (w 0x22122c0c3071011 0x123c1af85fd809a 0x28c25b86f30b02 0xf6c131829d018e) (w 0x22444f2448f8a4e 0x12de29383ff0866 0x1adc448840d13c9 0x177414245818a4e)))) (q (q (q (w 0x182e07f87a10bff 0x12dc22e80dd0b02 0x1c04131848f098e 0x117c50a448f8146) (w 0x84409d8218896f 0x19ba2c0c7c906be 0x13fc1bc811502e6 0x28c41386070b02)) (q (w 0xf6c131829d018e 0x155430745818a4e 0xb8c40486f28aab 0xd1c40d461185ba) (w 0x185e22f8269100a 0x24744f186111342 0x1bf437a89c50fa6 0x200c37946118a4e))) (q (q (w 0x156a312c2dd05c6 0x188c1f5462b8112 0xeac22f83471342 0x27c1628089100a) (w 0x31c31286fd0c56 0x31c30880a30e02 0x123c1d68263053a 0x123e2c080a30e02)) (q (w 0x160614287b50a49 0x125a308c34709fd 0xa9424d8623823a 0x18ae2da82848c4b) (w 0x277a323c1c512b5 0x131c4f2448f891e 0x28c2f2464d8e02 0x12c401482e88bcb))))) (q (q (q (q (w 0x19564cc86b68c9f 0x1bcc22f8315095d 0xe541528325100a 0x131c37e83f5068e) (w 0xb7430b85e8862b 0x247437a86fd062a 0x1c143e989e3138a 0x3742f543158e02)) (q (w 0xeb41db845d0d32 0x1bd43eb85b5062a 0x179420e829d018e 0x1514131848f0dee) (w 0x2cc37743158146 0x266414086b7049e 0x38405886b68bd7 0x117c2f445eb8bd6))) (q (q (w 0xfd413482dd0c2f 0x1514382831506ba 0x107414e80a30dfa 0x98c24786f70bca) (w 0x11142fe86f28147 0x25a218ac6f712de 0xb141d5448f8be2 0x123c1ae80890bcb)) (q (w 0x31c13180a3062a 0x31e1a8851a8147 0x14cc32f87b30a41 0x10bc38283ff1122) (w 0x10b438287030a0a 0x127405186fd0546 0x16fc14042638dfe 0xd4642583e6862b)))) (q (q (q (w 0xe6a247c2110fad 0x201406a82a500e6 0xf9c277809f08be 0xe9a28dc6fd069a) (w 0x22a428d86f5091e 0x14cc32c8861108a 0x14141ff84591122 0xdec38280a30e06)) (q (w 0x106c37b842f06ea 0x98c37e82a3085a 0x25bc22285ca885b 0xdec131842d0dee) (w 0x1bf4151841b06ea 0x131c171856084c7 0x123e2fb8618885b 0x14ca28dc5dd0501))) (q (q (w 0xd4612980a506a2 0x158633185bf050d 0x13ca2e5c4ed0a65 0x27142f088d5038a) (w 0x117c26284bc8bc3 0xf94277852f05ba 0x16dc42288a910d6 0x98c22e45fd8b6a)) (q (w 0x17f43d082868c33 0x1adc448840d01f6 0x141430c80dd01ea 0x1c0c1a685450e0a) (w 0x210c29946578146 0x394282840d04ba 0x19960c384388cbb 0x19a625e86678986))))))))) (q (q (q (q (q (q (q (q (w 0xd1c20685fd050d 0xe9c35b88910f42 0x141410880f501f6 0x198a108c0dd0e0a) (w 0x103412e853313de 0x1ada2fec0dd0a0a 0x37410885fd0c16 0x1bd42a287050c32)) (q (w 0x84605187030cae 0xa1c20688410a6d 0x3ec35b88910f42 0x186406e870501ea) (w 0x15143828505098e 0x28c38182110e02 0x7144d586ec8423 0xe5c279807300ee))) (q (q (w 0x148c32488611152 0xeb42a287050a0a 0x1bd41a683cf0d32 0x1bf41518211078a) (w 0x148a29bc0a30e06 0x1414206825d1182 0x84422d85368c17 0x13bc25b851e8423)) (q (w 0x1f242ce8a26896f 0x16e41db87dc8a6f 0x22441ab82870dea 0x167407a850507ee) (w 0x3742a287a10e0a 0x14dc07d80f90d32 0x1bf415180a30e06 0x228c4d0453784c6)))) (q (q (q (w 0x195e28284610fa2 0x14de10885370ded 0x27ea335c5dd0bd5 0x3d432a466f86ae) (w 0x195606e87d70b6a 0x196a338c3f31011 0x186232dc701098e 0x14dc2a287050caa)) (q (w 0xfdc33589de8c33 0x18641b983cf0d32 0xa8c10886f70a6e 0x362108c2630dfa) (w 0x186602685378112 0x186407a85fd0d6d 0x111437985450e0a 0x17f62a086f712de))) (q (q (w 0x17ac34c80f908b9 0x131c29886630b7e 0x31405887011122 0x25a4382854107ee) (w 0xca433889d8818b 0x25a428280c5009a 0x17f42a2866f0e0a 0x21c06c40c58e06)) (q (w 0x186646180d88bfb 0xf144b4804d08b6 0xa8c0518211018a 0xd42062c2630dfa) (w 0x133c3f44211881a 0x93c28c426389a2 0x195612e851886a3 0x19a2335c34d0de9))))) (q (q (q (q (w 0x1e84142466985e2 0xeaa337c0ff01ba 0x1ecc25b47b18026 0x12de4f5884d0c7a) (w 0x264a3eec6fd0235 0x1fc1d347e985c6 0x1fde22f84f48fdf 0x22023fec34707c9)) (q (w 0x3ac140481b82a6 0x20ae263852e903b 0x1f821d2c3630749 0x11a425e482d93d2) (w 0x145628a84fc905f 0xd4a420c03f01ad 0x210e27884ef00ce 0x2342f2484b9152))) (q (q (w 0x21f615283a88bcb 0xc1618282fd095d 0x1b2451c35d13f5 0x1b637e89fd0532) (w 0x352415c5051055 0xa5c21c48a7816a 0x20bc26180c9030e 0xaf424c40c988d2)) (q (w 0x22e616283a8857b 0x91412181ef03c1 0x22fe15d82a283c3 0x94c460c9c90a65) (w 0x14141ff84210d6e 0x1faa129c3350df2 0xcd437c82531416 0x1c1438185050dea)))) (q (q (q (w 0x23461d6845c84a7 0xcd437c80f5096e 0x1bd437b834d0a0a 0x141410886b70e0a) (w 0x1bd437b834d0e0a 0xf9c11585328423 0x18f4441886b09e6 0xffc25bc84d138a)) (q (w 0x94c37b834d0422 0x1c1438185050dea 0xcbc20c42118dde 0x28c16386f10df6) (w 0x13da129c3db0df2 0x137c29044198376 0x249e298827f11e7 0x17342ab81b709ed))) (q (q (w 0x98c29a8253082e 0x1064493850f0a1a 0x16fc3d9886b049e 0x1bec2a1884d138a) (w 0x28c16386d30de2 0x1c1410883350df2 0x177441e42538dde 0x9a2499c24f124f)) (q (w 0xb743fe494f868e 0x155a036c0c900da 0x20c42728179027e 0x183c1c184c50872) (w 0x127422f84670916 0x1b437f8279055a 0xc4c36986fb0956 0x139c37786f50e0a)))))) (q (q (q (q (q (w 0x1be410880a3052e 0x156412986f7066a 0x27144358883109a 0xfa23fec9dd1136) (w 0x193417184c7045a 0x1bbc38287fd0e02 0x247444182530dee 0xbcc064422d938a)) (q (w 0xc4c255846704f2 0x183414b84e70dea 0x1bc437d84090b82 0x1bdc382822d0816) (w 0x84405182c704a6 0x4323fec3350df2 0x131c41884b302b2 0x10643fe870105c6))) (q (q (w 0x150c2df86ef0da6 0x17044e2886b123a 0x102c37886fb0812 0x94c37b8705045a) (w 0x1be410880a3058e 0x117c4a74211866a 0x94e1a38394845b 0x22323fec3ad131d)) (q (w 0x3f408086b70f42 0xedc4c740fd81ba 0x253e3fe845c8203 0x1bd4080869901fa) (w 0x14ca07ec3350df2 0x3f41ff84211122 0x1c0c28289c510d6 0x3f619a86f90e0a)))) (q (q (q (w 0xd342f083ff0941 0x40434c80fd0dee 0x1be438185050ffa 0x84437a8705066a) (w 0x1adc448863481fb 0x1adc072837e8203 0x404508437f8cf2 0x15ec232437f86fe)) (q (w 0x96c17185510bd2 0x98c03685350e02 0x129c287850d0dfe 0xeb429287eb093a) (w 0x1c1436986f10df6 0x21ac441884d0f66 0x28c16384e7138a 0x1242250c3350df2))) (q (q (w 0xb7437f87c10c2e 0x17ac29283f9093a 0xf4416882d70d32 0x4322f4c0a3075a) (w 0x143c2e0827f036e 0x102c204852d094e 0x1bdc25085250fd6 0x1bec22e83ad0bd2)) (q (w 0x16fc38286d30de2 0xb1c42687b30a86 0x128619a86f90146 0x98c296c1bb04fd) (w 0x14d4299850f0a1a 0x1fa411689a08bd3 0x8b64e2891d05c6 0x130c1c1816d0871))))) (q (q (q (q (w 0x1b413c82f308be 0x108437b822d0e02 0x1bf41ff85e91122 0xc4c36986f10df6) (w 0x150c2df86f50e0a 0x8444e2886b1106 0x28c1638299052e 0x84619a86f901fa)) (q (w 0x128413cc66f06fd 0xcd437c80fd0422 0x178207ec5430b7e 0x27f2108c505069a) (w 0x32637e80c907da 0x11721bfc2d708b9 0x16fc3fe83ed84f2 0x1c0c19a86f90a86))) (q (q (w 0x224446044a18e0a 0x1be425083ff0842 0x1c143818505066a 0xfb62df83ec8bc3) (w 0x17ae14c82b90749 0x3142f5846d0705 0x1c0444884c50866 0x21ac41585330a5e)) (q (w 0x12841ff89c50ffa 0xc4c38185050bc2 0xcd437c80fd0e0a 0x11742ee82788943) (w 0x128405183c904f3 0x178619a86f901fa 0x9a415282b903e1 0xa6437e835d0f3e)))) (q (q (q (w 0x26da0f8c0a30792 0xcbc29285210a56 0x17a403686ff093a 0x1ecc441886b0e02) (w 0x27143eb822d0b7e 0x1bec37e8543109a 0xffc16386d30de2 0x28c0f886f70532)) (q (w 0x1be407e84a10bc2 0x1f72036c705066a 0x151403640fd84ca 0x8ba036c3350df2) (w 0x109415141f182a6 0xc34332422d8852 0x22e2212c4bd0986 0x2241d444298112))) (q (q (w 0x178607988408943 0x86410b81ed03c5 0x185e043813b0bd7 0x12f426184d902e1) (w 0x18d604688b889b3 0x20f2332c24f0501 0x16140b146fd849e 0x18f427741638aa2)) (q (w 0x59411947c1909a 0xa6414e80c48fd3 0x31e1a580c692b7 0x25ce22a884707d1) (w 0x8fa4bec09f01a9 0x11924c8c1dd02da 0x1fb42434993941e 0x283c233499588be))))))) (q (q (q (q (q (q (w 0x3f60fa80fc9337 0xc3a4cec35f09f5 0x15ec2a849a583ba 0xbb419249a988ce) (w 0x200616e88009357 0x2184422839507ca 0xf9c039897c935f 0x3744f185f7072e)) (q (w 0x26de15f84909363 0xd343e989b10fc1 0x61e0c381709363 0xe924ddc2b10729) (w 0x11521d2c2990566 0x1b437989e90f7a 0x1ef637c87d30c0a 0xbc43ff867107f1))) (q (q (w 0x26c41e386f68ce3 0x1bcc3de86f5113a 0x1ef638186f900da 0x1fc24d8c5050a65) (w 0xd9437947f1857e 0x173c15749c180da 0xcec28389c78af2 0x1bec43189eb067e)) (q (w 0x15e2283c06d0de2 0x240a4eac5cf0676 0x1bfc4ecc7d70c92 0x218c4ea82ae93b7) (w 0xef403686f10df6 0xabe1c285070772 0x1184157889d13b5 0x1ef438089c10dfe)))) (q (q (q (w 0x155a157c7030df2 0x1222283c1b70376 0x26ba3dec4a30246 0xa9424349af869a) (w 0xca24f2c4dd13ab 0x13406d49e9856e 0x27be02188a493db 0x1b437983430cf2)) (q (w 0x289443149f18df2 0x278c1294a0193d6 0xca415287d31402 0x1bcc1a186790086) (w 0x27c441686f500da 0x2682129c2af0df2 0x1eec37a42af8c9e 0x94c1d6806d0de6))) (q (q (w 0x94e37c82530762 0x200a327c39d0649 0xa741e9482d85ee 0x140c27f43d3852e) (w 0x251e183894693e3 0x84610884b70ddd 0x13f225bc5c10c85 0x73c47e4643838a)) (q (w 0x5860b084b49403 0xd8a501c2c3092d 0x10c4554a0786e6 0x113622686f89417) (w 0x283e24882d71009 0x94c22689c113b5 0x1494271828484a7 0x21343eb87b30b6a))))) (q (q (q (q (w 0x1f663ec8524889b 0xe5a4e0c1e90a41 0x19ac1f549db869a 0xc9c19482dd057e) (w 0xf841ca86f48cd7 0xca433582a5057e 0xe521f0c5f713c6 0x20ac380466b869a)) (q (w 0x3144d782ed0cb2 0xc9c15f82d10dea 0x27ac02183ad0652 0x3fc22e83ad0a0a) (w 0x26be129806d0de6 0x1c0c05182d11015 0x3fc22e8705135e 0x1bdc129806d0de6))) (q (q (w 0x27ac1f087d29017 0xb4405187030a0a 0x94c03686f30652 0x141428c43e1875a) (w 0x202c02183e0935f 0x3fc22e87050dee 0xf86129806d0de6 0xca44d982d10189)) (q (w 0x3fc22e83e10086 0xf86129806d0de6 0x16c3eb81a90c55 0x1b4379832905aa) (w 0x3fc03686f30086 0x94c1f08433018a 0x14ac1a289ea9017 0x13942f483e5099e)))) (q (q (q (w 0x16d431686590bee 0x12743eb87d30352 0xb5416e86ff00b6 0x1bec1948327056a) (w 0x1b437986d30de2 0x202c02182c700a6 0x10cc21080c50dee 0x94c07f83e107fe)) (q (w 0xb56382806d0de6 0x1bd41a685050421 0xffc21980c5074a 0x1bcc27387fd08ba) (w 0x84637b825300da 0xf4434c80e90bfd 0x1b43e586f2868b 0x84438180a3056e))) (q (q (w 0x1c14129806d0de6 0xe962ee866e8423 0x253a108c2530422 0x94c3eb85b50cde) (w 0xd161a2825287c3 0x28c1a283a508b9 0x84421083e10e06 0x94c16a86790f42)) (q (w 0x103446042118e0a 0x84444886b70dee 0x11b216ac7050a0a 0xc9421280c5056a) (w 0x196c33882f1083a 0x139c448850505aa 0x1c1403686f304a6 0x261443140c58422)))))) (q (q (q (q (q (w 0x326064866908be 0xf4434c85dd0201 0x31438180a30422 0x10ec13c410184a6) (w 0x1c0c051829712b6 0x4041088253018a 0xace159879e84f3 0xa5c4ad80c90ce1)) (q (w 0x40413c82b30dea 0x31438182530146 0xfb2036c06d0de6 0x1b4326854307fe) (w 0x94c44887050202 0x1b612985450422 0x98a062c04701b1 0x1492064c50f0a1a))) (q (q (w 0xcec2e64101894e 0x94e1d986f48423 0x11aa13cc4691009 0xace0b781a50272) (w 0xea216ac08901b5 0xd0c38843258582 0xd1607c80f70cf6 0x117c27484fb0e35)) (q (w 0xe542438503068e 0x10fc434849d0fa2 0xb0c16087170e1a 0x1e8c4308329054a) (w 0x1c442dc87b30b6a 0x6cc0d286ec874b 0xcd438543e18352 0x131c260871887db)))) (q (q (q (w 0x54c0cb443b898a 0x19361e583a889d3 0xfc38583390cf5 0x934493465b809a) (w 0x19c619a87108cdf 0xea23cfc3390e15 0x156e00780130ab6 0x6923fec16f0489)) (q (w 0x177427b480b802a 0xca438e870b088e 0x218e386865b0a8a 0xc042bc8563003d) (w 0x1154167836b0282 0xe5c29285230126 0x21843d985670c0a 0xa142da85b90b7a))) (q (q (w 0x3ac21f87130e12 0x1c4400fc70d0766 0x22400b807310c6 0x1c72049c07b0d36) (w 0x7c3888545111a 0x2d435c885501c2 0x1cc0498707015e 0x7e03d869b0112)) (q (w 0xb74171832b0e15 0x50643687108127 0x5022b1c407081a 0x243c2598335098e) (w 0x1c2c2b183e90bea 0x1c3c38c80930652 0x2d40a9816f0d72 0x1f2440f81a7015e))))) (q (q (q (q (w 0x5400b801f0a82 0x16a00fc09f0cb6 0x33400f81a90012 0x68a00fc67b0cb6) (w 0xe94385409382a6 0xfcc1954141866a 0xca400c83e0874b 0x20a438883ed0cb6)) (q (w 0xf8633d865b003e 0xecc38688ab07d9 0x20a438880f70d36 0x19ec32d801f01b2) (w 0x43417d85c08acf 0x148c1b5833f0202 0x1c24143825504b2 0x16941f487130daa))) (q (q (w 0x180c2df88450f66 0x159c22a86090c02 0x3cc35c809f0ac6 0x19ec414871107c2) (w 0x196c00f80d901ba 0x9340a0883c8203 0x40438780b50e0e 0x1c441f080f30d72)) (q (w 0x36406e867b1052 0x1c32080c65b003e 0x404474843f1156 0x19ec00f88290e22) (w 0x4061a1801f8cb6 0x50625284a704c5 0x7c32d88ab0f3d 0x966481871684ab)))) (q (q (q (w 0x1a6c19483b70586 0x1c2c32d80d9068a 0x9d438c4345888e 0x69c19586ed05e2) (w 0x1c2c1a28015002e 0x196c12a870d088e 0x8cc0a985b90f66 0x6f437e85b50fce)) (q (w 0x93404f881f003e 0x2c435c80b50e0e 0x40438885450e3a 0x207c37e85bf0a86) (w 0x151438e80b50e0e 0x404388801f037a 0x10ec11e84fe84ab 0x14d416e83470a06))) (q (q (w 0x21ac1f483e70a66 0x16d42db871b108a 0x6f404f82830cba 0x122213ac25d0ac6) (w 0x1c5c22f83e9091e 0x220425f82dd023a 0x1c640b7843b034e 0x1314263871b0282)) (q (w 0x14d428685050a1e 0x9d43e485610a66 0x2e42b1825d016e 0x196c38986d50e12) (w 0x6f42a2871d013e 0x1c3c0808711003e 0x207c499427584aa 0x9d435c80af0e0e)))))))) (q (q (q (q (q (q (q (w 0x7c0de85450e3a 0x2152080c1010e22 0x95408089571156 0x1ec34d41018cb6) (w 0x40406e80d901d2 0xfb200fc65b003e 0x7c06d80170652 0xca43cf41018cb6)) (q (w 0x40438880fb0cf6 0x7c06b80db002e 0x95c14041018cb6 0x93c47186fc84ab) (w 0x10cc21782a284eb 0x6ac0d6810c868b 0x90c0f782448357 0xf8628284ee835b))) (q (q (w 0x13ea21dc4070b49 0x6922b1c37d06e6 0x5bc12145678082 0x158e23485628af3) (w 0x179a2dec37306bd 0x69a2f3c66b069a 0x124a304c1a511ba 0x3d406b465b825a)) (q (w 0xf92335c0af0cbb 0xbca33dc455108e 0x1b5626184bf0612 0x46a389c7a50911) (w 0x3402c471d8e2a 0x160624e85808f3f 0x1f8c24547a58366 0x211e24e87e38a4a)))) (q (q (q (w 0x199e41784690ccd 0x158c4e982d70545 0x4c1d4456388d2 0x215609681a0905f) (w 0xdee151837b07ed 0x13ba430c1cf09e1 0x15d42ea46398c72 0x21a600a83a890c7)) (q (w 0x24e2436c9a10f01 0x36c05a860907e6 0x233c43382ef0112 0x6a40a98274911b) (w 0x24e447581a5034e 0x27c3bc85410846 0x36406e80b50e4e 0x12c43388cf0112))) (q (q (w 0x934471883c84eb 0x6940d381a902a6 0x2602211c0dd0a82 0x230606e85410352) (w 0x68c0a9863311d9 0x23a446ec1cf1182 0x108c471c11d026a 0x36413a835d11ce)) (q (w 0x2c439386c50112 0x219c2a0809f016a 0x23f213ac04b119e 0x9d416a48eb8a82) (w 0x9d60258867111a 0xb520f7c1ef04d5 0x2236433826b8096 0x22449c842301b1))))) (q (q (q (q (w 0x2d405887270d8a 0xa8c1ab888d013e 0x233c433877904ea 0x238c00d42758096) (w 0xea41ae82d911ce 0x22415d80d90756 0x2d405887270d8a 0x233c4338541013e)) (q (w 0x23b213ac2750096 0x24e0e788c10126 0x23aa15dc24d11d5 0x90c1228247038a) (w 0x219c13a82d4911b 0x2d446c42758096 0xb5602582750e4e 0x12c16a88ab1041))) (q (q (w 0x22bc13a42d584ea 0x23b642e828491c7 0x182247eca070751 0x5c00a895111fe) (w 0x43c0ba49278112 0xb541148926929f 0x236a4c0c04b04ea 0x73c2308093071e)) (q (w 0x7cc0ef40938a82 0x1dfc1c7c50109f6 0x11ac49c875d0126 0x254417883f30efa) (w 0x4d400c877b0e22 0x1b14211811d0272 0x36c06c809f0162 0x8a413a804b1302)))) (q (q (q (w 0x238c410409385aa 0x217414040938126 0x219a13ac541049a 0x217602582d58a6e) (w 0x140246dc3390d0d 0x7140e7877f06ba 0x13ec0f9850091c7 0x5f446941f386ba)) (q (w 0x7cc0ef85009303 0x2374473498586ba 0x108c08e893906ba 0x1c8404f885d0a82) (w 0x36c05886bf016a 0x12c21f87490112 0x23760498441119e 0xdea42dc54110b5))) (q (q (w 0x4d4211437b9312 0x2c406787210d7e 0x24c220809f016a 0x2374474885d119e) (w 0x2174025859890bb 0x11043a488dd11d2 0x85a42ec093087e 0x14446c48dd826e)) (q (w 0x244c3b349b390ba 0x5d408a81df0a02 0x244e3b2870d02a6 0x7140e785010ecd) (w 0x11ac48981a31182 0x1d8c16e82f107e6 0x6409c870d12a2 0x21e43608423026a)))))) (q (q (q (q (q (w 0x2c404f8093087e 0x26cc05a892701b2 0x2542211c85d00a2 0x108c160894307e6) (w 0x1444d980b5124e 0x22bc3ad442390ba 0x10f4211885d087e 0x248c06c40938126)) (q (w 0x119a211c8210112 0x56c02f81cf0aaa 0x81c101848d02ba 0x1f1c42b87a3032a) (w 0x4942a082850b6a 0x9d607082748aab 0x217612680e51079 0xb044a183730751))) (q (q (w 0x244e07487be9183 0x248e0d880e90aa9 0x1862493c04d0bf9 0x1dc13a4951809a) (w 0x6ac0ad855284eb 0x16fc2af827f0466 0x245c30d81cd038e 0x6ae0928541091a)) (q (w 0x117c47186330461 0xb1449281250356 0x1cec2a083ab054a 0x24c37c86e10eee) (w 0x23a20e6c8e910ce 0x8c40e281cf0432 0x217447385b50fce 0x1a1c1d581b106ba)))) (q (q (q (w 0xfc0088013049a 0x2c406987270d8a 0x1be42a0809f016a 0x352319c8670126) (w 0x219c16a86330112 0x8ba16ac42312a2 0x12f2319c19711be 0x24020c3c4c3030e)) (q (w 0x13416a8441007e 0xb140d5892491c7 0x26141d5845f054a 0x23a442488e706ba) (w 0x238c06c41ab849a 0x57412688e49203 0x27c05a887911cb 0x24c37a80d70a82))) (q (q (w 0xcac178876501c6 0xb5421f88670846 0x26fc36040e391c6 0x1ec00b86a301c6) (w 0xb5421f88e30846 0x38e48080891202 0xb5604981b30df1 0x13ba195c12111a5)) (q (w 0x73c279442388c2 0x240614489c691c7 0x65246ac8d509e5 0x73c10149178b2e) (w 0x11f44db87849367 0x37444649c788f6 0x163e2c78194911b 0x27ae147847311a5))))) (q (q (q (q (w 0x1de2508c3a10651 0xea2509c7510882 0x732169c2d705a6 0x8c40e788e706ba) (w 0x93414185b50fce 0x27c07180dd0a82 0x2c436280b50e4e 0x234a0e6c1ff119e)) (q (w 0xb540e64a19838e 0x184a0e6c8ab01b6 0xc7c24684b5123a 0x239c0cd84610642) (w 0x233c08e893906ba 0x23320cdc09312f2 0x38c06e8219038a 0x11b40498186863f))) (q (q (w 0xc7c09d893906ba 0x66a190c8cf0e4e 0xfcc190897702ba 0xc7c09d8939124a) (w 0x1d3436281cd11d2 0x27c04989790e4e 0x233c06d80b1016a 0x23944bb419b9156)) (q (w 0x25e407180dd0a82 0x11b404981870126 0xc7c09d893906ba 0xfcc46784410e42) (w 0x1c8404f831f1272 0x66c22086bf016a 0x22ac46780db0162 0x38c06e81aa839b)))) (q (q (q (w 0x1cd43a7809312f2 0x27c05886bf0db6 0x2d40cd84410e42 0x22ac06d81cd119e) (w 0x442f5419b8112 0x7361d6887c8357 0x4c1d483ad0f49 0x24c4bc80dd0a82)) (q (w 0x66c07180d1124a 0x440098498863f 0x110628285208643 0xc841d5835d08dd) (w 0xae41bd487d8026 0x18ca455c3ab074e 0xb4c15146338a82 0x151c43e8427092e))) (q (q (w 0x22ac1ab80110026 0x33c4678a13063e 0x346071819b01a2 0x342169c3ad0751) (w 0x214a068c19b009a 0xfe20cdc0d10126 0x126218fc0b10856 0x23fc1934427802e)) (q (w 0xe4c0ae876510a7 0x38c06e8541049a 0x66c0d980d110ce 0x344429886690fb) (w 0x1f1c274824490a7 0x205c42d85b5038a 0x1c32274c1b30a82 0x1cc27488ab810e))))))) (q (q (q (q (q (w 0x21f439180b501b6 0x1a0c02380f30d82 0x219c07180dd0686 0x10fc0cd80d11042) (w 0x21f604380da89d3 0x71442d48cf816a 0x233c38685c50482 0x2d406d807301ba)) (q (w 0x36c039885a919f 0x9140e288ab016a 0x2d406d80dd119e 0x344452886690b7) (w 0x38c049885a9157 0x13a401b843f10a6 0x202242dc0d11042 0x5743b288cf91fe))) (q (q (w 0x20f42da87e70466 0x27c05886c1049a 0x208443380dd0a82 0x10fc0d9885b10f2) (w 0x239606880e30336 0x1a0c49188a50ec5 0x1b0407880f30d46 0xa9439b86dd049a)) (q (w 0x27aa452c87d0e1a 0x8403181c70996 0x8bc25984b5023e 0x1f9c45081950466) (w 0x229441e85b50f8e 0xb74194887d0e1a 0x219c06e8541064e 0x214c3b2815d0dba)))) (q (q (q (w 0x21e4274803711ca 0x66c21f81b310b6 0x40a21fc0d101c6 0xf405680530172) (w 0x1403e85650ad6 0x150414240058a9a 0x10fc16a80e301ba 0x14fc281894a815b)) (q (w 0x22843d984b3098a 0x57405685b50b72 0x1a9c16e82f10efa 0x1e04078842b063e) (w 0x38c126824f0d8a 0x1d740cd882110ce 0x2b612380d1087e 0x219a18fc1cf0b3d))) (q (q (w 0x2862274c0d11406 0x80c0aa815b00f2 0x15ae2a08195040e 0x129c2b5811d1405) (w 0x1e94292877b0936 0x1cec0cd88670a82 0x3443ae86e10eee 0x1ecc2da88570f8e)) (q (w 0x37416a883d0b72 0x15ae21f80e3015a 0x139426d8303096d 0x149c274849b0a42) (w 0x4740e781c70a8e 0x155413e82050ef6 0xebc1da83890716 0x1cec0cd85410ad6))))) (q (w 0x3443ae86e10eee 0x16e43d985b510ae 0x1c4441e85bb1136 0x38c06e843f05aa) (w 0x27d815a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2497932575681792200681622541146679378442313738),(15,12215083062),(54,95663820357678),(73,15033819231),(81,1094498417932353582),(86,123151678152763),(98,113810192122001),(99,284756435538809092576119423010),(100,309520374923409404246408626210),(104,15034146911),(113,15033696351),(126,76471531802160004332847150),(128,1490998),(134,14905419600110310195234),(147,1324087980348211239),(148,1324114368627277863),(160,309517956924196228995452665890),(161,15532626910815719833608),(171,264949393987766175309473579026),(175,837748151007264784),(176,13355924648406880313355),(177,2028384577127457100133599765872650),(178,10994736874783114616842),(179,10994736881380184383498),(195,1058470170803519662),(205,15033163822),(213,1089973376687194255),(214,102816485294234),(215,202317387653161),(230,118207567044679),(234,282280554095039643588122443794),(240,1089973926376063130),(245,15385107008019447037972),(247,1135011021960085660),(248,11585325427914766245938),(249,1094498968963571893),(264,15052993577441682849858),(273,12416630936),(274,1441185968773398545),(278,1026942225773822109),(282,138554908508345),(283,3468267141473241481242),(297,7895990143215137570841),(298,1441220604396478496),(300,1693479915943034934),(305,2535571101611267883558907536539682),(308,9298253513218558951634),(309,14429839514),(314,28715198215058885496250393),(316,8966176092744169619654),(318,123157516902459),(330,14794739153262386675778),(340,1040451374918820039),(341,3468267142023601340442),(343,7343049354730749886066463599083596),(344,1468229558850879559),(345,8375664079363223412878),(349,28714165179373610070155286),(350,127008761258150),(361,118210788769881),(362,123151745540145),(368,259997634494815537700442308642),(372,12175256455500821782538),(380,133605831188693),(386,1630361895557636173),(389,100617260548239),(391,12349530290),(394,238048428654624),(398,123709621977230),(399,4612203984617176784951),(400,15503999119),(402,118761685901462),(405,17115838850114959986196219847254360074),(418,1026944424931295389),(424,4612208484366835736608),(425,12470404365078758055954),(426,3468402267056396288026),(434,1892559),(443,133605831123122),(444,138554908508340),(445,8412701705241055789210),(447,1049462423001047200),(448,15638003880),(449,8707921672962785788108),(455,1094498968359354550),(457,18740564029514220810010638),(466,8080624277618901082254),(483,15772377295),(486,981863339888590894),(489,123159866687693),(491,8670992145571644792974),(496,1666400589322141778),(502,113261912268854),(524,175930249535529),(529,13651113095330943262802),(530,1135036313882042570),(531,127008760971415),(532,15503917271),(534,309517352055422027111600873532),(536,1139536065151606984),(540,138554371571884),(541,29319808829438021958082586),(543,15033180255),(544,206716575572072),(548,14462679751585358856270),(550,51682952593440),(561,194620672491619),(562,194621209362531),(563,194621209395299),(565,15705358563),(566,16242229475),(567,16242262243),(583,2941275),(592,14497276102),(596,16443400371),(617,13429788191944845393964),(620,8670987640872774353070),(621,13724936101522781667380),(635,175930249535536),(643,1842027226665984034),(648,170427993702438),(650,1139544311555596466),(651,1013405584474882064),(652,522465939447840800),(653,51681207746592),(662,175926021685289),(667,14429716622),(670,247615514129579597174357114890),(673,28991799358),(676,1751936541212688394),(677,1860046026913366058),(678,1769950939722170378),(679,1787965338231652362),(680,14315123789751604543522),(681,1823994135250616330),(683,15089887040847405711394),(684,3449191),(685,123709487792271),(686,202864056467488),(687,3547451),(688,209460992016416),(689,8966176092744169758924),(691,96768768655505),(694,3547421),(697,14499591230488700059682),(698,14647165183078376472610),(699,14794739135668052885538),(700,1058449279075868826),(701,3187043),(702,133606032556210),(703,3186983),(704,463919144291926048),(705,3350823),(706,3186987),(707,3219795),(710,3350827),(711,11843088944889862635558),(712,1013430326440575130),(714,3468267135425726169102),(715,3547439),(716,118209782169742),(717,14647165200672710262850),(718,120408201453631),(719,4612203984617176752178),(720,255044362110371238552971591702),(722,29319845736440270149648410),(723,1022591369079290824800615227418),(724,1441185969578704925),(727,13892845721),(729,1053962173465329862),(734,119861331804371),(735,3547457),(736,14942313105852063088706),(737,11208491158),(738,128655545450667),(739,14942313108601580388418),(740,1053945129088696474),(741,114852565067372739238002739),(742,15052993570294320398402),(745,2028463814962558657141726528421898),(748,3481935),(749,3514703),(750,21542715454),(751,3187027),(752,10537353361),(754,127008023134391),(755,284754622187009192525403045914),(756,63144820480371908858827137961649733666),(757,1089973376687325334),(759,196819494387782),(760,14698537165),(763,3514715),(765,1044962122311065775),(766,12282232974),(767,51681207648288),(770,3514721),(771,133602676686911),(772,1053944579131490446),(773,563013181447536669),(776,134156727500883),(778,123617277192007761833295906),(779,133056410632375),(780,13892845710),(782,13892903054),(783,1026944424931451080),(785,127558852591655),(786,127000640020519),(789,226503556464672),(793,235226743528457478738983337998),(794,127008090284215),(796,1616856045618741330),(797,34760417784597621097512998),(798,3449203),(801,134156727894067),(803,134156726853683),(805,3121529),(806,1013428126947156118),(807,977399330801049802),(810,4612208484366835515421),(811,4612203991215320531018),(813,1044962122311000233),(814,123705595478158),(818,1441220604396527648),(819,9298253517067185127626),(820,9298217483321558556876),(821,123707608768654),(822,139099898642478),(823,3468267141473107181597),(824,123157516771382),(829,240188780772735502628699062304),(874,1058470171877425322),(894,1441220604195110944),(905,1445712661903589414),(910,819754099772031030),(975,896304296508899468),(976,11678122033),(977,3383655),(978,463919144291917856),(979,1040432130981970062),(980,2941231),(981,126458870440032),(982,423372453860212768),(983,113813010899089),(984,118211594076303),(985,3449209),(986,3088705),(987,207265190445104),(988,13893157015),(989,14497276111),(990,1612345298024587305),(991,175928236048401),(992,4280162592940142247998),(993,118761685827727),(994,1058469069210779711),(995,3383599),(996,12215238719),(997,1695942),(998,12654903335411828588576),(999,3088737),(1000,206715971493976),(1001,28723363902),(1002,27716730939),(1003,27716730942),(1004,57180913598526),(1005,3837319118187347099670),(1006,810743601982406702),(1007,1445724207111176252),(1008,3579091739248066805792),(1009,468430992001515558),(1010,522474188201197638),(1011,3383611),(1012,52178243255081865101840434942590533642),(1013,63777983365182),(1014,3481959),(1015,118761685926041),(1016,127008761372879),(1017,522474187932762174),(1018,27649802344),(1019,1666456664415027250),(1020,63778654502974),(1021,25233883239),(1022,1058448728716075162),(1023,1058466873409683663),(1024,13892149319),(1025,127008023109834),(1026,1040456873416392902),(1027,1094495670428688586),(1028,1695946),(1029,96768768532622),(1030,1058448728514674830),(1031,1058448729051619470),(1032,91277699689437103546294314),(1033,101167352111254),(1034,1094478076094898346),(1035,175926021578784),(1036,13892698183),(1037,1094504467595583531),(1038,1441205211233746969),(1039,12483739711),(1040,123159933796447),(1041,1049439330438029478),(1042,91277847263391892245962766),(1043,12483674175),(1044,123705125642382),(1045,1711436585595920476),(1046,8634116677871190270156),(1047,118761685434511),(1048,1711436585125765173),(1049,59380607942704),(1050,563008784206331952),(1051,2629947),(1052,68916704768358342830153928),(1053,3121523),(1054,1441184870067208224),(1055,3449143),(1056,10738679953),(1057,916177787583101432530488442964),(1058,3383643),(1059,56630754983974),(1060,34760122461037210319953946),(1061,1022640630961644136171813126228),(1062,28186492990),(1063,119861129502799),(1064,123159664386127),(1065,129207649812575),(1066,1040428282691272873),(1067,3383607),(1068,120409141239986),(1070,1441184319573041169),(1071,3449175),(1072,13651113095330338922551),(1073,12212194965348715659298),(1074,1040432131183337622),(1075,123159665295455),(1076,118761685827751),(1077,3416445),(1078,109417084843002236905455690),(1079,963869287847886934),(1080,14315123807345938333762),(1081,1135006073687965820),(1082,16309330098),(1083,120409073827982),(1084,1008923976758190138),(1085,1062978718233223343),(1086,12282183822),(1087,113811198787734),(1088,1094504467595583658),(1089,3416411),(1090,127008023109774),(1091,1896072624640409638),(1092,8929260079443331440723),(1093,138548934582331),(1094,56523554685133183942844438),(1095,1035930179346415677),(1096,1135002774078464046),(1097,1135035759427665981),(1098,8634085096041432768608),(1099,116560246309013),(1100,16309330130),(1101,3481969),(1102,963865984279191598),(1103,9298167939323382202461),(1104,3383659),(1105,133605361385687),(1107,120409073909910),(1108,3383667),(1109,127008626557023),(1110,13893157039),(1111,14430101679),(1112,118208037339289),(1113,12416630957),(1114,209461126332448),(1115,4612208486565859000352),(1116,127008090284182),(1117,103366643761203),(1118,103366642786347),(1119,1026938926769209543),(1120,118211795869846),(1121,13892771982),(1122,102816753819802),(1123,563013732344332380),(1124,120409073909902),(1125,18740564079055466381180954),(1126,3505147113872768081946),(1127,1058469072097370207),(1128,123709823385689),(1129,247607957051759260403119570954),(1130,1878064824006098994),(1131,1666400589322010674),(1132,13892796558),(1133,123154966773839),(1134,1040432681274695830),(1135,2580783),(1136,113811198918798),(1137,13651113095329265180727),(1141,3505151620222382506006),(1142,2287643989510319243286),(1143,130870463152294965243363354),(1144,13208332681418425950255),(1145,206715971543089),(1146,13892845718),(1147,31435871654545605177688086),(1148,129207784259693),(1149,129207314800782),(1150,8929206034605851328662),(1152,30226318708691662164000839),(1153,25233776728),(1154,96218408665131),(1155,109413219557518),(1156,1058448728581857422),(1157,113813010784411),(1158,13651108582383788974135),(1159,3481963),(1160,267427390867306544109615136794),(1161,175928235991057),(1162,103915594293390),(1163,15975159617400802197542),(1164,94904919870141509616984090),(1165,267427389981714209783853432858),(1166,3416427),(1167,15975159623998677336106),(1168,8265073678665901080719),(1171,13893034144),(1172,2028463815567242959403672777801746),(1173,25234939992),(1174,1135020363647705166),(1175,25234841688),(1176,1711436585058926652),(1177,4612109390881181007904),(1178,13892903066),(1179,1058469622188753101),(1180,14430126247),(1181,13893189807),(1182,118761685573782),(1183,99517681959056),(1184,1026944424662982860),(1185,118211594543254),(1186,101716906582168),(1187,1026942225236975816),(1188,123709890445462),(1189,206715971362841),(1190,123709890445454),(1191,128655344099497),(1192,1695904),(1193,125908712800351),(1194,2028404386284037923462673126932490),(1195,981897980679020598),(1196,981897978665754648),(1197,123709353738286),(1198,119856431841359),(1199,1094477526070509718),(1200,119861130412127),(1201,125908444364895),(1202,1053959974374162527),(1203,963883579619401744),(1204,963883581632667694),(1205,981902378993967162),(1206,1035947775424774239),(1207,981902378188660782),(1208,981902376712265752),(1209,240188780772735502628161847322),(1210,123705394077838),(1213,1094495120471548054),(1214,10738647067),(1215,1094498968963555482),(1216,2028404386888390116774549011972106),(1217,129207314800838),(1218,8966135553749580988598),(1219,93468153200689),(1220,120410617782426),(1221,1094498968359362743),(1222,133056142303399),(1223,563013181648863294),(1224,8966176069101918019757),(1225,282281160255261593010564563010),(1226,1914154643182379078),(1227,8634067138824709456076),(1228,1441220604396306461),(1229,282282369181081207639739269186),(1230,9003105606939157643476),(1231,8670992152169519997106),(1232,1630371791766306890),(1233,1013413832088191132),(1234,133603213639863),(1235,206715166138455),(1236,282282369181081190045405478946),(1237,129206509478086),(1238,84122707042446),(1239,4612203980767208374304),(1240,1711436585595797564),(1241,11437499273745889943590),(1242,24696946729),(1243,1044962122311327951),(1244,1099011914909311159),(1245,6937391252185562137352696987500616),(1246,113812004118673),(1247,120407261945998),(1248,206715165843509),(1249,783705506509873198),(1250,27918057534),(1251,125908511481958),(1252,25569247294),(1253,4612208495364099768382),(1254,1026921332435419303),(1255,1855551773738893372),(1256,14429716625),(1257,15571149026),(1258,1612398074985767010),(1259,118211594469465),(1260,56631157784638),(1261,103367400751576146292432918),(1262,28454928446),(1263,123706736082990),(1264,10335993889),(1265,3514711),(1266,1612398075321311330),(1267,23019192408),(1268,13893181582),(1269,29922832695026113986052106),(1270,13892796566),(1271,15503843473),(1272,133604757094517),(1273,3547447),(1274,423372453524684822),(1275,3468379733113528795161),(1276,10067492897),(1277,14497276114),(1278,76171292811814382176207058),(1279,15772278989),(1280,34758904980434145683701782),(1281,127558852665510),(1282,824256049930616982),(1283,133055538471123),(1284,95667175940142),(1285,14430101649),(1286,10738647185),(1287,1040456873416532166),(1288,977399330532155534),(1290,15503999081),(1291,127008761307302),(1293,3468267142023601274906),(1300,123707340333210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568013,get4 s2568013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c031800501b5 0x8bc11980370042 0xf6c4288541032e 0x1cec0cd80d11042) (w 0x1f9c3e3827d0dc2 0x10fc16a883d0b6a 0x1605680e301ba 0x140ae88cf0ef9)) (q (w 0x10fc0cd80d110ce 0x2b60438216800b 0x2b213ec64b0a61 0x21e405a8867126a) (w 0x12de0688821000a 0x219c106c20d13d9 0x13a60688821016a 0xe4c01b885302e5))) (q (q (w 0x91412381530306 0x150425b84e90482 0x66c07180dd0126 0x21e405a843f05aa) (w 0x60e0688821000a 0xe4e068804d10cd 0x12de05a85c50489 0x24c25b82391119)) (q (w 0x214c0c1871101c6 0xe4c06d8073087e 0x20840028879016a 0x22ac3bd409381a2) (w 0x90c0e281530b42 0x36c03980930482 0x2d40c187110726 0x10fc16a800510f2)))) (q (q (q (w 0x160cd80d11042 0x8ba049c1250ef5 0x34613981c704a2 0x38e2a0807711d9) (w 0x3e434289710362 0x110c00280dd01f6 0x38e07480e28307 0x258407185af0d49)) (q (w 0x2582071c1830886 0x11c062819b9186 0x110c4b080e30d0a 0x2582071c1b30306) (w 0x38c092896d06ca 0x60e2a2800481c7 0x2b411cc04d0c39 0x110c4b080e30e1e))) (q (q (w 0x1dcc282877481c7 0x9ce493896084a3 0x38c4b085af0445 0x280c4b0427384e6) (w 0x126c3d2896d0276 0x1ecc11183b70a4a 0x25c40d882850b72 0x37407d80f90d0a)) (q (w 0x142a080e304e6 0xf3430c40e38886 0x2584071884f0886 0x14644f8877284e7) (w 0x1dd412e83b7135e 0x110c00285410a8a 0x38c1e6819a85ab 0x16d20cdc84f0886))))) (q (q (q (q (w 0x9d4140811d0b4e 0xb5213ac541049a 0x5bc17b829d06be 0x25ac00c81a7047a) (w 0x3d436180dd04ea 0x1413980f912e2 0x27c4b083270652 0x110c1e6819b01b6)) (q (w 0x9d6071896f109e 0x69c16ac23d0431 0x36c19480190727 0x36c13a870f016e) (w 0x1413980f50336 0x38c1e6896112de 0x1602071c84f0886 0x234a0cdc541076e))) (q (q (w 0x13c2015c02b005a 0xc24261402d88c2 0xce433e4273897e 0x1c42184c72104eb) (w 0xbbc2c840938126 0x10fe19a8750879b 0x1c2a25bc0af01a9 0xcd43a444e98ce2)) (q (w 0x15ae48f85428aab 0x1e3408d4581849e 0x1686395811a8b23 0x362122c0b50489) (w 0x171603d85a78096 0x1692325c6050c7d 0x440d046718762 0xcd439048218346)))) (q (q (q (w 0xfbc1ba8362907b 0x10342b0893086eb 0x14822b0c25d01ca 0x20410c427d84fa) (w 0xddc11a4081826a 0x12c0d2423589fa 0x25604a80d8909f 0x82c11048518fde)) (q (w 0x1262105c14703da 0x11a4249485388d2 0x7d60fa823e90b7 0x219e0a581470341) (w 0x126243cc0f71419 0x1ecc495488d854a 0x19c61a68670914b 0x22ae0d3816b0c11))) (q (q (w 0x1c9a26bc4d7097d 0x12c06d48cf866e 0x5a448a824291a7 0x239e19b86f891cb) (w 0x35407b80f90cf2 0x234c138804d0de6 0x1be44e186f291d3 0x1ec47480da91ff)) (q (w 0x7d60f681f491d3 0x7e137801f11d1 0x67e0a58147033d 0x1b4248fc3430ce9) (w 0x69a491c405080e 0x24ae00f8925826a 0x24aa49ac0f901b1 0x182c4ef492b8096)))))) (q (q (q (q (q (w 0x256c0388097075a 0x257c47387030d6e 0xfc00886f30cf2 0x182e067804d000e) (w 0x1bdc00f807d0436 0x23a441380af0b3a 0x270a473c92b04e2 0x1f4428496b90f2)) (q (w 0x77445284fe90a3 0xd3422a87030c06 0xd1c42886f5113a 0x167437b84070a82) (w 0x1f449a86f901ce 0x209c05786b7003e 0x1bca301c27111d2 0x25ac1d6889d064a))) (q (q (w 0x101c07386030b4a 0x1adc47389350df2 0x167441386f7015e 0x23a404f82711256) (w 0x24922cec01f00fa 0x39c33848a58096 0x1de43b6878d080e 0x46c4af89350d92)) (q (w 0x1f7403e81350096 0x168405a80af04e2 0x168604f826d10de 0x101c073889d0b49) (w 0x27c49a86030df2 0x1adc05a86f700fa 0x16840b48271015e 0x7c10d821d0b3a)))) (q (q (q (w 0x5a437b860b11d2 0x1f413880b5015e 0x86c10e859d0b42 0x213a301c8e9003e) (w 0x6043018827026a 0x7c10d821d0b42 0x21a210ec59d11d2 0x86400c8011012a)) (q (w 0x2da04ac07d047a 0x3c442885a186ba 0x2042e2804b03c6 0x87404a88270436) (w 0x7e474801f0b3a 0x10ea040c3350d7d 0xefc34a4095877e 0x1adc04a86988437))) (q (q (w 0x3d446740958dee 0x4d40f68218843b 0x167600f8827044e 0x52c0a3884f104d) (w 0x1aea2cec08b0b3a 0x1192301c727080e 0x19c62ab860b8c1e 0x14da2cec59d103d)) (q (w 0x6447e48518096 0x4d41c948cf9272 0xff44c482f491cf 0x249609a821891d3) (w 0x8f4066801f0446 0x9aa111c59d04d6 0x88c428492b815e 0x67c0fa821e8447))))) (q (q (q (q (w 0x7c2ce82230096 0x90a10fc223114a 0x9c43ee40cf819e 0x51c0fa82268447) (w 0x20ba3eec01f0b3a 0x43c4d1482f86e6 0x8640f680f5044e 0x13ca452c7c9003e)) (q (w 0x9c447f464b8c96 0xfc06a88a5009a 0x22c10c823b01b6 0x229610f87c90b3a) (w 0x23f600988fd0f61 0x16743ee88a5019d 0x35405a88fc819f 0x22c3ee895f019e))) (q (q (w 0x33e2ce821f0f92 0x2d41b1827112b5 0x23fe3e4808b12be 0x166447f845b074d) (w 0x22c2ce80cf01b2 0x33e3ee821f0f92 0x21141f48331018d 0x10ec20384550c02)) (q (w 0x1c0c37986b70df2 0x150437d86d30dee 0xe9c4a183ad04e2 0x11842618700818f) (w 0xf9c2f9863d09ea 0x1c0c35b86f9080e 0x11b413886ff0dee 0xdcc46088390c6a)))) (q (q (q (w 0xd8c14c82a1053a 0x2d405780c7068e 0x3642cc80dd013e 0x7142ce895f0a82) (w 0x1f2404587dd0432 0x20ba063c0cf043e 0x2d412140cf8116 0x1ec406783628df7)) (q (w 0x257c45280c70df6 0x1f24045859d0fba 0x24e410c40c7843e 0xeac0098599047a) (w 0x7c11340cf8116 0x13ce45484f28fbb 0x1c1422a85050c95 0x10ac13887c50e06))) (q (q (w 0xa5c01980cb07fe 0x3742a080f507b2 0x25021ecc173075a 0x5cc1ec8103079a) (w 0x1bc3ee810f0226 0x22941b181c503da 0x441b9895f0432 0x36c01f80130752)) (q (w 0x33c1a3808b01aa 0x167410f87c9018e 0x2543e24373803e 0x4540b9845b04e2) (w 0x36406e801f044e 0x51c00c80110752 0x2d4057823d0432 0x33c1a38373013e))))))) (q (q (q (q (q (q (w 0x16743e4808b018e 0x104c3ba4095843e 0x1d5a063c9230d86 0x141434840cf925a) (w 0x1f344ed41738d26 0xb9416f853c843f 0xdce19c86a085bf 0x1c5a1ecc16f0da9)) (q (w 0x9bc38e459d84de 0x1b5613786b88c97 0x40238ec01501b1 0x140c30847c584de) (w 0x1f3646d874c8c23 0x1afc3eec3390ce9 0xd0c19a8680905f 0xce43a847cd8f9a))) (q (q (w 0x31c44f48398d16 0x227e09c81a4818f 0x3c40548a58642 0x43c0ba88669017) (w 0x23fe24e84e491b7 0xb8c1f449238366 0x25ae05983f692b7 0xe0231cc639090d)) (q (w 0x12c216bc14f05ae 0x53c10b496d82ba 0xddc1bc496f8926 0x3ac2ff497789fa) (w 0x227644e86f892f3 0x1a6a4efc3b70d39 0x4d400d49f1876e 0x1a9a00dc04b010e)))) (q (q (q (w 0x1a8a501c3b1076e 0x284e501875d077e 0x69241dc83b0a61 0x1c320a4c14d0292) (w 0x3c06a4a1984de 0xe140714a1d81ae 0x16f61cf85bc81c7 0x21e24edc44313b5)) (q (w 0x234492487980f6 0x31607980c4943f 0x9a24f5c10b13d5 0x38415d42699132) (w 0x1ec600787b08577 0x502131c47704c5 0x11dc064414188ea 0x24ce13689328193))) (q (q (w 0xcaa2c0c26d0b01 0x9bc4bc432b820a 0x1e9613887a492f3 0x1582221c4430bcd) (w 0xfc417b4561837a 0x179e09a85ea85ef 0xfda21dc34d0875 0x11842444a2187fe)) (q (w 0x2896156848a9447 0x289e3ac82ad0f2d 0xe02515c00f042d 0xe62516c493057a) (w 0x1504156849d13ce 0x28c624e8796945f 0x352519c0490651 0x5c425f4a3580fa))))) (q (q (q (q (w 0x28e609a80ac946f 0x20a2203c40712e5 0x9cc21c4973808a 0x12743ca4a3b897e) (w 0x28fe24e8792947b 0x83e09a8087041d 0x29063b385050ed1 0x101a521c2e30969)) (q (w 0x25410944078a82 0x291e0ee8234948b 0x1e34524c5050f21 0x1d5a526c11b1497) (w 0x1702527c6910672 0xce43ac43418682 0x294e23d811a94a3 0x1a4a52ac1d70235))) (q (q (w 0x5f40b14a5194a2 0x16c62bb85b082c7 0x20824f8c9f10e19 0x1ac0154a5782de) (w 0xae06180c100d2 0x85a034c35d09f5 0x295410940c3802e 0x173252cc015025e)) (q (w 0x13c0d34a5b8a0e 0x297e0fc84fc94bb 0x28aa530c32f0b99 0x63425f4a2b8022) (w 0xb741fe4a639476 0x28861a38a2087fb 0x84c10b813114a9 0x27264e489b094cb)))) (q (q (q (w 0x18461f386110a65 0x147a533c50f0219 0x29a61318141076a 0x1f6e1db80770fb5) (w 0x812535c08b11b9 0x20ec2784a6d839e 0x299241dc24f039e 0x124c24c814f002e)) (q (w 0x97429a41318262 0x91c37d4a6f898e 0x65c29a869d02a6 0x18bc2cb886b104a) (w 0x131c0da84e50c6e 0x1a643398541093a 0x1ab401b8051008e 0xbc44a686af0d66))) (q (q (w 0x107c1b283ff07e2 0x25c20dac809000a 0x140da84570f76 0xfc62a088ec836b) (w 0x252220fc5450d65 0x25641f780050746 0x6d435084470d46 0x256420e89410942)) (q (w 0x111c35180050d56 0x25044fd81b50d42 0x2564223841d0d46 0x1aac00281b50d42) (w 0x23b63c4811a836b 0x12224a4c7510235 0x209c03647a98f52 0x9b40ae891a929b)))))) (q (q (q (q (q (w 0x1d34171876a9237 0x29c60a981a092e3 0x26ca47bc12511ed 0x1de408d49b384da) (w 0x29d63c2811a94e7 0x150a53bc2dd0965 0x9b44ee4a79922e 0x654011898094f7)) (q (w 0x9b415549818332 0x6cc2ae89228557 0x1c4e389827e8abb 0x144424485030c8d) (w 0x1ecc41f85590a42 0x29f60ed85148c8f 0x14c20b6c16d09ad 0x183c281855709a2))) (q (q (w 0x135e22f846709fa 0x8bc118802702c9 0xd34471416584da 0x238e27b879a8463) (w 0x25123efc7df09ed 0x4745164945822a 0x54c0b88195021e 0x2a0600287d694ff)) (q (w 0x248a187c235061d 0x12f43b24a838c5a 0xb7422f84c5095a 0xc3e0ee830e895b) (w 0x26a6282850f1351 0x1702542c01f1471 0x95c30a4a87881e 0xb34267899a8c2b)))) (q (q (q (w 0x148427285050a1a 0x16e42dd87b31136 0x1d7c39b899b84fe 0x14943da827e9513) (w 0x139426889a88f6b 0x16ec3d9889b0fa2 0x1ed2268c49d0b72 0x2082544c49d1512)) (q (w 0x1c8c531c16f14c6 0x2a24545c527049e 0x9fa544c76508be 0x151400285430b7e) (w 0x119a546ca890ed2 0x166c20083e50696 0x189c314875b0af6 0x1d2425e84d305e2))) (q (q (w 0xcd426284ad02fe 0x17dc272833f0676 0x1cdc4ee87d31136 0x143b2845f0ebe) (w 0xcee3b485450eba 0x3ac35180dd0b89 0x2a2419d8a8c8697 0x266c26844ad893a)) (q (w 0x12fc0a981950242 0x248c2a284c50ed2 0x1f1c3eb889b000a 0x1d7c39b85b50b76) (w 0x12743b2845f0dba 0x1a0a25ec4ad0dea 0x9fa268c0ed10f2 0x14ac29044bd897a))))) (q (q (q (q (w 0x16ec3d9889b1246 0x2872269c49d0b72 0xa1406e8627815e 0x974360824f0e46) (w 0xcec269c4d30c53 0x12b437a849d097a 0x12f64cd87b4895b 0x85a3dac7b70a41)) (q (w 0x1ede03e85c38b86 0x151c4cdc80b12e5 0xd2c18a4a898a4e 0x1514002875d0a86) (w 0x84218aca890ed2 0xc521dec3b9077a 0x1a0c0d986f50352 0x155a18ac4ad037a))) (q (q (w 0x149429083bd03d2 0x143ae884d0f66 0xc5454587690a8a 0x117c36e875f0e6e) (w 0x6ec0db849d0eca 0xc5625681b30dea 0xef628189b91481 0x1c8c53182710de9)) (q (w 0x52c51c44ad84da 0x63429d823f14aa 0x1bd40b78a57097e 0x1c8c2568a1904e2) (w 0x1d843b2831504da 0x189c360431588be 0x1da4314827e895b 0x139429dc6370b7e)))) (q (q (q (w 0x18de1ff88d08c53 0xa0429a852501ba 0x21342df886b0f66 0x7c2544c543138a) (w 0x198c0f8c1a30abe 0xc043a489310086 0x10c0f84a8d865e 0xccc48187490ca6)) (q (w 0x71454685c1059a 0x143c28684fd021a 0x1b743af87370a06 0x1274391824f04fa) (w 0x241c19441f1898e 0x11446449078086 0x2a24483896101f6 0xbec16685c09193))) (q (q (w 0x1ecc28684b30a4a 0x277442687f9121e 0x8f450e4907898e 0x1d22544c82109fa) (w 0x12cc16e83170f5e 0x140c29086491142 0x54c07f89071512 0x974410810d0d82)) (q (w 0x1cdc0f888c904ae 0x131c24e86dd0ebe 0x54c02281a281ff 0x1da20f8c24f045e) (w 0x6dc0dd868301fe 0x127431481a9037a 0x3fe2a38769098e 0x1bd40d9853b1245)))))))) (q (q (q (q (q (q (q (w 0x11843b3845f01fe 0x14ee18a8769098e 0x68c193815314ed 0xd2c14248c98092) (w 0x1492483c5430b7e 0x1d7424e828508a6 0x21343d985430b7e 0x29de29d8545000a)) (q (w 0x136c544c5070c89 0x149429083b903d2 0x23243a44a8d8502 0x1bd434184e1066a) (w 0x29dc0d481b3037a 0x1418a89dd121e 0x14ee29d85450eba 0x12b606e80e70959))) (q (q (w 0x13dc3918a77850a 0x134626886a2951f 0xd7a548c4ad0501 0x25da549c241016a) (w 0xddc549853903f6 0x28644dc81dd1316 0x1d9c29d826d0e46 0x7ee22f831508c2)) (q (w 0x134218ac02302cd 0x103c2e6453b81d6 0x140c321440f8822 0x5e40a98a3a9527) (w 0x8620bcc165045e 0x1c3409b8a95810e 0x7140fd8763039e 0x135c2538520952f)))) (q (q (q (w 0x13f44bb850303ca 0x5e40e28a970ece 0x16e43f3886b0f66 0x63c27b85b50b6e) (w 0x149c22f86dd0ebe 0x118c307858d0eca 0x135e391824f03f6 0x17024bbca7f097d)) (q (w 0x139428684a50602 0x25dc26285310a6a 0x16ec3e3886b1136 0x28ea4bbc5b50b6e) (w 0x25dc27b417182e2 0x1c8c12784d70dea 0x1d8c22f875f0e6e 0x7ec231860d0eca))) (q (q (w 0x124c24d852089af 0x12fc0a98195023a 0x1f1c0fd876308be 0x25de2dc87b30b6a) (w 0x13140d786150a61 0x183c36e875f12ee 0x298c37a81fb08c6 0x117c3b2852709ae)) (q (w 0x16ec44d85b710d6 0x96c24d84bc92ef 0x47c08e89a90926 0x13f438681c50406) (w 0x1cdc2818a41077a 0x7ec3b186dd0ebe 0x149c26b8a630dea 0x25dc25ec45f0eca))))) (q (q (q (q (w 0x6624bbc5b510ae 0x148218ac195062a 0x164c3d9883f097a 0x129c516811d062a) (w 0x95c12d8557027a 0x298c37a897704fe 0x1b743af84d70452 0x1d94293876308be)) (q (w 0x7ec231860f0b1a 0x10462088a86862b 0x77c0a981151475 0x45627e81c5045e) (w 0x1c340e2811f0a21 0x23cc41844bd89fa 0x6dc0dd85071352 0x118c30786dd0ebe))) (q (q (w 0x16dc435831503f6 0x1bd226bc5b90f66 0xc54479ca630366 0x1c8c22f85270eca) (w 0x208c38644d789ae 0x5e40688493038a 0x194c437855f025a 0x12fc290815302d6)) (q (w 0x1d8c22f84c509be 0x183c2c687650a4e 0x79437a81fb08c6 0x5e40e3870c825b) (w 0x198c24d855f0bf6 0x26a4096883104fa 0x1d7c20c81b70a0e 0x149c3b1845f0dba)))) (q (q (q (w 0x135c127858d0eca 0x7ec231860f062a 0x4b618a81b30dea 0x117c09688f30e45) (w 0x4b618a87650a4e 0xc041b885051325 0x24c429884e5059e 0x7ec3af8737098e)) (q (w 0x16ec44d85b710d6 0x143c338416b825a 0x6ec29881798a0a 0x5ac167c4c7036e) (w 0x21ac0fd86dd0ebe 0x13920b5c12d0b6e 0x117c2638315942a 0x163609c8a1689af))) (q (q (w 0xbf41b684a50b99 0x141425985230a42 0x208423281531056 0x6cc28386f50c1e) (w 0x95c26384d70352 0x21ac3d9889b02d6 0x16dc2dc85bb1142 0x1b743af87370b6a)) (q (w 0x5ae09681fb0ec6 0xcfc207467189ee 0x28b44a781a0881f 0x71c283860e9047) (w 0x1c344d9851108ca 0x27cc411811d026e 0x6cc37a82cf0cc6 0x1b743af86710352)))))) (q (q (q (q (q (w 0x12ac0fd876308be 0x19c6391824f025a 0x4c2479c16b04fd 0x4c609b8a2d021e) (w 0x253e103807312e5 0x9f424d8493023a 0x198c4f981310e1a 0xb3c37a868302f2)) (q (w 0x6cc0de81bb036e 0x1d7c2a384c711e6 0x1d8c22f86dd0ec2 0x4b4338852703f6) (w 0x23ce40588dc859f 0x1d7c0bc84a70c51 0xb3c12d85270dba 0x25de09684c703f6))) (q (q (w 0x17b410380910785 0x17ec2ab811d0e1a 0x126c25284a70926 0x1d7c291852106da) (w 0x7ec3b1845f0dba 0x135c29786310f66 0x149c2a3844b098e 0x96c3b1828512ee)) (q (w 0x7ec09682cf04ae 0x25821e1c85702d6 0x10cc21082a3056a 0xeb4248845d085e) (w 0x1ecc27285230936 0xf0c330865f1136 0x131c29385470fae 0x1d8c14280dd12ee)))) (q (q (q (w 0x974360876108be 0x5ac0fd812d059e 0x148c31b852e8787 0x3741e186490cb2) (w 0x5ac2a38977050a 0xf0e09684c70a4e 0x29041de84bd02f1 0x117c36e875f0a06)) (q (w 0x148a0bcc52703f6 0x149c2a380dd11a2 0x215c0bc852f07fe 0x1ecc26383c30dea) (w 0xb3c12d84d70c62 0x7ec3b1812d0ce2 0xc520b5c16b050a 0x5ac33081799136))) (q (q (w 0x131c0fd876308be 0x18b426b416b825a 0x7ec096876302d6 0x5ae022866a825b) (w 0x1a0a12dc6371055 0x6cc0de86f502d6 0x97436085270a8e 0x4b6167812d0ce2)) (q (w 0x28b40a6814f11e5 0x117c167c5fb026e 0x2a0218ac1fb0ec6 0xf0e3b483bd8a8a) (w 0xa142da842f825a 0x1da42a2875d0696 0x4a42884433825a 0x71c14085b510ae))))) (q (q (q (q (w 0x10cc0dd85070492 0x1d7c231860f0b06 0xd2c0c781fb0dba 0xc5438685450eba) (w 0x182a0e3c12d0ed2 0x92408e85071366 0x16d40d482811046 0x21343eb85ff107e)) (q (w 0xc5438681c70956 0x117c36e875f0696 0x1d7400281fb0ec6 0x1c8c09687690a8a) (w 0xa0c40e84d0838f 0x15143ae842f0b6a 0x1da40e386f50366 0x129c19d4315825a))) (q (q (w 0xc5412582490aae 0x1b743af84630c1e 0x1bd40d9872303f6 0x1d2218ac12d038e) (w 0x47424c83350586 0x5742a18597032a 0x71c37a81b3062a 0x7ec3b1845f0e46)) (q (w 0x1da42a2875d000a 0x16d453b41c7825a 0x15143ae81c7085e 0x4a218ac12d0ed2) (w 0x10ce288833b8afe 0x7a427584bd8aa2 0x6cc0db8a8d0a42 0x150c4f984e30376)))) (q (q (q (w 0x12b400286dd0ebe 0x16d454886490e1a 0x7ec3b18131085e 0x15143ae876108be) (w 0xc540d986f5038e 0x28b2096c12d0ed2 0x12620a4c4930292 0x28b40a781c78186)) (q (w 0x4c437a43158926 0x117c3b08a1904e2 0x9b439181fb0ec6 0x2414258412d825a) (w 0x71408e8a948263 0x1f9c3d1822f0912 0x7ee25f8153025a 0x7ec217c5b504fd))) (q (q (w 0x2a2c1678763093a 0x12b62938a630e46 0x127425684c50c51 0x12b629382cf0ec6) (w 0xb741ff83f50eb5 0x2684415834707c6 0x2284454886b0846 0x2904316862f0ff2)) (q (w 0x131c07f84e50ece 0x4b429384ad0eca 0xf8e1678763093a 0x151400289070eb9) (w 0xf8e1f184ad8ed2 0x1c8c28181151481 0x12fc0a980d0822b 0x129c262836d04c6))))))) (q (q (q (q (q (q (w 0x14c42998523094a 0x21ac3d981150a42 0x16d42db85b90fce 0x298c545872304fe) (w 0x149c38686dd0e6e 0x56428682e081a3 0xc14298883109ca 0x2284435889b0962)) (q (w 0x1f7c2da85b70b76 0xb86263824f09ee 0x143418b84a50ba5 0x139401483df05fa) (w 0x268425889310a62 0x22843eb886b1136 0x9fc2da85b70b76 0x2bc1214305898e))) (q (q (w 0xc5e45084b102a6 0x12743b181390925 0xc5c31684e50936 0xc14123825d0d82) (w 0x1d9426382e10e46 0x1b743af873701a2 0x3461f184ad025a 0x148429282cb0191)) (q (w 0x1d8c24e85ef0242 0x9fc2dc87b3062a 0x47409686dd0e6e 0x131425f8153032a) (w 0xc521efc7a30f8e 0x248c3b183158276 0x9fc37a85bb1136 0xf7e21786f507be)))) (q (q (q (w 0x1bd418a84d30ec5 0x3d450e431587be 0x34418a43df815e 0x149416680c8862b) (w 0x1d8c4e9849b0a42 0x54c0ca8125023e 0x1b7439b84c5097e 0x16e43d9870d0dea)) (q (w 0x139450a876287c7 0x226c1f184ad9246 0x1b021f1c6f50b76 0x97439184d187be) (w 0xf8c13f84f709a7 0x14ac27243e38f8e 0x274c3b144d78a42 0x9fc26b849b093a))) (q (q (w 0xf8c2da862d0c92 0x3443b283150a8e 0xc5c36043158a4e 0x12b21f1c24704ba) (w 0x97436083170c5a 0xb841828723048e 0x4b436e875f0e6e 0xc5426380d10dea)) (q (w 0xc5e15e82a2862b 0xa12256c3150785 0x14ec40b44eb8a76 0x34437a84ad0b6a) (w 0xc543b485450eba 0xc56027880c81a3 0x1243d384bb064d 0x502256c3430d06))))) (q (q (q (q (w 0x12ee298852106d2 0x16e443587b31362 0x13c40e5827f0b6e 0x11a43b38a4109de) (w 0x93c09686dd0e6e 0x22b43a4453b8ed2 0x160e2f782a50636 0x1f5c29d85d38ec6)) (q (w 0x14ee45487a3025a 0x25841a381c5133d 0x290418a84ef09e2 0x4b423481370ece) (w 0x257c069880c862b 0x77424487fd023a 0xc543b1846d093a 0x22a43d1812d0fae))) (q (q (w 0x1d941de853b0e46 0x290443040d38dea 0x11a42e943158ece 0x4b43eb83150a77) (w 0x1c3445487a301a2 0x1ecc25d85328ba7 0x9fc2db85b910d6 0x7140e4823f048e)) (q (w 0x1d9c52084ef09e2 0x1da409686dd0e6e 0x134612e84d08977 0x4b43eb853b0975) (w 0x1c8c0b788a90f46 0xef438680d10ba6 0x1d9406886f501a6 0x1d24199829481a7)))) (q (q (q (w 0x1d6c1a987ff0bc6 0x133c1ff83dd06d2 0x16dc43585310a66 0x9fc1a3875f0e6e) (w 0x290427784f100ce 0x1f5c454812d0ece 0x14ca14ac769049e 0x324480851f06da)) (q (w 0x248c26782c90636 0x16ec43587b31136 0x1d7c39b85b70b72 0x48413f849d0dba) (w 0x1d8c24e85ef0912 0x93c14a82c988d2 0x1f5c3b487a3025a 0xf741b48928852b))) (q (q (w 0x129426e852f0602 0x16e443587b30a42 0x12033c0670b6e 0x19c13f431b89a2) (w 0x1d9c52084ef09e2 0xc6c096875f0e6e 0xc6c16487690e46 0x4b43eb82950e46)) (q (w 0x3443b488a90f46 0x19e3b280d3077a 0x34e19a84ad0e91 0xb8418283e30e45) (w 0x4b436e875f0e6e 0x19e1e18067098e 0x1da403385b509ed 0xb26547875c852b)))))) (q (q (q (q (q (w 0xeb422e83ff1395 0x148c18d80dd09ba 0x290413f82850a42 0x16d406884690592) (w 0x1c8c3b480670c92 0x10ba068c765052a 0x127432484d700ce 0x3443b180670c5a)) (q (w 0x16d427540d18ed2 0x19e2a2875d00ce 0x93c26940d181a2 0x1cdc3b48547060a) (w 0x19c068812d0ebe 0x346024855480cf 0xa56391816f0346 0x20ec45484df0fe9))) (q (q (w 0x1da4096870d062a 0x1922164ca410ece 0x9f429084c503f6 0x1d8c24e81fb8ed2) (w 0x1bd452082c9059e 0x1da412780670366 0xc1602280d685c3 0xc6e06e8315813e)) (q (w 0x13f42a881c50865 0x20fc29085030a1e 0x131440d43538f66 0x45418d85310466) (w 0x16e42d5865f0502 0x1bd436e875f06a6 0x120c3b48723049e 0x20fc28843538e1a)))) (q (q (q (w 0x45427e85ab038a 0x1da4391824f0a06 0x27cc4a741158e1a 0x47408a85310cc6) (w 0xd4c24d84df0926 0x6ec0db82cf0e1a 0x6f434181b30dea 0x1da4127854700ce)) (q (w 0x12221a9c72305c2 0x16b43f68127824e 0x7142c4857f02ca 0x143c27e85750aa2) (w 0x49a0b2c49d0a06 0x5940fd4127893a 0x4b436e875f03fe 0x19c0d981bb036e))) (q (q (w 0x1d941708769049e 0x4742b34165893a 0x8ca08ac11503f7 0x157c0a982810636) (w 0x131432984bf0b7e 0x59408a827d0a42 0xb841a98763093a 0x1a0c0d986f50352)) (q (w 0x93c3b28067037a 0x159a08ac7690e46 0x43f44165826e 0x157c0f881d500c6) (w 0x16242bf81270c36 0x1bd40d485750aa2 0x6ec12781bd0d06 0x4b403381b70366))))) (q (q (q (q (w 0x8ca000c75f0dba 0x122418d811d14e2 0x16fc2af87a30502 0x143c29086530c92) (w 0x1bd40d4812d0002 0x19c0de86830366 0x11b4273849d049e 0x6a40ff81650ec6)) (q (w 0x6f434181b30dea 0x4543b4872300ce 0x17a418085cc8003 0x143c28682cb0a0e) (w 0x1ecc2f785210a4a 0x21343f685bf10d6 0x93c53d8543138a 0x1e8c2c14063893a))) (q (q (w 0x19a093c12d0b6a 0x7ec244416589c2 0x240a0eac49d025a 0x21ac32485350c6e) (w 0x5940ea86130f46 0x6a4093828101ba 0x6f434181b30dea 0x1d8c031824f0a8e)) (q (w 0x4543b282c908d2 0x19c3b487230002 0x1cdc3af86dd025a 0x6cc37a81a914ae) (w 0x1542000c76500ce 0xa044d982490676 0x18e2a185bf13e6 0x1ecc08ac4e31519)))) (q (q (q (w 0x149c2a1884d0b7e 0x120c167870d00c6 0x1437a875d0696 0x6cc0dd80010a8a) (w 0x1d7c36e8067036e 0x47406881a4824f 0x4b44ee87ed0912 0x140de86830352)) (q (w 0x1bd400085450eba 0x1d8c24e80670366 0x1c32093c12701a3 0x1b743af806301a6) (w 0x1bd41a581bb036e 0x1d9c24180670366 0x1d7409380d108d2 0x1d940008545000a))) (q (q (w 0x42a2875d052a 0x1a0c0d986f50352 0x63b28067037a 0x2292031c5070421) (w 0x19c0d986f50352 0x54c27084b081a3 0x4b44ee890f1042 0x151400281a90002)) (q (w 0x152c32440d38ed2 0x29040d1852102a6 0x149c26380ff008a 0x6cc37a81a9025a) (w 0x403381bd0d06 0x34c0688763093a 0x34603381b30dea 0x1ebc2e683330e91))))))))) (q (q (q (q (q (q (q (q (w 0xb7417e850706e2 0x268441885350a62 0x29ec4e2890f10d6 0x4b436e875f0e6e) (w 0x6f434181b30dea 0x93c00084c700ce 0x244404f897481a7 0x34c02281a302a6)) (q (w 0x149c263824f0a8e 0x6cc37a81a9025a 0x403381bd0d06 0x1b743af811481a7) (w 0x12ac068846f09ce 0x6cc37a875d0696 0x1ecc2a185bf00ce 0x1da42a28005109a))) (q (q (w 0x68a000c00101a6 0x1bd40d480450566 0x19c0de86830366 0x6000872301a2) (w 0x1822033c90f0961 0x4d40d240d1809e 0x257a07fc04f01a7 0x444af4115810e)) (q (w 0x4b6043812790fa 0x1bd450c80871249 0x21f20b2c00104e2 0x1bd411e81d58096) (w 0x1c8c50c816504e2 0x28e20f8c00104da 0x7c4a241fb90ce 0x7c40fd8a551472)))) (q (q (q (w 0x286413886f502ca 0x413687230ec2 0x131c0338a7a8003 0x7c604f887e82cb) (w 0xd7a0fdc05111f5 0x1842108c50106ee 0xaf214ac86b1106 0x9b448c42c988d2)) (q (w 0xbf6178818685c3 0x15aa18dc1b309ed 0x25b21a5c26d02ba 0x144c18b43538996) (w 0x8d4109431788d2 0xda60ae822e846b 0x14521b8c46109e9 0x135418b437783b2))) (q (q (w 0x14941b784da862f 0x237c11943bd8a42 0x1b421e1c15d104a 0x6921eec6cf0a0a) (w 0xa341cd43e3809e 0x16c412f44338512 0x12b612e86be84bf 0x1d6225dc3350ea9)) (q (w 0x9c434c44d1866a 0x13560d987ac89a7 0x1be2275c1250b29 0x9c444e44ef84e2) (w 0x1014342453b870a 0x1942a4454b8d26 0xec18c83e907ca 0x11e423a851e80cb))))) (q (q (q (q (w 0x26603880988633 0x26421f2c1b3122d 0x6cc2ff455584ca 0x160e0e782aa8ad7) (w 0x2ae2a785690155 0x153e07380ed0ce9 0x28922b4c8bd0a21 0xab42464589824a)) (q (w 0x16ae26387548b2b 0x13d22d6c3b10d81 0x19ba2d8c1cf069a 0x2a42a945d381ce) (w 0x17b623483828bc7 0x182e15684610c75 0xfea2f1c0a70bc5 0x60408d43fb87fe))) (q (q (w 0x18460928a228303 0x25b2314c7fb0e59 0xefc350462f88c2 0x46a31dc3350c63) (w 0x1a2c08d46618eda 0x19be1df869c8cd7 0x1ab231dc63b08a9 0x16ac29a46718766)) (q (w 0xcd43a946838eb2 0x1c36007895e8dbb 0x1d7e399815d0f35 0x18ba3b2c0190bd5) (w 0x1a44349867d098e 0x11f4248462f8d1e 0x180e30187248ed3 0x1ebe4c8846b148d)))) (q (q (q (w 0x23fa3efc3430d15 0x1a4c34787e9898e 0x206e364811a8feb 0x283240ec13b0159) (w 0x22c06c4823810e 0x13e424a4831807e 0x20ee1ae87b0892b 0x291217bc30705ed)) (q (w 0x9b411943078116 0x8be136822e8467 0xf0a412c26d1049 0x9c411243c384da) (w 0x58e0838162844b 0x13aa18bc481062d 0x9dc2b544eb84ee 0x8de13682368ad7))) (q (q (w 0x17fa42bc27711ed 0x4244aa45ff84de 0x21861368a1a8213 0x19210fc43d043d) (w 0x37c0154065888a 0x37e23484fa8057 0x205a21ec26d14d9 0x11144ad44fb84e2)) (q (w 0xda61368368902f 0x1f422aec2710ab9 0x233a433c753019e 0x170a44ec08b016a) (w 0x131c3be45c38116 0x22f64ef8722914b 0xe644ed82ad0edd 0x10ce2198736919f)))))) (q (q (q (q (q (w 0x234651885051479 0x1c8e39183b10e4d 0x237e3b183b70d59 0x28e2479c5050d65) (w 0x127453a48f7812a 0xd02482ca4d0a42 0x86c362433d867a 0x24dc4a089fa8437)) (q (w 0x16843d8434186ba 0x241e2cb88248b43 0x125616b84950431 0x1dba488c40d0e95) (w 0xec4539491791fe 0x1ac0f5491990de 0x170e04a85c29253 0x6524a7c1690235))) (q (q (w 0x3ac34e49558366 0x25de02289ac92b7 0xa0a4c8c7a313a9 0x2a241de458f8b1e) (w 0x267e0788a349327 0x8924d4c2ad0ead 0xdc22eec2710bba 0x26a43ca4371869a)) (q (w 0x19ca4d4c9db0732 0x232a4d6c0ed01d6 0x3ec41148cb8a82 0x38c00049d5800a) (w 0x2dc07a80d893b7 0x7141b44a0d800a 0x4742da82190fce 0x5742a0858f0506)))) (q (q (q (w 0x71418589348507 0x3940cd88cb0d42 0x1afc3908753049a 0x140008447037a) (w 0xc2e4ea8967010e 0x1afc39080e51199 0x7141b4c001088e 0x2c4185813b0432)) (q (w 0x27544b38087013e 0x154c53387588617 0x2840aa813d0a8a 0xda43198227004e) (w 0x7140ec81b10a32 0x17ac4b483b7049a 0x12c35086bf0432 0x3d401b8a2b0022))) (q (q (w 0x35406d80dd01f2 0x1cd439086db0616 0x150400084470e9e 0x27544b38087000a) (w 0x54c4d186fa804f 0x6c42da87c7032e 0x23144a28969044a 0x3d401b8a2b0096)) (q (w 0x35406d80dd01f2 0x142a08027016a 0x9e4ea8967010e 0x128c29283890915) (w 0x5542a9832b021a 0x1e8c3d9823302b6 0x16e40e581d30fce 0x6c442e88cb0b6a))))) (q (q (q (q (w 0x8ca050c0e5049a 0x1aba0e9c85d106e 0x1a52119c7930336 0xa0c447824d0336) (w 0xc2e0cd869c8507 0x261c11982830e5a 0x36c05a8001126a 0x27a40514283800a)) (q (w 0x275447d81770506 0x2d447a80f501ba 0x21c013804d01b6 0x18742f54177800a) (w 0x13406d80b502ee 0x70a0bbc087004e 0x28e40d288ab0296 0x36c05a89d5026a))) (q (q (w 0x5da141c087009a 0x9e013828306ca 0x1ac20bbc19b0d65 0x1aa433986950142) (w 0xc2c0cd869f0d2e 0x223c0ae81d28143 0x284396868d0d96 0x1bfc0cd86988143)) (q (w 0x2863d082330142 0x74e1c383890c71 0x1a41e2854506f1 0x9c00288a303e6) (w 0x34609a80d083e7 0x27ec1d48357117d 0x253a119c0051282 0xa0e0d281a70296)))) (q (q (q (w 0x250c02683a50b31 0xc2e013808d0582 0x12c2f580b50b31 0xc72195c08d026a) (w 0x9c04680050356 0x2d42ad80da863b 0xc7449e4369800a 0x9c04683690bd6)) (q (w 0x26ba0f9c46b03e6 0x22444d7431d84ba 0x12621c3c7030e0a 0x1794162835d08de) (w 0x7ce01381f30276 0xd7449b88990465 0xbbc26c43a5800a 0x275418588388947))) (q (q (w 0x66401c81728ab7 0x1f1c1c388670a46 0xa142dc87b30b6a 0xeb406e87a10a82) (w 0x6ac1d4811d01b2 0x2d405887650bd6 0x156c11983cd0a8a 0x144ea830b0656)) (q (w 0x9c04681f3074a 0x85453281e28357 0xe0416b8111021e 0xb1424b83c908fa) (w 0xe940d5813b0c6a 0x14013808d03e6 0x22fa0d5c9db004f 0x25044fd83a906b2))))))) (q (q (q (q (q (q (w 0x14544e641e3800a 0x774187895f128a 0x19342cc8a0d134a 0x9c00282c1009a) (w 0x16620f9c1ab011a 0x2340138215941a 0x20d43ba42d78356 0x20d43ac430b8ee2)) (q (w 0xc2e18584450eaa 0xcae3b784450ea5 0x4c1d483ad0615 0xe1c1878214870f) (w 0x1405181b30306 0xcac23581ab011a 0x257c10a4387804e 0x7cc1c381350096))) (q (q (w 0x23401381e3052e 0x250a0f9c46b0356 0x148210ac8c106c6 0x1fd424e8339019e) (w 0x16ec3d9889b0a8a 0x36406e82850b72 0x85419580050a82 0x1e8401381ab011a)) (q (w 0x67c08d438793aa 0x287c4a281d7047a 0x24d416b83871472 0x140f988fd0b32) (w 0x67e0d5808d004e 0x13410a89b905ad 0x11ac0cf848112a6 0x67e0d5808d004e)))) (q (q (q (w 0x257c3d2801905a5 0x23406c82d701ba 0x15140b841d78356 0x86432684f9128a) (w 0x4400987b112be 0x1405181d71456 0x6ac04681e3052e 0x12c4af82d682e3)) (q (w 0x27fc1958171026a 0x6ac046802703c6 0x12c16b4171833e 0x45c23f89b9146e) (w 0x67c0b8847b0902 0x226c47c88fe82e3 0x1e8411e82850b76 0x227406e83d90432))) (q (q (w 0x166406c89d505ae 0x11b410a88fd0656 0x9c2a0819f02e2 0x1a120b8c1ab011a) (w 0x1114128419f888a 0x125440e41d7819e 0xd8c162813b011a 0x9c0028635078a)) (q (w 0x9e0d581710bca 0x5c61e285bd04d1 0x18b432484d704fd 0x6ae30d87a30b7e) (w 0x275a0f9c4c70ab9 0x108c28f82a5068e 0x1e8c45487b30bde 0x127423086590cbe))))) (q (q (q (q (w 0x1e44525882b04a3 0xb4e3c2878d0f12 0x1e3452582510a5d 0x1f92128c791098e) (w 0x292c23086571002 0x1a8216bc78d0f12 0x111c35043638336 0x111c1b18752870f)) (q (w 0x122c0e6890286c7 0x1ecc2da87a3093a 0xc7435f41cd8b72 0x422387570eb2) (w 0x142a080dd01ea 0xe941db8000874b 0x1407c8001070e 0x1dd42228758870f))) (q (q (w 0x108e3b48a0e874b 0x18342ea8465055d 0x1a0c20b833d0b36 0x129428688a110d6) (w 0x20cc28c85b50b6e 0x9740de87bf135e 0x1a8435f8967076e 0x37407c80f501f6)) (q (w 0x25841ed80050a82 0x16ac4b287350e9e 0x2012157c4470eb2 0x257220bc39d08de) (w 0x111437b448b888a 0x67c34044958de6 0x1afc22286c2833f 0xd462a083508a2b)))) (q (q (q (w 0x14c228fc5411401 0x13ca2adc541116a 0x148c49b8649068e 0x13ce00283ad1282) (w 0xe9c454834711ad 0x147c14080730b6a 0x93c279845d01ba 0x14140028541039e)) (q (w 0x147e175894089e7 0xfd22aec12507e1 0xbb44a043f58c9e 0x4424b458f9012) (w 0x9a44a384248b37 0x6ac24442f985f2 0x12742a081250366 0x16f61e487ba8b77))) (q (q (w 0x1e54365831d0f2d 0x33c19c8172863b 0xe940eb86548bab 0x122c48846338a82) (w 0x2d450e46358a6a 0x222c12e87330c73 0x15042ea85188c9f 0x195e07286728cab)) (q (w 0x197e327865501c2 0x20ba340c2c50921 0x141e583ad0cbe 0x3541cf89888d07) (w 0x25021cfc6830162 0xe7e002839f1072 0x149418e849b0d01 0xa042dc87b31206)))))) (q (q (q (q (q (w 0x27441cf46838a82 0x2c42d08536873f 0xd7444c837b016a 0x27440cf439f873e) (w 0x14de32985bf1226 0x224162859b01b1 0x1ecc292849b0b37 0xc2c2dc832b0b43)) (q (w 0xeb40cf81bd1226 0x15141e5895908b6 0x116c1cf89d1000a 0xc2185c0050a8a) (w 0xc62608311030a 0x1b441ee83510d75 0x16e42d0846c830b 0x61432782810d06))) (q (q (w 0x1a520c2c3ad0a82 0x2c432f867501d2 0x6144e88005079a 0xf341ae80b50162) (w 0x141e583ad126e 0x27c477872a830b 0x287404483690ca6 0x29342c881530a46)) (q (w 0x120408b80691476 0x250408c847b0226 0x4042a283ad030a 0xc2c002845b004e) (w 0x126c2cd832a830b 0x14dc1d685251206 0xf2c0c2895908b6 0x11143b84185800a)))) (q (q (q (w 0xc462d584c70617 0x1952185c30b0ea9 0x1407d80dd04ba 0xd4600280fb14a2) (w 0x131c23188430f31 0x21c42ad857b0bbe 0xda623a851d093a 0xe7e2908505149d)) (q (w 0x131c267874306d1 0x1ecc1cf851d0ab6 0x9742da85b91152 0xf6c1c285411332) (w 0xd441dd83c114a2 0xd4600280fb01ba 0x131c12e85050ab5 0x1abc35986b106d3))) (q (q (w 0x1407c80dd06a2 0x33606683f686a3 0x20bc1a8835d12f6 0x1422e80f501f6) (w 0xfbc06a4351830a 0x384355807f0fde 0x97452588b701ba 0x12043c886c900d2)) (q (w 0x106c21082a308f6 0x15041a883ff083a 0x142a28185000a 0x3742ea855a86a3) (w 0xc21cfc00501f6 0x3341d3403185de 0x11f43408904819b 0x46423d8113022e))))) (q (q (q (q (w 0xe7c26280310546 0x9744cc85b90f66 0x3ec07a80dd0a82 0x1422e80cd06ae) (w 0x1aea018c18506a2 0xa8c27983cd016a 0x40401886c90d9e 0x3341ab80f5004e)) (q (w 0x6141a8800508ba 0x2d442487328063 0x1b4415183cd013e 0x40401887910f3a) (w 0xd5c07a80dd004e 0xd44002845d019a 0x1174066835d030a 0x1a2a018c185000a))) (q (q (w 0x38407286ab10f2 0x1b24525825d116e 0x228c15185410f22 0xffc20e841b0842) (w 0x60c0c280050062 0x98c0e489288063 0x129c39c86df0ee6 0x14841dd83c1081a)) (q (w 0x9740eb86330a66 0x16e43d985b710d6 0x9c4ab85411332 0x11a432140cd874a) (w 0xcac1bc81eb06a3 0x50424e81e500d6 0x14a439c86df0a42 0x1ae1d2840d082a)))) (q (q (q (w 0x1ef408e885b0655 0x7423383810286 0xcf4131860d027a 0x1b6c0a085250782) (w 0x6f401389570e6a 0xc4426384770f66 0xce4287850d09ce 0xa742f6832a827b)) (q (w 0x14cc290806b093a 0x131418880cd027a 0x1e8c43587b30c6a 0x26642da85b70b72) (w 0x14544ac819f04ba 0x37407a80f901f6 0xe94002854108ba 0x1ae01881850306))) (q (q (w 0x28c066c07f12ed 0x3940d98959033e 0x16fc4cc827f01c2 0x150412e89310cc6) (w 0x25dc24a413d800a 0x25640cf81b300fe 0x16fc07080e504fe 0x24c40eb8663116e)) (q (w 0xffc2a0830b027a 0x1ac1a2851504ba 0x254c0c183a5000a 0x2dc50e413d8062) (w 0xa8c051830d10f6 0xcac1ac89470b76 0xbe422f846913f6 0xe94013895708b2)))))))) (q (q (q (q (q (q (w 0x1ac1a281850306 0x4f4002803112a6 0x1fbc1ba80d48147 0x3844ac813d80fe) (w 0x28c0eb88b701ba 0xffc1a2851504ba 0x254c0c183a500d6 0x142a081850062)) (q (w 0xa741ad89968063 0x28e0de819a80d7 0x3ec15786a112ce 0x111c00280dd01f2) (w 0xdc44583c2830b 0x3644b487a10e42 0x171404f80b50162 0xf5450e887900f6))) (q (q (w 0x187c4b2818508ba 0x111c002896112c6 0x187c03580310002 0xc44b0800512c6) (w 0xd8c281835080d7 0xedc0de851911d6 0x1a844b3825d00ee 0x3d407c80fb0d7e)) (q (w 0x111c002854101ba 0x1e9423487528337 0x259c4b484d901ca 0xbbc05a88790b8a) (w 0x258c15183d5079a 0x7961d68961000a 0x71403b82bb0e41 0xfdc27f86a1016a)))) (q (q (q (w 0x7941ad83cf06fa 0x258400289630c3e 0x2c450e41e5888e 0x11740f286bf03d7) (w 0x408084470336 0x258c30f802700d6 0x149c0188961000a 0x4223875880d7)) (q (w 0x14035854503cb 0xedc350406b8062 0x37407c8519055f 0x2d41208247143a) (w 0xc7c2cf8721038a 0x111c3ab80cf0eb2 0x1ac2a280010202 0x142a0803112c2))) (q (q (w 0x15843464031804e 0x384074867480d7 0x157403981cc819f 0x1e642b08772839b) (w 0xaee1ee850502e6 0x1b2c263849d118d 0xaec45b825d0d9a 0x1ac36542ef8a82)) (q (w 0x13ea035c76f0f2e 0x40409281b3039a 0x103417741cd804e 0x16fc3df867485df) (w 0x148413e865304ba 0x16d213ec4c70576 0x118448988ad1322 0x1e7435986930e0a))))) (q (q (q (q (w 0x1ac24e81cd04fa 0x1dc2035c0050a8a 0x1ac366879b05de 0x1eea035c0050a8a) (w 0x736002803108b6 0xd94235817111e9 0x142a280310f76 0x33c0354171839a)) (q (w 0x35c17b832684fb 0xaec023827c8577 0x11741a2813d036a 0x1401887f1039a) (w 0x1a5209ec17108de 0x9f403582ef8cae 0x148c468852480d7 0x1ab213ec0050a8a))) (q (q (w 0xbde35786b3106a 0x244c346862f0cf1 0x1e8403583df05ee 0x362035c0050a8a) (w 0x228403542f79422 0x9f432986490b7e 0xbdc023846f0fe2 0x4f41d683cb115e)) (q (w 0x734002803102e2 0x1eec1ce889880d7 0xb4c31b82d6827b 0x271c41685b3027a) (w 0x734035829f0f22 0x1ae01880050a8a 0xe843cf80c50069 0x1407d80470652)))) (q (q (q (w 0x1ac2c787ba818b 0x244a035c0050062 0x240c34586530b7e 0xa7c35589c7018a) (w 0xeb41e5806b022e 0x1ae01880050f76 0x212a062c7bb0061 0x292c324836d08c2)) (q (w 0x241412882d70f1a 0x19a403488ed136e 0xa7c23e89c70f22 0x11ec0898481022e) (w 0xf6c22485870232 0xe14002844b0626 0x31428f83f4827b 0x1ac2a2813d0c3e))) (q (q (w 0x50a035c031000a 0xfe200ec01d0246 0xd9423540c59216 0x25fc05a838e8247) (w 0x28209ec02706b6 0x36c04f80b50c12 0x13419480170032 0xa8c091813d06ca)) (q (w 0x3ec06282f105d6 0x187c06e80f501f2 0x1ac00080e3000a 0x28601889510062) (w 0x236209ec3650061 0x50e44c83f3009a 0x292c16b846103a5 0x202424e81430f1a)))))) (q (q (q (q (w 0x19a43c4813d0f0a 0x28423d829f0f22 0x1ac2a2800101c6 0x1282018c0050062) (w 0x258400283c90572 0x2240f1406b8062 0x322050c29b052e 0x1b6c2908635003a)) (q (w 0x122c43587b30e6a 0x9740de85b70b72 0x14544ac819f1332 0x37407a80f901f6) (w 0x9c4ab80050a82 0x1094188401d893a 0x2840eb846d118e 0x7422e83ff05e6))) (q (q (w 0xe94035832b093a 0xf2416382970a8a 0x76002803112c2 0xc400285bd0001) (w 0x8ca00ec01d01c6 0x7414d82970112 0x614000406b8062 0x40cd81008143)) (q (w 0x111c35f40e3804e 0x38c050413d8d82 0x1ac1c3806b03ca 0x17144b440a18306) (w 0x9fc07081b3036a 0x24c433185bf0502 0xffc210813d0c9e 0x25940f280050a82)))) (q (q (q (w 0x38e050801d00d6 0x6f41f8862306c5 0x111c350807701d2 0x16c0c580348287) (w 0x287401f80b100b2 0xb64168814312ce 0xdfc000810107a2 0x14071803588ba)) (q (w 0x740188297004e 0x149202cc0a100d6 0x21ac3d985350282 0x143428785b70b72) (w 0xedc07085191332 0x47416440e38a82 0x119c2f783f10ea6 0x149430683890716))) (q (q (w 0x3240a085c10376 0x21ac3d98535099e 0x16e4286850f0f46 0x266445b85b50b6e) (w 0x12ac27382c70a82 0x111c36d87350e9e 0x50643c89668193 0x38c0da80c901ca)) (q (w 0x40422387350db6 0x108409e864f0002 0xc4013800507fe 0x16403581e50142) (w 0x9c0028035003a 0x1ac00e8031052e 0x358142 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(2,1835103),(13,108863933505672),(14,1785951),(15,12416393279),(19,1499231),(21,386577386038278515699307387713842374189073),(22,13651113095330943262770),(24,1638495),(26,138554774241375),(49,247617327407579009581060595746),(50,7890714018136336792444254701240335),(51,1914089222441812010),(52,1099011914909573335),(53,1761375),(54,95663820357678),(64,113260167438364),(73,8486511180284925698087),(74,14429921343),(76,534854176828936409132123234454),(81,3800457168979671326737),(85,19949415999091713996111882),(86,12349530278),(97,109413756493990),(98,990912328437940385),(99,1135030266030686301),(102,118209245290641),(103,85771570913305),(104,1053956124741918895),(105,100617126535310),(111,1099011915513651410),(126,76471531802160004332847150),(127,113811735838895),(128,1490998),(132,247607957310063223078939590666),(134,14905419600110310195234),(138,133603213631654),(145,15705333967),(147,1094477526070411414),(148,1324114368627277863),(150,133603213631642),(152,109414243783225349371682914),(158,963883580424708124),(160,963883580223381520),(164,1040455770481934478),(171,264949393987766175309473579026),(175,837748151007264784),(176,13355924648406880313355),(177,247606446115881703097323814922),(178,4612167957469895024682),(179,10994736881380184383498),(181,1013412732240896145),(182,1139539913509134509),(185,1135040156668960784),(187,623967723556233467732026589216),(188,1914156850392956976),(192,1026919682966642856),(195,1058470170803519662),(213,1616860992682573872),(214,102816485294234),(215,202317387653161),(218,121506236194840),(227,1040455771086053542),(234,12282355866),(240,1089973926376063130),(242,1135024767666978911),(245,14698152093),(247,1135011021960085660),(248,113811198754843),(249,563008784205996064),(250,102816753819818),(253,129207314800815),(261,12416606375),(262,932346839973650586),(263,101167352135855),(264,1094498968896454834),(266,1089990971021189270),(269,1008892088639234076),(270,6862913961276924706833),(271,284755528881373903497283764246),(273,810743601982406719),(274,175925014822929),(278,1026942225773822109),(279,1414163272303001642),(280,111829918476942290041921591),(282,9298253512116161364118),(283,423370803921633306),(284,1695911),(290,120409074057386),(297,7895990143215137570841),(298,1441220604396478496),(300,1693479915943034934),(301,114856254618867608469725273),(303,2515266397298923014271456770277404),(305,309517956149306867213540851746),(308,1135040711928479954),(309,14429839514),(313,129207784546474),(314,102264245706810),(316,8966176092744169619654),(321,68915671633582329186009230),(330,8458366497383650343857979038072858),(340,1040451374918820039),(341,423371354281492506),(343,927825092095434830),(344,1468229558850879559),(345,8375664079363223412878),(349,1053963822732411022),(350,127008761258150),(359,127008761110703),(362,6899906536318566621334),(367,247615514129579598823826194466),(368,11585073225236054728730),(372,12175256455500821782538),(375,702645114417455128),(382,8670987648569691291822),(386,96218006110353),(387,118209782366271),(388,113262181089338),(391,1135040711928275127),(394,96218006036507),(395,76473598089726430331855014),(396,25233760344),(397,175930249535535),(398,623994928298123235143490977824),(399,4612203984617176784951),(400,15503999119),(402,118761685901462),(413,1751956333227474983),(416,8966176091094701007063),(421,3948026603128125538351),(425,13355924648405873582125),(426,3468402267056396288026),(434,1892559),(436,4612203991214783201309),(440,111829881547431942942285874),(441,113259898404881),(443,1139544311555612853),(445,8412701705241055789210),(448,15638003880),(449,8707921672962785788108),(455,1094498968359354550),(457,56524034363536096271450254),(478,13873626950668336824372),(483,15772377295),(486,1058469622188712090),(489,123159866687693),(491,8670992145571644792974),(492,8670987648019868377263),(494,1135040157474267164),(495,15101026461),(496,1666400589322141778),(497,113811266068646),(498,1950092726666346534),(502,113261912268854),(509,986403780672307293),(510,120410617364555),(515,240187873930720264126225162266),(519,15053106169082507141186),(520,122408351372412926619615298),(523,599233709697994210938191503560),(524,175930249535529),(527,123705259687960),(529,127008761389254),(531,127008760971415),(532,15503917271),(534,309517352055422027111600873532),(535,226503556562992),(536,1139536065151606984),(537,1540348726613663766),(540,138554371571884),(541,284755528844466903997535723546),(542,1396179110363324438),(543,15369617505),(544,206716575572072),(545,34760011924706101771681818),(550,51682952593440),(561,194620672491619),(562,194621209362531),(565,15705358563),(566,16242229475),(567,16242262243),(583,2941275),(592,14497276102),(593,8670987648569557074094),(596,16443400371),(598,927827293534535741),(603,102815075901590),(605,128656685744225),(606,51509653890049695051188111275354030114),(616,138552290541665),(617,95667712679960),(618,423372453860204576),(619,13873608936818911715376),(621,13724936101522781667380),(628,123159128227894),(629,3800452647788931833870),(631,123156980039743),(635,175930249535536),(637,21475221536),(643,1842027226665984034),(648,170427993702438),(651,1013405584474882064),(652,522465939447840800),(653,51681207746592),(662,175926021685289),(669,1008901980016009279),(670,247615514129579597174357114890),(673,28991799358),(676,1751936541212688394),(677,9298140877039728304144),(678,1769950939722170378),(679,85771571437601),(680,14315123789751604543522),(681,1823994135250616330),(682,9335147005211651268781),(683,15089887040847405711394),(684,3449191),(687,3547451),(689,8966176092744169758924),(691,96768768655505),(692,11437828105237896192038),(693,51680737878048),(694,3547421),(697,14499591230488700059682),(698,14647165183078376472610),(699,14794739135668052885538),(700,1058449279075868826),(701,3187043),(702,133606032556210),(703,3186983),(704,563001634427650090),(705,4243174508307478405146),(706,3186987),(708,108202698242195238399959087),(710,127008761307311),(714,13208332681419566997542),(715,3547439),(716,118209782169742),(718,126456051843135),(722,29319845736440270149648410),(723,11745362070),(724,1441185969578704925),(725,1053955570891857998),(726,963856088674541596),(727,13892845721),(728,111829881506892948957519927),(735,3547457),(736,14942313105852063088706),(737,118209782218815),(738,11745362073),(739,14942313108601580388418),(740,1053945129088696474),(741,114852565067372739238002739),(742,15052993570294320398402),(745,3579091722753446117405),(748,3481935),(749,3514703),(750,51680200884241),(752,10537353361),(753,14942272563558670942235),(754,127008023134391),(755,1089973376687399062),(756,63144820480371908858827137961649733666),(757,1089973376687325334),(759,196819494387782),(760,14698537165),(763,3514715),(765,1044962122311065775),(766,12282232974),(767,51680737886240),(769,8265123232005697019962),(770,3514721),(771,133602676686911),(772,1053944579131490446),(773,284758551601733291994249576486),(776,108203104088588605979025455),(778,15089999657227509891106),(779,133056410632375),(780,13892845710),(782,13892903054),(786,127000640020519),(787,12550668445),(788,1693479916211699770),(789,226503556464672),(792,927825092632322126),(796,14698373280),(797,106393072869246211692658720),(798,3449203),(803,15533252941954410799142),(805,819754099772031039),(806,1013428126947156118),(813,1044962122311000233),(814,123705595478158),(816,981883686357368922),(818,1441220604396527648),(819,9298253517067185127626),(821,810742502202146832),(822,139099898642478),(823,837753100084912186),(824,8486186877131357364311),(829,240188780772735502628699062304),(874,100066027626524),(878,126457662455905),(893,120409141239978),(894,1441220604195110944),(902,1094477526070509711),(905,31435871780646395079688230),(910,11208491150),(913,1008923976758140986),(943,9298212957725321977899),(975,896304296508899468),(977,3383655),(979,1040432130981970062),(980,1364647868610920486),(981,126458870440032),(982,423372453860212768),(983,623995230529722300724615241901),(985,3449209),(986,63778923020336),(987,101167351988377),(988,13893157015),(989,14497276111),(992,4280162592940142247998),(993,118761685827727),(994,1491007),(995,3383599),(996,12215238719),(997,1695942),(998,15034073232),(999,3088737),(1000,206715971493976),(1001,28723363902),(1002,27716730939),(1003,27716730942),(1004,57180913598526),(1005,3837314614587719729177),(1006,85771571290140),(1007,15369109601),(1008,3579091739248066805792),(1009,468430992001515558),(1012,1657393389530570800),(1013,63777983365182),(1014,3481959),(1016,127008761372879),(1017,522474187932762174),(1019,1666456664415027250),(1020,63778654502974),(1021,25233883239),(1022,1058448728716075162),(1023,1058466873409683663),(1025,127008023109834),(1026,1040456873416392902),(1027,1094495670428688586),(1029,11812593815),(1030,1058448728514674830),(1031,1058448729051619470),(1032,91277699689437103546294314),(1033,101167352111254),(1034,1094478076094898346),(1035,12765628834750780792858),(1036,13892698183),(1037,810742502202245148),(1038,15503655095),(1039,12483739711),(1040,11812593834),(1041,12282232977),(1042,11142315338119512449038),(1043,12483674175),(1044,123705125642382),(1045,1711436585595920476),(1047,113260167823388),(1048,118209782218897),(1053,133605361377423),(1054,113262180704314),(1055,3449143),(1056,10738679953),(1058,3383643),(1059,56630754983974),(1062,28186492990),(1063,11812593830),(1064,14429839520),(1065,1094503917571063974),(1066,1040428282691272873),(1067,3837386676579804241942),(1068,120409141239986),(1069,1094503917638443174),(1071,3449175),(1072,423371354281426970),(1073,12212194965348715659298),(1074,1040432131183337622),(1076,118761685827751),(1077,3416445),(1078,109417084843002236905455690),(1079,963869287847886934),(1080,14315123807345938333762),(1081,1135006073687965820),(1082,16309330098),(1083,120409073827982),(1084,1253521),(1086,12282183822),(1087,113811198787734),(1088,1094504467595583658),(1089,3416411),(1090,127008023109774),(1091,1896072624640409638),(1092,8929260079443331440723),(1093,138548934582331),(1094,127008760971335),(1096,1135002774078464046),(1097,1135035759427665981),(1098,8634085096041432768608),(1099,116560246309013),(1101,3481969),(1102,8929192508411927126171),(1103,127005405601934),(1104,3383659),(1106,1053965466496508000),(1107,120409073909910),(1108,3383667),(1109,837765749569536142),(1110,13893157039),(1111,14430101679),(1112,118208037339289),(1113,12416630957),(1115,4612208486565859000352),(1116,127008090284182),(1117,103366643761203),(1118,963872585039945786),(1121,13892771982),(1124,109415424419900207481585771),(1127,6937153602757642903437406078885910),(1129,11745312918),(1130,1878064824006098994),(1131,1666400589322010674),(1133,1053944579802652841),(1134,1040432681274695830),(1135,1035945572240769113),(1136,113811198918798),(1137,11807051242930184871984),(1138,842269349196808334),(1139,6899906538516851638414),(1140,1053962723422486682),(1141,3505151620222382506006),(1144,13208332681418425950255),(1145,1134990676833755160),(1146,13892845718),(1147,118209782341695),(1149,129207314800782),(1150,1089990971020722319),(1151,202317388111920),(1152,30226318708691662164000839),(1153,25233776728),(1155,15975362285431414972430),(1156,1058448728581857422),(1158,13651108582383788974135),(1159,3481963),(1162,103915594293390),(1163,13577839586018541125680),(1164,8265105214309727010905),(1165,32644945066126123295170586),(1166,3416427),(1167,85771571437596),(1168,8265073678665901080719),(1169,202317388111919),(1170,100617260753046),(1171,13893034144),(1173,118210050777245),(1174,1135020363647705166),(1175,25234841688),(1176,1711436585058926652),(1177,563001634427633696),(1178,123705327009934),(1179,1058469622188753101),(1180,14430126247),(1181,13893189807),(1183,99517681959056),(1184,1026944424662982860),(1185,118211594543254),(1186,12416557208),(1188,927840490828922958),(1189,206715971362841),(1190,102266259095598),(1191,8412557569709665771688),(1194,1360121175480811558),(1197,837753100084658209),(1199,1094477526070509718),(1205,990912328639144093),(1206,13355929156955920621615),(1207,8523413676186255278230),(1208,8265123242997524987979),(1209,123706803404945),(1210,123705394077838),(1211,96217536315537),(1212,436900844592824345),(1214,10738647067),(1216,3367548648892281095422663763606074239930875922),(1217,129207314800838),(1218,8966135553749580988598),(1221,1094498968359362743),(1222,133056142303399),(1223,563013181648863294),(1225,930968390449340098374653059106),(1226,1914154643182379078),(1228,1441220604396306461),(1229,123706870718609),(1230,9003105606939157643476),(1231,100615851294873),(1232,1630371791766306890),(1234,133603213639863),(1235,206715166138455),(1236,6937183316948720518830955654995990),(1237,129206509478086),(1238,83572548182049),(1240,1711436585595797564),(1241,1396179110363324454),(1242,24696946729),(1244,1099011914909311159),(1245,6937391252185562137352696987500616),(1246,113812004118673),(1247,120407261945998),(1248,206715165843509),(1249,783705506509873198),(1250,27918057534),(1251,125908511481958),(1252,4612203984067756539964),(1253,4612208495364099768382),(1255,1855551773738893372),(1256,14429716625),(1257,15571149026),(1260,56631157784638),(1262,28454928446),(1263,837753099548024890),(1264,10335993889),(1265,3514711),(1266,1612398075321311330),(1267,23019192408),(1268,13893181582),(1269,3652689537967054798858),(1270,13892796566),(1271,15503843473),(1272,963870386016690230),(1273,3547447),(1274,423372453524684822),(1275,3468379733113528795161),(1276,10067492897),(1278,76171292811814382176207058),(1281,123155503587415),(1282,824256049930616982),(1283,133055538471123),(1284,95667175940142),(1285,14430101649),(1289,123159664853081),(1290,15503999081),(1294,1310874),(1296,120406858768467),(1297,13208386729564038815782),(1299,9298194954321929101383),(1300,123707340333210),(1301,12349530255),(1302,127008760987814),(1303,3800425643785434161174),(1304,138553901154409),(1305,113812742463633),(1306,100616052621465),(1307,8707921672960638042284),(1308,12349530287),(1311,128658296356969),(1313,13355924648408021327914),(1315,9298253512116429856951),(1316,138553833988211),(1318,9298248983227028275317),(1319,133054732566642),(1320,138552290705532),(1321,124806650757288),(1322,8412557571359201657000),(1324,8412557571909225906343),(1325,247613398103517356856889974818),(1326,113811198918822),(1327,1094498966681591986),(1328,15052993570294521724994),(1329,1135036313881764015),(1332,62476251390326538038186455142729318434),(1333,1040449723772100783),(1335,1711436585058926621),(1337,1008905284121591904),(1338,1035926881885814886),(1340,3468267135425726201894),(1341,28454928443),(1342,1139544311555645621),(1345,226506643922991),(1346,100617059246143),(1353,133605830336563),(1354,12282380454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568013 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1663b384470ead 0x38407281410369 0x108409e825d116e 0x74002854107fe) (w 0xfda050c06b0a0a 0xc7c39080b506c2 0x2840008101088e 0xa64013803500b2)) (q (w 0x1ac0f2801d0062 0x1b2a01ac0050a8a 0x37412e86c10146 0x97433a800501ea) (w 0x16600280fb01ea 0x1a4c3cb81bd02ed 0x23ac54985188143 0x150403b83b700b2))) (q (q (w 0x9c080800101ba 0xadc4568698804f 0x9c35786ad03e6 0x48c07c80dd00d6) (w 0x11641b280c505e2 0xd40028031003a 0x3e406e80a0804f 0x9c050c00501f6)) (q (w 0x1ac000854506ca 0xd2013c035000a 0x28c0b940c986ca 0xedc02c8519063a) (w 0x3ec07a80dd0a82 0xda434a4059800a 0x37402c86af0d62 0x28400280f901ea)))) (q (q (q (w 0x31417880270192 0x742a2800108b2 0x9e002806b006a 0x9c01a804d0575) (w 0x7601a801d078e 0x1422e82d10f95 0x7401380350062 0x7606782ee800b)) (q (w 0x9e34e80e10d75 0x1f0a018c3390ce5 0x3b434740358026 0x1ae136866480b3) (w 0x1b0a050c09f102d 0x1aba051c6a501c2 0xcd439340c581d6 0x150c2df806a8193))) (q (q (w 0x24ca067c00504da 0x1643be40e3800a 0x1a9c074868680b3 0x37450e4123935a) (w 0x506002842c827b 0x1df20a1c2e31341 0x39434240c5818a 0x5ce0d9827e82e3)) (q (w 0x2284134845f0285 0x60e002851a82ef 0x22406c803f0039 0x62e2568758830b) (w 0x253a0cdc0b701a9 0x67e121824103b6 0x22c20dac1390acd 0x32439041cd815e))))) (q (q (q (q (w 0x1d542d584b083a7 0x22943c041d78eb2 0xb14434849883c7 0x7ce0d4882083cb) (w 0x15aa119c45f0f51 0x7cc1424243800a 0x946002835483e7 0x115213ec0050729)) (q (w 0x141f44297800a 0xae600283e6856f 0xe6a15dc0050731 0x141cb42c7800a) (w 0xb4600283ea8593 0x1f82169c0050645 0x144c742d7800a 0xbae00289f485b3))) (q (q (w 0x1f5a177c00513ed 0x143f542f3800a 0xbe600287f885ef 0x2132185c0050a85) (w 0x144e2430d800a 0xc7600287d28623 0x8da18fc00513b9 0x143ea4237800a)) (q (w 0x1b6002806c8647 0x1602195c0051375 0x143e0433d800a 0xd460028978868b) (w 0x272a1aac0050fe5 0x144a64357800a 0xd8600289c886b3 0x17fa155c0050555)))) (q (q (q (w 0x1453d4363800a 0x596002816486d3 0x1eb21a5c0050695 0x1414a4375800a) (w 0xde60028a78852b 0x21821bec00509d5 0x1431d437f800a 0xe2600285d2870f)) (q (w 0x160a1c5c00509a9 0x144ec4395800a 0xe6600288ce872f 0x10ca1cdc0050fb1) (w 0x142ee439f800a 0xe9600289a88743 0x19ea1d3c0050899 0x27c1684005800a))) (q (q (w 0xf062fb831c8777 0x30a1e1c9e30575 0x69403640c38032 0xf4600788fc879f) (w 0xc921eac5450f39 0x16fc1424325811a 0x434124827e87cf 0x47c0aa815b0aa6)) (q (w 0x16fc2cb8199032e 0x21e4348415584de 0x66607586b101da 0x21e406e85af149d) (w 0xfae17985b487d3 0x10ba1f7c86b0621 0xf7c39843f185e6 0xfac2a2879d09ee)))))) (q (q (q (q (q (w 0x1cc40b5870287eb 0x1b20b5c26d04e2 0xfd40d481b31336 0x1a4407086cf02d6) (w 0x1dfc1f486b101d2 0x9c41c5416b8332 0xe2e0ae82368333 0xfa606d892101a9)) (q (w 0x12621fac0f5096d 0x18744af4415826e 0x1096282894a883b 0x2244d2889d042d) (w 0x10be2e187c4885b 0xb42219c34d04a1 0xbcc3154445869a 0x11261a682b8888f))) (q (q (w 0x113639385a90d89 0xc3222ac7c900d9 0x5bc0f944598c7a 0x117644d831e83e7) (w 0xa52233c1bd06c5 0x278c1634295881a 0x125646a83108917 0x273a256c90f063d)) (q (w 0x260a25bc4c705e6 0x4e452e42b5856a 0xd3417182d08983 0x1356387870b0e32) (w 0x298226cc3ef0a69 0x97414344eb8666 0xf0e1e1831c850f 0x93c26c44f3855a)))) (q (q (q (w 0x13fe282835689b3 0xc7228ac53d04f9 0x146e13e851993c6 0xcf228ec4ad0969) (w 0x73c11b433d82a6 0xa3c25787428a3f 0x51440645298516 0x215a299c16f0346)) (q (w 0x6cc1e74537893a 0x11fc29f43cf8352 0xdc43a445418902 0x1d2c3ab87550ea6) (w 0x156e44a877a8a87 0x217c16b8a210591 0x9c4129455d861a 0xc72129c4d309de))) (q (q (w 0xfbc498456184e2 0x159e12e867487df 0xaea2b5c16f097d 0x10ec35b458180ee) (w 0x9b4377809f015e 0x83610682408b07 0x83405a85830ded 0x1a6412986f501d6)) (q (w 0x9b4377801f012a 0x14ec2c1420d8896 0x1adc073842d0dea 0x1bbc05a80af0dee) (w 0x21f229dc44b04da 0x83429d8587809a 0x27b2106c6f30e06 0x21c1f4458f80fa))))) (q (q (q (q (w 0x1bbc133844b0b1e 0x94c2c143e984da 0x1bdc183801f0dea 0xfa405a823b0a76) (w 0x83413386b701ce 0x1bcc13686ef0896 0x1bca106c66d0e06 0xf5c40a43e98b0e)) (q (w 0x64097846b01fa 0x1344af82130276 0xfa405a8211010e 0x1bbc10681dd060e) (w 0x1a6207ec6f304da 0x1bb4109801f084a 0x224429a420d8e0a 0x118438084bf098a))) (q (q (w 0x8340e2823d09ea 0x21143d9863d0cb2 0x1bd41a682b90be6 0x1c0c382840d042a) (w 0x1adc20e846d0dfe 0x1bdc043804d015e 0x1bbc376809f016a 0x1bb2106c36504da)) (q (w 0x3f410689ed010e 0x9c413786ed0de6 0x4d416a8a5c81fb 0x4d4304420d90fe) (w 0x8360438051041a 0x203c39243d78956 0x144136820d11f6 0x21fc40780b6841b)))) (q (q (q (w 0xf6c05c8051010e 0xac0dc828687d3 0xadc2fc85bf0ada 0x21fc49a809f0d5e) (w 0x1e1c3738743010e 0x97402880e507d2 0xf5c106893b05ba 0x1a3c407867c87d3)) (q (w 0x14413683d707d2 0x70c0a5820e87af 0x6943048169047a 0x21c43f813514ba) (w 0xf5c3e243e980a2 0x103410643d781fa 0x83607e87c507ae 0xfa21ebc0870f89))) (q (q (w 0x3d435d83e9901e 0x9b410683d701b2 0x83607e87c500a2 0x1cca1f4c05107d1) (w 0x83413683e90a8a 0x46a106c0fd0f8a 0x22ac10c814b03da 0x14451c8135034a)) (q (w 0x83a1f4c26d0e56 0x4d452e801f047a 0x3641f480af0206 0x1443e283d710fe) (w 0x2da081c20d01fa 0x69c16a817505e2 0x24ec028887f026a 0x14406c80f3037e))))))) (q (q (q (q (q (q (w 0x14408180d3010e 0x1c8205bc7c501fa 0x3f43e2826d11ce 0x3f402580db016e) (w 0x257a05bc7c5010e 0x1ee4069c019002e 0x3f411c821881fb 0x4438640fd83ba)) (q (w 0x26e411989548207 0x5d60fa81f902a6 0x291c123845f0e25 0x5d44a485550f5e) (w 0x6cc3a980b7093a 0x1b4097811d134a 0x3f408a813b026a 0xf94329412f816e))) (q (q (w 0x205424e852102a6 0x13f452385030a72 0x1b43a9812f08d6 0x45408e81350276) (w 0x77405b89a501fa 0x4be3f6831e81fb 0x1f420baca530af9 0x1ecc4d341bf8762)) (q (w 0x7e61d8829683eb 0x46a0eac0b503a9 0x9dc408417582ea 0x83e13685a8841b) (w 0x2da119c27112a9 0x28bc05b42398672 0xe26136838885ab 0x13620c2c0dd0309)))) (q (q (q (w 0x9c41f343d784da 0xa1e070828687cb 0xb221f3c07b11a5 0x98452943e980e6) (w 0xb0c456426184ca 0xac624282b084cb 0x108a20ec5450ef1 0x1c9a242c429058a)) (q (w 0x53442a44d992b6 0x51450245358cb6 0x15563d585208a77 0xe1e1c386050639) (w 0x222c35d825d0e65 0x160e07988228afb 0x161e18685590919 0x11b427a81c510c9))) (q (q (w 0x20322c7c4e708be 0x39434345918032 0xb4a2a7c54f0d8a 0x3c44df459b806e) (w 0x1686005805a8b3f 0xbaa2d4c139034d 0xeb41cd45ab80e6 0x27c412c45b3893a)) (q (w 0xab423085ee84b3 0x2740fb80968b6f 0x10d43648430812f 0x10c60ae837e83ef) (w 0x1dc43ad85b70edd 0x16de4808486886b 0x9b404a89a50d75 0xbec18184ae8b77))))) (q (q (q (q (w 0xc0e4b78a2c85f7 0x16f634a80e70d4d 0x1cb22e9c0e10d89 0x23822eac72f08c2) (w 0x57410645dd80a2 0xe6c1c682068bbf 0x17121c6c30b13e6 0x15143cb45ed81f2)) (q (w 0xa1c0dc802a8bff 0x15b42ff840d04ba 0xb8c16885f90b7e 0x1dbc4448793013e) (w 0x7544af880f01b6 0x3d436581350096 0x1e0c4b985a70d1a 0x1d8c05b86e50e82))) (q (q (w 0x1bfc2f686ad11ee 0x1674136872d04e2 0x6e606e89268057 0xba2143c45909e9) (w 0x11dc17f817f10c6 0x1df42ad886c82ff 0xbfe1d8827c85d3 0x1e543ce87e90f31)) (q (w 0x1a341b8868e88ef 0x17b600788c28b3b 0x85c10c814f14a9 0x17fe10b894508fa) (w 0x187e18585bf09f5 0x250a311c0dd1045 0x774108462b811a 0x14c420c8a688c5f)))) (q (q (q (w 0x38c27083d68c67 0x18d619486be81c7 0x3ac2a788790b79 0x1ff40f785788c6f) (w 0x206194808083df 0xcd448f8a0b0d7d 0x247c4f786be8c77 0x18dc3624643866a)) (q (w 0x1956088893e8c9f 0xda232bc5bb0da9 0x54213465b8fda 0xedc49a8694884f) (w 0xc841d681e50d82 0x24bc24841e5884e 0x24bc249465f8032 0x16e43d981e50cbe))) (q (q (w 0x197e02d867483cb 0x9fc06e81a9037a 0x4400583eb0502 0x19d402086b68cc7) (w 0x9fc1e781bd0366 0x18ba331c66307d6 0x16ec35d86b703aa 0x16ee13682710daa)) (q (w 0x269408183770505 0x247a141c135061e 0x6940d381810382 0x247a0e0c1350d92) (w 0x1b140e086658082 0xa0c2be854506ee 0x7062dd86630d92 0x1b02141c6650d89)))))) (q (q (q (q (q (w 0xa1431d85b903ea 0x7d624e86c50c6e 0x4741bbc6470619 0x1ae424e81f5079e) (w 0x7d62dd81c10506 0x1b2c0a4c1390291 0x5220fac28303ea 0x117447f41498642)) (q (w 0xf3c40686cd098e 0xc34323811d0096 0x15f40a486cb093a 0x1ae40fa85450da2) (w 0x7062dd86630382 0xc3c35c812506ed 0x70403686630afa 0x16b20fac49d0b76))) (q (q (w 0x1b141cb82838c76 0x7d62dd81f50a8a 0x28b2181c13b0605 0x8820a7c493029e) (w 0x53c099820b14be 0x225c0fe84fc8267 0x1f6c34a809b00e2 0xa6445c849b0d82)) (q (w 0x6440284230922 0x16ec364811d0016 0x109c18181330d72 0x197a038c1f50d96) (w 0x16fc27d833901ba 0x37427d409b8ca6 0x1b1434a81e5013a 0x14944d383ad076e)))) (q (q (q (w 0x53435f86c10136 0x3416182c50936 0x1c424c8493145a 0xc8421383030266) (w 0x70403681f50d96 0x1c04040718b76 0x5441c0409b801a 0x16cc365413385b6)) (q (w 0x2c00484970752 0x54632b8133001a 0x6ac2f782ad0c69 0x1b4400386d5079e) (w 0x125c365849d0a8a 0x1e006800b0266 0xaac0c1809f13c1 0x1aec2be81c504da))) (q (q (w 0x1514003895f0432 0x544360807108be 0x1b12003c0090016 0xe6a003c0070136) (w 0x1afa004c49d0762 0xdb4297400b8092 0x18542e6850d05ee 0xbcc32c85b504fe)) (q (w 0xbcc31684e5094a 0x143c1668a5a8137 0x138c17c839b0a1a 0x1ad436382fb0136) (w 0x131c18f890f0d7a 0x131c179862d136a 0x2a0a8c07108be 0x141c35b867509d6))))) (q (q (q (q (w 0x139449181bd079e 0x127435e86b50d8e 0x98c295852c8017 0xdbc165850f0016) (w 0x1af435a83970ff6 0xbcc324862d0b6a 0x15642f78489023a 0x11a4365849d061a)) (q (w 0x1c422f81510d9a 0x247c02186be8017 0x1b442a286c5066a 0x190c36240438016) (w 0x54600586d10a8a 0x2020d5c2830d89 0x19243d185ef054a 0x117c24e81ab0a4a))) (q (q (w 0x1b442a286c500e2 0x54436580430016 0x1adc069801a8017 0x9b435d86d504e2) (w 0x111a003c00b000e 0xea400c800b879e 0x54005401b806a 0x1282005c0350036)) (q (w 0x2c36a80950186 0x9c454286b68017 0x23d4417401b8daa 0x1a5403d80f910f2) (w 0xeb400586c1076e 0x2005c2830d8a 0x2c34a83b7030a 0x1fec45c86ca8087)))) (q (q (q (w 0x19241ee83ad0106 0x10c003854505e6 0x9fc26f853080e3 0x173418084fe8103) (w 0x20412b861504c6 0xed41d78521094e 0x192432c80710d82 0x1b441ee82f30b6a)) (q (w 0x1af435a86c70a8a 0x2c32780070d9e 0x2c00d80428017 0x4d41c980da8017) (w 0x10e043801b8096 0x1aec36a82710d6e 0xb64368407184da 0x193c1d340838a8a))) (q (q (w 0x1b3c04180710016 0x1e038800b000e 0x1a52005c3e50615 0x19c43bd4071884a) (w 0x5c00d86168107 0x76411340c3882a 0x21944af801f11b6 0x4dc237808711ba)) (q (w 0x616025880c82a3 0x4dc0a884690e62 0x209a0a8c7c504da 0x544381813b022a) (w 0x18ba08ac7c504e2 0x209c38181dd060e 0x254535415184e2 0x7060f681808357)))))))) (q (q (q (q (q (q (q (w 0x1f1408a82cf02a1 0x5c2ff411587b6 0x30c41384990926 0x4ec00f811509ce) (w 0x30c09d81c68187 0x71e09d82168187 0x26341d48a070755 0x79604a808b042e)) (q (w 0x7d645486490849 0x4ec10c81c509ea 0x117c0e3801f0d32 0x30c0f286f5069a) (w 0x45413883db09ce 0x7d42c741c7810e 0x9b4000869d069a 0x2b40c28087003e))) (q (q (w 0x11bc0e381370356 0x40408a84e70186 0xb9405540c384de 0x87c00285a500ea) (w 0x3d42778253069a 0x49c06a870301ba 0x1bc405c80b704da 0x2bc4cf86990da6)) (q (w 0x1613886f5104e 0x209c37c80af1451 0x12c2fe407584e2 0x86429d81c08157) (w 0x87433e40b99472 0x12c05b858301b2 0x45640f826d010e 0x21c08a80af11a5)))) (q (q (q (w 0x3ec18241158f8a 0x6ae07c8a34830b 0x70613780430201 0xce433e80fb0191) (w 0x79607d8274838f 0x9b40e081c7016d 0x2e60ce80b8838f 0x66a0fac335016d)) (q (w 0xf6c45e82d500e6 0x71c2e18001022a 0x9b4061872d103e 0x23c16341158382) (w 0x17cc2b6885f0182 0xd3422182b90bf2 0x454542881e811f 0x1edc22a40c18382))) (q (q (w 0x4560608271003e 0x3e407b89c309dd 0x30413880b7022a 0x9c4043845481ef) (w 0xfc50441158182 0x9c405b811501b6 0x4b4381419b8182 0x4b6413827108aa)) (q (w 0x47437a86130b29 0x257c22f8307052a 0xf6c38181510c0e 0x1adc06186ff016e) (w 0x66c043809f1122 0x30422a8527104e 0xab4047415184e2 0x254216408f816e))))) (q (q (q (q (w 0x27c0a8808f0dea 0x3dc34c80e10336 0x149c35b8891081a 0x30c13886ff08aa) (w 0x1662047c0c1104e 0x9c422a86f507a2 0x1d2061c12d09ce 0x9c40608455080a)) (q (w 0x4540024075811e 0x2bc061838500ea 0x30422a8827011e 0x1d5a002c3db04e2) (w 0xbe4464850d09d6 0x138c28387030d22 0x1ba40d481b3037a 0x1d6263878b0e8a))) (q (q (w 0x1c6a047c0fb13a1 0x9c413787030086 0x187c060c26d0e62 0x2cc2f040c38e06) (w 0x30e0b580c281ef 0x4563c586e91325 0x3e00a800f1019 0x4b612780c10305)) (q (w 0x16020a8c7310f3a 0x7b4432419b876e 0x71e30a81828383 0x7b60b580c1088d) (w 0x4520fec3b1074d 0xa0427189c109c6 0x16d418687b302d6 0x149c0f680c105e6)))) (q (q (q (w 0x1d5c5198690822b 0x82e06183350686 0x12cc3cc8a6302a1 0x68c16e898d02a6) (w 0x1a440248327034a 0xd0c270820b0eae 0x7b40d48115066a 0xc7c487816b0186)) (q (w 0x51424b40498182 0x6a40f64145829a 0x25ac1e6841682a3 0x4b20d1c3c90166) (w 0x1243bf83d502d6 0x213c09c80c28093 0x11da096c1510186 0x1cc4531879900ea))) (q (q (w 0x5ac06182550092 0x16d408a879d08da 0xc7c48782f30c5a 0xde2024c0c1025a) (w 0xc7c3f68a2309be 0x2f405d89b080eb 0x151447983548177 0x9a44ca831e817b)) (q (w 0x2f4024841f0a4e 0xa941ce86ad093a 0xeb417689ab1006 0x2dc1e286ab1282) (w 0x2dc2d940bd8d42 0x268420f40c18d5a 0xc7c487842308be 0xb7415f86af016e)))))) (q (q (q (q (q (w 0x2f435080c11006 0x1a9405a83cc817b 0xd5413680050d3a 0x1242a286b30a0a) (w 0x1acc00283968183 0x3041a086a50a8a 0x1ab43558941075a 0xeb416c80488183)) (q (w 0x9e41ce89fc8187 0xf2435585270186 0x30620f80c1078a 0x304061c45b085d) (w 0xa942cd879e8183 0x243c0a1845f0846 0xbc18f82e30bb2 0x5dc024402f8d66))) (q (q (w 0x50427f8659068e 0x131c206825d14de 0x1a540178030822b 0xf143558941022a) (w 0x1acc22d80c3017a 0xbe06086af0a8a 0xc64b5835d0345 0x20ec48d860900d9)) (q (w 0xb741bd809f1272 0x1abc355880706ba 0x141425b40bd8d3a 0x93c05e8049022b) (w 0x25041e480310d3a 0x131c22b80c30d56 0x30435785450d66 0x12ba018c02f0d4a)))) (q (q (q (w 0xb74134845f095a 0x454024880706ba 0x1a94018800704ba 0x115c35984c7005e) (w 0x1abc1e280c30a8a 0x16cc356402f8182 0x6a017c0c3005e 0xb041b940318116)) (q (w 0xbe044802f0752 0xbe017808f0ce5 0x122047c1bd088d 0x114c27940bd90a6) (w 0x19416f82d28183 0xcc4196845110e2 0xab41a485610bee 0x1cc13680c080cb))) (q (q (w 0x11405780d909b2 0x48c35385bd060a 0x176c03240c181ba 0x1a5c06086990ac2) (w 0x19635386a90d3e 0x1a8c060c0dd13a1 0x48a032c12300ca 0xdfa061c0dd13a2)) (q (w 0x56c054815504f6 0x189c4ad41158076 0x1aa434f8697022a 0x214c304411581ba) (w 0x11405780d9002a 0x14f408a8699060a 0x1a5c15282a7065a 0x1241a780dd0d52))))) (q (q (q (q (w 0x8415b4015869a 0x45617282d308a2 0xcc419684530a29 0x278c2fb8015022a) (w 0x1f14185831d0bb6 0x16f435486970d36 0x19435681230d4e 0xb2200ac0c30d46)) (q (w 0x1cc18e89e308a6 0x1f144e880d50d46 0x1a8a032c0dd1046 0x113c4e880d907d2) (w 0x1f1418e825113c6 0x27c01f80dd1046 0x1a9c411801500ca 0x186200ac0dd0246))) (q (q (w 0x48c00a86a1008e 0x644117401581ba 0x1a92032c1cf1366 0x16f406e801503d6) (w 0xd341db86a48187 0x198208ac2bb058e 0x122096c9491486 0x19642e541418a02)) (q (w 0x50e17982ab04a2 0x5462e6850704fd 0xd340adc5050689 0x102c267835682d7) (w 0x646440804882ef 0x1220d1c35d0091 0x76c02441d983b2 0x7b627e804883b7)))) (q (q (q (w 0x11ba105c4690091 0x13e4024421d89ce 0x89e2898048843f 0x12212ac35b0091) (w 0x139c23641dd83ba 0x9d64c5804884c7 0x122134c2690091 0x27f4024428392be)) (q (w 0xa9e2738616852b 0x12215bc99d0091 0x9e402442b9934a 0xaee4c2804884f3) (w 0x12215fc4e70bd5 0x158c02442c18cce 0x1a603480488597 0x122166c4e71499))) (q (q (w 0xe3c02442d59372 0xb7e53e804885b7 0x122108c2110091 0xc5c0244235846a) (w 0x37e06f804885cb 0xe92176c4e71139 0x139c10a42fb89ce 0x67e0cf8048842b)) (q (w 0x122181c6470091 0x3f4024430790b6 0xc3e273854281fb 0x1220bac1750091) (w 0x139c0f04127824e 0xc5e2738a0683c3 0x122081c1030091 0x34c024432190ea))))))) (q (q (q (q (q (q (w 0x34e27385e68093 0x94616b82510ed5 0x5a411e82df02e9 0x5d6484882108d6) (w 0x8fc130853903d9 0xd1c137825084c3 0xc408080dd013e 0x22406c845b075a)) (q (w 0x9ac05a89390096 0x14fa128c01910d2 0x12a42a0811b031a 0x674130823b03b6) (w 0x9441ff80c702ea 0x21a449c845b062e 0x24ac09c80190256 0x22406c826b016a))) (q (q (w 0x6a41b1412b8096 0x374080812b034a 0xc4025808901b2 0x4ae4b882e88063) (w 0x60a0bac3c105a1 0x374428418d84de 0x76e06687cc833b 0x19e18f846100cd)) (q (w 0x1c1403680050ded 0x1cb430887068477 0xcfc03142518e5e 0x29cc075801480c7) (w 0x9860e782ea802b 0x298a135c1cf0715 0x117c09843278416 0x10602081490272)))) (q (q (q (w 0x1c9a098c1f70a7d 0x1920fbc6bb01ce 0x3ac2e9406584f6 0x384364432d8186) (w 0x39440d43318d56 0x39c36543418cd6 0x5bc10e43498ef6 0x219411e87a6869f)) (q (w 0xd5e02585a886ab 0x122c18e435b82de 0x13041a7858c86bb 0x227c0d483f0869f) (w 0xf0a1b6c7c5048e 0x223408a436f911a 0x27c417581c510b2 0x4186885f06de))) (q (q (w 0xd6c10e87c500f6 0x3741b184d486df 0x36c06c809f016a 0xdba1b9c3111106) (w 0x1f14000837300e6 0x4e40d281a906b6 0xd3e025834f06da 0x10721adc40d0891)) (q (w 0x1ecc3fd436d8896 0xc4036436f861a 0x131c03343738e56 0xdee0fa877886ef) (w 0x88c13681d50e55 0x45c08c81130c96 0x88e2a2879083ab 0xdec0ea876d000a))))) (q (q (q (q (w 0xd142a28a4883ab 0x21bc53a8461069a 0x15ac01885fb0f12 0x11f408b81130232) (w 0x120416a876d08fe 0x4741bc437b88f6 0x9741ef800686ff 0x75417985b502e6)) (q (w 0x45c08c811310e6 0x15140ea837b00da 0x934098879086f7 0x120414d8247049e) (w 0x11ec15b413188fe 0x18ca14dc2a10902 0x21ac2da84090396 0xbcc1b084950f66))) (q (q (w 0x1cfc371830d0622 0x21cc166834d03aa 0x1db4437829b0a8a 0x44c1bd872b0262) (w 0x5ca0e5c1170232 0x6f41f8436187d6 0xd8403689730d16 0x1cac045813103aa)) (q (w 0x1b20e5c37b0396 0x27821b0c7890ad6 0xfd404c437b80e6 0xeb435580f900f6) (w 0xa8408c82d9084a 0xc343d982210446 0x21bc14d81d50396 0xe060898119022e)))) (q (q (q (w 0x8bc284817b13d5 0xfc405380a9027e 0x26cc0e782310b62 0xe043958131072a) (w 0x44c3b6886f0536 0x157c4f981170232 0x1c54186863d0616 0x2744053c1d50396)) (q (w 0x3404e40a981ea 0x361e5807f0c9a 0x3435580e9011d 0x75407a80a90d16) (w 0x72c08c81130442 0x83c1b9400d814e 0x44c3458341044a 0x1b240ea81170232))) (q (q (w 0x16fc4cc8222811f 0x3436481d50616 0xf2c03f80988153 0x23c07d80a90662) (w 0xc2c2df80a7001a 0x44c11081d50542 0x60a006c1cb0232 0x1fe0ea872b0262)) (q (w 0x1b22047c1d50305 0x21cc047825d07be 0x46408b807f06da 0x10844b5407f8226) (w 0xfe406882f48133 0xaac04f829f07fe 0x1cac0e2813107ae 0x120423d82d50642)))))) (q (q (q (q (q (w 0xdb44398789098e 0x3408c81170226 0x12740ea82f8814f 0x71419e84be8153) (w 0xc84053872b01a3 0x21cc0548a4905aa 0x11fc240847b06da 0x29e0898119022e)) (q (w 0x77c1758073114d 0x1c5408c8321038a 0x2a4166836e8153 0x1fc06e81d5014e) (w 0x46408b800d06da 0xd3c39540a78226 0x124c054811d1366 0x29c3c285fb0e2a))) (q (q (w 0x374006847d08f6 0x754186883f00fe 0x29c0ce807e814f 0x4c431c872a814f) (w 0x3403f80dd07e2 0x754053806d0366 0x4640ef8320801b 0x1c544cf86aa80ff)) (q (w 0x1b240e7809f01d6 0xe241a5843106ea 0x754036800d0ef2 0x11ec1bf8492814f) (w 0x2a60d981d508fa 0x10ac08685e30ed9 0x92c36481210a7e 0xe2c1bc82470492)))) (q (q (q (w 0x2a453a834b0712 0x11ec51b878902ba 0x1b8c23f84710902 0x1cac00687790e7e) (w 0x1b40d98321038a 0x45c08c811303aa 0xd41c186088153 0x4d41cb83ad064a)) (q (w 0xa8414f8481056e 0x17ec53a81d508fe 0x45c03f847b08fa 0x21ba090c1190226) (w 0x29d409080690012 0x46403f80a90bf6 0x45c240811308f6 0x343bc81d508fa))) (q (q (w 0x19ac058830480d3 0x37407380ed0d92 0x1de408b81190226 0x7540fe407f801a) (w 0x34a054c00d0ef2 0x10ac36440d3811a 0x23c123824d0a7e 0x1cac23f848100fe)) (q (w 0x3421f87788243 0x92403183628263 0x11c41d3808f0772 0x1de40ea873f0dc6) (w 0x334335417b801a 0x46408980ed002a 0x6760068779022e 0x6740bd80d30e29))))) (q (q (q (q (w 0x1db4034872b0ec2 0x171400a417b8242 0x46408980a901ba 0x4843b6800d022e) (w 0x8ac219401582f6 0x10ac53a876d06e2 0x47429f849307fe 0xde436482470c7a)) (q (w 0x11ec1c480a7061a 0x1de423f847d0902 0x46408981b3001a 0x754036815d022e) (w 0x1c5404682148153 0xde448e8125025a 0x44c0d984610622 0x1b40ae81170232))) (q (q (w 0x10fa090c76103aa 0x343bc8121138e 0x14fa054c0a90ec2 0x29c36482470856) (w 0x6cc3c480a90712 0x11ec00a806d146e 0x75408b847f0902 0x1a4395800d0ef2)) (q (w 0x11c40e3840e802b 0x1de40ea873f0dc6 0x38c37e81bb001a 0x44c00a88730e56) (w 0x50a034c119022e 0x167c3b68405062a 0x21cc12781d5008a 0x3ac35580dd002a)))) (q (q (q (w 0x3b433580e70d92 0x1cac19185b500d2 0x45c089800d0ef2 0x11ec51b40a98232) (w 0x29c3c4847f022e 0x754054806d0366 0x44c00a8873049e 0x29e39581170232)) (q (w 0x1a406e804b137d 0xc840e2834b00da 0x104c2da876d0d92 0x7541f782f3080a) (w 0x21cc127800d0ef2 0x45c08c8113002a 0xc82034c0a70e56 0x29c034878901a2))) (q (q (w 0x54439847f08f6 0x1cac08b81190226 0x1aac0e686c8802b 0x343bc80eb01ce) (w 0x1eec3a84069802a 0x75416b8335075a 0x29e034800d0ef2 0xffc2a082470305)) (q (w 0x151c0ea8069014e 0x39c0fe4069801a 0x120429f82670d92 0x343bc81d508fe) (w 0x45c034886f002a 0x23a053c1130232 0x21cc202876d00fe 0x45c08983ff014e))))))))) (q (q (q (q (q (q (q (q (w 0x1fe00687790232 0x1b40cc80dd03d5 0x10143b681d500fe 0x29c43984130d92) (w 0x46408b811307fe 0x32a03fc00d0ef2 0x3dc078803300de 0xa7c08b81190c72)) (q (w 0x1fc12380b30542 0x1014209876d0d92 0x1de41ff80a710e6 0x46408b8015001a) (w 0x246416b40338226 0x1a4006877903aa 0xcc0898119022e 0x39c0f586c880d3))) (q (q (w 0x343bc806901ba 0xfbc0cc836080d3 0x39c053887304ba 0xa7c23d86c9086e) (w 0x464089847f0542 0x343bc81d5022e 0xce0348033002a 0x4c401989bd0fbd)) (q (w 0x360068779002a 0xa941d182c70001 0xa8a00ac34700e6 0x3414a4033801a) (w 0x1be006811a80d3 0x9e203fc00d0459 0x34165408f801a 0x2a60068a58814f)))) (q (q (q (w 0x602059c00d033d 0x3405c40cb801a 0x2e603b8206801b 0xf8203fc2b500fd) (w 0x1472068c28d051e 0xa3c145835902ba 0x19fa07bc71f04da 0xa3c4864113866e)) (q (w 0xa3c0ad4117851a 0xec428d4119851a 0xa2c0f882d08237 0x151439d4121851a) (w 0xa3c14488f0825b 0x50e45d85108263 0x1bec50e83bb0e71 0xfc4123828d0516))) (q (q (w 0x17dc0a9824301ba 0xa3c145831d0a3a 0x1cd20adc2770366 0xd4419a869f0b5e) (w 0x90c06e85450e76 0x9dc08c87470366 0x91c2b4417b8de2 0x165c4f98173041a)) (q (w 0x4942f7861b0b7e 0x6cc13b828f0512 0x126c0f487b48303 0x47408f83070aa2) (w 0x168a0ccc6d90e7a 0x82c0d9814302f2 0x6043a08191098a 0x13142c281990de2))))) (q (q (q (q (w 0x54c0be819102ce 0x1d040d982290006 0x91c37887430302 0x140c50a85208287) (w 0x9dc10181c503da 0x20fc3d9820b0de2 0x1d1c229812c82f3 0xc1c24d84d70a4a)) (q (w 0x1ecc3168179023a 0x1a7a0ccc5930f8e 0x71404e82050122 0xeb406f81ed002a) (w 0x217c29085250a06 0x37410587b3107e 0x15402d867e802b 0xc1c5168133029a))) (q (q (w 0x6540cb811d006e 0x6cc13b81430332 0x1bc40c087410416 0x5202dc0dd0e86) (w 0xc1c0a7849b0266 0x16e40bc811d017a 0x6cc13b805b04fe 0x1bc40c087410416)) (q (w 0x5637882430e86 0x16e3a0812f0261 0x1bc40ad817b0029 0x24619a873a802b) (w 0x46e14682890235 0x1cec04f89750cfd 0xcd416880370072 0xc742ec85f705a6)))) (q (q (q (w 0xa2c1448739063e 0x196c098412f851a 0x4bc15d820b0e82 0x1c7c378827703fe) (w 0x4be00a80f70e86 0x4bc08bc459022d 0x5438f86f104ee 0x1cec414867e825f)) (q (w 0xb4c19a80370072 0xc7c1ae85d900e6 0x9dc146828b0512 0xe609787370de2) (w 0xc72096c3350259 0x4be4f186f104ee 0x9dc02d820b0fe1 0x5ec01c87350de2))) (q (q (w 0x50e00a80f70e86 0xbf439c897d05a1 0x17dc09887410416 0x3e41b4831d0fda) (w 0xe7c03980770d3e 0x4bc3a181430e6e 0xa3414580f702f6 0x5438f86f104ee)) (q (w 0xbfa01cc0390e6a 0x1212098c28d0512 0x4c439b805b0416 0x3dc0bd812f0e86) (w 0x1cec00a86f104ee 0xe645780158072 0xd742fb80730241 0x2dc1468289063a)))))) (q (q (q (q (q (w 0xe439b87390626 0x1cc1ae405b802a 0x2dc146828910fe 0x5401c87370626) (w 0x36406e820e8243 0xc2c1ae85bf00e6 0x2c405a86bd0e3e 0xa24028805b0242)) (q (w 0xc4c05b8015051a 0x45a01cc0390e6e 0x15642f7405b84da 0x45e1478289061a) (w 0x48638f874104da 0x14a2097c5450e8d 0x47401b84dd101a 0x243c243848d05a6))) (q (q (w 0xc3418f85590bb2 0x54147828b0512 0x48401c87350e82 0x14d4037403984de) (w 0xc9c0b782df02da 0x130439a41218416 0x4c62a2873b066a 0x13020a1c26f0639)) (q (w 0x54c260414d82de 0xa2c0a687430a3a 0x5401c826f051e 0x53402d871e829b) (w 0x56e4d0812e829b 0xcd439d828f0e86 0x1cd4137831f121e 0xfc20bcc28b029a)))) (q (q (q (w 0x242411f81a9048e 0x13d40e2817902de 0x16c01b863d0e3e 0x53439a82d3061a) (w 0xa34147828b0512 0x50c2ed801504de 0x29432e86bc80b7 0xa2c168814d813e)) (q (w 0x24d434f4179851a 0x1cdc1cf807300ee 0x278c0bc87390576 0x1c7c10581430bee) (w 0x5401c805b0242 0x163400a412183fe 0x16e01c805b0416 0xcd401b81210e75))) (q (q (w 0xa2402d873505a6 0x16e0a185db0516 0x243c4d081310e8d 0x1d0c28e831f02a6) (w 0xa3c145803900b6 0x179200ac26f002a 0xe600a87090346 0x89c3a3824f0555)) (q (w 0x27c09d82bd0066 0x5041fb871f038a 0x82c06f893704ea 0xca02dc0150e12) (w 0x2f415e80490946 0x54384820b0276 0x16e02d82550093 0x12602d841b0091))))) (q (q (q (q (w 0x172202dc22901ed 0x16c38f81dd016a 0x1243a180150e12 0xa34144851a8093) (w 0x1c7c039828280b7 0x243c42f8369073e 0x82c3a189a10c42 0x4dc2a28747059e)) (q (w 0xa3c14580390092 0x56a01cc0150e12 0xa242f78613123a 0x1d043a1828f0516) (w 0x77412240498072 0x1fb41b4871f02de 0xa3c14480490bde 0xe43a080150e12))) (q (q (w 0x1d0413881168093 0xe601c80490de2 0x54384833501f9 0x1cea024c0390e76) (w 0x1c7c13680390236 0x242024c7370092 0x18ac39a40398072 0x1c2402481a30072)) (q (w 0xeec0934039802a 0xd7418880731106 0x1c24146828b0512 0xe439c8005002a) (w 0x1d0410587428093 0x1fb448785ef1342 0x8d404f82d10bea 0xa3c1458289024e)))) (q (q (q (w 0x5438481dd051a 0x23401c87390e8e 0x1c243a380490e6e 0x1c22024c12d002a) (w 0x126024801501fa 0x12438f826d0235 0xa2428c8514811b 0xc36c873d0526)) (q (w 0x12438f826d0522 0x6aa001c0390e72 0x1a7c18888830776 0x23439d8003076e) (w 0x54384828d0516 0x1ce4024871f04da 0x1cd2001c7370072 0x123c2f7408d809a))) (q (q (w 0x221404f874105a2 0xa3c14582890b32 0x1ce400a8709051a 0x23400187350072) (w 0x1ce2046c0910007 0x12438f8039029a 0xa341458175011a 0x1ce4024871f04da)) (q (w 0x27c514408d8072 0xa3416880a50d7a 0xdc16985d71106 0xa2c1448003011a) (w 0x12438f80390e72 0xc04880150e12 0x35407981128007 0xde00a87090116))))))) (q (q (q (q (q (q (w 0x24e400c83170751 0xc05880af057e 0xe600a87090116 0x6c40054037806e) (w 0x2dc39a80510de2 0x19fc06e8599006e 0x22c01c80d501e6 0x1c22005c0150e12)) (q (w 0x9f201bc015124e 0xc7434f89e30766 0xc4c01b80b701e2 0x2c39b828d0512) (w 0x2c02d8736806f 0x2e00587370762 0x19fc01cc0f30609 0x1c7c37880af066e))) (q (q (w 0x1cd4005826d04e2 0x16a005c73b006e 0xa3c143403783ea 0x1260e28003051a) (w 0x12201bc3b1006d 0x161a024c73b03ea 0x1bc202dc28f0512 0x16c3a088650c3e)) (q (w 0x22c0248219023a 0x39c0fa80370e6e 0x54384800b0d7a 0x464097400b8e76) (w 0x1bc4138800b0006 0x9f41db869e806f 0x18fc05a89e30356 0xa2400280d10e72)))) (q (q (q (w 0x1cdc0058003051a 0xdc136871f11ee 0x1d1c08c80150e12 0xe00580030a8a) (w 0x21a414c835f00d1 0x2f41058423011e 0x6451640058a8a 0x6441058439021e)) (q (w 0x1514105800504e6 0x1415480688017 0xb0c1c140158a8a 0x141058015053a) (w 0x151414e82c0800b 0x5400580050972 0x2e2a28726800b 0x14cc47281ad00dd))) (q (q (w 0x3cc418401582de 0x1260018062806f 0x40202dc0e1041d 0x2ac383406386c6) (w 0x236413826f04da 0x9b404681e5016d 0x23613680b70192 0xae417680110b31)) (q (w 0x22e046808b042e 0x1c02047c8770119 0x1bdc1a6860b02da 0x2a40e2808f0476) (w 0x47404382131456 0x22c37a808d016e 0x207413182710dfe 0xae4046408b815a))))) (q (q (q (q (w 0x22e04388130116 0x6e043801b0119 0xa0c08e83b7108d 0x7c26980b7055a) (w 0x19b2047c08d0116 0x24607082710876 0x296045801f09a6 0x7c04a854504a5)) (q (w 0x23c05280a98116 0x21c11d86f70d6e 0x2d404f82710036 0x242047c08d015e) (w 0x8ec37b86b70152 0x22c00f827109a6 0x23405780b5013e 0x384203877a8123))) (q (q (w 0x1dbc365802b05c6 0x203c1aa87930d5a 0x7c05b80870096 0x2bc05a809f0116) (w 0xac04140a5811a 0x21c02580a506aa 0x22c00f808d0122 0x4ec37f401f811e)) (q (w 0x7740438283124a 0x234138808f003e 0x7e04580950002 0xcd411c85170df1) (w 0x7c06a8271016e 0x6e3e2801b010e 0x7e0e2850303d9 0xb4c02a80570509)))) (q (q (q (w 0x16fc18f85d905c6 0x1b92015c01b0616 0x156082810b0b2a 0x60a02bc01b0621) (w 0x6c17940838036 0x23600d84328117 0xbda047c3470fed 0x6c0cb40918036)) (q (w 0x29600d8284812b 0x812054c01b04fd 0x6c10340ab8036 0x2de00d8280815b) (w 0x55a05ec01b0411 0x6c4cc40c98006 0x35600d82d881a3 0xbba06fc01b05d5))) (q (q (w 0x6c17c40f78036 0x44e00d830a81fb 0xc7208bc01b0619 0x6c18f41198036) (w 0x48600185c68237 0x1702093c0030aa5 0xc2e6412d8006 0x4c60018548825f)) (q (w 0x17a209dc0030a99 0x1b20a0c01b0006 0x6c1a2406d8036 0x53600184108287) (w 0x55e00d80031301 0xde2084c0030211 0x6c1cb415b8036 0x5d600d839a82db)))))) (q (q (q (q (q (w 0x111a0bcc01b074d 0xc0aa417b8036 0x60600d84f282ab 0x7ca0c1c01b0a39) (w 0x6c2ae41918036 0x65e00d8386832b 0x2020ccc01b0c3d 0x6c04d40818036)) (q (w 0x6c1e7409b8006 0x67e00d838c833b 0x1d20bbc01b02ed 0x6c0a840758036) (w 0x6c2d540038006 0x5ae00d816a82a3 0x7f20b9c01b02e5 0x6c00441a38036))) (q (q (w 0x6ae00d83768013 0x9820d6c01b06b9 0x6c03341b18036 0x71e00d83f080cf) (w 0x113205cc01b0171 0x6a40d2401b8036 0xc41a741cb80da 0x756304806c839b)) (q (w 0x77629184ed0155 0x5ea0f2c2e30eb1 0xb9c0b041f18352 0x7ce098855082c3) (w 0x44a0fac20b05b5 0x1d403341fd93e6 0x7060e088dc80eb 0x1b2097c507025d)))) (q (q (q (w 0x354399420384ca 0x7140fe8510840b 0x81e08e80bc83fb 0x432049c09302b5) (w 0x241c089414d829a 0x1f320adc77d0e4e 0x4c01f80890c9a 0x22406e80d9009a)) (q (w 0x125c24d81748027 0x10a41d689f90022 0x1a3201fc089058a 0xd41d680e902da) (w 0x224017803f01b2 0x37400980c10246 0x69c0a580ca8027 0x15f41ca402f834a))) (q (q (w 0xfe0408520806b 0x45a026c0f313a1 0x162040c19f110e 0x112c02cc0c510f2) (w 0x31602886188183 0x1b2024c5090091 0x14cc03640cb82d2 0x5260a4806c8247)) (q (w 0xb2200ac01500d9 0x1ecc41f885f03ba 0x5a60c8806c8297 0xd6a0c8c11d0159) (w 0xbc46e40bb8176 0x20a0cfc1370382 0x21415f41c18afa 0x7760e28210810b))))) (q (q (q (q (w 0x1c8a042c0850c61 0x8260bc83ad0f76 0x20cfc19f00d9 0x49c2c542138346) (w 0xec40428000824f 0x12f2042c13702f2 0x5ec12582490376 0x4de0e78243016e)) (q (w 0x4a20fac25503e9 0x6ec2a8857f02e6 0x22c2da81c7036e 0x85608282328253) (w 0x6cc19781af0135 0x1c843978733098e 0x85e045862d0e52 0xd8c31483b90091))) (q (q (w 0x1ca436b870702f2 0x1b2024c08b0c92 0x4dc38b40d381a6 0x22c2da87830dca) (w 0x3f209bc117107e 0x1ccc396849d0a0a 0x56426684b081fb 0x1c8419a800a82b3)) (q (w 0x13ec18185b88017 0x155c32283bc8443 0x3fe07f806c8447 0x29201fc50f007d) (w 0x33c3cd42258376 0x1b9c0b286ea819f 0x29a085c1070216 0x3040ad40a787a6)))) (q (q (q (w 0xd1c1fd40c1904a 0x724064807482b7 0x94405e849f03a2 0x1c1c3968729024a) (w 0x45c2ac883f0e5e 0x1d4c157890280eb 0x5960b6872c817b 0xf601e813b0ac9)) (q (w 0x182209dc02100ba 0x65a028c0510e3a 0xcfc2db419783b6 0x118424e84030802) (w 0x15643a9874f0e96 0x24b401641c9822e 0x24ec17e402d8ea6 0xff40c141d185e2))) (q (q (w 0x45c31e84f5068e 0x77e0ef81ec83b7 0x2020b2c8bd02c9 0x352040c125093a) (w 0x5dc231860d0242 0x1ccc392850502d6 0x5be0b7806c82d7 0x1b209ac13500d9)) (q (w 0x4e4036404f809e 0x12e025806c8273 0x1b20bbc1a100d9 0x69c03641a1834a) (w 0x116022806c834b 0x1b20d3c91500d9 0x63c0c342278566 0x8a6456806c830f)))))))) (q (q (q (q (q (q (q (w 0x1b2115c5c500d9 0xf64036422d9042 0x8c6406806c845f 0x1b211ac87f00d9) (w 0x202c03642399472 0x9164b9806c8477 0x1b2129c18f146d 0x63c17e426194ba)) (q (w 0x2ce059806c831f 0x1b20dac1b500d9 0x1ff403642658af2 0x336066806c84cf) (w 0x1b2136c97700d9 0x1644036426f87ce 0x9ce2ee806c84e3 0x1b2006c00d00d9))) (q (q (w 0x7bc036427594c6 0x10e021806c83df 0x1b213bc3e300d9 0x614036400f801e) (w 0x106020806c830b 0x1b213cc35700d9 0x73403640318062 0xe601c806c839b)) (q (w 0x1b2017c02f00d9 0x314036427d8b4e 0x9fe428806c818b 0x1b20fdc1fb00d9) (w 0x1440364197832e 0x1b6042806c80a3 0x1ffa042c0130001 0x1fe03f818f011e)))) (q (q (q (w 0x2e201ec0250079 0x277c292819b0c4a 0x98c0e8408f8d3a 0x1260248726831f) (w 0x144408e812504ed 0xd8c09b89f30352 0x1240e781ff0226 0x24396404983fe)) (q (w 0x111448b41d18e4e 0x12fc26184c505ba 0x147c170815304f6 0x157c03989e1013e) (w 0x44c06f862d0bee 0x21413183230232 0x2140e88281839e 0x72a024c18f0092))) (q (q (w 0x27cc4d9817b023a 0x72e027818f8226 0x63c141c0450f99 0x9f2143c199050b) (w 0x2c44f0428981ba 0xa1c14481250692 0x27cc28880df00e6 0xa1a144c1cf0226)) (q (w 0x1240e982890502 0xa06066867c8093 0x41a1866f0486 0x1c9c0e8816d010a) (w 0x1f3c14b41d18e5a 0x334301866f0a4a 0x1682143c727009a 0x6a430181a101e6))))) (q (q (q (q (w 0x16fc30280a5052e 0x1c8c4d386530ca2 0x19f41e382870002 0x1cb424e87270686) (w 0x8ac26c40f3809e 0x3ce079828781ba 0x886092849d0441 0x1c8c0af88190fc5)) (q (w 0x494110801301da 0x1c9c396849d01e6 0x2079c3130092 0x5e40d183ad0f76) (w 0x6dc124822282bf 0xd8c04186490376 0x1ddc3d581bb8116 0x149c0af82218dc2))) (q (q (w 0x1dea0afc0f30092 0x30c50980eb02da 0x57c06e80130456 0x136c1b5832a8447) (w 0x15dc2b986410b9e 0x1b9412582490513 0x2425284a702e6 0x16d4004c4750762)) (q (w 0x22c0ba809113c6 0x2141d883130ac2 0x2043bd428b8a4e 0x57c042828b051b) (w 0x3ce07980490446 0xea402580190339 0x5e400083ad0112 0x1a00cc1a306c6)))) (q (q (q (w 0x279c0cd4089849a 0x57e3ae86a71426 0x12400c82210e4d 0x8ac06140198a4e) (w 0xa2e06e80eb0447 0x1eac156822b02bd 0x214145877b0e9a 0x3cc00c80dd0026)) (q (w 0x22079c1990033 0x278c2da8009866a 0x158404581750122 0x21429383b103a2) (w 0xa34024801901e6 0x151c00c80f3010a 0xe28780028033 0x8aa024c0dd0455))) (q (q (w 0x151400c40f381e2 0x7e00f851082bf 0x912145c0f90455 0x63a146c67d0476) (w 0x28c434981bb008a 0xa3403586eb0f1e 0x641b181a9037a 0x90c04585b502be)) (q (w 0x66c1db89e68033 0xcbc001418f855a 0xebc23c86b3049e 0x12740b687fb031e) (w 0x15404586490b6a 0x4a2001c1170ab2 0x1ab412780b9007e 0x15400187830f2e)))))) (q (q (q (q (q (w 0x27cc2ac80bd0666 0x45c2da86490cb2 0x5940fd808b0226 0x21400980dd0456) (w 0x31202ac15f0032 0xa094c01901ba 0x8ac0b280bd0666 0x64042801301ba)) (q (w 0x4a4045864902be 0x1024205812c8007 0xccc0db8141021a 0x93c20c84f7007e) (w 0x1e0c3cb876f0ea6 0x1964001872d0dca 0x4a404585b50c92 0x20a2001c15f00aa))) (q (q (w 0x204001403f808e 0x1e5a00cc019010a 0x16d400c872d0636 0xe001815f0116) (w 0x1cc03b826d0d39 0x68433e811d015a 0x27cc0bd81a9037a 0x11cc27840198226)) (q (w 0x17c093404788f2 0x8c083817d02ce 0x8344d98511015a 0x6cc0b9812506fa) (w 0x6f4022867c8047 0x35a00cc17b0032 0x3d40e040558096 0x2060e5820880bf)))) (q (q (q (w 0x206040828503a5 0xa3205ec0f104fd 0x35e1b181a9037a 0x632078c0f504fd) (w 0x2042a280f10afa 0x20400c80008103 0x49e07a81ea8103 0x92409f81050979)) (q (w 0x20c0bd89b30496 0x18f4023811313e6 0x204094c1cf022e 0x4b600180818906) (w 0x21406e80f70445 0x4b409fc287039e 0x49c2a2816a8283 0x50404284830956))) (q (q (w 0x506001812d0e52 0x3740a0822b004d 0x1cc13e4027825a 0x3740e780df0283) (w 0x9e013812d02bf 0x39636880e50d25 0x9a096c1710d85 0x23439241658486)) (q (w 0x1c84228813b00fe 0x5f41008335012a 0x129c03c825f02ae 0x165c31e814b03d2) (w 0x45c0e3809102ea 0x35407680e70226 0x1c8c39381f70366 0x9c00186d70e52))))) (q (q (q (q (w 0x1fe0b280850026 0x147c13d819302a9 0x4144f0809f0556 0x1cc03c89b3008e) (w 0x45c06f89f30c7a 0x3560e780850226 0x1fe0b2802700fe 0x15142be812702d5)) (q (w 0xc24184ab038e 0x1ca403f8165010a 0x9c06a80270366 0x82c0a4402782ca) (w 0x356013800300ff 0x27cc00f41278486 0xc1a00fc1130122 0x7c0ba811d0936))) (q (q (w 0x4cc4e9401f8416 0x51c03741338416 0x1ec04e80971166 0x27209dc1ff012f) (w 0x30c09d814f00f6 0x4cc06e820b01d6 0x49c06e809680f7 0x7fc00180270266)) (q (w 0x94c17281de812f 0x25c5168111021e 0xc01380d50416 0x284c00f409783fe) (w 0x49c00980a7012e 0x7e2a280270006 0x22c12785b502e5 0x29c03d87270f02)))) (q (q (q (w 0x7c03f81270026 0x287203dc003004e 0x7d4034818707e6 0x7c03f807b000a) (w 0x9c105812701ba 0x532001c00303fe 0x38c2858159067e 0xca44f28066803f)) (q (w 0x74c027827302a6 0x175439681170ab2 0xe52013c0030e5e 0x19e04f80b10112) (w 0x147c04f80170469 0x13c13981530652 0x1ee25d877c80d3 0x2033c06707ed))) (q (q (w 0x19a044c19703f2 0x45c31e84f5068e 0x22400d4067839e 0x118403383ff0856) (w 0x16d40ff807b026e 0x9c034808b0c02 0x9240f9401b8006 0x20c0828061036e)) (q (w 0x27cc4d9843d02f6 0x18f40e780470226 0x22c2da8225022e 0x68c19a81c880c3) (w 0x19e04586010112 0x1d34030c16100c1 0x4dc23084f500ce 0x45c31e81ff00f6))))))) (q (q (q (q (w 0x6c0e78057123a 0x6e013800300d2 0xd604f80b10069 0x8d40ea8073040d) (w 0x56a033c003009e 0x1d6203dc4f505ba 0x11842788335003e 0x73c0238057123a)) (q (w 0x16d411281170c7a 0x33c08586dd0116 0xd408989f300ce 0x9c001801b039e) (w 0xba403d83d6803f 0x7c0f187810ab6 0x247408b863d006a 0x9c0e7800300ae))) (q (q (w 0x1a4013401f8036 0x31c04f803880cf 0x93c071854b072a 0x7c03384d10686) (w 0x33c09580270036 0x9c00d801f00ce 0x6e0018057123a 0x37406c80730361)) (q (w 0xa1c0288283003f 0x6e001801b01ba 0x95c0b140278a8a 0x6ac4d080290106) (w 0x1cbc11280270e66 0x16d4394872d0baa 0xc02b891d0116 0x2474030802c8053)))) (w 0x18f423084f500ae 0x16c1cf022e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1753174),(1,15772106807),(2,1058472921126355058),(3,1277980),(4,465559451732936467987726141373115070373935),(5,139102046863418),(6,824256050064703534),(7,129205166858286),(9,1761313),(10,1058448727105191982),(12,6862580640477063004192),(13,8486511182485224087598),(14,85772108693537),(15,639574372965081121),(17,792375328036014902455224950831),(19,9335088431473627684910),(20,69520097334582444174983200),(21,481935193209880593),(22,5111736734802215164993305552805920),(23,833264898251276334),(24,14429937710),(25,14228750536),(26,76170407147380673350164535),(27,118209782194321),(30,2878029864163648602127),(31,123708950888593),(32,13356483120601479602222),(33,12550856750),(34,9731956782),(35,203417369485362),(36,10268033057),(37,1171502),(38,14429692049),(39,13892706350),(40,1053956124741730350),(42,10738679854),(43,416),(44,128657893703713),(45,175925820104729),(47,1135030813639057440),(49,12214206496),(50,777520040665255825968759955489),(53,175930249535520),(54,4685746705961524082983596502401056),(55,12081004712),(56,113644783112542010357768220),(58,579425458483194323608281669654),(63,129208119345198),(64,8523233494810113720352),(65,491552),(66,704545),(69,413),(70,517964540790104090),(71,7627032855660173533161111750656055),(72,950360),(73,69521499588894111385903146),(74,1360113478899417102),(76,1013430326775996573),(77,37782916810078830373175330),(80,12765845015779298992207),(81,981870490875019297),(82,21475229728),(84,21475328048),(85,170427993702422),(86,170427993604118),(89,6936818037214422122542),(91,21475328032),(92,1396163716931960857),(93,940939006552489656765099810845),(94,118208037330990),(96,6125867123947898378954145863573518),(98,13892845614),(100,32342455257719094366240786),(101,102815948431406),(102,118207768829998),(103,1135035756071837728),(104,175930249314333),(105,968376186747904046),(107,8301872534589517709344),(111,3691397142),(114,1134992877669023777),(120,123709487816750),(121,10537345070),(123,47832447205401),(126,1135033562417750074),(127,113811735838766),(128,1490998),(129,102816619290738),(132,30225322453892447099748362),(133,138554169057315),(134,14905419600110310195234),(137,432),(138,103371201042077302919839766),(139,420),(140,428),(141,424),(144,1824012830639841356),(145,1058448728111824942),(148,4243210536554473046048),(150,981870490338148385),(151,30226244885683270161145890),(152,213857293451274),(154,12282290222),(155,8486321992267339358240),(156,15503515694),(158,1261601),(159,8264979077778179997729),(160,10737795095),(161,63779392733266),(162,127006882013353),(164,15503999022),(165,15532676472404940611606),(168,10133889074),(175,517946396431990817),(180,1441281085924556832),(182,843864),(183,129205167022126),(185,21475328047),(187,96768433111086),(188,720928),(189,393248),(191,2211005499581924213504224828604426),(192,463919145969901590),(193,58830449360938),(194,123705394077742),(197,1135020366264647741),(200,170435509936150),(202,66194370657973198062354454),(204,385056),(205,1540278906014588953),(206,11141234737),(207,1040432129304018990),(209,6510272544),(210,93469629595694),(211,103915459821614),(214,47834259308566),(215,202317387653161),(216,63225878470678),(218,127005405356078),(220,13893034017),(221,307043587966006484840070004768),(223,1693417238478725207),(224,138550948626464),(227,491568),(230,1040434330474537006),(232,1035951072080248887),(234,1053944578527313966),(235,109417084888092659004588074),(236,100617462112370),(237,66194370739048437453832234),(238,1017933376915390515),(240,842273197286178931),(242,9298086822849754652747),(246,134155586650226),(247,76170997447703980284264494),(248,1450016),(249,30225064149929771279728650),(254,12012937254),(257,15503843374),(258,1135009368396988474),(263,175925820129309),(264,1017933376915914866),(265,14362091552),(266,166029410254883),(267,76170960639791915789049890),(269,1008892088639234076),(270,15705333875),(271,124808731189362),(272,569520122492479339105387733024),(274,21475172384),(275,8375664079362954739758),(276,13893156910),(277,10738671662),(278,11812552750),(279,8670987648019868377134),(280,1058448727910498350),(281,166029410254886),(282,113809789468718),(283,32438948806682),(284,12349530158),(285,11812397102),(289,3691372576),(290,123705125642286),(296,7261682063565781206096727329161263),(298,120410819158130),(300,13872987489003837259830),(301,114856254618867608469725273),(303,2515266397298923014271456770277404),(304,113810863341614),(305,15436898419),(306,1058449279075696686),(307,1058448728715903022),(308,1135031365140103282),(309,4243233054552609906714),(310,84122707042350),(311,10336018478),(312,1058455326389551150),(314,1135036313881763886),(315,113811265994798),(316,15503540270),(318,10738647086),(320,7932937705342330322960),(323,1008908575005065249),(324,255926110645628518909796914346370866223997352501641250),(325,15100747822),(339,127006076756083),(343,927825092095434830),(344,12027750056905287458855),(381,846820507706404471567714803734),(388,113262181089338),(391,7505070978810781986970028349177906),(396,25233760344),(406,123155772538913),(413,1751956333227474983),(420,1035951070067343393),(421,481918149437308975),(425,13355924648405873582125),(433,3691380768),(434,1892559),(445,10335035415),(460,846820508149126327687409426454),(464,3154378769),(478,13873626950668336824372),(495,15101026461),(502,113261912268854),(538,886435798775263908915116195919),(542,1396179110363324438),(544,206716575572072),(546,12765664862997775466522),(562,194621209362531),(563,3691249681),(565,15705358563),(628,123159128227894),(635,175930249535536),(650,56826525286097205461726660409856114698),(667,463909248217505814),(679,123155772473377),(680,14315123789751604543522),(682,1693479918761836640),(683,15089887040847405711394),(684,3449191),(687,3547451),(688,3506223),(691,702640715096104976),(698,14647165183078376472610),(701,3187043),(702,138550948626493),(708,108202698242195238399959087),(715,3547439),(718,7505070978808051422927532427984912),(727,13892845721),(735,3547457),(746,8634112156672665083962),(751,91277847448039477437923375),(758,1695895),(760,14698537165),(763,3514715),(766,12282232974),(782,13892903054),(785,12282109985),(787,12550668445),(796,14698373280),(798,3449203),(810,12148154512),(823,837753100084912186),(913,1008923976758140986),(943,9298212957725321977899),(981,126458870440032),(998,15034073232),(1006,85771571290140),(1014,3481959),(1016,127008761372879),(1021,25233883239),(1042,11142315338119512449038),(1045,1711436585595920476),(1054,113262180704314),(1056,10738679953),(1071,3449175),(1083,120409073827982),(1084,1253521),(1097,1135035759427665981),(1131,1666400589322010674),(1135,1035945572240769113),(1137,11807051242930184871984),(1140,1053962723422486682),(1144,13208332681418425950255),(1151,202317388111920),(1159,3481963),(1166,3416427),(1206,13355929156955920621615),(1235,206715166138455),(1247,120407261945998),(1265,3514711),(1268,13893181582),(1273,3547447),(1281,123155503587415),(1289,123159664853081),(1294,1310874),(1299,9298194954321929101383),(1304,138553901154409),(1311,128658296356969),(1313,13355924648408021327914),(1320,138552290705532),(1345,226506643922991),(1354,12282380454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568013 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc013805f00a1 0xb409b401b8036 0x9c00d80cf03fe 0x167200dc0290006) (w 0x10d400f80450672 0x18f400980850ab2 0x7e0e78003022e 0x142014c02701f9)) (q (w 0xdea016c0dd0006 0x44c4f9843d006a 0x9e00d80270052 0xb40e7801f061d) (w 0x4c01481170c7a 0x6e001801b004e 0x79c0a1401f8486 0x8cc1c880c909ea))) (q (q (w 0x494478849f00f2 0x1754128872f00ea 0x165c0ff87290e5a 0x45c31e85590226) (w 0x1e4a013c01b0006 0x165c04585b50046 0x6c001811313e6 0x6c404f837a8047)) (q (w 0x9c011802984d6 0x6e00d801f010a 0x6400087f10015 0x2e00d8003043a) (w 0x6c00584830251 0x662a282868017 0x6a005c00b02be 0x96c102401b8102)))) (q (q (q (w 0x4fc045865901ba 0x1ccc001872f0036 0x57c00d400b8016 0x41c10a400b8016) (w 0x7e121800a8037 0x25425983350079 0x1e412f80c90996 0x148c0a584a70a12)) (q (w 0x45c39189a702e6 0x165c04586490b6a 0x1ca402b891d0226 0x1c9c0d980030e5e) (w 0x4c39380e701da 0x7c2a28527010a 0x2c08985970036 0x1e408f81f28047))) (q (q (w 0x6c411982490496 0x574135834b0042 0x11c2cb80590182 0x44c0e781170c7a) (w 0x15140d980850006 0x44c2cb801b0046 0x20f2010c01f0016 0xc0404d402386ca)) (q (w 0x6cc263882b035e 0x18b4394872f0e66 0x6c010808b0cb2 0x2c00181130b2e) (w 0x22c2da88e2804f 0xa401380210006 0x1940058027003e 0x27cc2af801f004e))))) (q (q (q (q (w 0x19ba005c00b0226 0x5e41a187230502 0x7e12180d70e4e 0x143c09740198032) (w 0x1fec19988ff065e 0x192431687290dae 0x6040d683670116 0xce433e824500e6)) (q (w 0x1cb40288721055a 0x1ccc263828701ba 0x21400180190e5e 0x6440ea4019803e) (w 0x86122804500e6 0x278c00c822b011d 0x44c08c864913e6 0x7c04280dd0116))) (q (q (w 0x1c9c01181d08033 0x131c541401f8a8a 0x1cb400f87330116 0x8e00c80030e5e) (w 0x8c00f8365042d 0x6600186d70032 0x1a2433b849d0375 0x7e1b181bd0d1a)) (q (w 0x134365821b02d9 0x16d4107801f019a 0x6429380010116 0x68c110401f8016) (w 0x2c2938019003e 0x6fc2aa401f8486 0x7b44df85030692 0x2c06f81c50422)))) (q (q (q (w 0x4c045864908d6 0x3640398003010a 0x4e00f80dd0096 0x269c1d880090121) (w 0x2c0ff81b30126 0x22c32485b50a4e 0x574042811913c6 0x7c02c80190026)) (q (w 0xefc0bc40098006 0x2f402686870ce6 0x68c0da86868027 0x6f400380130002) (w 0x16d41b1820f0352 0x90c00480190116 0x12c09c81d48027 0xd4a00fc0030012))) (q (q (w 0x15c42bd857508ca 0x129414440238ade 0xec44d383190122 0x4644f1808b0c92) (w 0x48428a817e804f 0x129415884c9004a 0x11941de896d096a 0x43430785d10c8a)) (q (w 0x192401387770aae 0x15c48e811913c6 0x8cc08f81b3104a 0x924089859702ba) (w 0x22c2da81730496 0x42407b80ee804f 0xec19a87770046 0x92412580270672)))))) (q (q (q (q (q (w 0x5cc412811f049a 0x149c00d81b30466 0x22c2da80850906 0x15c48e81130b2e) (w 0x6400f805902ba 0xc009800b0012 0x1e3c51881ba8013 0x16d4085800b00d6)) (q (w 0x4e00c80030116 0x1514004c0090a8d 0x154419d80b8803f 0x3c411286b30002) (w 0x15f4375878f01e6 0x27cc12782490496 0x22c08980830b6a 0x7c00984830012))) (q (q (w 0x22009c2430032 0xc08989f30042 0x8602480128013 0x8e34980e90d65) (w 0x8c27b804b0339 0x240a080ad023a 0x16d400c80dd0042 0x4c08989f30116)) (q (w 0x17411b4009803e 0x94084813101be 0x154430784650306 0x2094119811f0aae) (w 0x92c3c7875f0bbe 0x5cc27b88e30492 0x16d400c800b0366 0x44c2cb801b0116)))) (q (q (q (w 0xe0048003003e 0x4d407f800d04c1 0x260018101010e 0x17f2005c0030201) (w 0x664004400d8096 0x13a2004c00b0372 0x1d4a009c0090006 0x2403683b102da)) (q (w 0xcd400980d30002 0x2400183ec8027 0x6e03e826c8033 0x7e00180d30e21) (w 0x1a1c00d8a030a49 0xa9c00dc3390f56 0x19243a680030e22 0x2400f80010116))) (q (q (w 0xba009c1990026 0x12c11c821903b2 0x4c00c8135010e 0x66025819e8027) (w 0x62009c1990025 0x243e64019810e 0x1b1402d86a6803f 0x1a1c0008037019a)) (q (w 0x16fc32483390036 0xc38881130116 0x4c004874d0e4e 0x64388401b8332) (w 0x66400d80030026 0x6600483088027 0x6e3a582af05f5 0x6c15688df0731))))) (q (q (q (q (w 0x3d4006401b822a 0x842a281c08043 0x2e0cc80130016 0xc00586230201) (w 0x3200fc01f0027 0x2c001810101ba 0x6427b8a508007 0x1514004808b0b6a)) (q (w 0x7c00180130366 0x2602580da8007 0x1a9a005c19500e6 0x21e4196400d90f2) (w 0x28fc22040138a9e 0x6604586490f36 0x1e5a00fc1e10005 0x5bc001402188c2))) (q (q (w 0x9605a80028047 0xa013c23d0005 0x8fc0014029815e 0xbe1208002805b) (w 0xa01ac0cb0005 0x8bc0014037844e 0xee11880028073 0xa01ec3df0005)) (q (w 0x189c00140458166 0x1261328002808f 0xa026c2670005 0x48c00140518c72) (w 0x1660b4800280af 0xa02dc1030005 0x9d4001405d84e2 0x1860f7800280bf)))) (q (q (q (w 0xa021c0430005 0x264001400f801e 0xc6018800280cb 0xa033c1cd0005) (w 0x54001406990ee 0x27a42f880328007 0x187413b4015809e 0x1ae0f88033809e)) (q (w 0x16608985bf00b1 0xe2036c4350e95 0x17b411a403984c6 0x1741144075804a) (w 0x84a01cc039009e 0x6a4031404f8062 0x7c411d40338066 0x284a02ec025046a))) (q (q (w 0x18e012803104de 0x1a6039804b00d1 0xc400080630015 0x9bc353400b804a) (w 0x408b885f0336 0x1d3415687110062 0x402e800b0ef6 0x152005c0250062)) (q (w 0x94005805d81ba 0x1a1c0cd800c8017 0xab408c802b13c6 0x1dec3b5877d0e9a) (w 0xc4000804f0e22 0x2e02c80330016 0x374023822b0659 0x22005c00b001b))))))) (q (q (q (q (q (w 0x10c0054009810e 0xae01280548017 0x7140ed88d70041 0x6405b8247005e) (w 0x45c31e808b0b6a 0x106c12a83f68043 0x560058015005f 0x18402f821f00c9)) (q (w 0x151400881770312 0x8c001804d0092 0x151402f40038016 0x82008c00b04c6) (w 0x7c4748153068e 0x94008854500ea 0x10340f240118016 0xa40468445000e))) (q (q (w 0x344038401f813e 0x287452880f901ea 0x1ac036801f030a 0x16d432485f70fda) (w 0x6404581190236 0x2c00880390a8a 0x19ca008c0310002 0x289a00cc07708ce)) (q (w 0x44c0d685bf01a2 0x3d41a38069000e 0x11ac2a2802b04d2 0x9400a8003005e) (w 0x4401880010016 0x69c0fe802c8007 0x47402b80230386 0x12c00782450076)))) (q (q (q (w 0x2c0118101045a 0x7e145800a802b 0x400c81dd0155 0x192412c811313e6) (w 0x7740a840198116 0x96400c82450043 0x2c0458649003e 0x11ac00180110062)) (q (w 0x2e09e8003802a 0x82007c00f04f9 0x9f4039801b08d6 0x3c08c89e30202) (w 0x9400180dd018a 0xc4000801f0016 0x2a52001c0090003 0x40018135004e))) (q (q (w 0xc02581a48007 0x102000c001026a 0x1dc43ba8685098e 0xdc00b81448007) (w 0x1bc025814901b6 0x413c8001006a 0x16d402e80b68013 0x19c02282470116)) (q (w 0x2600080090222 0x2e000803504f1 0x5c13e80dd0149 0xdc0d4806f028a) (w 0x22c2da81490096 0x2e000800b04f2 0x6a42a2800d0149 0x12c01b808b0b6a))))) (q (q (q (q (w 0x3600082790292 0x5ec0708a430d5d 0x21e400681d70006 0x243c005865500a6) (w 0xdc22f81a90236 0x12c101814902a6 0x19c03f800704f2 0x400480250052)) (q (w 0xe0cc80018086 0xc09e80290025 0x1a4a005c5450013 0x361d080830ace) (w 0x32007c0fb1081 0x450e80f50016 0x3e09e8009001e 0x6cc2df80bf0151))) (q (q (w 0x2140038113011a 0x27c00080030146 0x4600780250052 0x39409680bb000d) (w 0x342fb8659010a 0x2c43c85610116 0x3c01280290002 0x17b401f400d8022)) (q (w 0x461568536801f 0x4e19680290279 0x14200ac0010332 0x4435f401781ba) (w 0x21407080770d96 0x1622008c001007a 0x1ab408b849d0ab2 0x21400a80110d42)))) (q (q (q (w 0xc00b80050002 0x160808015001a 0x662008c5450029 0x5e0008025027a) (w 0x62c44980a11439 0xf40518007017e 0x4642da85f702e6 0xc06e80110116)) (q (w 0x5c0008005002a 0x21c02d80d8800b 0x1400180dd001a 0x11c007801c800b) (w 0x14001801301ba 0x1f72002c8790007 0x29440e3818b04ba 0x2c00281b3007a))) (w 0x3e42d780090002 0x30012 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h32 h40 h55 h56 h59 h60 h61 h67 h79 h95 h96 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568013 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1355,Z2330,Z3758⟩,⟨(R u67 Z546 67),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3906⟩,⟨Z821,(R u40 (R u34 Z1916 34) 40),(R (R Z2964 u123 123) u125 125),Z4029⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),Z3505,Z4140⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1442 u96 96) u124 124),Z2359,Z3805⟩,⟨Z624,(R u98 Z1742 98),(R u60 Z2655 60),Z3928⟩,⟨Z924,Z1976,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4053⟩,⟨(R (R Z1177 u95 95) u119 119),Z2205,Z3575,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1496 u95 95) u125 125),(R u63 Z2390 63),Z3847⟩,⟨Z694,(R u67 Z1790 67),(R (R Z2750 u119 119) u125 125),Z3950⟩,⟨(R u18 Z986 18),(R u56 (R u40 Z2030 40) 56),(R u63 Z3246 63),Z4091⟩,⟨Z1214,(R u60 Z2243 60),Z3620,Z1214⟩⟩,⟨⟨(R u1 Z421 1),Z1533,Z2499,Z3877⟩,⟨(R u32 Z789 32),Z1860,(R u56 (R u40 Z2875 40) 56),Z3999⟩,⟨Z1043,(R (R Z2114 u73 73) u97 97),Z3341,Z4117⟩,⟨(R (R Z1285 u73 73) u81 81),Z2283,Z3699,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z1367 u59 59),Z2335,Z3764⟩,⟨(R u79 (R u67 Z556 67) 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3910⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R u60 Z2969 60),Z4036⟩,⟨(R u82 Z1113 82),Z2175,Z3521,Z4144⟩⟩,⟨⟨(R u1 Z213 1),Z1447,Z2364,Z3813⟩,⟨Z638,Z1752,(R (R Z2699 u120 120) u124 124),Z3932⟩,⟨(R Z940 u3 3),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3194,Z4057⟩,⟨Z1182,(R (R Z2221 u111 111) u123 123),Z3591,Z1182⟩⟩,⟨⟨Z336,(R u32 Z1501 32),(R Z2404 u15 15),Z3858⟩,⟨Z721,(R u40 (R u34 Z1800 34) 40),(R u56 Z2756 56),Z3954⟩,⟨(R u82 Z1000 82),Z2065,Z3317,Z4103⟩,⟨Z1239,Z2254,Z3637,Z1239⟩⟩,⟨⟨Z460,(R Z1548 u96 96),Z2525,Z3882⟩,⟨(R u32 Z794 32),Z1874,Z2920,Z4011⟩,⟨Z1051,(R u34 Z2122 34),Z3445,Z4123⟩,⟨(R u18 Z1306 18),(R Z2300 u61 61),Z3719,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1389 u95 95) u123 123),Z2343,Z3784⟩,⟨Z572,(R u34 Z1714 34),(R (R Z2641 u119 119) u123 123),Z3915⟩,⟨(R u82 Z907 82),(R Z1955 u104 104),Z2990,Z4041⟩,⟨Z1130,Z2185,Z3538,Z4152⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z1470 u61 61),Z2369,Z3828⟩,⟨(R u79 Z648 79),(R Z1769 u3 3),(R (R Z2722 u55 55) u61 61),Z3937⟩,⟨Z952,(R u40 Z2016 40),(R (R Z3199 u61 61) u64 64),Z4062⟩,⟨(R u32 Z1190 32),(R u60 Z2229 60),Z3602,(R u32 Z1190 32)⟩⟩,⟨⟨(R u79 Z346 79),Z1507,(R u40 Z2450 40),Z3863⟩,⟨(R u79 Z755 79),(R u98 Z1827 98),(R u56 Z2768 56),Z3960⟩,⟨(R u82 Z1012 82),Z2083,Z3323,Z4107⟩,⟨Z1251,Z2267,Z3651,Z1251⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 (R u32 Z1562 32) 63),Z2541,Z3886⟩,⟨(R u79 Z804 79),Z1892,(R (R Z2934 u59 59) u61 61),Z4020⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2134 34),Z3471,Z4128⟩,⟨(R u82 Z1322 82),Z2311,Z3735,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1393 u95 95) u123 123),Z2351,Z3791⟩,⟨Z614,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3922⟩,⟨(R u82 Z914 82),(R u40 Z1962 40),(R Z3015 u124 124),Z4045⟩,⟨(R Z1154 u55 55),(R Z2195 u59 59),Z3553,Z4159⟩⟩,⟨⟨Z310,Z1478,Z2379,Z3833⟩,⟨Z671,Z1780,Z2736,Z3944⟩,⟨(R u67 Z962 67),(R u56 (R u40 Z2021 40) 56),(R u128 Z3216 128),Z4083⟩,⟨(R u32 Z1199 32),(R u60 Z2235 60),Z3616,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z401 u104 104),(R u32 Z1514 32),(R u128 Z2477 128),Z3873⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1840 98),Z2789,Z3989⟩,⟨Z1032,Z2093,Z3331,Z4113⟩,⟨Z1265,(R Z2275 u124 124),Z3684,Z1265⟩⟩,⟨⟨Z528,(R u32 Z1608 32),(R u34 (R u18 Z2561 18) 34),Z3900⟩,⟨(R u79 Z810 79),Z1905,Z2958,Z4025⟩,⟨Z1076,(R u98 Z2152 98),Z3493,Z4134⟩,⟨(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3741,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1363 u28 28) u59 59),Z2331,Z3760⟩,⟨(R u67 Z547 67),(R (R u32 Z1630 32) u64 64),Z2594,Z3907⟩,⟨(R Z829 u96 96),(R u40 (R u34 Z1917 34) 40),Z2965,Z4031⟩,⟨(R u82 Z1107 82),Z2166,Z3506,Z4141⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1443 u96 96) u124 124),Z2361,Z3806⟩,⟨Z625,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 Z2656 60),Z3929⟩,⟨Z926,(R Z1984 u55 55),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4054⟩,⟨(R (R Z1179 u95 95) u119 119),Z2211,Z3577,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1497 u95 95) u125 125),(R u63 Z2394 63),Z3848⟩,⟨Z695,(R u67 Z1791 67),(R (R Z2752 u119 119) u125 125),Z3951⟩,⟨(R Z995 u28 28),(R u56 (R u40 Z2031 40) 56),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4093⟩,⟨(R (R Z1234 u96 96) u120 120),Z2245,Z3632,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z423 1),Z1534,Z2511,Z3879⟩,⟨Z790,Z1866,(R u56 (R u40 Z2878 40) 56),Z4002⟩,⟨Z1044,(R (R Z2115 u73 73) u97 97),Z3352,Z4118⟩,⟨(R (R Z1286 u73 73) u81 81),Z2287,Z3703,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1369,Z2337,Z3765⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3911⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z2972,Z4038⟩,⟨(R u82 Z1114 82),Z2177,Z3524,Z4147⟩⟩,⟨⟨Z249,Z1453,Z2365,Z3823⟩,⟨(R Z639 u15 15),Z1754,Z2700,Z3933⟩,⟨(R u67 Z949 67),(R (R Z2010 u111 111) u119 119),Z3195,Z4058⟩,⟨(R u32 Z1184 32),(R (R Z2222 u111 111) u123 123),Z3593,(R u32 Z1184 32)⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R u32 Z1502 32),Z2435,Z3859⟩,⟨Z722,(R u34 Z1801 34),(R u56 Z2757 56),Z3955⟩,⟨(R u82 Z1007 82),Z2070,Z3318,Z4104⟩,⟨Z1242,Z2256,Z3639,Z1242⟩⟩,⟨⟨Z471,(R Z1552 u96 96),(R (R Z2537 u81 81) u97 97),Z3883⟩,⟨(R u32 Z796 32),Z1880,Z2921,Z4015⟩,⟨Z1053,(R u34 Z2125 34),Z3446,Z4124⟩,⟨(R Z1311 u28 28),(R Z2302 u61 61),Z3722,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1390 u95 95) u123 123),Z2345,Z3786⟩,⟨(R Z590 u28 28),(R u34 Z1715 34),(R (R Z2642 u119 119) u123 123),Z3917⟩,⟨(R u82 Z909 82),Z1958,Z2997,Z4042⟩,⟨Z1141,Z2188,Z3539,Z4153⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1471 u61 61),Z2370,Z3829⟩,⟨Z654,Z1777,(R (R Z2724 u55 55) u61 61),Z3939⟩,⟨(R u67 Z953 67),(R u56 (R u40 Z2017 40) 56),(R (R Z3200 u61 61) u64 64),Z4064⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2230,Z3613,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z353,Z1510,(R u40 Z2453 40),Z3864⟩,⟨(R u79 Z761 79),(R u98 Z1828 98),Z2778,Z3981⟩,⟨Z1023,Z2086,Z3325,Z4108⟩,⟨Z1254,(R Z2270 u124 124),Z3661,Z1254⟩⟩,⟨⟨Z512,(R u63 Z1566 63),(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨(R u79 Z805 79),(R (R Z1900 u69 69) u97 97),(R (R Z2935 u59 59) u61 61),Z4022⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2145 98),Z3488,Z4130⟩,⟨(R u82 Z1323 82),Z2320,Z3737,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1423,Z2356,Z3792⟩,⟨Z615,(R u98 Z1737 98),Z2647,Z3923⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 Z1963 40),(R Z3017 u124 124),Z4047⟩,⟨(R Z1155 u55 55),(R Z2196 u59 59),Z3564,Z4161⟩⟩,⟨⟨Z316,Z1479,Z2380,Z3835⟩,⟨Z674,(R u67 Z1781 67),Z2745,Z3945⟩,⟨(R u67 Z963 67),(R u56 (R u40 Z2025 40) 56),(R u128 Z3218 128),Z4085⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u60 Z2239 60),Z3617,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z404 u104 104),(R u32 Z1515 32),(R u128 Z2480 128),Z3874⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1841 98),(R Z2805 u120 120),Z3993⟩,⟨Z1037,Z2096,Z3333,Z4114⟩,⟨Z1268,Z2276,Z3686,Z1268⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R u32 Z1620 32),(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨(R u79 Z812 79),(R u40 (R u34 Z1906 34) 40),(R (R Z2959 u123 123) u125 125),Z4026⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),Z3495,Z4135⟩,⟨(R u82 Z1332 82),(R Z2327 u125 125),Z3745,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1364 u28 28) u59 59),Z2332,Z3762⟩,⟨Z548,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2604,Z3908⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R u60 Z2966 60),Z4033⟩,⟨(R u82 Z1108 82),Z2170,Z3510,Z4142⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1445 u96 96) u124 124),Z2362,Z3808⟩,⟨Z628,Z1746,(R u60 (R u56 Z2664 56) 60),Z3930⟩,⟨Z935,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4055⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3579,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3849⟩,⟨Z701,(R u67 Z1792 67),Z2753,Z3952⟩,⟨(R u82 Z997 82),(R u40 Z2033 40),(R u128 (R u127 Z3293 127) 128),Z4097⟩,⟨Z1235,Z2250,Z3633,Z1235⟩⟩,⟨⟨(R u1 Z424 1),Z1535,Z2512,Z3880⟩,⟨(R u32 Z791 32),Z1867,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4005⟩,⟨Z1046,Z2117,Z3384,Z4119⟩,⟨Z1288,(R Z2297 u61 61),Z3716,Z1288⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1370,Z2339,Z3773⟩,⟨(R u67 Z558 67),(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),(R u60 Z2977 60),Z4039⟩,⟨(R u82 Z1115 82),Z2179,Z3525,Z4148⟩⟩,⟨⟨Z261,Z1455,Z2367,Z3826⟩,⟨(R Z640 u15 15),Z1763,Z2706,Z3934⟩,⟨Z950,(R u40 Z2013 40),Z3196,Z4059⟩,⟨(R u32 Z1187 32),Z2223,Z3594,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R u32 Z1503 32),(R u40 Z2446 40),Z3860⟩,⟨(R u79 Z751 79),(R u40 (R u34 Z1810 34) 40),Z2762,Z3956⟩,⟨(R u82 Z1009 82),Z2076,Z3319,Z4105⟩,⟨Z1247,Z2258,Z3641,Z1247⟩⟩,⟨⟨Z498,(R u63 (R u32 Z1557 32) 63),(R (R Z2538 u81 81) u97 97),Z3884⟩,⟨(R u32 Z797 32),Z1881,Z2922,Z4017⟩,⟨Z1058,(R u34 Z2128 34),Z3458,Z4126⟩,⟨(R u82 Z1316 82),Z2307,Z3732,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z1391 u123 123),Z2348,Z3787⟩,⟨Z610,(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3918⟩,⟨(R u82 Z910 82),(R u40 Z1959 40),Z2998,Z4043⟩,⟨(R Z1151 u55 55),(R Z2191 u59 59),Z3540,Z4155⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1472 u61 61),Z2371,Z3830⟩,⟨(R u79 Z660 79),Z1778,(R (R Z2726 u55 55) u61 61),Z3941⟩,⟨(R u67 Z960 67),(R u56 (R u40 Z2019 40) 56),(R (R Z3201 u61 61) u64 64),Z4079⟩,⟨(R u56 Z1192 56),(R u60 Z2231 60),Z3614,(R u56 Z1192 56)⟩⟩,⟨⟨(R u40 Z362 40),(R u32 Z1512 32),(R Z2458 u64 64),Z3866⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1829 98),Z2787,Z3983⟩,⟨Z1025,Z2089,Z3327,Z4109⟩,⟨Z1259,(R Z2273 u124 124),Z3665,Z1259⟩⟩,⟨⟨Z516,(R u63 Z1568 63),(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨(R u79 Z807 79),(R (R Z1901 u69 69) u97 97),(R (R Z2938 u59 59) u61 61),Z4023⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2148 98),Z3489,Z4132⟩,⟨(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3738,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z158,Z1428,Z2357,Z3801⟩,⟨Z616,(R u98 Z1739 98),(R u60 (R u56 Z2652 56) 60),Z3924⟩,⟨Z917,Z1969,(R u60 Z3085 60),Z4049⟩,⟨Z1156,Z2198,Z3572,Z4166⟩⟩,⟨⟨(R (R Z322 u3 3) u15 15),Z1490,(R u63 Z2385 63),Z3837⟩,⟨Z675,(R u67 Z1782 67),(R (R Z2747 u119 119) u125 125),Z3947⟩,⟨Z970,(R u56 (R u40 Z2027 40) 56),Z3222,Z4087⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u60 Z2240 60),Z3618,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1516 32),(R (R Z2483 u104 104) u111 111),Z3875⟩,⟨Z777,Z1852,(R u56 (R u40 Z2871 40) 56),Z3995⟩,⟨Z1038,Z2102,Z3335,Z4115⟩,⟨Z1274,Z2277,Z3691,Z1274⟩⟩,⟨⟨(R u79 Z544 79),(R u32 (R Z1627 u28 28) 32),(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨Z816,(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z4027⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3496,Z4136⟩,⟨(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3752,(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1366 u28 28) u59 59),Z2333,Z3763⟩,⟨(R u79 (R u67 Z555 67) 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3909⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R u60 Z2968 60),Z4034⟩,⟨(R u82 Z1109 82),Z2171,Z3517,Z4143⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1446 u96 96) u124 124),Z2363,Z3810⟩,⟨Z637,Z1751,(R u60 (R u56 Z2665 56) 60),Z3931⟩,⟨(R Z938 u3 3),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3177,Z4056⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3589,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z335 79),Z1500,(R u63 Z2399 63),Z3854⟩,⟨Z720,Z1799,(R u56 Z2755 56),Z3953⟩,⟨(R u82 Z998 82),Z2064,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z4101⟩,⟨Z1236,Z2253,Z3635,Z1236⟩⟩,⟨⟨(R u1 Z426 1),Z1536,Z2513,Z3881⟩,⟨(R u32 Z793 32),Z1868,Z2912,Z4007⟩,⟨Z1048,(R u34 Z2119 34),Z3434,Z4121⟩,⟨(R u18 Z1297 18),(R Z2299 u61 61),Z3718,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1388 u95 95),Z2341,Z3774⟩,⟨Z569,(R u34 (R u1 Z1669 1) 34),Z2636,Z3913⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),(R u60 Z2978 60),Z4040⟩,⟨Z1129,Z2183,Z3536,Z4151⟩⟩,⟨⟨Z288,(R Z1469 u61 61),Z2368,Z3827⟩,⟨(R u79 Z647 79),(R Z1768 u3 3),(R (R Z2721 u55 55) u61 61),Z3935⟩,⟨(R u67 Z951 67),(R u56 (R u40 Z2014 40) 56),(R (R Z3198 u61 61) u64 64),Z4060⟩,⟨(R u56 Z1189 56),(R u60 Z2226 60),Z3596,(R u56 Z1189 56)⟩⟩,⟨⟨(R u67 Z345 67),(R u32 Z1504 32),Z2448,Z3861⟩,⟨(R u79 Z752 79),(R u40 (R u34 Z1811 34) 40),(R u56 Z2767 56),Z3958⟩,⟨(R u82 Z1011 82),Z2077,Z3321,Z4106⟩,⟨Z1248,Z2262,Z3644,Z1248⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u63 (R u32 Z1560 32) 63),(R (R Z2539 u81 81) u97 97),Z3885⟩,⟨(R Z799 u15 15),Z1886,(R (R Z2933 u59 59) u61 61),Z4018⟩,⟨Z1064,(R u34 Z2131 34),Z3469,Z4127⟩,⟨(R u82 Z1319 82),Z2309,Z3733,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1392 u95 95) u123 123),Z2349,Z3789⟩,⟨Z613,(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3920⟩,⟨(R u82 Z912 82),(R u40 Z1960 40),Z3001,Z4044⟩,⟨(R Z1153 u55 55),(R Z2193 u59 59),Z3543,Z4157⟩⟩,⟨⟨Z300,(R Z1473 u61 61),Z2377,Z3832⟩,⟨(R (R Z669 u69 69) u73 73),(R u67 Z1779 67),Z2732,Z3943⟩,⟨Z961,(R u40 Z2020 40),(R Z3203 u64 64),Z4081⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u60 Z2233 60),Z3615,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u40 Z363 40),(R u32 Z1513 32),(R u128 Z2473 128),Z3868⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1839 98),Z2788,Z3985⟩,⟨Z1027,Z2091,Z3328,Z4111⟩,⟨Z1262,(R Z2274 u124 124),Z3682,Z1262⟩⟩,⟨⟨Z522,(R u63 Z1571 63),(R u34 (R u18 Z2560 18) 34),Z3898⟩,⟨(R u79 Z808 79),(R (R Z1903 u69 69) u97 97),Z2948,Z4024⟩,⟨(R (R Z1075 u69 69) u81 81),(R u98 Z2151 98),Z3491,Z4133⟩,⟨(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3739,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z1441 u96 96),Z2358,Z3803⟩,⟨Z618,(R u98 Z1740 98),(R u56 Z2654 56),Z3926⟩,⟨Z922,Z1973,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4051⟩,⟨(R Z1176 u95 95),Z2200,Z3574,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),(R (R Z1495 u95 95) u125 125),(R u63 Z2388 63),Z3840⟩,⟨Z687,Z1789,(R (R Z2748 u119 119) u125 125),Z3949⟩,⟨(R u18 Z971 18),(R u56 (R u40 Z2028 40) 56),(R Z3228 u125 125),Z4088⟩,⟨Z1211,(R u60 Z2242 60),Z3619,Z1211⟩⟩,⟨⟨(R u1 Z420 1),Z1525,Z2488,Z3876⟩,⟨Z788,Z1854,(R u56 Z2872 56),Z3997⟩,⟨Z1039,(R (R Z2112 u73 73) u97 97),Z3339,Z4116⟩,⟨(R (R Z1282 u73 73) u81 81),Z2278,Z3697,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u79 Z545 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3904⟩,⟨Z818,(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),Z4028⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3498,Z4138⟩,⟨Z1341,Z2329,Z3756,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
