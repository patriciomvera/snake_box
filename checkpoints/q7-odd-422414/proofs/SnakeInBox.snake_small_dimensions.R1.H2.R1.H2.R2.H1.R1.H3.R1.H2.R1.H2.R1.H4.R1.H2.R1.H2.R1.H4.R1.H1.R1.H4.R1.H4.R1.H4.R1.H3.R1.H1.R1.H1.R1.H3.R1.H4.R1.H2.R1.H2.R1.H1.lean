import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2568070 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241680498) (lf 90119) (lf 90119)) (lf 1400875) (lf 7315628109) (lf 1121530463204868280)) (node (node (lf 43431850270727) (lf 133055269191766) (lf 43431850270727) (lf 43431850270727)) (lf 92487031301390908245950482) (lf 119311441748119) (lf 3326251)) (node (lf 118209782145171) (lf 106115288604825) (lf 16309346531) (lf 3514795)) (node (lf 15100780697) (lf 1581245) (lf 9298240007367613317292) (lf 10200834072))) (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 53331750412305) (lf 16980476092)) (node (node (lf 10035244958226898321416) (lf 16643981413) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 7852204085) (lf 66526963769429) (lf 3522871)) (node (lf 32437673615379) (lf 103916399648923) (lf 127558852821158) (lf 3244397)) (node (lf 1400995) (lf 1630279) (lf 7852679219) (lf 86871887822876))) (node (node (node (lf 13745036271623) (lf 117660629778496) (lf 13745036271623) (lf 13745036271623)) (lf 166029477363750) (lf 47834460741651) (lf 3211529)) (node (lf 14161191059) (lf 1396146674501828646) (lf 136903762043033) (lf 3260741)) (node (lf 51129237069837) (lf 68723839311917) (lf 136904835915977) (lf 3449251)) (node (lf 3691323431) (lf 7047028807) (lf 66528306159701) (lf 100066161770526))) (node (node (node (lf 10403029131) (lf 16643981379) (lf 10403029131) (lf 10403029131)) (lf 62126769446929) (lf 6241853525) (lf 3408159)) (node (lf 47832447000599) (lf 66524816023607) (lf 14094516378) (lf 3162451)) (node (lf 10671579279) (lf 139100905906333) (lf 15839346858) (lf 85771570872336)) (node (lf 2751782921) (lf 15638012041) (lf 9150688575524852891828) (lf 12482723875)))) (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (lf 10994520700901422022666) (lf 14027432077) (lf 207816020082746)) (node (node (lf 2080497675) (lf 15369764960) (lf 2080497675) (lf 2080497675)) (lf 133603213631667) (lf 118761685926038) (lf 3457327)) (node (lf 6715326495144419672198) (lf 7084382990303170461848) (lf 893029) (lf 3260771)) (node (lf 12953264273) (lf 614467) (lf 1657386792527921200) (lf 105563317338136))) (node (node (node (lf 4764917767) (lf 12482887738) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 62128917192721) (lf 3195139)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622771) (lf 53332287234073) (lf 3522875)) (node (lf 10537361555) (lf 12550758555) (lf 66528037642343) (lf 3441009)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 63228563054643) (lf 10469531676))) (node (node (node (lf 110512261111943) (lf 126456722931776) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 133605092925651) (lf 3490065)) (node (lf 12013756563) (lf 12416639155) (lf 136904298930377) (lf 3211591)) (node (lf 10478164998020038606860) (lf 106115557187757) (lf 136905372803241) (lf 3162491)) (node (lf 6912663591) (lf 5436416009) (lf 112434676543674628493180980) (lf 10603839518))) (node (node (node (lf 11476787339) (lf 827470) (lf 11476787339) (lf 11476787339)) (lf 132503030800529) (lf 7852433429) (lf 3522847)) (node (lf 30238650327047) (lf 35737953542169) (lf 68725987057741) (lf 3424599)) (node (lf 10671579279) (lf 1581215) (lf 68727060930637) (lf 105562780467216)) (node (lf 7046832169) (lf 1486229663507824650) (lf 66528305946681) (lf 548899)))) (node (node (node (node (lf 1335435) (lf 12214452278) (lf 1335435) (lf 1335435)) (lf 837764100167843978) (lf 1504246261309063182) (lf 8389501021)) (node (node (lf 43432789794823) (lf 136354475212896) (lf 43432789794823) (lf 43432789794823)) (lf 8929043885775664726162) (lf 1777753) (lf 3277107)) (node (lf 10330573028832560988168) (lf 4094124059) (lf 1941733) (lf 3424615)) (node (lf 864778000343957648) (lf 11953940565911115726914) (lf 132507057660081) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 15369453626) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 132506252353737) (lf 3326211)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 123709622509781) (lf 3440961)) (node (lf 10671579275) (lf 35738222026805) (lf 66528037642313) (lf 3539313)) (node (lf 1417385) (lf 118210990497927) (lf 133605898215603) (lf 15369207836))) (node (node (node (lf 1138699) (lf 138551351017536) (lf 1138699) (lf 1138699)) (lf 4362477609) (lf 16309215443) (lf 3293463)) (node (lf 954862087250813074) (lf 12416639127) (lf 9150593986187843240136) (lf 3244363)) (node (lf 1302559) (lf 139100906021045) (lf 8855486620552901755048) (lf 3277179)) (node (lf 127005875314855) (lf 14027399367) (lf 139104664576213) (lf 15369224222))) (node (node (node (lf 13624500363) (lf 16241279054) (lf 13624500363) (lf 13624500363)) (lf 1080969475564863632) (lf 16443416725) (lf 3260709)) (node (lf 84023517438318590189256710) (lf 66524816023577) (lf 1843297) (lf 3277145)) (node (lf 10671562897) (lf 105565600006302) (lf 16175177933) (lf 123154966773776)) (node (lf 11879653543) (lf 1663115) (lf 1693419988130136120) (lf 14362001443)))) (node (node (node (node (lf 1006706695) (lf 15369420854) (lf 1006706695) (lf 1006706695)) (lf 3020251149) (lf 53331750412365) (lf 139104664527037)) (node (node (lf 86871083442314) (lf 16107044965) (lf 86871083442314) (lf 86871083442314)) (lf 4094074931) (lf 66526963769431) (lf 3408183)) (node (lf 1269787) (lf 11584825526706189451290) (lf 1612345848116297766) (lf 3178857)) (node (lf 352291) (lf 1745101) (lf 132506722107568) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1080987069898653896) (lf 3514795)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 9002857885867424759956) (lf 136904298930391) (lf 3547567)) (node (lf 6862900449933387776138) (lf 68723570860061) (lf 108807751488355205353373736) (lf 3342709)) (node (lf 1876141) (lf 126457260597382) (lf 1099011914909499570) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 827459) (lf 5033287691) (lf 5033287691)) (lf 7583703057) (lf 1089988771796639890) (lf 3244315)) (node (lf 30238247673875) (lf 31339772813337) (lf 14161633435) (lf 3440975)) (node (lf 157232243359766) (lf 139101174472885) (lf 15906463915) (lf 3391869)) (node (lf 1035927981128999074) (lf 14564335817) (lf 139104933028021) (lf 136350046027806))) (node (node (node (lf 112711552868493) (lf 14362124374) (lf 112711552868493) (lf 112711552868493)) (lf 63225610018867) (lf 1540279456911474710) (lf 3326247)) (node (lf 100615582834823) (lf 136901614297257) (lf 193520556769360) (lf 3375457)) (node (lf 15100797073) (lf 175926223011896) (lf 15906480301) (lf 136349106503696)) (node (lf 12416589993) (lf 7315497035) (lf 136905574121688) (lf 15436374118))))) (node (node (node (node (node (lf 155659) (lf 16643981347) (lf 155659) (lf 155659)) (lf 3959791659) (lf 14027432139) (lf 1024115)) (node (node (lf 2080514063) (lf 136353804124246) (lf 2080514063) (lf 2080514063)) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3359023)) (node (lf 118208171532423) (lf 136902151184553) (lf 1089997568963535010) (lf 3539297)) (node (lf 12953297041) (lf 1581233) (lf 1974385) (lf 10939990040))) (node (node (node (lf 2617368583) (lf 138550679928886) (lf 2617368583) (lf 2617368583)) (lf 4094009357) (lf 62127843434513) (lf 139104597409980)) (node (node (lf 10035389090457605750796) (lf 16644874360) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 4094074901) (lf 53332287332377) (lf 3211577)) (node (lf 32437673615371) (lf 103916399583387) (lf 127558852591782) (lf 3309933)) (node (lf 1466531) (lf 47834058006599) (lf 64329148424243) (lf 100066027552796))) (node (node (node (lf 9740205152083120300038) (lf 123158187999296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 166029477363726) (lf 12470512451469814947906) (lf 3293449)) (node (lf 10403111059) (lf 1396146674501828630) (lf 136904298930389) (lf 3293509)) (node (lf 51131384569883) (lf 68723839311901) (lf 136904835915945) (lf 3473785)) (node (lf 6912548903) (lf 4899528713) (lf 68727597867061) (lf 102265185058846))) (node (node (node (lf 11476770955) (lf 16912449603) (lf 11476770955) (lf 11476770955)) (lf 132504104607917) (lf 5973385237) (lf 3440927)) (node (lf 30238650327059) (lf 31339772715033) (lf 14094516378) (lf 3293523)) (node (lf 1302683) (lf 7084401006900703232156) (lf 129757540335786) (lf 86871082516496)) (node (lf 7046766631) (lf 8560262142083443769480) (lf 9298262528114529304756) (lf 12483584058)))) (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 12550774955) (lf 15906480269) (lf 2072701)) (node (node (lf 43432789794827) (lf 126458870415456) (lf 43432789794827) (lf 43432789794827)) (lf 133602945163411) (lf 972895731106496662) (lf 3506479)) (node (lf 1253401) (lf 1531963) (lf 958565) (lf 3309923)) (node (lf 15100747921) (lf 680003) (lf 1657386792527724592) (lf 10201096216))) (node (node (node (lf 9597689991) (lf 117660227125306) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 132506252353741) (lf 3227907)) (node (node (lf 1204243) (lf 133056342933606) (lf 1204243) (lf 1204243)) (lf 12685058227) (lf 66526963769369) (lf 3277117)) (node (lf 10537361547) (lf 102816351084699) (lf 62129454243881) (lf 3457393)) (node (lf 1384611) (lf 98530627489893313900199942) (lf 134706483716307) (lf 10469621788))) (node (node (node (lf 110511187435657) (lf 131954281152576) (lf 110511187435657) (lf 110511187435657)) (lf 4362477613) (lf 118211795902611) (lf 3522833)) (node (lf 14161240211) (lf 101717107957927) (lf 123709622395033) (lf 3293511)) (node (lf 10537361557) (lf 106115557187741) (lf 132506789159081) (lf 3187075)) (node (lf 6912532487) (lf 7047159881) (lf 139104933028083) (lf 117658348077086))) (node (node (node (lf 13624270987) (lf 1876046) (lf 13624270987) (lf 13624270987)) (lf 132504104607889) (lf 14564368595) (lf 3178789)) (node (lf 47830836371463) (lf 66524816023605) (lf 53332555702301) (lf 3473751)) (node (lf 10671595673) (lf 1532087) (lf 68727060930605) (lf 9664225296)) (node (lf 3825541129) (lf 1679563) (lf 66527500640313) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1504246261309030414) (lf 8389500989)) (node (node (lf 5301723143) (lf 138553498501216) (lf 5301723143) (lf 5301723143)) (lf 8929061900174174208146) (lf 53332287348821) (lf 3309875)) (node (lf 14563877015) (lf 3959840811) (lf 2007269) (lf 3457383)) (node (lf 1008911880251736216) (lf 1679561) (lf 132506990739664) (lf 10201374744))) (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 123709085524113) (lf 3350935)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 136903762043093) (lf 3473729)) (node (lf 12550660251) (lf 35738222026797) (lf 66528037642281) (lf 3178869)) (node (lf 1482921) (lf 127007083520135) (lf 134156727894226) (lf 126454307012636))) (node (node (node (lf 1812045835) (lf 639043) (lf 1812045835) (lf 1812045835)) (lf 7583703081) (lf 14430134419) (lf 3424537)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 8265118743802991411352) (lf 3293515)) (node (lf 17044242358287) (lf 103916399599773) (lf 9150634525732254580904) (lf 3309947)) (node (lf 127004935774343) (lf 14564270279) (lf 139104664576181) (lf 126454441230366))) (node (node (node (lf 15944059559947) (lf 16643981390) (lf 15944059559947) (lf 15944059559947)) (lf 1080969475564830864) (lf 1761367) (lf 3309861)) (node (lf 100615582834835) (lf 94298575369917379513745432) (lf 1585320401323098192) (lf 3293529)) (node (lf 12953313433) (lf 1581121) (lf 16175177901) (lf 126453501706256)) (node (lf 12416524455) (lf 1679437) (lf 1693419987324829752) (lf 14362632278)))) (node (node (node (node (lf 1543577607) (lf 126456051843126) (lf 1543577607) (lf 1543577607)) (lf 7315234859) (lf 62127843434573) (lf 16980541676)) (node (node (lf 86871083442310) (lf 16108003440) (lf 86871083442310) (lf 86871083442310)) (lf 7852171315) (lf 53332287348761) (lf 3424567)) (node (lf 17044376608787) (lf 12685107379) (lf 1612345848116068390) (lf 3211625)) (node (lf 417827) (lf 1876173) (lf 1085497268139327664) (lf 133051108442136))) (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 1008921229187940496) (lf 3547567)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 1499191) (lf 123709622509721) (lf 3178821)) (node (lf 1286173) (lf 35738221977629) (lf 136905372803303) (lf 3252619)) (node (lf 1876149) (lf 126458200121478) (lf 133605831098546) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 62126769446957) (lf 1744981) (lf 3326235)) (node (lf 30238650343447) (lf 66524279136309) (lf 1720522) (lf 3457359)) (node (lf 157232243359758) (lf 139101174472877) (lf 15235375275) (lf 3416479)) (node (lf 1035920284480454790) (lf 15638077641) (lf 136905641074869) (lf 138549069316126))) (node (node (node (lf 918828891648401546) (lf 15369683030) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284424723) (lf 1540279456911376406) (lf 3162411)) (node (lf 118207768879239) (lf 136901614297241) (lf 15101264080) (lf 3440993)) (node (lf 15101075615) (lf 175926223011888) (lf 139104396091597) (lf 138548129792016)) (node (lf 11879653513) (lf 6241787981) (lf 136905574121656) (lf 16107044899))))) (node (node (node (node (node (lf 548875) (lf 16644333688) (lf 548875) (lf 548875)) (lf 3020251147) (lf 15906480331) (lf 1024059)) (node (node (lf 43432789811215) (lf 138552827412566) (lf 43432789811215) (lf 43432789811215)) (lf 133602945179827) (lf 118761685926086) (lf 3408175)) (node (lf 118209782210711) (lf 136902151184537) (lf 827491) (lf 3162467)) (node (lf 15100780689) (lf 106115557171377) (lf 62129454063665) (lf 100065759117336))) (node (node (node (lf 4764852231) (lf 105565599039546) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 62128917192781) (lf 3162371)) (node (node (lf 10035389090457605750792) (lf 16912449637) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7852236853) (lf 66526426865689) (lf 3359035)) (node (lf 10404224881745549475850) (lf 12550824107) (lf 127008761233574) (lf 3285391)) (node (lf 1859747) (lf 56630151028807) (lf 7718330419) (lf 102265050841116))) (node (node (node (lf 9740205152083657170950) (lf 12885729344) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 166029477330958) (lf 12470512450370236071954) (lf 3326217)) (node (lf 12013723795) (lf 1396146674501730326) (lf 123709622493337) (lf 3342661)) (node (lf 51131384569877) (lf 95509714816837451367415836) (lf 128108608430249) (lf 3506553)) (node (lf 56628540153895) (lf 5973352521) (lf 66528305913909) (lf 105563719991326))) (node (node (node (lf 13624254603) (lf 14362001486) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 7852499029) (lf 3473695)) (node (lf 47830836371475) (lf 66524279136297) (lf 68725987057749) (lf 3342675)) (node (lf 1302671) (lf 1581243) (lf 15168258218) (lf 100065222246416)) (node (lf 3825606697) (lf 1663051) (lf 9298276040562678857908) (lf 12885426211)))) (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (lf 11611234443) (lf 1062963875027697804) (lf 8389566557)) (node (node (lf 5301723147) (lf 131956428636256) (lf 5301723147) (lf 5301723147)) (lf 133603213598867) (lf 118761685827734) (lf 3522863)) (node (lf 48929945346057) (lf 4094124083) (lf 1876195) (lf 3342691)) (node (lf 15101075609) (lf 811075) (lf 1657386792259289136) (lf 10201186328))) (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (lf 11611234445) (lf 123709085556881) (lf 3285391)) (node (node (lf 1812111379) (lf 136354877866086) (lf 1812111379) (lf 1812111379)) (lf 12148170901) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 12550643867) (lf 846779546229620890) (lf 66527500755017) (lf 3482023)) (node (lf 1417379) (lf 98531217821732469624815622) (lf 134706483716275) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 133053792796736) (lf 110512261177481) (lf 110512261177481)) (lf 3288702993) (lf 16309199059) (lf 3391763)) (node (lf 14161436819) (lf 101717107957911) (lf 136904298930329) (lf 3342663)) (node (lf 12684861595) (lf 139101174472891) (lf 136904835670185) (lf 3219847)) (node (lf 56628540137479) (lf 5973286921) (lf 136905641320661) (lf 123155906297886))) (node (node (node (lf 11476885643) (lf 15435874382) (lf 11476885643) (lf 11476885643)) (lf 864788446778294416) (lf 16443416787) (lf 3195173)) (node (lf 47832447049751) (lf 35737953443865) (lf 68725987057693) (lf 3490135)) (node (lf 10671595665) (lf 1532063) (lf 13429788191944442740780) (lf 9664315408)) (node (lf 7046897705) (lf 13758980235) (lf 1693419988130267224) (lf 639011)))) (node (node (node (node (lf 89070240874630) (lf 123157516910646) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 1504245711217672206) (lf 8389369917)) (node (node (lf 5301854223) (lf 15435874405) (lf 5301854223) (lf 5301854223)) (lf 1482805) (lf 66526426882133) (lf 3326259)) (node (lf 14563877013) (lf 3959840795) (lf 1892455) (lf 3506535)) (node (lf 1008911880251736208) (lf 1745097) (lf 132506990739632) (lf 15369175064))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 132505178546321) (lf 3449251)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 16443220149) (lf 119311441764505) (lf 3506497)) (node (lf 12550627475) (lf 35738222026781) (lf 108807456308923179341512744) (lf 3277173)) (node (lf 1876137) (lf 127008023044231) (lf 134156727894194) (lf 131951865233436))) (node (node (node (lf 1812062219) (lf 14362001475) (lf 1812062219) (lf 1812062219)) (lf 4362477585) (lf 133605092909203) (lf 3522841)) (node (lf 1237015) (lf 1515577) (lf 9150562459341049888920) (lf 3342667)) (node (lf 1288046537603203086) (lf 139100906021037) (lf 9150666052578913616040) (lf 3342715)) (node (lf 127005875298439) (lf 15638012103) (lf 134706483601589) (lf 131951999451166))) (node (node (node (lf 24740957921293) (lf 16912449614) (lf 24740957921293) (lf 24740957921293)) (lf 1466419) (lf 48934106488855) (lf 3326245)) (node (lf 118207768879251) (lf 94300641405253634983526424) (lf 193520556802136) (lf 3244381)) (node (lf 15100797081) (lf 35738222010417) (lf 16980484301) (lf 131951059927056)) (node (lf 11342766217) (lf 5436448843) (lf 136905641238745) (lf 15033172003)))) (node (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 53331750412361) (lf 139104597409980)) (node (node (lf 86871016292486) (lf 16241279077) (lf 86871016292486) (lf 86871016292486)) (lf 4094107701) (lf 66526426882121) (lf 3473719)) (node (lf 17044376608779) (lf 12685107371) (lf 1612345298024710182) (lf 3309929)) (node (lf 811043) (lf 1876181) (lf 1990771) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 3288653839) (lf 1080978823225868432) (lf 3383707)) (node (lf 82814444134824463330082835) (lf 31339772796951) (lf 136903762043081) (lf 3195205)) (node (lf 33537051025429) (lf 68723839311925) (lf 132506789404873) (lf 3375481)) (node (lf 1026919682631073954) (lf 1646665) (lf 2007157) (lf 10603487262))) (node (node (node (lf 5033385995) (lf 16107044931) (lf 5033385995) (lf 5033385995)) (lf 35737416572945) (lf 5973385299) (lf 3391773)) (node (lf 47830836387863) (lf 35737953558569) (lf 1720474) (lf 3490127)) (node (lf 157232243326990) (lf 139101174472861) (lf 15839543498) (lf 3383707)) (node (lf 1384489) (lf 14027399305) (lf 139104664330421) (lf 12214255651))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 1540278906820018198) (lf 3244331)) (node (lf 118209782161559) (lf 136902151184565) (lf 1859683) (lf 3473761)) (node (lf 10537345169) (lf 175926222979120) (lf 139104396091565) (lf 85772107743256)) (node (lf 15637815465) (lf 7315529805) (lf 136905573990584) (lf 16107462768))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3959775243) (lf 15906513101) (lf 942139)) (node (node (lf 5301739535) (lf 15033213024) (lf 5301739535) (lf 5301739535)) (lf 133603213615283) (lf 972895731106496662) (lf 3440943)) (node (lf 118209782145159) (lf 136901614182553) (lf 860261) (lf 3228003)) (node (lf 15101075613) (lf 581699) (lf 1657386792527921232) (lf 102264782405656))) (node (node (node (lf 2617434119) (lf 12482797626) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 62128917192777) (lf 3187075)) (node (node (lf 14026940559) (lf 16913309820) (lf 14026940559) (lf 14026940559)) (lf 7852171285) (lf 66526963769417) (lf 3391803)) (node (lf 10671595675) (lf 12550824091) (lf 1908841) (lf 3375473)) (node (lf 368681) (lf 56630687948871) (lf 7718199347) (lf 105563585773596))) (node (node (node (lf 110511187370119) (lf 15369502784) (lf 110511187370119) (lf 110511187370119)) (lf 166029074677774) (lf 14430150867) (lf 3457297)) (node (lf 14161207443) (lf 1396146124410372118) (lf 136903762026649) (lf 3162439)) (node (lf 10478164998020038606868) (lf 106115557187765) (lf 136905372803273) (lf 3539321)) (node (lf 3691307015) (lf 7047094345) (lf 112434528969722038816768052) (lf 10603749406))) (node (node (node (lf 10403045515) (lf 15033172046) (lf 10403045515) (lf 10403045515)) (lf 132504104607913) (lf 6241820693) (lf 3490079)) (node (lf 47832446984211) (lf 66524279136281) (lf 53332555767837) (lf 3359063)) (node (lf 10671579287) (lf 1581239) (lf 1941613) (lf 102264245534736)) (node (lf 3288670217) (lf 43435877294091) (lf 2039929) (lf 12886237248)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 12550758539) (lf 1504246261309063238) (lf 8389566525)) (node (node (lf 2080497671) (lf 133055940280416) (lf 2080497671) (lf 2080497671)) (lf 6863008549520194945170) (lf 118211594469526) (lf 3162419)) (node (lf 10330573028832560988180) (lf 4094124075) (lf 1908965) (lf 3359079)) (node (lf 15101075601) (lf 696397) (lf 132507057856689) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 12483076154) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 132505178579089) (lf 3293443)) (node (node (lf 3422724115) (lf 138553901154406) (lf 3422724115) (lf 3422724115)) (lf 16443154611) (lf 103972048137830297449857048) (lf 3375425)) (node (lf 10671579283) (lf 1548349) (lf 66527500754985) (lf 3506545)) (node (lf 1482915) (lf 127008023060679) (lf 134706483585203) (lf 123155772080156))) (node (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (lf 7583703085) (lf 14295916691) (lf 3162391)) (node (lf 7748434236364146507923) (lf 12416639143) (lf 136903761928345) (lf 3162443)) (node (lf 846763051944411276) (lf 103916399665309) (lf 9150666052579048063144) (lf 3244411)) (node (lf 88859811120682653817520134) (lf 7047028745) (lf 136905641320629) (lf 10604027934))) (node (node (node (lf 13624369291) (lf 16107044942) (lf 13624369291) (lf 13624369291)) (lf 1080969475564863656) (lf 16443449557) (lf 3227941)) (node (lf 47832446984199) (lf 66524816023593) (lf 12839492372788570325020) (lf 3539287)) (node (lf 15100797085) (lf 1499295) (lf 16980517101) (lf 117657408552976)) (node (lf 7046766601) (lf 13758980235) (lf 1693419988130267192) (lf 1335374)))) (node (node (node (node (lf 1105927) (lf 12214640694) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 1712209) (lf 14020088509751603462204)) (node (node (lf 87420906365067) (lf 15436914790) (lf 87420906365067) (lf 87420906365067)) (lf 3825639475) (lf 53332287348809) (lf 3359031)) (node (lf 7969822186296669536392) (lf 3959775259) (lf 1612345848116297798) (lf 3539303)) (node (lf 319523) (lf 1876169) (lf 132506990543024) (lf 126454038577176))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 132506252353681) (lf 3482023)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 16443154581) (lf 123709622509769) (lf 3522881)) (node (lf 12550627467) (lf 68723839311931) (lf 108807751456828358694338600) (lf 3309941)) (node (lf 1482925) (lf 117661167575174) (lf 134156727763122) (lf 133051376877596))) (node (node (node (lf 2885804043) (lf 15033172035) (lf 2885804043) (lf 2885804043)) (lf 7583834161) (lf 16309182611) (lf 3162395)) (node (lf 17044108140563) (lf 35737953558581) (lf 9150593986187708924056) (lf 3359055)) (node (lf 1288046537603203086) (lf 139100906021021) (lf 15906660555) (lf 3375485)) (node (lf 819747502366670982) (lf 13490512009) (lf 139104933028053) (lf 133051511095326))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 32439284441139) (lf 1540279456911474758) (lf 3162407)) (node (lf 118208171548823) (lf 136901614297269) (lf 193520556802128) (lf 3318163)) (node (lf 12953313425) (lf 1441187618913452080) (lf 16980484269) (lf 133050571571216)) (node (lf 15637749927) (lf 6241755211) (lf 136905641238713) (lf 15435874339)))) (node (node (node (node (lf 4764803079) (lf 133053121708086) (lf 4764803079) (lf 4764803079)) (lf 3288702989) (lf 62128917192783) (lf 16980541628)) (node (node (lf 1187857) (lf 16242221170) (lf 1187857) (lf 1187857)) (lf 3825639445) (lf 66526426882073) (lf 3506487)) (node (lf 32437673631771) (lf 12685107355) (lf 127558852821190) (lf 3342697)) (node (lf 1368227) (lf 125358554317000) (lf 7852679267) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 12885540928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 2886000655) (lf 1728595) (lf 3178761)) (node (lf 10403094675) (lf 31339772698647) (lf 119311441666201) (lf 3227973)) (node (lf 33537051025421) (lf 35738221912093) (lf 132506789404841) (lf 3424633)) (node (lf 1368103) (lf 5973286983) (lf 68727597867123) (lf 10940039198))) (node (node (node (lf 5033517067) (lf 16241279043) (lf 5033517067) (lf 5033517067)) (lf 62126769446953) (lf 6241820755) (lf 3359007)) (node (lf 30238247673863) (lf 35737953558553) (lf 1654938) (lf 3539279)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 15839543466) (lf 83572547584016)) (node (lf 3825541159) (lf 15638143177) (lf 9298276040563618513076) (lf 12215148598))) (node (node (node (lf 1140973579) (lf 131955757547606) (lf 1140973579) (lf 1140973579)) (lf 63225610002451) (lf 119311441748167) (lf 3309867)) (node (lf 118208171532435) (lf 136901614280857) (lf 13060808269526108487714) (lf 3490145)) (node (lf 12953297049) (lf 12953559217) (lf 132507057627309) (lf 86871619387416)) (node (lf 15637881001) (lf 5436448781) (lf 136904768684216) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15b245ec4510909 0x95c3b448bf8a12 0x107c20748c184b2 0x23161ec839e9187) (w 0x1c3a463c0830485 0x2326357870f8eba 0x1abc465c75d0cbd 0x1a1a467c159119b)) (q (w 0x234e38888d18e82 0x235644585291121 0x1d0a46bc75d0d5d 0x1d0e38985ef0c6e) (w 0x198a46cc63b0d6d 0x1ad246dc7110e82 0x2376333837d0c72 0x1ac446fc7410e7d))) (q (q (w 0xdf4471c5ef11c3 0x1cfc3a0872891cb 0x239e280851e8e53 0x1a0a474c4bf073d) (w 0x1d0437d48eb8eba 0x23be27c88ed8e7e 0x14a42f648f18be2 0x23d646586f891e7)) (q (w 0x23e627c88f782ba 0x17c247dc75d0e79 0x1be239fc6350e7e 0x23d427c48fd8eba) (w 0x2406387873c91ff 0x19ca352c75d0d49 0x240e0d486c30dee 0x18dc38949058722)))) (q (q (q (w 0x242647f8158920f 0xdf4341c8d70d05 0x23ee47d86969217 0x136a486c1f70aa9) (w 0x100c462490f88a2 0x24463ae8726918b 0x1c82334c63b0cd1 0x15b433789138e76)) (q (w 0x244c35f49158352 0x19222b6c3910ada 0x244e39786498e02 0x1c9a48bc1c90481) (w 0x95c1be491991d6 0x1a2439686649237 0x90248fc159123b 0xcd43da490b9216))) (q (q (w 0x248e21484f89243 0x1632492c0fb0919 0x1c9c1be84f90bd6 0x52493c6af0df2) (w 0x1a3a146c1a3051a 0xb84160468f8e96 0x94c29985889253 0xf441ec848c9257)) (q (w 0x24be48e815a925b 0x24c61878311048e 0xa3a499c0db02b9 0x8bc30e49358552) (w 0x1a9435749378456 0x24e62b785928d4b 0x24ee31b86890489 0x24fe0ae893d8cca))))) (q (q (q (q (w 0x15724a0c4c10bfd 0x23340ae49438ade 0xd2c41d494586f6 0xd5c412494790a2) (w 0x524a3c94706ba 0x1c0437f49498fe6 0x13dc4a6c6b51297 0x254639686da929f)) (q (w 0x1a2c36ec7010db9 0x18d631a869a92a7 0x5247ac8f509ed 0x1a9a4aac1290256) (w 0x1f8c4aa46a78eb6 0x202400a4955825a 0x1f9e3f3801492af 0x1f123f1c7e30029))) (q (q (w 0x12d44744959831a 0x256e4a6837a91d3 0x1aca344c6370d11 0x1d7434b493b9276) (w 0x257e47085f092bb 0xb144b0c95d0d5d 0x259631c869e92c7 0x186a4b3c667058a)) (q (w 0x1ba24b4c5110a26 0x25ae33186e98e82 0x1d74373496d88f6 0x197a4b8c73d12df) (w 0x198a32fc58d1222 0x18ec39849738c6a 0x1ade35b89758b1a 0x25de3338965058d)))) (q (q (q (w 0x1a323efc7df0029 0x1ba436c49798c76 0x204c170888292f7 0x1264410497d9082) (w 0x1be24bfc8151026 0x13dc23d898192de 0x1d663ad87589307 0x1b9a31cc6390ccd)) (q (w 0xb84448466791ae 0x19b2373c8151086 0x235e0d486a30e9a 0x19c4141862d0d21) (w 0x21ec3f981bc8c5b 0x261635d83908fe7 0x202645388090379 0x18ce0d486330ce9))) (q (q (w 0xa7e1c8829f1205 0x17f233ac6d70825 0x144c2da48a78b96 0x114c24449038a1a) (w 0x1be431e8674930f 0x16d233ac4f70c7b 0x14042af49898b96 0x263649d837a9317)) (q (w 0x1b5a4c7c12f0029 0x264637c875d8eba 0x22d20aac97302a9 0x17e24c9c8af0a76) (w 0x254433249958b96 0x21fc29d887c932f 0x266e48386ea9333 0x57234dc8d10d35)))))) (q (q (q (q (q (w 0x1d0436c48d192da 0x1f5c14487c2933b 0x267e3ed86030c0a 0x268619b83350f75) (w 0x268e41983350f65 0x26963db8335106d 0x5724d3c5290a35 0x235c17a49a991ba)) (q (w 0x1fbe3f7801485eb 0x235e28685130b65 0x112e25a844b0911 0x16620edc19f03b5) (w 0x154a4d5c1f103ee 0x26b62cb859507b6 0x20cc3e9811f0f65 0x143c28985fa935f))) (q (q (w 0xf641ef85989363 0x26d631b872a9367 0x15824dbc06f0ac1 0x16024dcc22b046e) (w 0xdf24ddc511080e 0x10fc27149bd84aa 0x16224e0c3e5137f 0x7e413649c39232)) (q (w 0x271e0f981d8938b 0xe7a4e4c8e9090d 0x1a6c12349cb888e 0x273e3a58624939b) (w 0x27460d480070cd6 0x17c24e9c5270bdd 0x12ac2f845c18b82 0x275e0b9878e93ab)))) (q (q (q (w 0x2766121868306f5 0x18963138625000d 0x189e16288fb0be5 0x23ee16f82e10f39) (w 0x13720ecc19f03b1 0x18ec35449db8266 0x1aa617385f08c77 0x14724eac2e713a9)) (q (w 0x143428149dd8392 0x18dc34e4503834a 0x1b4037856493bf 0x1a4035856493c3) (w 0xdf44b0892880d3 0x278e170837c80d7 0x157a4f2c5290be5 0x244436b49e78ade))) (q (q (w 0x1cac31b86b28daf 0x162c488c37d0c6f 0x27ae197861e93d3 0x15bc30d49ed8b7a) (w 0x27c617087c493df 0x138a4f9c9c30485 0x17824fac13508a6 0x258416149f788de)) (q (w 0xb0a4fdc37913f3 0x55617380db02aa 0x13724fec2af0c3d 0xad430d49ff826a) (w 0x277c3894a018c42 0x25f417389d68e27 0x11b422c49d78576 0x280e2b3862093bf))))) (q (q (q (q (w 0x14f42c94a05865e 0x246648c8242940f 0x1aec370c74b0dc1 0x282e29385169413) (w 0x187a367c74b0d9d 0x9543ba4a0d8bae 0x25bc3934a0f84ae 0x284e173884e9423)) (q (w 0x1c4250ac45109c5 0x270c1224a178e82 0xce619c87a69387 0x286601c803d091d) (w 0x164c2cb81fd0aa5 0x286e237839e8aa7 0x287625884b7073d 0xe7a50fc23106c5))) (q (q (w 0x13ec246840307a2 0x1a6e34d82409443 0xe7a511c4c9073d 0xacc2f14a2587a6) (w 0x17c2513c5f90bfe 0x6c41384a29893e 0x2574393427184e6 0x146c38982c484e7)) (q (w 0x17f40ff85509457 0xfc42714a2d8bf2 0x246648c858a945f 0x52346c9750d19) (w 0x18d416147838f06 0x1c4e786ba92eb 0x9ec4e846bb8722 0x6ac00a49cf84ee)))) (q (q (q (w 0x10c6218839e8357 0x17ea518c4fd0b69 0x11bc30d4a338a4e 0x28de23584da946b) (w 0x1360da804d073d 0x13d251cc3d3076d 0x1c043974a3b92b6 0x28f622884888e5f)) (q (w 0x249251fc3eb09bd 0x113426e492591d2 0x290e24d84f49483 0x29162a684bd0bf1) (w 0x291e2fc81ff0bf9 0x292624783d30911 0x6a2525c0830ec9 0xa6c2d0862d8c5a))) (q (q (w 0x181c22888b0949b 0x5644b58478949f 0x89e113890494a3 0x16ea529c0dd02b1) (w 0xf442914a558512 0x14042d94a5787b6 0x187c11b861a94b3 0xb0c4b9815c94b7)) (q (w 0x297e1a1837894bb 0x10f24afc95f06f1 0xe641ca84fb030a 0x298e133859494c3) (w 0x13e2532c53b0b31 0x299e23d89819302 0x29a626584c5073d 0x17cc12485270b31))))))) (q (q (q (q (q (q (w 0x288a535c2f106fa 0x10ac2184a238986 0x29b647f815a8863 0x562537c0850842) (w 0x23bc2f94a71823e 0x25b2477c5290956 0x29ce52980dd0936 0x1bfa53ac5750ab9)) (q (w 0xa242da46ff8e5e 0x29de1f885648e5f 0x29e627c8991081d 0xb0a4b2c9650dd9) (w 0x29f60ac8a7b92e6 0x11e453fc96b02b9 0x2a0e20f85869503 0x3b44b6c96d02b1))) (q (q (w 0x2a1e29f8520950b 0x76a544c41d09f1 0x1b141c84a8b83e2 0x16040e98a868d8b) (w 0x23f434b4a87837a 0x23f6076815c8d2f 0x1bb2546c6f909ed 0x83c14646ed8e02)) (q (w 0x1c0c46c8a5e8e03 0x2a4620f8a78951f 0x1222350c6b90d41 0x13d2549c4850076) (w 0x1b5c2c34a8f951e 0x121254ac41f1186 0x13da54bca930772 0x124427a4a99883e)))) (q (q (q (w 0x2a7620f858a9537 0x13da54fc4b909f5 0x284423b4aa18852 0x284620f83a70b0e) (w 0x1cac39686fd09f1 0x260423b472b8b0e 0x2a9607681589547 0x145a553c44d073d)) (q (w 0x7cc2ff4aa98a52 0x1482555c5430a42 0x16d2556c54303a2 0xe42557c5cf050a) (w 0xf41db46bf8d7e 0x2ace28f8ab18a42 0x243628f890d0a49 0x186a55ac53b0bf1))) (q (q (w 0xf942b04ab78b96 0x136a55dc2011573 0xa142db4abd87d6 0x1b0c1c84abf8b9e) (w 0x16ec15785e48d87 0xbc41bc4ac18b66 0x886110856c9587 0x14e2562c8ed0bd9)) (q (w 0x78e28b851d03c6 0x1b6c396866502b5 0x2b1e04284130db7 0x13e2504ca090721) (w 0x131c2fe463d8c7a 0x2b2e06e8a669593 0xde2566c0ed0585 0x1c42567c5f311c2))))) (q (q (q (q (w 0x174430d4711933a 0x2b461d388c2933b 0x164a569c3eb073d 0xbc44af4ad58a76) (w 0x2b66042815a95af 0xdf256dc3a10825 0x68c1494add85be 0x75e0cf81d68527)) (q (w 0x178a2f0c5130bc1 0x68c14845e38a26 0x8460d082108523 0xa3a2efc5130bbd) (w 0x144c2f2428f8346 0x153e287854e8bcb 0x15522a8c50f0aa1 0x14442c045558a1e))) (q (q (w 0x24d60d189348b03 0x27da4e3c19f138d 0x141c29a49f78a26 0x172628585c88a6b) (w 0xfa21d6c3870759 0x66410443e98712 0x14de28385368413 0x171a29cc5070a71)) (q (w 0x66c14145c78a16 0xa060cd82808507 0x110a222c38b0889 0x65c0e744438716) (w 0xeae1c383aa839f 0x112a27fc19d09fd 0x275c441444b81ea 0x263e402898e93af)))) (q (q (q (w 0x2a1a526c50b1499 0x18bc0034a87801a 0x18c631880068c5f 0x1a314c629000d) (w 0x193405e40078c56 0x18ae33581a8817b 0x6a2326c66d0351 0x19c40d4466b8cde)) (q (w 0x6a633981a88cdb 0xe42337c6bd0721 0x1d3c30443918d82 0x19ce3a886088ce3) (w 0x182235ec7530c11 0x1d2430446c18eaa 0x19763ad865c8c13 0x194a05ec75b0179))) (q (q (w 0x1cb432346538e82 0x192e35c864a8c8f 0x1c1232ac6b90ca9 0x1d2c36346b98e96) (w 0x193e3a5864e8d8f 0x19da32bc74b0cad 0x1d2c33d46778e96 0x18263a586088cf7)) (q (w 0x1932314c74d0c51 0x1d34337464d8e9a 0x1c1639d87068cdf 0x19aa003c73b000d) (w 0x1cec35f466b8e76 0x1c1e39287088d7f 0xe42336c7250cd9 0x1bdc32143918e4a)))))) (q (q (q (q (q (w 0x194637b86508c87 0x1b4a365c6f70d95 0x1bdc37146d38dee 0x1bce37b86f28dc7) (w 0x1b0a317c6f70c5d 0x1ab432246c38dee 0x196e356865a8c8b 0x1a0233cc6ad0cf1)) (q (w 0x1ab434a46818d5a 0x18c635686308d2b 0x520cfc19f0029 0x69400a41af835e) (w 0x6860d08014834b 0x520d1c1a30029 0x1fac00a41ad835a 0x1bde3df80148d5b))) (q (q (w 0x52384c7f90029 0x1ff400a47259002 0x5640280148e5b 0x6f2006c00d0379) (w 0x4c0de40118022 0x14141c684fe8027 0x13fe0cd8a4c837b 0x2a1a282c06d136d)) (q (w 0x266c28b473b8a22 0x1d260ea828e8e83 0x17ba166c2cd1269 0x340d1474b86ea) (w 0xcd41bc474d8022 0x14b429789048e9f 0x1d4631b858a8a5b 0x11e23a9c62f0d25)))) (q (q (q (w 0xb0a3aac5f112e2 0x15ec2a9475b8d42 0x16d423685ba8f7f 0x1fe636d84148fd7) (w 0x18ca3fec16309b9 0x173455a48018682 0x26de0ea819e900b 0x1c32526c9b50b15)) (q (w 0x23842f94a878c62 0x9242938adf86fa 0x1042570c5970b26 0x21421186db8db6) (w 0x28c613a8a3095c7 0x1882572c34d0c41 0xcbc4af4ae7880a 0x1372574c6210b7a))) (q (q (w 0x2bb608c8aeb887e 0x123a577c0dd14a1 0x130c4024af1876a 0x1d560708754900b) (w 0x187a579c8cd06f1 0x8bc2c04af588da 0x3542464af78aca 0x2bee070847895f3)) (q (w 0x1d5257ec5670b0d 0x1b0c38e475585ce 0x127c06e8a8095ff 0xde44f685f09603) (w 0x25bc46c873d1607 0x1c6c29a4b058dde 0x4cc26f4b078c9a 0xb0c2d085ee9613))))) (q (q (q (q (w 0x17c2585c63511be 0x24122d1c2c30b46 0x137a2b4c56b0ad2 0x2c361f2856b8232) (w 0x136a587c5d70c35 0x2c4e21f8b1187ca 0x188235bc6b706f9 0xad42f04b15856a)) (q (w 0x13e258bc61b0c42 0x186a58cc6b51296 0x941d64b1b8af6 0x2c7e0f68534963b) (w 0x1882590c0f70911 0x28d458b4b238462 0x2c9e29e851e964b 0x2ca61ea83d10b25))) (q (q (w 0x2cae2cb83db0b29 0x2c762088b1d081d 0x2b02596c26b0b31 0x14042ae4b2f8a02) (w 0x17cc15085c89663 0x174422485b29667 0x2cce59985ec966b 0x18c259bc5d30b69)) (q (w 0x104c20780590042 0x11ec05a84449673 0x2ce43724b3b88ee 0x11dc23d80b5088a) (w 0x17b458f85f0816b 0x1afc37a84ee963f 0x1bd61f5855c89df 0x1641f44b3d8ae2)))) (q (q (q (w 0x13e259fc413081e 0x41c5784b41883e 0x1634200822095e3 0x1c7a110c5290b0e) (w 0x253427a4b438c66 0x8ac1084b4586f2 0x2d260958a14968f 0x28ba5a5c0fd1479)) (q (w 0xfc426f4a2f826e 0x1b525a7c137169b 0x10425a8cb3f1672 0x183c1bc4b5387ca) (w 0x26064c0847896ab 0x137c5abc06d0ac9 0x4c426f4b5987e2 0xf542904b5b87e2))) (q (q (w 0xc7c3104b5d8a4a 0x2d8619a8a3a96bf 0x2cb25b1c4ed09e9 0x1b4c59f4b2d8a4e) (w 0x105c5704b658e16 0xe8406a848e96cf 0x2dae1da848c96d3 0x5625b6cb290909)) (q (w 0xf7c49c48f591ea 0x15bc5b68b6f87b2 0x2dc61f88a1496db 0x2dce2e982870b69) (w 0x2dd626f80cb08b1 0x2dde1cc83eb157a 0x137a5bcc3a708ed 0x15d458b4b7b87ca)))))))) (q (q (q (q (q (q (q (w 0x2dfe2bd8b1696fb 0x24e25c0c53d0a05 0x27b41bc4b838a7a 0x2e160818b6a93db) (w 0x2e1e59f86cf1309 0x148428f803d03ad 0x2aac2ff82cf1713 0xb542fd4b8b8a42)) (q (w 0x2e3e2a3839e971b 0x2e4625e84b3073d 0x15e45c9c06d0421 0x2daa5cac55d0aca) (w 0xf4c5594b97820e 0x131c1cf4b998a3e 0x151c51344c7899e 0x15c42c94a27872a))) (q (q (w 0x2dd65ba84da9737 0x2e762bb89b90c41 0x17fa5cfc575073d 0xcdc1bc4ba1860a) (w 0x2e8e09484dc866f 0x29d25d2c35d0c41 0xd543104a7587d6 0xd4430f4ba78aee)) (q (w 0xc742af4ba98bb2 0x28fc2ba8b5e9757 0x1b525d7cb91175b 0x2144d44bb18c62) (w 0x2ed61b086209767 0xbe42ff4bb78aee 0x17fa5ddc5431773 0x15bc2a4859503f2)))) (q (q (q (w 0x2efe2188938977b 0x2e6a5e0c4170b31 0x2aac5c44b9b8862 0x2f1622b85ba9787) (w 0x16da5e3c0db02b1 0xde25e4c5cf050e 0x2ec41f44bcb867a 0x164010838f0882)) (q (w 0x230c20980b508ee 0x260c37c875d12de 0x17fa279c41f09e6 0x15f430e498385aa) (w 0xe7c2bd8ab69763 0x14045c54bcd889a 0x2f4620b84fa979f 0x6f45e9c6b90c55))) (q (q (w 0x2f5e2b8839e97ab 0x28b25ecc22f0421 0x2bea516c3950bae 0x2c3c1cf4afb8936) (w 0x2df65be839e961f 0x15bc5b78a3509a1 0x23b647684f489a3 0x2f6e12d825f0c65)) (q (w 0x14be29781c50a31 0x24e25eec11902b5 0xd40eb4bdf882e 0x2f8e22885b297c3) (w 0x12225f2c0c909b9 0x16ca5f3c4550202 0x11342d94be98b9a 0x2dbc51a839e97d7))))) (q (q (q (q (w 0x7e42cc4bed8ade 0x2fc62e589ee97df 0x298a5f9c2ab051d 0xc8426e4a638a7e) (w 0x1744226861f0b72 0x2fd636187368643 0x13725fbc49909f1 0x115c5d14bf9889e)) (q (w 0x147c1ef890c9747 0x2b1656284f897f7 0x17fa5bfc39916fd 0x17ba5fec543060e) (w 0x1bfc2c64bff854a 0x300e21489231803 0x2972602c5d90bf9 0x174c30f4c0781b6))) (q (q (w 0x302e2e9861c9813 0x15ec2c985f50c35 0x303e18185fe981b 0x16d2600cc0109f1) (w 0x14044864c118a02 0xe4063819e9827 0x18ac33d8208982b 0xffc231829e982f)) (q (w 0x5240a381e5043e 0x5262768a8e828f 0x87e1a184ed1475 0xdea14fc2f11041) (w 0x14042b243ff866a 0x2a3e302880a88c7 0x2d1260cc34306f5 0x90a60dc4ab05e2)))) (q (q (q (w 0x48c3184c1d8d06 0xbac5e54c1f8242 0x92c128862a9797 0x92c12881a89843) (w 0x4c00887de9847 0xbbc3194c259032 0x30960068c24984f 0x16ca614c16f0f81)) (q (w 0x1882615c46f08d6 0x54c5334c2d86ae 0x30c62818564985f 0x136a619c5011855) (w 0x187a61ac4df0196 0x3744684c3786be 0x26464c8841091a3 0x30925facbf51665))) (q (q (w 0x14a456f4c259032 0x240428d4adf84ae 0x8cc31049018be6 0x140457b4c398462) (w 0xf7c1cf4af79662 0x14046198b991877 0xa1c2e785b4987b 0xa0c30285c8987f)) (q (w 0x1cde14d86930e6e 0xb7c37384c10f21 0x310e32580a29883 0x31162428c150919) (w 0x149429381bf0c4d 0x1a341224c478a3e 0x3126201843a8d1b 0x68a4b1c96306f9)))))) (q (q (q (q (q (w 0xabc1474c4b818a 0xee2626c5bb0b66 0xee6247848907a6 0x237c2f74c4f88a6) (w 0x314e22885ba98a3 0x11442d982af0b75 0x315e10b89d098ab 0x114462a828f0b75)) (q (w 0x258e16f896298ab 0x147c29281f703ad 0x3106620881498b3 0x2f662b28bd90ab9) (w 0x316e3c780ff0f05 0x1d9a62ec3af073d 0x26c44514c5f84b2 0x318e33d862a98c3))) (q (q (w 0x2b72632c27d0581 0x1a0c1204add84ae 0xf7c1ea848c8d07 0x1abc4ae82c098cf) (w 0xd401b852498d3 0x31ae2938588806b 0x1232636c3af0919 0x49c26f4c6f8922)) (q (w 0x31ce20b858a98e3 0x31d6101820713a1 0xe7a63bc1c91115 0x2bd426e4c799482) (w 0x31ee29d852095eb 0x17e25ebc9b317ad 0x16f44af4a0b9416 0x1cc03a89d098fb)))) (q (q (q (w 0x1d62a3859280e7 0xc942af85770e99 0x17e449a82a90a1e 0x187a63fc5fd148e) (w 0x32062e585b50636 0x24d40dd8c3b0bf5 0x31fc6408c3b851e 0x172c2da85b3019a)) (q (w 0x32062ba861a98ff 0x1d342bb83550c39 0x17e449a82a90a1e 0x31fa641c5fd148e) (w 0x3346408c831856 0x31fe2e585b50b66 0x6c40fc85990b01 0x23141ef85fb0612))) (q (q (w 0x159428884c7073e 0xc9461f83650abe 0x16cc0668c7f1876 0x159261dcc2b0b6a) (w 0x22d2641c55f080a 0x21d2642c8350c0a 0x108c5634c878c0a 0x32263028850958f)) (q (w 0x2462c847f076d 0xe4c2b885510422 0xc9414781b70366 0x17ec37a80cd1906) (w 0x30ec6418325126a 0x1bd62da85b3019a 0x1d8a4f9c25713e5 0x1db261dc087012a))))) (q (q (q (q (w 0x322e61d87c90106 0x1632646c3a70825 0x107c3954c8f8846 0x31de63b88148e57) (w 0x264620f899109f1 0x11e2648c3a711a1 0x47c3d54c9381da 0x1ed264ac8290f92)) (q (w 0x325e41a87d5023e 0x326641686051125 0x2a9a64dc5730abd 0x1d3449a820b1906) (w 0x143c52385fd0552 0x16cc06686f50bf2 0xe9c54a4c9d8b6a 0x1f4c3e487cd152b))) (q (q (w 0x26a264fc7cb0faa 0x264507803f01aa 0x21fa650c2d51916 0x26d42c4881d11fa) (w 0xdf435786b31196 0x32960768a5c9947 0x328c12b881d10fe 0xb5465080a900fa)) (q (w 0x2a5442149c7938e 0x212c424883f1082 0x13ec0d18c9f138e 0x9d41f8836d06ca) (w 0x16d42d980cd126a 0xf6c228856707ca 0x32742a083d507c2 0x15942af82390466)))) (q (q (q (w 0x24d41058c9b0a4e 0x291c2fe82a90e9a 0x33437a85f90a1e 0x104237ac5b50b66) (w 0xe9c20a49c7883e 0x20fa54ac86f1152 0x1b426f4c9d84ae 0x2543e24c9f80e2)) (q (w 0x18bc33f4ca1907e 0x4400687249947 0x343f14ca7913e 0x32a600988310022) (w 0x1f4400680110ded 0x1f9a655c7d10026 0x211c00680110026 0x23b647685f0908f))) (q (q (w 0x1492656cb5d076d 0xe9c4204caf8a02 0x14042904cb19092 0x32d638785189967) (w 0x177a65bc5770abd 0x10a443745df8c42 0x10c42cc4cb98842 0x32f63ae84109977)) (q (w 0xee265fc56f0b29 0x28fc50e4cc188aa 0x33162e5861c9987 0x422663c3a71021) (w 0xdda664c4891526 0x10cc1cf4ccb98d2 0x8bc655442d885a 0x181410587c2999b))))))) (q (q (q (q (q (q (w 0xfc409584de999f 0xf3400e804499a3 0x7432181a8803b 0x190e05180a50432) (w 0x162221dc3990875 0x335612b8cd38a52 0x148428f83d11355 0x9a46554cd78a96)) (q (w 0x25ec2074cd984ca 0x28142c54cdb88ee 0x7c0224cdd86f6 0x29427c8413079a) (w 0x1fac1cf401f8842 0x1f5c3e18b3d050e 0x337e3e886030c0a 0x2c562b78b1513dd))) (q (q (w 0x165266fccdf0fb6 0x2ae42084ce18a76 0x15f43104ce38eba 0x33941188b2a99cb) (w 0x181c3eb4ce78afa 0x10c430d85d119d3 0x15f431083550f86 0xd6c1b081950fa2)) (q (w 0x4e2675c57d0c42 0x33b626d84dd00de 0x12ac3e5877f0896 0x16542938ac50932) (w 0x186c23685bd0fb2 0x10bc3e6839f161e 0xd841188ceb086e 0x105c673862106aa)))) (q (q (q (w 0x1872225c57d0fa2 0x642673c5d906a2 0x10c427d4ceb86ae 0x252c5ef84f899df) (w 0x9242ca4cf18d6a 0x33c4310832f06f6 0x33c62a484910ade 0x33c667883650f89)) (q (w 0x18845728cd919d5 0x1334215857b0b36 0x1f4467887cd1446 0x2ea46558bbd0a92) (w 0x1f0c2e58ce88b37 0x187a2cdca470b36 0x1872675c5d90562 0x33ac2fe4cf18ade))) (q (q (w 0x32ac679c5d919d7 0x17d44f7459b8b36 0x256c27c4cf58b36 0x28d419784310f9a) (w 0x105c24887d10c42 0x92413385910f8a 0x2e341bc45919272 0x256e27c870311b2)) (q (w 0x256c3e283030bf5 0x1f342eb861f065e 0x16542bd8a23073e 0x105c24887d10b22) (w 0x166c655893907b2 0x17644f7459199ea 0x10d41cf45918b22 0x256e09684dc8b37))))) (q (q (q (q (w 0x239a5c6c6050f85 0x2f6267ac3df07a6 0x33de0e8828f001e 0x16ec2e787011956) (w 0x32aa67cc5010b66 0x33dc2904cfb9556 0x8bc3808cab0a7e 0x1404598856515ee)) (q (w 0x33f60668be499ef 0x17542e8899f051d 0xfac1cf844d0b66 0x1f4467e86f70766) (w 0x31e24cfc0710a02 0xcac1d987d107d6 0xcae038899f051a 0x267e1da84550ded))) (q (q (w 0x2b4c1d984570ded 0x1c419585bb0fd6 0x1bda195c5010fa2 0x91267ec45707e2) (w 0x230420a8cff92a6 0xa3c05483651876 0xf94007806900ca 0x1945f286f680cb)) (q (w 0x1f5465581f103a2 0x2b04157856f0aee 0x6fc67e85b30b76 0xf441d983d716ba) (w 0x1f241d087d1072a 0x196280832b0abe 0x2acc0d88c9b0aa9 0x2f9437b83b50e76)))) (q (q (q (w 0x11342d985d50ba2 0xe7c3f5855f07e2 0x1f441958c8300ca 0x175467b40658a02) (w 0x1fac2248b350b66 0x2b02195c5010732 0xed44cf832b173e 0x19459885010fa2)) (q (w 0x17542e8873a8657 0x1cee1cc844d0b66 0x1b4424a849d0d7d 0x1d744b78b3f08ee) (w 0x1d8c21185870e4e 0x2b040fe843f0152 0x101c2ba87d50aaa 0xe7c1f98b3d0816))) (q (q (w 0x149c01a80310e76 0x1f443e58ab3076e 0x1f241d087cf0f8e 0x2cc411785670fb2) (w 0x1cee28080650aca 0x1cec50a806d0655 0xcae28080650aca 0x90464582490151)) (q (w 0x16643ea473b848e 0x1d8c61d84130846 0x18143ed4b9f8152 0xa142da85d317cb) (w 0x2e7c0f88cab1712 0x1f0c39d868b0dba 0xe84034820f00c6 0x804598822f0f92)))))) (q (q (q (q (q (w 0xf541e880650aca 0xcac5ae81bf07ae 0x3242704cf78a02 0x1d52270c4570b76) (w 0x138437b4755893e 0x19419583b319ee 0x8bc67d40658a02 0xecc67e8b310aca)) (q (w 0x1942e7850107a6 0x2cc42a18ccc8657 0xe7c5698ab31906 0x14043e8899f0656) (w 0xcae03285cf0b9a 0x150c290803d19f1 0x1404598822f1956 0xe7c64183eb00ca))) (q (q (w 0x1942e785cd0fa2 0xa345c6403d8a02 0xcac2dd803d0766 0x2e3201ec7db0a02) (w 0x2b4a146c501187e 0xb242fe8bd91866 0x16cc2da80cd051e 0xa2437a432b8a02)) (q (w 0x1bdc1d9828d0656 0xf42d985b5019a 0x19428087d10fb6 0x15dc49b898a807b) (w 0x16d41428aad1956 0xa3628085cb18fe 0xa3401e820d14ed 0x2ab4655850100ca)))) (q (q (q (w 0xcae2808065050a 0xe7c1e985411785 0x173c14787011906 0x2428087d10b9a) (w 0x194146803d001e 0x140419586f50656 0x254c39d432b80ca 0x26ec0f881f5173e)) (q (w 0x80411780631956 0x1592270c1bf0f92 0xa3401e800919fa 0x140419585bb00ca) (w 0x1a41d084e08e03 0x150c29080711662 0xf4380820d1956 0xcac2da85cf051a))) (q (q (w 0x2aaa270c50100ca 0x13842b8839f1366 0x32ac2a1852103e2 0x1c04038820d1662) (w 0xcac2da87eb0b9e 0x1f44032828d007a 0x14f41cf403d8a02 0xe4c57b40658ae2)) (q (w 0xcae2e980650aaa 0xa142da87eb0b9e 0x8345988c591956 0x7dc3e8800900e2) (w 0xf447385010a4a 0x138661f8210841b 0x1c062da82870421 0x138438085d50655))))) (q (q (q (q (w 0x1f4411785591956 0x239c280852503ee 0x842195c20d007a 0x308412045d586d6) (w 0xb0405982830d1e 0x1d1c4bc86a1058a 0xd943e282e10bde 0x84418587cf0f7a)) (q (w 0x6fc47385270b3a 0x1f642de82950402 0x138438085d50f82 0xf4292820d036e) (w 0x25643e644e18a02 0x1c063a486f68bab 0x7dc2708ccf1955 0xf447385010a4a))) (q (q (w 0x2c1458c588e77 0x2f14380c5250e02 0x1384655820b041a 0x239c280852503ee) (w 0x112c2cb4749807a 0x10a42ea877e8897 0x17bc2c682e705c2 0x1a1c47588df0e4e)) (q (w 0x1f043b182590482 0x1bdc01a81d50152 0x15543a483db07c2 0x172c3ec844b0faa) (w 0x16d42de873b0fb6 0x8a4116820b0e02 0x83419584e11956 0x7dc0df85270402)))) (q (q (q (w 0xf447385010a4a 0x129439c85c8841b 0x17cc2f7824f0c66 0x26d439e85891256) (w 0xb9c160869d12ba 0x316401c81170efe 0x14940df87cf0f7a 0xa1415482ad0f82)) (q (w 0xa542e985b504ea 0x15545fd8cab07c2 0x15bc2bb87d90faa 0x16743e8860b051a) (w 0x239c29281f70a4e 0x8342af8567007a 0x9644e1428d8a02 0x1a405487631916))) (q (q (w 0x6fc47385270e02 0x157c2b3803d0a4a 0x318a034c501041a 0x15c10482db05ca) (w 0x1a8412082450582 0x9642c4873112f2 0x316401a80a90ec6 0x1a418582890f82)) (q (w 0xf842f285b504ea 0x1f642aa839507b6 0x6fc29387cf0f7a 0xf4473852503ee) (w 0x84c0db87d50ace 0x320c2c082390466 0x1404106855f051a 0xe7c2e68bea806b))))))))) (q (q (q (q (q (q (q (q (w 0x320c01e88e70a82 0xd43e88501041a 0x326c66f8caa806b 0x14940fb80350a7a) (w 0x1404106803d11ce 0xf65f287c2806b 0x1a641c849f0f0d 0x836410849f0f09)) (q (w 0x1e4211cc3db0aa9 0x2242144c499093e 0xa36144879d0936 0xaa643b84ab0f1d) (w 0xabc2d780cd0525 0xe541cc843c8527 0xa341548882855f 0x90c55d8410851b))) (q (q (w 0x112e01a87d68657 0x17fc2fd846f17ad 0x12141ea85fe894b 0x1386334815c87ab) (w 0x1b522eac99b0a39 0x1a061f482090d02 0x1c061b5836f0f85 0x204239dc5750c41)) (q (w 0x24ae40e8749883e 0xe7a49bc0951021 0x101c50d45dd8bba 0x25661ec86210c3e) (w 0x72144c2890551 0x4c3a6401d83c2 0xaa62d0873683c3 0x310239bc397144d)))) (q (q (q (w 0x1444032474d86e6 0xf5625e83d480cb 0x28b24cdc8d71581 0x126c565439d873a) (w 0x15a62848568933f 0x26a296c5070a59 0x104a04cc0990012 0x26e1d38421010e)) (q (w 0x16d24ddc8311951 0x4e22f2c7eb0bca 0x1e1a4e1c0090016 0x14045584a1b8316) (w 0x10843bd4a2791ce 0xe9c28d4a2d90ea 0x2aee38681bc9563 0x2b0628785110b29))) (q (q (w 0x2b2e43a83a7115d 0x2e362908b5d0aa9 0x2e7e1d3841f0825 0x108c3e6818f0ec5) (w 0x14a445d4bc3883e 0x1c41084bd7915e 0x8425fdc55f0aba 0x262c59880710452)) (q (w 0x20604080a49883 0x14da654c3850c39 0xad42fd4b439686 0x1dc42118866999b) (w 0x333e29487d88ee3 0x337e2af8c830b01 0x3400880130029 0x32b42924cf79146))))) (q (q (q (q (w 0x33e62368488995b 0x2b9267dc0c30211 0x177c5d84ae58ade 0x244c05245df8afa) (w 0x4400981a49227 0x67a67ec50d001a 0x11b42f14d018026 0x1ddc21188708bc7)) (q (w 0x1aae33686aa9a07 0x2a4a682c5290bdd 0x46c3184d0788a2 0x4b426f4d09823a) (w 0x34365a087cc9a17 0x11f2687c42911e1 0xf642ff4d11874e 0xfdc3614d1387b6))) (q (q (w 0x345e12c87629a2b 0x32b268cc0c30ded 0x14a428c4d1b83a2 0x347e1d387c89a3b) (w 0x112a05ac3a70169 0x3843134d218c06 0x33f2313c2e7093e 0x2852691c2f705f2)) (q (w 0x316a50ac06d00e2 0x68262dc4730206 0x1fba692c013001a 0x21ac0098011001a) (w 0x21b40e488109a4f 0x17fc4ac85989a53 0x6d4133854912b3 0x179c63089589a57)))) (q (q (q (w 0xe7c2bd862092b3 0x25642a3861f0bae 0x17ea4acc5e718c2 0x912696c61d0b1e) (w 0x34b44ac48d391a6 0x34be29d8b889a5b 0x34698c1a113cd 0x176467e80130022)) (q (w 0x98c6958d2d0a26 0x181c4dd495992b2 0x2624653834d1a57 0x31840098cfd03c2) (w 0x25641ac835b0bce 0x31862e585fa92b3 0x32fa57fcaff0a71 0x25664ac82670a92))) (q (q (w 0x1f8a696c42f073d 0x34d63928d338c0e 0xbf41818cfd1a61 0x8444f34d3192b2) (w 0xbf41818cfd0616 0xd3430e4d3792b2 0x342898d371062 0x256418182fd1a62)) (q (w 0x32a465f4d318ade 0x34c400885130a1e 0x256417e83030ade 0x143c1c28cbe9953) (w 0xbf41818ca90026 0x4c289861d12b2 0xc0c17e856f1952 0x17dc5d8438592b2)))))) (q (q (q (q (q (w 0xd6c13189590b2a 0x21c21c2c56f070a 0x181c45545f7810e 0x181c40f461d9066) (w 0x36c3c749599016 0x7245154bb181da 0x1f0c06e882a9457 0x3744094ca98f0e)) (q (w 0x1e5a698cbb10f0a 0x1c2269bc1c901b6 0x225c0088013001a 0x329e0098ca69a73) (w 0x104269dc1c9127d 0x22b24a9c24312a6 0x137269ec8210392 0xf6445e4d3f88a2))) (q (q (w 0x25447b4d4187a2 0x25420a48f79532 0xb126a2c3a71a87 0x15c62b4d4781da) (w 0x2f1a6a4c2450482 0xccc1bd4d4b823e 0x95c4888cd49a9b 0x354634183769a9f)) (q (w 0x167e2f7859f0a31 0x24a428c85bd1461 0x237c31a8a170bde 0x24464888c8e9463) (w 0x14626a9c2f115bd 0x95c1bd47138e26 0x355e16f83789aab 0x2c46acc27b058d)))) (q (q (q (w 0x303e2a18c0e9ab7 0x24fa6aec09510cd 0x2540ae4d5f812a 0x358e303888e9ac3) (w 0x26a26b2c23d06f9 0x1ce26b3c2550106 0x187c44246958d2a 0x144c28785f89ad3)) (q (w 0x283c460884a9ad7 0x35be0fc826e9adb 0x35c617f83071a4d 0x27e616f89f915b9) (w 0x35ce2b7826b0b2d 0x1f2a6bac08302b5 0x18144154d778106 0x35ee30188809af3))) (q (q (w 0x1b0a6bec5c317a9 0xcf44004d7f89ca 0x238647083769003 0x2f56303833317a9) (w 0x8226c0c1810f1d 0x35ec4424d8380ae 0x13a427286c49b0b 0x9046c182449b0f)) (q (w 0x2a262538a889b07 0x2d726bfc4e91afd 0x5f43b74d89837e 0x90c01181ce9b17) (w 0x86c45f4d8d8482 0xccc1988c269b1f 0x309e12b837b1236 0x364617282db0c65))))) (q (q (q (q (w 0x36326c9cb5d073d 0x13da6cac62b0cee 0x1acc4da858b0c22 0x21926cbc6b51296) (w 0x363c6c64d99883e 0x1b1436186790e46 0x14cc29884a10802 0x16342c584f909ee)) (q (w 0x1acc35a89b51296 0x73c00082088a67 0x1c8e6bc88848cf3 0x22022b6c4010ad9) (w 0x5fc3d64d798c0e 0x1dbc0bb87ca9b1b 0x21da6cdc0871b1f 0x48c3124d9d8302))) (q (q (w 0x368629d85fa9b3f 0x17ba6d1c1810f59 0xfac2b04da58b86 0x28a6d4c5711b4f) (w 0x984647407380e6 0x36b60c688769b57 0x1eb26d7c8050861 0x1dba6d8c11f030e)) (q (w 0x3a43124db38312 0x36de29f8cbe9b6b 0x1acc4da8a030b15 0x36ee2e5861e9b73) (w 0x18824e9c5bd13a5 0x304443e4dbd8ade 0x232c18a81589823 0x198c18689749b7f)))) (q (q (q (w 0x1abc6ab497582b2 0x131a6e0cbc71196 0x20aa6e1cab70aea 0x6fc1604dc59af2) (w 0xaae15589fc9b8f 0x187a4fec5bd13dd 0x2c541b14dc988de 0x23be20f88ee9b97)) (q (w 0x13ec30d841715f9 0x1fca57ec4910b7a 0x15dc6624dcd86b6 0x373e3f986071102) (w 0x14726e8c41715a9 0x193c0788029037a 0x9dc13d8c210d72 0x72416082c518ca))) (q (q (w 0x14741e0853898cb 0x70416043c18a32 0x7a428c4dd385ca 0x1894386862b037a) (w 0x91c044808f0c62 0x367a6eac1c90482 0x47c6c64d9f8242 0x36d60718db49b1b)) (q (w 0xf026ebc1bd0a31 0x7044e743c1837a 0x37661018207038e 0x273c3188abb0a5d) (w 0x92c120452f84f6 0x9dc13d83131baa 0x23ac4ae870f1252 0x7241bc86070d5e))))))) (q (q (q (q (q (q (w 0x21fc4fe89d49577 0x237c120825718ca 0x1ac4475895d0e1e 0x215455d81c90d5e) (w 0x27f643c87f110ee 0x27f44ae83131251 0x220c4be83790d5e 0x27f640981c91082)) (q (w 0x32fa55dccbf10fd 0x95c43f8bcd0a8e 0x31825e6c87b0492 0x14641bc852705aa) (w 0x1a1c4758a170d5e 0xc4c2db8bcd0482 0x172c40981c904ea 0x181c4408c7f09fa))) (q (q (w 0x20ac391884113fa 0x95c5f8887e979b 0x229c6e1878e98cb 0x319466582d505be) (w 0x27f43038881179a 0x204c415887b0392 0x3c24fec8410e46 0x275461080210c9e)) (q (w 0x237c1208247058a 0x1abc35888eb12ba 0xdc42de815106f2 0x9dc13d83130b6a) (w 0x204c3f8887904ea 0x220443e850110ee 0x27f4441897d0c0e 0x204c494882b1082)))) (q (q (q (w 0x220c1bc86af12ba 0x2faa327c84112fa 0x6fc5ae839f0ba2 0x140453a864f179b) (w 0x20ac43d86071102 0x193e4fe887d0e46 0x31fa5f5c57b073d 0x181c4408c658a02)) (q (w 0x20ac4fe887d0c9e 0x274c290464f8e46 0x24a24fec5010b6a 0x9ce0e48cd504e6) (w 0x6fc34dc69b1251 0x9cc43e850116ba 0x15d443f839f04ae 0x18842e885670ade))) (q (q (w 0xc3418788810c3e 0x204c43d88830c0e 0x20ac327832f0e46 0x172c44042739082) (w 0xcbc13986071ad2 0x1c8c305882b0c9e 0x193e0b987ca84e7 0x92429385291575)) (q (w 0x8401482450a36 0x54c1b487ca9577 0x370e1ac8dcc9ad3 0x34b26e6c58910fd) (w 0x15bc2cb8b2b133a 0x93c126887f0ede 0x363a696c24910f6 0x26b203fc08900fe))))) (q (q (q (q (w 0x774129887f0ade 0x924696807f139e 0x215412382410042 0x14543f8887b10f2) (w 0x99c65f4d8f8392 0x3756293852910fe 0x146c0de8029150d 0x15bc6054a878a32)) (q (w 0x375443f8dc30fe6 0x1cd42e44dd58a52 0x17cc0de84a10e0e 0x32fa39ac5190bde) (w 0x14a46ea887f04c6 0x285c39a4dd58a4e 0x363c1624ddb91be 0x1cf439a4d8f8392))) (q (q (w 0x363c34e895d120e 0x220c3058ddb0d0e 0x363e13b81c91102 0x23c4ebc9d70f95) (w 0x90403f8d2d139e 0x1fc443c8855048e 0x21926edc88305ca 0x57c4eb43a98752)) (q (w 0x1c2c1d4862f00fe 0x18e428c851b037a 0x376c343868b142e 0x9ec0e487f110aa) (w 0xc4c6c782bd062a 0x9cc30388811baa 0x220c415872310ee 0x307c6cd4d8f9026)))) (q (q (q (w 0xc6412380250756 0x193a012c7f110aa 0x2154543864f81c6 0x366e40981c90fe2) (w 0x366c1d480bd0c5d 0x110c0128207062e 0x1c2c38686cb0dc6 0x129c14684a1054e)) (q (w 0x17bc2f98735037a 0x1a9c39e85190a36 0x1a644ae8689120e 0x1fc442a82c10d3a) (w 0x204c0e488770c16 0x20ac30388811baa 0x363c39182731106 0xb1c6b48318804b))) (q (q (w 0x146438b86a10c76 0x34b46c8870d037a 0x1fc443c82470482 0x3c205ec1c91102) (w 0x2a1c38581230ca2 0x146c6ad8029037a 0x285c18c82c70a32 0x1a1434386a70c6a)) (q (w 0x7243f88855017a 0x36d44eb402985ce 0x146438b86a1058e 0x3644315870d037a) (w 0xb9401482070406 0x37546c7802505b6 0x1fc443c88550392 0x220c13987231026)))))) (q (q (q (q (q (w 0x9641586071102 0x94c5c4853d10fd 0x844e7402983ba 0x21e442a82c500fe) (w 0x9646d940bd8fe2 0x17bc4ea85350f1e 0x1c7c05e895d0e7a 0x90469680290c66)) (q (w 0x14043f88879048e 0xef4409827710fa 0x45c0bf80d28053 0x239c5c483d70602) (w 0xb14293878f01aa 0x237c31a85ef13aa 0x2cdc40980290d0e 0x29d41cf8cf504ea))) (q (q (w 0xa643e887b0a02 0x219205ec09310c9 0x34b405e89cf011a 0x21e442a82470482) (w 0x1c8c409882b0fe2 0xa417282bd123e 0x16ec3f585bd08ae 0x9d418a83130b6a)) (q (w 0x140443b87231026 0x220443e83690f96 0xa6139882b0c0e 0x18aa05ec09510c9) (w 0x57c1608db505b6 0x271c36f86690d42 0xf9443f886504a6 0x81c18b846313ce)))) (q (q (q (w 0x9141238d2d0402 0x21dc3f8887910aa 0x3c630388810a02 0x38c63a8d8d0631) (w 0xb1c16d80e91a62 0x1a9c31a8dd30582 0xa407886850d0e 0x204c3f8887910aa)) (q (w 0x1f2c05e88830e46 0x9443e827306d2 0x140453a8bcd1056 0x181c440802510fa) (w 0x96391882b10f6 0xa604780890c5d 0xbf41818dc31b9d 0x1c9c541886481e3))) (q (q (w 0x146455b870f0ace 0x7240788c610a4e 0x31fc63284fd10fa 0xe1443f86071102) (w 0x1c8c409882b004a 0x902012c27310ee 0xaf610e82a78406 0xc062ce8dd51bad)) (q (w 0x187a1d4c0cd051d 0x3732221c39f0ba2 0xaf447587271b7a 0xaf6197821d044a) (w 0x241c39e8bff0e69 0x18ee160869d12ba 0x1fc32780210c5d 0x25e43508247058e))))) (q (q (q (q (w 0x6a438683010e2e 0xb6c1728d910f1e 0x375415e863b05ce 0x1fc443c88550392) (w 0x1fe440860b1026 0x24c40df8b5d0885 0xda453a87cb017a 0x21ec03f887d0a02)) (q (w 0xcbc13988770e46 0x2204012830f061a 0x220a03fc82b0c0e 0x181c440807f1b76) (w 0x1c8c4158025065e 0x1fe2b78596804b 0x95443f876f086e 0xb12139c24904ae))) (q (q (w 0x2574387852f1576 0x1abc103820311d6 0x215413983771aa2 0x81e0e487f110f2) (w 0xaf613988e113f9 0xc0628085d11b25 0x1f2a221cd310f95 0x2674218452f82f6)) (q (w 0x1fca31dc56f00fe 0x98c1338dc31816 0x18ee43d856f0c76 0x1e3c3b7808302a9) (w 0xaf2327c18d031e 0x81c6a8887d037e 0x181c44082750626 0x58c63c420784e6)))) (q (q (q (w 0x21f42808b5d14ea 0x204c43d81bf0392 0x20ac39186071102 0x9cc1038cca857b) (w 0xc34187869a840f 0x25f41b882bd040e 0x210413988131106 0x81e39180251056)) (q (w 0x155c26f816306e1 0x22041038c7f156e 0x81e41587230c0e 0x352c15ec91d0485) (w 0x1e3c3d6808304b2 0x63c0c681870ede 0x18ec43f88130626 0x9410386071102))) (q (q (w 0x204c327882b0e46 0x941038db11106 0x94103852f1056 0x229c2ba8a228a5f) (w 0x81c29780f1156e 0x1c8c01286071102 0x32b2012c82b10f6 0xbe43f940f18a02)) (q (w 0x5f43c7420785ee 0x8a411985608a5f 0x16642bf8b8e8c77 0x10bc2cd457f8b2e) (w 0x1fca327c57f0b37 0x2f02328c26904ca 0x2cf458746858492 0x1a6e07989488d33)))))))) (q (q (q (q (q (q (q (w 0x1042353cb150e45 0x13bc43283f7010e 0x13dc27c84a70942 0x1abc35a875d1296) (w 0xcbc1b1837b0276 0x210443b887910aa 0x1b2e20b87230c16 0x7f43b789390c42)) (q (w 0x1c8c2b787f304d2 0x1c8c2b78b230492 0x1dbc12a86ca8dc7 0x27bc2e8839f085e) (w 0x26b459581b10c42 0x220c43d86e300fe 0x1a9c391856f1082 0x84411585de8d97))) (q (q (w 0x140c4f3855d00e2 0x1c8c2b786a70d96 0x14041428b3680e3 0x944158d79050b) (w 0x8ac31046a78e46 0x262c6db87f30d97 0x1a9c6bc856f1882 0x1c6391882b00e2)) (q (w 0x1cc446c89eb06f5 0x95c2e98d990b1a 0x26d46cc858c8d4f 0x1b8e197837b0d66) (w 0x14a4420825710ee 0x23860be87ac8e6b 0x362a48fc1bf0a35 0x145c0e583ab010e)))) (q (q (q (w 0x2f543d682410486 0xdec3668335061e 0x25e4387878f184e 0xbc417583bd11b2) (w 0x353c1cf87310e4e 0x159c2ba85d119aa 0x1cd40ee86210c3e 0x2204353887b0fe6)) (q (w 0x21e43f882570c0e 0x21dc39185291056 0x1b8c31041cb9082 0x21f429481cb0aee) (w 0x95c391888310ee 0x72e420807110fe 0x1abc4758d990a65 0x9415d887910aa))) (q (q (w 0x15d418043ab8a2a 0xdec19786210c3e 0x21ec3f981d10756 0x9414282570c16) (w 0x15dc365898a8603 0x35e443f88830602 0x21dc41580710396 0x1fa038c7231082)) (q (w 0x2fc46bc41cb8462 0x10bc58743019056 0x16242b38ab68757 0x2ada217cc610a4e) (w 0x10bc10385338aee 0x21fc01286071102 0xcbc1bd86b3136a 0xdbc3e5442f9056))))) (q (q (q (q (w 0x21fc12b842e8d4f 0x1c8c42080710602 0x20ac6dd8d788603 0x1c639180710602) (w 0xbec2a084cf0bfd 0xbc46c087ac8603 0x10be1bd837d066a 0x2f12366c54b073d)) (q (w 0xc5c12146e38516 0x20ac13980bd02b6 0x1abc47588cb00e2 0x9435387231082) (w 0x1a9c139842e8d4f 0x1c4420882b1106 0x288c453442f8e46 0x2adc52d8575040e))) (q (q (w 0x56a103c87b0b96 0x105c04a8411161a 0x2ddc51184fb10ca 0xdbc3e5887b040e) (w 0x1c4465875d004a 0x13ea103c42f0e46 0x1cec511839f1a26 0xdf419782d5141a)) (q (w 0x2104139887b06f6 0x81c357872300e2 0x1d2c6694071885e 0x12942ca42078a52) (w 0x954043824284e7 0x12961708378885f 0xa0a353c2e10f45 0x18344af47238ea6)))) (q (q (q (w 0x1d2e12a89e28e6b 0x4923a9c9731a8d 0x171a32cc0070cb2 0x1ce41fe86170c06) (w 0xb5c61186330d86 0x91a2e3c24b05ba 0x24760ae8739923a 0x56a498c083127d)) (q (w 0x196c3724949919a 0x2e605c8445024a 0x196e1c3838b08f9 0x1c8e0cd80b70e45) (w 0x97616e825d06f9 0x25ce0768a7b1549 0x25121a2c6ab0689 0x15e42b046ab8106))) (q (q (w 0x278e16b8c2293af 0x27724f5c3430f55 0x24432c49fd874e 0x25bc6494a878116) (w 0x16bc2d886f49577 0x2c362a685fe8b5f 0x8c46704b37873e 0x10745334237846e)) (q (w 0x131a1d1c3a3092e 0x82c4eb4b8f87d6 0x1aae12a86aa9783 0x2f1640d853b1039) (w 0x32e43b6841f0ee9 0x1a5e34b82c28eeb 0x2f3616f80e113f5 0x2f563b282df0ebd)))))) (q (q (q (q (q (w 0x1f025f8c2690b31 0xa7c3c24937926e 0x284c3c4429f91f6 0x3843bf4a1391f6) (w 0x326a5ffc4731a62 0x180c3cf4c278416 0x31d6301879a9883 0x1e7a65cc0dd1ac1)) (q (w 0x180c4044ccb98ea 0x34960088d249a5b 0x17646a7c2ff0bf9 0x356e12b88b09aa3) (w 0x2e226b4c0ed1039 0x18dc2c44d8183e2 0x363665a86f89b17 0xbbc175833f0351))) (q (q (w 0x363e12b891b06f6 0x3666132826903c1 0x329a46bc8d7113d 0x21c4ec4ca7913e) (w 0xb843b24d9b84aa 0x29343324db18ef2 0x36ce6dc891a949b 0x2a726dcc257083e)) (q (w 0x21c3b44a9d84ae 0x9a46db4dc3907e 0x2a7437f8a989b9b 0x373e12b8ca08dff) (w 0x374e3da83431169 0x375654c894d1235 0xd126ebc6c31845 0x376e14e821703be)))) (q (q (q (w 0x377627584e70d89 0x208a6efc6031125 0xc3c1214de18c0a 0x72467f8c8c9bc7) (w 0x12641708b4499ff 0x13fe05d84fe968b 0xbd2651cca30411 0x91419d833f03be)) (q (w 0x1a2c35a837b06fa 0x142c28385ec9bcb 0x379e0f885948a17 0x18aa6f4c53b0bfd) (w 0x351a0f5c62503d6 0x37ae1be896192c2 0x374a6f6c6150e69 0x1eda6f7c3791236))) (q (q (w 0x181c4384df189da 0x278e4f183789be7 0x37d61c383890ff1 0x8ea4e6c9cd058d) (w 0x1de03b820b0ae6 0x37de17f85cf0bf9 0x2d63ae896f0169 0x17ca558c1c91561)) (q (w 0x14726fcc2e10932 0x1ae46104dfb874e 0x37fe1a787f29bfb 0x21ca353c6a70f71) (w 0x33da700c81105c2 0x26ea701cc2505c2 0x1cb21afc36106be 0x4e008800d0026))))) (q (q (q (q (w 0x1fec44c885d1209 0x2d422f847686c3 0x13cc2c6872712de 0xe9c24c841f0a52) (w 0x24161ce8b3689e7 0x209259bc5cf0bf5 0x18144124e058c0e 0x38261148d249c0f)) (q (w 0x382e3e48c8d0fa5 0x20e2706c35b0bbd 0x383e41988351a0a 0x38461ad835919f9) (w 0x1f0a68bcd170fa9 0x20d2709c829012a 0x321c4144c5f98be 0x3774322801e9c2b))) (q (q (w 0x26ec3028808803f 0x386630288b89c2f 0x180c41b4e1b8c0e 0x328a70ece1b1076) (w 0x328e02f80b101d2 0x246610085671231 0x1d82690cd210fb5 0x325c12c8767023e)) (q (w 0x38862818b3c9c3f 0x1f62711c3f10355 0x1f543e587d309e6 0x38963e487bd0f8e) (w 0x22c2009c89b0025 0x22a2713c8350c0e 0x12ac4394e29874e 0x33a43e14e2b8f1a)))) (q (q (q (w 0x14a411e851a99d3 0x1f4c7058e25074e 0x1d7438787d7006a 0x107c27c86f90c0e) (w 0x1f643e187c90faa 0x12ac41c40358f96 0x382e17b8c048a37 0x2122712c3a10a45)) (q (w 0x8bc5984e2d8a52 0x12ac45d4b3188c6 0x146c3c34e2f8f3e 0x1e7c65c87da8a37) (w 0x1f0c65c87869c63 0x19a471886051c67 0x32545294e318e06 0x13b43dc4e358f1a))) (q (q (w 0x1eac27688749c6f 0x38ee30287669c73 0x38f63c386070f35 0x38fe3cf849b1109) (w 0x1f2a71bce371175 0x21426bac76f1aea 0x7844c44e079c0e 0x30ac2a684d29313)) (q (w 0x3832720cc61114e 0x15bc5fd4e0d836e 0x324604a8c909c87 0x1dda722cc2b1335) (w 0x22ea723c8710842 0x392e41c8e498c0a 0x13d427c841f1c71 0x2546438e129c73))))))) (q (q (q (q (q (q (w 0x393604a8990990f 0x23e2727c60310e9 0x221247cc095083e 0x108465e4e518c06) (w 0x394e23684dc997b 0x340272ac20f0ac9 0x20d2008c011001a 0xf4c26b4d01949e)) (q (w 0x329a26bc489091e 0x181c45b4e579a56 0x27dc67c85e09cb3 0x1e1c302879e93ef) (w 0x21d427988ae99f3 0x201c43188b51176 0x96460144f38c0a 0x396672c88389807))) (q (q (w 0x1962497c92f0485 0x21fa72dc05b0162 0x34fa72ec7990936 0x17dc3bb4e5f8262) (w 0x316e07b8c5a8bef 0xd7a5ffc2bb17fd 0xe14706435f86ae 0x2e6e1cd8b9a9c1b)) (q (w 0x26b203bc26500ed 0x141c5a149ad9582 0x177e0db85de9687 0x37622b6c5090ad9) (w 0x387c68b4dd98336 0x273e0cd89ce9a2f 0x193a2bfc1b90afd 0x2b04139464f8372)))) (q (q (q (w 0x2fd62858bf484e7 0x171a321c1990c85 0xd4c03b45c785c2 0x387e5a78e1c80ef) (w 0x1042327c2650c9d 0xe5421d4e618842 0x8be1178d248877 0x6ec30f8b7f0bb9)) (q (w 0x398e303882c8bbb 0x39962c686d71919 0x1d7a68fcd1f0fa5 0xe9c4144e67893e) (w 0x181c3e14e699066 0x39b630387669cd7 0x181c3c34e6f8eee 0x39ce4a88c8c9ce3))) (q (q (w 0x20ca73ac0691055 0x108c6464e778a3e 0x196e32d88549cf3 0x1ca6669872911e5) (w 0x20ae41584991059 0x221273dc08511a1 0x22d273ec8930932 0x180c45d4e7f8c06)) (q (w 0x3a0e1d08af89d03 0x2a5a742c18f0ef5 0x3a1e2288abd143a 0x20b2744c11f158d) (w 0x37cc4144d639ac6 0x3a2e30388329be7 0x2232746c6071069 0x3a3e459887f0932))))) (q (q (q (q (w 0x20aa748c6071071 0x358c72c84991af2 0x3a4e41588389af3 0x136a74ac8df17e9) (w 0x3a662288e9787e2 0x135a74dc1a119bd 0xa2c08085b708de 0x261a22ac45517ce)) (q (w 0x354c3c144d78202 0x2f9e38487e70e5a 0x91a0fac1f503b5 0x17ca6e7c2411b9e) (w 0x236446f891b1c5a 0x38b627c87030df6 0x64a74ec36b1c39 0x2d3427881310256))) (q (q (w 0x115c26e4e9f86ce 0x38c43348e349d43 0x4a471c80350e06 0x3a7c5f38ea1025e) (w 0xdac1b38071190a 0x38c6278828d1d3a 0xd9c22a8e9917cd 0xdac7188e1d09e2)) (q (w 0x146c3028e2e88ab 0x28ea22ac36b08aa 0x28ea5f3c60f0c1a 0x20cc39486130c22) (w 0x1c2394c60517ce 0xd9c07e84f389e6 0xd9c2794a3b9076 0x11441dc44f38b3a)))) (q (q (q (w 0x1ca441d8a3b09e6 0xd9c70382570b3a 0x32141b584551d3a 0x2d2c03844f386d6) (w 0x3a7427984910932 0x11561b3845506d6 0x1b0a279c5670c45 0x23cc6c784f508ca)) (q (w 0x109c46f86af0df2 0x242433188cb084a 0x3f434d472982b2 0x1a0e341837a8d37) (w 0x23ce09b81350e59 0x213251dc8d91235 0x39344364be78c0e 0x1e2407e89869c5f))) (q (q (w 0x124424c84ab00e2 0x138c22b884c9c63 0x20fc4c883e50c0e 0x20941b78e311942) (w 0x2d341b583670fce 0x3ce07987ee9c63 0x38d60d1819f05a5 0x76c0fb811507c5)) (q (w 0xb4c1dd80cf0096 0x34fc145845718f2 0x1db43038871147e 0x3cc71a882910d6) (w 0xbc420b841f0f1a 0x2b7c6018c0105aa 0x395a067c52904ae 0x6ac0d681af1a7e)))))) (q (q (q (q (q (w 0x124424c807109ae 0x22aa067c367019e 0x20cc38486071d42 0x38c45a6836b019e) (w 0x3ce20f883e819f 0xa435180d705e5 0x19a40d4864d02b6 0x1c0c1508253049e)) (q (w 0x2b147168c011212 0x211441e80f309f2 0xa2e42485290fca 0x12ac0388b4b0f11) (w 0x1f1414584910932 0xaec303884d0262 0x1c2145c8250232 0xa8624884990912))) (q (q (w 0x16dc2de80f31589 0x32c1508607109a 0xa2c3f380c90186 0xa2e4248529104a) (w 0x1e2c3bf87290ef9 0x2b7c17887930f02 0x1a8e21f84da85e7 0x3f4038803514a2)) (q (w 0xd61b380d505e6 0x7d654581f50151 0x159426d85b105a5 0x7d4414860710e2) (w 0x105c20f80350eda 0x2b7c6018c0105aa 0x1bc12b81190a52 0x4ac098806d00c2)))) (q (q (q (w 0xd9c1b5828b00ce 0x2544364035819e 0x1abc465815b00c3 0xd43e989a306f6) (w 0x4ac09882570232 0x33c1b3836b0516 0x3f474c8e3c806b 0x12242288c3080cf)) (q (w 0x1264255807100ce 0x1bc03680350922 0xd61b3836b019e 0x1ac20fac0c30fdd) (w 0x2d841bd84e71d2a 0x214c3d58607066a 0x38d2179c5291052 0x109c0fa82f30252))) (q (q (w 0x300416a841f084a 0x95c305852915be 0x1f4c1f28e2e83eb 0x7d4384812f186a) (w 0x30c34d878283eb 0x32c2288d3485e7 0x12ac03882f30542 0xa2c01a81f50932)) (q (w 0xd9c22a836b019e 0x33e04a886e806b 0xdec35788cb02b6 0x10642738dd683eb) (w 0x1fec0fa84f909ea 0x1be419a889910ba 0x7d604a815b1196 0x3a3c0338d010771))))) (q (q (q (q (w 0x2b0c54482eb03ea 0x232c35786f906f2 0xcd4437809502b6 0x4c409587d50f6a) (w 0x212c2788b4d0232 0xdac01a883506ce 0x181c75088b080cf 0x18820fac72d106a)) (q (w 0x6c41b184db0aae 0x257c16a82d303b6 0x1ed42de85d3066a 0x22c409485bb0b6e) (w 0x30c06582a10c0e 0x19c39681f50192 0x20d41b3884b08aa 0x20a201ac03506d6))) (q (q (w 0x3a8472c40678c0e 0xd45a6801506d6 0x4d409b801483b7 0x37920fac1db006a) (w 0x95c04a8c8d0dba 0x21cc20f83a7133e 0x228440182bb1106 0x1f643dc890f115a)) (q (w 0x22cc03781310256 0x21ca095c367109e 0x1abc465815b012a 0xd9c427825706f6) (w 0x4a43ec87b9066a 0x39640958015131e 0x76c08c81f51072 0xd9c01a884f1166)))) (q (q (q (w 0xd63df839e802b 0x390c4f3822b0bbd 0x68c4f385e48257 0x76e0d281a1035e) (w 0x26b40fb81ff05a5 0x2a2c0fac56f197e 0x8ac721428b85a6 0x5f43b642f393ce)) (q (w 0xf4c1eb811688ab 0x1a6e658883e8b63 0x140c00a836b0255 0x181473447299d3a) (w 0x2d340ed47bf9596 0x1ca400a84dd08ae 0x214427687a6931f 0x32406585ba9517))) (q (q (w 0x1ba435184769697 0xf25a6c15b0cc6 0xf45a68b61990e 0x243c03884990f7e) (w 0x1b409885610ade 0xd9c1b581db00de 0x1ca400a898f0232 0x11141fd8a08969b)) (q (w 0x13e41e3838b08be 0x142c2f6847709ea 0x232c46f86e90df2 0xf45b0815b0cc6) (w 0x33f2285c5bd0f7e 0xa2c0fa81f91872 0x142c03841f58ba6 0x16dc15081f50772)))))))))) (q (q (q (q (q (w 0x32c09a812f1696 0x2d3405580c90186 0x263c08c801506ce 0x1fe2065c7290b3a) (w 0x4dc26f41f587ca 0xa860978bf88517 0x142e1cc840516e9 0x1ca628785110b25)) (q (w 0xa2a4c7c101189d 0x95c49d428b87da 0x114c4ff43ed9236 0x282612b85889277) (w 0x1ada5a6cb5f09bd 0x10145924bf984c2 0x30c625b8b7c9807 0x110a627c1850f41))) (q (q (w 0xbc0eb444397fe 0x14f429183e31356 0x28742288abc805f 0x26ae258896916fa) (w 0x3a6a5ffc49f0f19 0x6ac5c64c87835a 0x6946434cb1833e 0x317662e88bc990f)) (q (w 0x6ec0da83091361 0x375e29d8b989a6b 0x164c0fe822904d9 0x12126f2c5970abe) (w 0x3040684e2d87a2 0x38be12b86b681a3 0x2032718ca131019 0x1f1465088491a76)))) (q (q (q (w 0xdc019848c9c6b 0x38e6042877a8067 0x98406d82df1765 0x61441287870ece) (w 0x311a5d9c1870302 0x173c55a4c4785ce 0x15242b98caa9cd3 0x2ee274ac5990b2e)) (q (w 0x3141664e998a92 0xb364a58a98818b 0x249274dc0db11ed 0x259c0ac4e9d8762) (w 0x3a862b78b2a9d3f 0x3a8e3e4841f0fa9 0x1d6a752c25706ed 0x1d6e38186f91b7e))) (q (q (w 0xdf2490c9211095 0x27ac43a4dbf853e 0x3a9e3988c8e93d7 0x3aa63b981c90ec9) (w 0x26ea755c0fb16d5 0x3582756c26504d2 0x1be45a04eaf81b6 0x28c61708a309d63)) (q (w 0x3ace45481c91039 0x36c4b14eb584ae 0x3ae66318d829d6f 0x3aee12b8e130485) (w 0x1a324b3c9671ac1 0x1da46b68423010e 0x36c4b34ebd9096 0x3b060e48a309d7f))))) (q (q (q (q (w 0x3afa6c6c4fd1b19 0xb9c4b34ec38392 0x33f44c44ec581b6 0x3b1e2a485929313) (w 0x3b2641f89a90f91 0x2bca765c8cd1aa9 0x30345114ecd85e2 0x3b460fc8ca69d9f)) (q (w 0x1f02769c8fd0fad 0x11da221cd310886 0xb2449a47418e82 0x24d60e489cc8593) (w 0x3b562b9863b0b2d 0xf8a76bc96b08f9 0x357a015c0370056 0x34ec43e40378392))) (q (q (w 0x1dba69dc7cb1026 0x2140ae4d779aee 0x22e276dc6691db3 0x104a76ec8d9066e) (w 0xacc2f14edf9d06 0x25122f1cab51bd2 0x1b12770c08504c2 0xc22771c4a30952)) (q (w 0x2b7442643098566 0x63c3bb4ee586d2 0x47c4a483fe9dcf 0xf861f085fe87ff) (w 0x1c9c27b84010b15 0x104a212c4250df2 0xdac1494ee9812a 0x292149c5fd05a6)))) (q (q (w 0x265c4e342d38852 0x8a61148ed09dd7 0x20c15ec2bd02b9 0x3bb60ef82409da3) (w 0x119e23380ad0d75 0x14c111801b03d5 0x28c052815b0162 0x14e14e808302ba)) (w 0x16c01381df18ad 0x56c12282430162 0xa74334897902ba 0x3d7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073959),(9,1080962878159519856),(10,9150666050926625734753),(14,1188999232510689289),(15,2158003674857811199545077173846992892750257682380247670798),(18,117660227911766),(20,14942159955973921456143),(21,8560262142083443318919),(23,72846304000435343800713398),(25,118761685377159),(26,626472622171585122908642083016),(27,3800385093794521145366),(30,138550948642846),(38,954875282531164297),(41,389328223537849340062758766730644623187985),(48,126450682552335),(50,1085497817962438868),(51,12483190862),(52,9150422813659485626426),(53,36572404372303933834919974),(56,117660630597718),(57,24846642980786600741089406530492738447876611489798),(58,1121528814205796553),(59,1085470326144606353),(63,139104395854000),(64,82209907568657337390530567),(76,10604380303),(77,12322888965331752706065),(90,68623707732133345900019043124610875426),(92,34457485285851971472023562),(94,117653515788303),(98,102266997989527),(101,9150620989088540336225),(103,131948911779855),(104,954879131560116373),(120,1094501717406695558),(121,864753257372328000),(149,9335169527061703049402),(163,25942769225122153660684405521167855167062856146970),(164,4612122915974116999197),(170,36572035410387666129330190),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,23757471843),(229,1139543210836074669),(231,10847144912192706764806),(235,100066833784966),(236,126456052383911),(237,9150679567770338803846),(240,1026919683100868776),(241,7302553858654636807934968194465862),(245,8782530966338557152774082900779022),(250,7489733916781627785230),(259,7627097171416228316220263823319101),(260,1342104577746755594),(262,9150404799260976144438),(264,102266125508746),(271,4612122915974116933661),(272,500916249596007452038377671161135122415682),(275,18112759891526742782501742838389424141),(276,8929057396574412693618),(279,1067478468093370536),(283,1121528813870096557),(284,1117024664621293736),(302,1441187618577784849),(312,131954281685136),(313,1121528813937164464),(320,11289920813158069854226),(321,11289920815357093109778),(322,1139544311891157173),(324,1008923974476701785),(325,13758849163),(326,1117015867252736089),(327,837769598330101906),(328,1089971177462849682),(329,75263602214811197378969750),(335,1116992773347090489),(336,14295490707),(339,1360119526280503334),(340,1819518576525467666),(341,16980025523),(343,131955691233424),(350,216195873938522126),(356,102266997989522),(358,1932106369059225679),(361,82211125134830995513655304),(377,1139543212044034234),(378,2434136757675242939008448914014232),(384,1121523314298642585),(388,9039769388963176186008),(400,1139544311555858619),(405,100956448834135554483683342),(411,1441220604597854264),(412,7084252354570109820987),(418,2515266397298923014271456770277404),(431,1139514620849135674),(432,594245071879327059109264850984),(450,139104932995265),(456,14794739153262386675778),(462,9335174029561080512725),(465,436896997912944662),(468,950361788171845811),(469,626472924403067048163498590353),(470,12027736550504451858438),(476,1035946125889290374),(480,7302553929377092452842147573727270),(490,1121514518809747640),(496,1121515067961442441),(500,181424519471114),(502,508942495779176462),(511,2398342468350616248334),(530,1855545175393804336),(534,1026944424327389329),(535,1360130522537607185),(536,1085492869623087313),(541,123159598211216),(545,963870386419859479),(546,1522279351851835410),(549,127004197142558),(554,86321931075600),(561,133606166577322),(563,16617236399593237087901235419493253126),(594,1441218405574606903),(611,1121521666105114777),(616,9335169526510806311126),(619,118761685704851),(624,238046347968526),(631,307039356319737415769300418588),(633,139104597016685),(639,4316911943906366947368),(641,16242229475),(642,15838961803),(645,133056813514957),(653,9150422813660022513722),(662,2454431560583041301546289728946210),(663,963856641651556376),(665,139104933011629),(666,13282160193960348811304),(667,13282196222757367775272),(668,13282196226605859799080),(679,1117024664621465768),(680,1080992019110232232),(681,74962293209726508034818248),(682,1117024664621220008),(692,2535581007851665260734022372622370),(693,1654811),(694,37480722217142522764345388),(703,9187564032779745624237),(704,1135039063399170220),(712,9335174030106943537182),(717,1085492868750647441),(719,931039112868091513011654033446),(721,7626953570371634206016490371997718),(727,1121529912039489715),(728,7416487435122425118868),(736,13872496542212319518776),(739,284361177655804617240852458975203838012993990346285090),(740,13724936101522781667380),(746,1544791303614152742),(750,76473708765689469635887285),(751,9335169527061702738093),(752,1117027414004367540),(753,76171514204273961841918163),(754,9298276039463032750258),(763,133050571571215),(772,213863334035514),(782,133056343523430),(786,14351864145614343323654),(787,4464580488031405129753),(788,14499438098204019736582),(789,14315123789751604543522),(790,2312442300355490579888528234397714),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3449143),(795,3023169),(796,3514655),(797,13557440685),(798,3579064711052628901902),(801,3033037474736217297269997036726999103628779534),(802,3350793),(803,3481873),(804,3514641),(805,3547409),(806,14499591230488700059682),(807,1121528812594897041),(808,8892294512816187121750),(809,3449113),(810,3547417),(811,3186971),(812,163425615864559321056148537350),(813,188030850195478),(814,3416349),(815,1292595222442278960),(819,2810177),(820,3547423),(821,14647165183078376472610),(822,14794739135668052885538),(823,14499591248083033849922),(824,217711624732730),(825,219910647988282),(826,3579082725451138383886),(827,3186983),(828,6044886001461046055642087851098151),(829,3186987),(832,2804242901064694980618),(833,292766964349485094),(834,132506721067057),(836,3481903),(838,4169432579003291844622),(839,3186995),(842,3055923),(843,1589801458478759958),(844,76473745654671270527910088),(845,1035945574924869696),(848,3547447),(849,1654867),(850,2629947),(851,9150404801458388541468),(852,13872496542762075086873),(853,292766963208470545),(854,80273610948675),(859,4169432579004432842800),(860,3187043),(862,222109671243834),(863,14647165200672710262850),(864,224308694499386),(865,14942313105852063088706),(866,15052993570294320398402),(867,3187015),(869,139104060022955),(870,8892380107599735521449),(871,3187019),(873,3318091),(875,3023183),(877,2951834876848101343246),(878,3514703),(880,3187027),(881,133605830877331),(883,9150593972441799458873),(884,3449175),(886,3514711),(889,3318105),(890,1121530463943147702),(891,711649014735487006),(895,4169450602750603288641),(896,12281397278),(898,3252579),(899,3285347),(900,1035908187906162790),(903,3383655),(904,2941263),(905,1400676665629884454),(913,282270278373146871828672757766),(914,1089951383434608754),(916,16175112400),(917,4169450606599229603919),(918,1080944184179867760),(919,1099011914909311159),(922,37783396393906147640705080),(923,9298280542513911234761),(924,157782737469454),(925,16980222140),(927,1896081971361808440),(928,31435871780660690543067206),(929,1616858794464968760),(932,819717261098623030),(933,1441218405574565905),(934,67707852753721205614714937),(935,1441187618846343197),(936,1445717610041311280),(937,10588822942266880737311),(938,4464634531228745654297),(940,3416445),(941,13023667059206975119382),(942,3383631),(952,1008885488952279121),(954,131951059804241),(961,684627416971264024),(991,1135033562417520711),(1007,819735405792378934),(1009,837749804301860922),(1011,864771402066083904),(1013,133605831123122),(1015,80273610948686),(1017,963869287847886934),(1020,2914918868503522131982),(1022,1720479),(1024,123617277192009961460531234),(1026,9187573055923462873301),(1028,1135006073687965820),(1045,8265105217604838694970),(1059,864790096045736000),(1107,1139547611231617208),(1118,133605160050886),(1119,1639378441399271468),(1120,105562780868657),(1121,12322934001327489499206),(1122,1026940026280878283),(1123,1360113478563782673),(1124,2941249),(1125,3383583),(1126,2629919),(1127,176473696845846),(1128,3247018808625449869326),(1129,197365558722574),(1130,9150621011627119288416),(1131,15369650290),(1132,3547457),(1133,2941215),(1134,157784281120816),(1135,3449209),(1136,963854442628300828),(1137,1445722008624889912),(1138,4464634540573453647920),(1139,133606233923782),(1140,1026940026482163865),(1141,3383599),(1142,4464634536726975152184),(1143,36574175471427284128694297),(1144,4464634536726706651192),(1145,1080966725309087856),(1146,3579082725447916797974),(1147,4169401060405050335254),(1148,4169401058206027079702),(1149,1116976274834137143),(1150,1288077325875011598),(1151,157786428866640),(1152,36573843430029008950460454),(1153,16309330098),(1154,5132066196407472442726687203328169),(1155,3481959),(1156,3579064711049407315990),(1157,292764765326229542),(1158,74962256293719262832951494),(1159,16309215434),(1160,34155991682700714220847121),(1161,13614057440757258764296),(1162,307042076661049923723839471650),(1163,1360143716006101034),(1164,8744526868602383892494),(1165,175929444278328),(1166,189172077151043598),(1167,1612380482799722566),(1168,8855301932278463569979),(1169,1585329197751664657),(1170,8412683683694915035271),(1171,124523824041332732282282032),(1172,11437526296992653131814),(1173,1080963972637270070),(1174,118211527385238),(1175,216195873938554894),(1176,216193674915266577),(1177,1288059732078305294),(1178,3800277004654282457102),(1179,100066161770511),(1180,139104396050640),(1181,14429937811),(1182,157783140122638),(1183,216193674915266574),(1184,1121523864993988761),(1185,139104396001482),(1186,2398346971950243561486),(1187,851266649557827642),(1188,176473696845838),(1189,3514721),(1190,2892097),(1191,176478126571600),(1192,3481935),(1193,2951834876849242325006),(1194,86322065752122),(1195,1134987379708313724),(1196,133053390700598),(1197,14094393501),(1198,3383607),(1199,4464634531777360658488),(1200,11843201539279130247199),(1201,2398324453952576495638),(1202,2810167),(1203,2914837795464362057750),(1204,2072805),(1205,2810143),(1206,3247018808625449877526),(1207,3383639),(1208,3088727),(1209,3209985700644520189978),(1210,18438295717155610424459286),(1211,1292563332980850710),(1212,3547439),(1213,2810191),(1214,9150548936445525671993),(1215,9150593984536427307062),(1216,3579064714901121007638),(1217,136904768684089),(1218,14315123807345938333762),(1219,118761685434515),(1220,76473745663674068514472104),(1221,133606502359210),(1222,292766964349452302),(1223,1035946124077326470),(1224,4169401058206027431950),(1225,9298280537558256320614),(1226,1139547611231748312),(1227,2744607),(1228,9187528005075795230806),(1229,9298276039463033012434),(1230,139104530301141),(1231,3579060207452397232153),(1232,1134992872366907451),(1233,8486340029205837258813),(1234,8929061886975671803965),(1235,13208413754460270542886),(1236,2398328957551734079502),(1237,9335169517714243510472),(1238,9150670557827942449320),(1239,8486340030308973068315),(1240,16711983288),(1241,132505715417264),(1242,3481969),(1243,1040432130444902538),(1244,13557538989),(1245,837768498281513018),(1246,175926222979089),(1247,13557252179),(1248,10335445067),(1249,837756402579759239),(1250,864792845160382608),(1251,12322934001327489499150),(1252,68916704763853643288092822),(1253,1026938926702100680),(1254,2029367051181713702926),(1255,2028404386284037923462673126735878),(1256,2028404384168011861222355525255174),(1257,1693488165703065656),(1258,13872496542762679066649),(1259,112713499254954),(1260,292766964349485070),(1261,14094393503),(1262,1612345298024710199),(1263,1103514963975757970),(1264,15167873163),(1265,1000352269497798014159198494754),(1266,13872496541113814548536),(1267,139104396001450),(1268,4169450593402942324784),(1269,1134992873239355453),(1270,1441290976831742008),(1271,16980541681),(1272,7084261359569871495198),(1273,4169450606597081743374),(1274,118211057508499),(1275,9150688575523980214422),(1276,4169256924874063159318),(1277,2398346976349900914710),(1278,13208332681419566997559),(1279,14094393491),(1280,16980476085),(1281,16980082797),(1282,16979435581),(1283,1085497268072218825),(1284,1657386792527921217),(1285,108208048433055081740124230),(1286,139104932765884),(1287,131951059542065),(1288,2292179711696996176202508521848911),(1289,1116998270905163831),(1290,133605092581515),(1291,3449191),(1292,118211594215559),(1293,1013412180471005208),(1294,1026944424662982860),(1295,7084401006900703273116),(1296,68917073725762763497234582),(1297,1121521666642092236),(1298,1026940026280837319),(1299,1094502268303753416),(1300,13872496542762007986201),(1301,3837386676579871416342),(1302,1134986279256858705),(1303,14094393483),(1304,1042418959786412277015595376678),(1305,136905573728361),(1306,139104060383445),(1307,14564368586),(1308,119311374540934),(1309,238051851247672),(1310,133605160050838),(1311,1679514),(1312,16309199002),(1313,1585320401323089945),(1314,1121530462063894697),(1315,136905573990569),(1316,118211594494102),(1317,819734300642762767),(1318,1292595222710714416),(1319,1080982122229792827),(1320,3247018815222519644182),(1321,1288077324264357913),(1322,1094498968359362743),(1323,127007620407462),(1324,134156727935186),(1325,16980541613),(1326,2066283061724846407694),(1327,1441220604597829661),(1328,1080987620124303517),(1329,1085497268072095913),(1330,1121528813870252208),(1331,3579064714900986707990),(1332,1026944424662892697),(1333,931027632500442595834974445593),(1334,3579064711049407315982),(1335,3579064710499651502097),(1336,1288061931101593622),(1337,3579060201952221806617),(1338,16980394189),(1339,15167996043),(1340,3579064711052628934726),(1341,1292563883072307222),(1342,2066283061724846440470),(1343,188568324718606),(1344,3247018815222519611406),(1345,13577312604388730871887),(1346,3247018808627060531226),(1347,1602473784304346536324238242103311),(1348,1585333595798102089),(1349,9298023790046486437952),(1350,226505905635408),(1351,102266796220470),(1352,4169401058206027432006),(1353,118761685926023),(1354,100954161410866409458188302),(1355,1035946675981140168),(1356,1585329197751697487),(1357,193528609906780),(1358,13577312604388260962369),(1359,136904298914000),(1360,1585329197751697425),(1361,3579064714901121007686),(1362,1288077325875011610),(1363,1094500067938238664),(1364,13208413754460270772294),(1365,1121523315976634537),(1366,1121523315976364201),(1367,1121529913046130869),(1368,13208337187767973437495),(1369,1044962122311319752),(1370,1121530463808970968),(1371,139104933011692),(1372,15839084619),(1373,15237406969485557424159),(1374,1720525),(1375,1121529911972389045),(1376,16175112368),(1377,1441218405574606873),(1378,4464634540575601393744),(1379,4169319983513908494353),(1380,1121530461929537689),(1381,1135033558256771143),(1382,11437373169657520209951),(1383,4464580488581832212536),(1384,100949475365906288218857546),(1385,125358554308808),(1386,1121528814205984976),(1387,4464634531777360658457),(1388,1288072926217846801),(1389,1504311682318065678),(1390,1441214007528054809),(1391,4464621029226359300152),(1392,72846488431799447537066040),(1393,4169319985712931749905),(1394,139104395731131),(1395,139101979893948),(1396,76473598058137451399487544),(1397,1261651),(1398,679963),(1399,3247018815222519644185),(1400,1040449725516931207),(1401,157784281153592),(1402,139102516641946),(1403,9298253519815964197066),(1404,118761685827607),(1405,12618009843415447429145),(1406,111230510470421426278826073),(1407,2434166482744992868098160277864488),(1408,4464503924087350042638),(1409,113650834099459548619743288),(1410,12655605911796836737080),(1411,2271889873848535090615370251567138),(1412,13557522591),(1413,127243907144476693860114454),(1414,1121515067961442473),(1415,9335174027361922941128),(1416,1720395),(1417,680011),(1418,16980517045),(1419,1139547061408858324),(1420,176478126538832),(1421,139104597450957),(1422,827042477460455760500823244872),(1423,931039717331005828323848421448),(1424,972895731106177177),(1425,139104060055725),(1426,1139547061408858329),(1427,1085494518957547718),(1428,132506990485703),(1429,132506990485680),(1430,1085481872358776937),(1431,76171477315283916290687186),(1432,133606166577325),(1433,931043344219167655751412547668),(1434,1139544311555875029),(1435,1121529913448792245),(1436,8296332496021207130562548075782162),(1437,103375628089503363965288518),(1438,16175087821),(1439,12323911273100780077126),(1440,1585329197751664719),(1441,297137347494716228791800496162),(1442,36573585126071831024336951),(1443,103916332474506),(1444,1094492920508293259),(1445,133605830647955),(1446,139104060260539),(1447,1532043),(1448,6774522901905032740218755923238930),(1449,1504313881341321230),(1450,1441220608087564344),(1451,124258371199115),(1452,1851531),(1453,1302667),(1454,127008761258150),(1455,139104060137627),(1456,138550948642831),(1457,1585335794821431325),(1458,13098692538595090726982),(1459,72846488039968137544212536),(1460,118211593429015),(1461,1040450275608019079),(1462,1139543211306008777),(1463,139104395927753),(1464,133605092442251),(1465,1139544311555645621),(1466,133055269994698),(1467,16242098381),(1468,12618036865563303231567),(1469,1261643),(1470,9335169527060830519496),(1471,1139547061408899277),(1472,1090003616613032137),(1473,1139543212379734217),(1474,1040450275608092807),(1475,6774572421017909044438524787998786),(1476,1044962122311057576),(1477,1121523866068074712),(1478,9150666051479267508390),(1479,1121521666105106585),(1480,1121521666105204940),(1481,102266125508763),(1482,1017926229285093531),(1483,1040450275608289415),(1484,1044962122311344342),(1485,1085495068646342861),(1486,16980197549),(1487,100949475365906288218857486),(1488,1121523865061171353),(1489,16308740243),(1490,139104060186781),(1491,16980074669),(1492,139104932552885),(1493,129757540229307),(1494,16980222139),(1495,9335174022963138322619),(1496,963853886832238615),(1497,557129238521819793298523873311),(1498,139104060022941),(1499,16979959965),(1500,1121523865061089449),(1501,1121523315305275561),(1502,1139547611097399465),(1503,9335137996365880893652),(1504,112713499369645),(1505,7121154843320854896670),(1506,9187527987483609186358),(1507,1288059732078313497),(1508,1121529911972421813),(1509,1441220608355999797),(1510,3210026235790281293849),(1511,1121529913449177304),(1512,15101263953),(1513,13097638680886774136866),(1514,6715299469142836846608),(1515,9298276032309361516649),(1516,124258371453066),(1517,123616834470152191827386402),(1518,157240564899854),(1519,139104396050513),(1520,100066833784975),(1521,134156727894231),(1522,138549068783646),(1523,133053792387131),(1524,1121529913046376658),(1525,9335137999114659856584),(1526,1139543212178481356),(1527,1085495067505270953),(1528,1085495067505139857),(1529,851282596369686674),(1530,62476231120297846563851675032787419202),(1531,1585333595798167632),(1532,4169432579004432842769),(1533,129757540204716),(1534,1121523315305160857),(1535,684613669787197518),(1536,4169432588351825379376),(1537,9335169527060092264651),(1538,1139547609419415733),(1539,2066283061724846432270),(1540,139104529907893),(1541,1139544312226742453),(1542,9335174030109963845837),(1543,1121523315305357481),(1544,9003105600339402604630),(1545,74962367014717751138255046),(1546,116009685147786),(1547,247605539200120032794440384522),(1548,1441220604597764125),(1549,4464548965583463874585),(1550,176474837827598),(1551,123615100291544634567647238),(1552,14315123796898967068706),(1553,14905419607257672720418),(1554,819754099772031030),(1555,132506319282349),(1556,1013409982253023262),(1557,133605831155925),(1558,139104060137629),(1559,240186967199489090452912824335),(1560,626472622208469602207874605268),(1561,133606166700245),(1562,1654931),(1563,139104596959389),(1564,16979992749),(1565,86871082917903),(1566,8966158076695654613196),(1567,1121529913046163637),(1568,138548666589208),(1569,15975240682192081371148),(1570,972895730300936330),(1571,571996609764109550677863374870),(1572,1008921229120831632),(1573,98416425255046),(1574,8966135548799832473746),(1575,1013396787307986972),(1576,1896081971361939512),(1577,133605831139506),(1578,8966135551548611543186),(1580,1040455772025569414),(1581,968361341193633816),(1582,73450766964290252902662348),(1583,1080966174814453809),(1584,1139547611231748280),(1585,11031603344631304355874),(1586,1139547611231740086),(1587,128107534688406),(1588,1445686270402904102),(1589,1657452763561164848),(1590,1040450275608436886),(1591,118210788769881),(1592,13557293213),(1593,1657439569421631536),(1594,133051108532248),(1595,1035951071812124711),(1596,1094500067468443802),(1597,1121528813870399654),(1598,9039449580055466311736),(1599,1139547611231699126),(1600,16980541645),(1601,15168282794),(1602,138554572750960),(1603,1135039057291722886),(1604,138551350526011),(1605,10604380175),(1606,12322888959833724805134),(1607,13577312602188029493265),(1608,3800425643785433899033),(1609,12617969311018801094687),(1610,837756402579128347),(1611,8855274911783164182555),(1612,138553499009120),(1613,132506319167658),(1614,105560700207153),(1615,1400971),(1616,105563719991311),(1617,12462851243135096229352136712359469079),(1618,3209985700644520189966),(1619,1089970077414260850),(1620,7896044219949998620695),(1621,810742502202261534),(1622,1040455773099180166),(1623,133606166544550),(1624,74962256293718157952106630),(1625,133606233923750),(1626,1860043827621675046),(1627,139103388934314),(1628,1288077327485624345),(1629,8892375604000980631728),(1630,15237447497483620065294),(1631,139104396050608),(1632,8966153565944704819334),(1633,1026944424662982810),(1634,1139547611231781052),(1635,819711762869313590),(1636,65289927304997658451706002),(1637,138554706690072),(1638,1121523863249158325),(1639,9150296691430516383774),(1640,1286283),(1641,13577348635934797389872),(1642,13577348635934797389889),(1643,1085494518957547689),(1644,8892141388778314014750),(1645,26599578134329822517215302),(1646,111232982460225891686948912),(1647,1135039062660710570),(1648,1121528814205984944),(1649,15238073547860006789134),(1650,139104395690157),(1651,1139547610761617589),(1652,133053390503966),(1653,1139547611298726069),(1654,945858186933665938),(1655,1085492869623120084),(1656,139104597450940),(1657,139104932790453),(1658,133606166700233),(1659,1116991675178483832),(1660,138550948593688),(1661,6715326496793754263686),(1662,124806650757288),(1663,31133049948876931300982798),(1664,1080982122230399088),(1665,1089950282312196177),(1666,13872496542763753201720),(1667,133605160050823),(1668,123615100178952994481725446),(1669,13557522589),(1670,106393736979063258691002398),(1671,36574286196927723263688721),(1672,12618036865013211848726),(1673,136903225057464),(1674,122407429003676895716900930),(1675,72542412077327683131154459),(1676,5829869268256850755614),(1677,8523413693229625057414),(1678,13208413754460270772262),(1679,1035914781552861214),(1680,138553968541726),(1681,1121521114201645228),(1682,1026919682631098536),(1683,98967590600782),(1684,126456051646503),(1685,837768498281513075),(1686,1135006073687965811),(1687,9187564043226314096808),(1688,963870386016215063),(1689,837749804301860979),(1690,1121522214183026840),(1691,8486186851288941322263),(1692,1035926881885814886),(1693,569517102317950767968066650126),(1694,1117019163639873575),(1695,16309215386),(1696,133605092892873),(1697,1504245711217672223),(1698,12322888959833657655327),(1699,11437373169657520111647),(1700,411077715929231053555777610326019267510278),(1701,10551803352778528759833),(1702,1441187618846277677),(1703,1121530462130839705),(1704,1139547609419391129),(1705,4464621029226359300121),(1706,175929444278332),(1707,1441187618913443865),(1708,11437247068317056942099),(1709,1090003058869936177),(1710,123151745015823),(1711,355810761391726614),(1712,157235464626198),(1713,133055940870240),(1714,1441187618644877327),(1715,292764764185214993),(1716,8855256872091256086551),(1717,16711983320),(1718,131954281414705),(1719,1080969476101775532),(1720,1121498023584800846),(1721,1139543210836107409),(1722,10552501467353203785754),(1723,963857191340261391),(1724,9150675054829426393177),(1725,133055269281878),(1726,2535600817311252396811032652480546),(1727,122408351372412926619615298),(1728,8560329705972183736487),(1729,11143175525098584375334),(1730,138554707198038),(1731,123315045737123898500644930),(1732,127008761258023),(1733,1445717610041507888),(1734,1589895470011703334),(1735,1000352270272777460028016967709),(1736,123617129618052973334986786),(1737,8523422707027896008870),(1738,50180425894264476946820392258879422498),(1739,11843372707403870634032),(1740,8892357563211104788625),(1741,355820108717047825),(1742,963856642188509270),(1743,117570471193471488694116358),(1744,1121530463808970936),(1745,1013427574170894364),(1746,13872514559910437388341),(1747,15839371434),(1748,16174915754),(1749,13577312602188029632529),(1750,963876433397809238),(1751,75264598474125008059506897),(1752,9150404794861318774800),(1753,76471494575347752812085296),(1754,117570471175457090184601610),(1755,1139543212379472041),(1756,76471494575357099600519224),(1757,139104933011644),(1758,16980517052),(1759,11807033199947460124720),(1760,2398346975798534291481),(1761,105562780467215),(1762,133055269781590),(1763,1396207697464320050),(1764,139102785282236),(1765,76473450286063868091662492),(1766,1139543212379414673),(1767,11142698198518026551334),(1768,1121528814205984849),(1769,9298239962829606625341),(1770,4169401060405050613816),(1771,9187564043226314383574),(1772,30225580726326077035995175),(1773,2515266397298923036788905084207132),(1774,123314123386407213708361757),(1775,138553498427488),(1776,138550679396406),(1777,1360120626530353166),(1778,8892393617298837471376),(1779,1085497268139008167),(1780,1121528813870317752),(1781,26296534905579585715617823),(1782,4612231005115496538168),(1783,11807051246232075247672),(1784,8928926761944420720733),(1785,16241868878),(1786,355821206282387470),(1787,1121529912375025817),(1788,113643491624268673533354039),(1789,13208332681419566997542),(1790,13097638688034136662050),(1791,64684505060910222651138134),(1792,1116992768381034553),(1793,74960116241692341310070841),(1794,105565599457344),(1795,138551351525440),(1796,1026919682966642856),(1797,1139547609419407541),(1798,1139543762806513837),(1799,931005871798895159290219675704),(1800,1139535513248047272),(1801,102265185058831),(1802,16912957518),(1803,1135009372759752872),(1804,138554706378811),(1805,16913416251),(1806,16913416378),(1807,16913416331),(1808,133057082081485),(1809,111611772813446),(1810,127558852329543),(1811,133057014612080),(1812,8855473044873370263623),(1813,1116976276981882958),(1814,972895731106586825),(1815,508963937866752056),(1816,9150449851754151936057),(1817,86445059002893715792060474),(1818,69520318997307479908810774),(1819,9298275991627162722397),(1820,9297807599670978142223),(1821,102264246083600),(1822,133053390454808),(1823,9298122867041077305433),(1824,5132066197314019215469570044534936),(1825,1139543212044009644),(1826,9298276039463033053394),(1827,1089950282312065105),(1828,138555109081147),(1829,138555109621880),(1830,4169401058206027431967),(1831,16912375886),(1832,138552827338838),(1833,16443416730),(1834,124258371461259),(1835,1089973376486047912),(1836,136355683713144),(1837,163425616196627736531044589574),(1838,8855401009271242760281),(1839,133605092483211),(1840,12322861933837510909966),(1841,123157785501792),(1842,279805884750227058823260405774),(1843,5608458783280471924752),(1844,9187573055923462799541),(1845,102265185525790),(1846,102264246001680),(1847,133053390389264),(1848,102264782872600),(1849,15680196381248863199246),(1850,9150548933144977547322),(1851,8560307172581151916090),(1852,100949475365900790123339790),(1853,26599578120813522855338001),(1854,9298167937122211668057),(1855,138554572169328),(1856,138555109081203),(1857,118761684787223),(1858,1135030814108516368),(1859,8966153573096564121800),(1860,34155069304961331884171281),(1861,126456320385126),(1862,131953878524016),(1863,9150666047630171045977),(1864,136351925076083),(1865,9150593984536695742522),(1866,75264524538501884481355806),(1867,1720459),(1868,1121528812863414441),(1869,34155733486838173957087257),(1870,8412683683695116361863),(1871,2066283055127776673814),(1872,139104395796656),(1873,1080950778497736734),(1874,1441214007528095800),(1875,15938495843622852100113),(1876,1035927979517337616),(1877,1040450275608043655),(1878,8892168412026620747834),(1879,1288072927828500505),(1880,1855545175393894479),(1881,1080990366620844071),(1882,8855473083354800594983),(1883,2398324453952576544793),(1884,6125535305842004606079812594090018),(1885,91280762281330790537576490),(1886,72542633375177581198311462),(1887,2914837795464362057753),(1888,127248408177052279909130295),(1889,3800385094344746721305),(1890,4464467880447393914905),(1891,1121528814205796521),(1892,58034268863941053086089230),(1893,157787502420028),(1894,1292599617871380505),(1895,76473745654666872279998672),(1896,216195873938522129),(1897,86447125038209080540717070),(1898,132505111445677),(1899,1292580927314640918),(1900,1288072926217814033),(1901,1950102071441276945),(1902,130875518222230544124960824),(1903,100953275899579284265820174),(1904,34155069282443883503075345),(1905,123314123386405014953541657),(1906,96722994509437029897920537),(1907,1089994817834729488),(1908,1504246261309030431),(1909,10588940058398791647246),(1910,1360118426768850985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568070,get4 s2568070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4013805b0c61 0x35840ad82450486 0x88e04a88cb11d6 0x299235dc5d71569) (w 0x26f2119cad50466 0x7b45a14c579632 0x36567768d949687 0x23641be81eb06f5)) (q (w 0x43c056815883d7 0xfc463840ad81ae 0x3bb64ad8e1c81af 0x1ddc12c85f70655) (w 0x101c2b0432b90e2 0x294c766884c9ddf 0x22dc440832f06ba 0x130c258861f0f36))) (q (q (w 0x223a766c46f098a 0x22c44388ecd1c9a 0x46409387d713de 0x124426d84dd07ca) (w 0x3b362358eed08de 0x3bc60a7816d00f5 0x2b0c779c41f1631 0x2e443cd888f116e)) (q (w 0x124444f88e9143a 0x26440b685f69deb 0x2fb4458816f111e 0x31c41f283eb10e2) (w 0x124444f836d1c3a 0x2fb472688b09def 0x124444f83eb10e2 0x15643104ef987ca)))) (q (q (q (w 0x3bdc77c87d69df7 0x164c4584ef9911e 0xcb42ac8efd9c9a 0xf9477e4eff87ca) (w 0x9240768d5e9dfb 0x22ac2cc881f0392 0x16042ab8cd706d6 0xd4c1a78ca71dfa)) (q (w 0xe7c43883df1dfe 0x116426c83eb019a 0x223c77c8eed1c3a 0x231477b87d70922) (w 0xd3e4408ecd113e 0x2bbc23c8a8714fd 0x2ac438879b01ba 0x2ddc21f845914d2))) (q (q (w 0x217c44f8eed1c36 0x3b34248813b0ffe 0xd3c4408ef70fae 0x29ac76788b694ff) (w 0x1abc2088d031162 0x199446588df12a2 0x21c40428ed90cc6 0x3743bb8491113e)) (q (w 0x1abc4f68a289d9f 0xbc433188cb11be 0x2134767879a93db 0x29fc0c281870302) (w 0x3bdc3eb8881069e 0x3b3444f88c507ca 0x287425c8c02869f 0x1abc5814a29913e))))) (q (q (q (q (w 0x29fe33188cb11be 0xdf412489b31ab5 0xfec23284ee9607 0x252c2f884f909ea) (w 0x2c0c35886b511be 0x4ec42f889d05e2 0x28a4447860b0922 0x3b341cf83bd116e)) (q (w 0x2c9420288e90f36 0x119a581c34f113e 0x43c088801900aa 0x19a432a893302b2) (w 0x23c4476874707f6 0x16f417380db0be2 0xd741b3861f103e 0xef43cd8b03109a))) (q (q (w 0x2c94202839f11d2 0x217c44e889f116e 0x1f5c76684910ffe 0xd3c514888f1dee) (w 0x28a61f58b90880b 0x10161a7889f080a 0x301c581c36b103d 0x9d43cd87d705e2)) (q (w 0x300c1b2884c9807 0x1f5c2488eff012a 0x227c1cf83df118a 0x1cd460d48c5911e) (w 0xcbc1a5884d05e2 0x1e6c44788b7118a 0x21c44748a1d1722 0x22e470e812d07d6)))) (q (q (q (w 0x124444f834f080a 0x38721a5cef71d9a 0x376c1bd434f9a16 0x1a24357824506fa) (w 0x56c49786651196 0x23e2202c257012a 0xd9c40f887101b6 0x2874458879b111e)) (q (w 0x18842ba856f11d2 0x1f5c248889f06ba 0xd2c5ba834f1dee 0x16f430f47359d9a) (w 0x3bd420f832f11e2 0x223c45b82f110e2 0x28745c888b10f36 0x124444f8bed11d2))) (q (q (w 0x23140a6873a918b 0x2dd426f8735109a 0xd2e766834b069e 0x12ac1a7c1710f35) (w 0x246c178834e8e6b 0x107c27c870311b2 0x22dc39a88b710e2 0x107c27d888e869f)) (q (w 0x15ac4974735882e 0x159c1f285610402 0x56c18b86c08ad7 0x25e433482230486) (w 0x15ac2c587310e4e 0x15ae20887ff10be 0x231644f84b91861 0x15845ce836d0421)))))) (q (q (q (q (q (w 0x107c31e4c038ade 0x231625888c48c7b 0xdec54e832f09e5 0x1c0c37e88d9136a) (w 0x13ce20f825709f2 0x162c3eb81791a05 0x1acc46589b51972 0xa0a618c3770d5e)) (q (w 0x21c22e4c5c90d2a 0x13ce248846f09e6 0x21c234ac1790fad 0x159c19782f11862) (w 0x187c44088b70f36 0x287426184c5164a 0x227c12b84f3111e 0x22c2262c46f0732))) (q (q (w 0x131623784c513de 0xcaa279c3431aa9 0x2ae2195c68912a2 0x162c20882010ace) (w 0x18244c24ab99da2 0x199e33383788c13 0x1e22463c259118d 0x25442094c3182ea)) (q (w 0x1b5c2084d5b8dd6 0x376e76b815e8daf 0xd21d5c4350755 0xe642158b9b0a7e) (w 0x1b345df40358726 0x1b361d08ee88857 0x1de25dfc5910fb1 0x2a2766c79d0316)))) (q (q (q (w 0x265c55240318062 0xf9408c840f1d9f 0x3492768c4db09ba 0x20d2776c30705fe) (w 0xa7c718427d84fa 0x28741ef8b989c63 0x62c3c44ef5873e 0x3b6e76d86de9def)) (q (w 0x1b6a77cc46d13dd 0x136c26e83e50232 0x3bfe29d8ab29dfb 0x254423e8b130829) (w 0x3b433186650dd2 0x15bc34c4f0191fa 0x2ed62be8bb48d33 0x349c2be82370c41))) (q (q (w 0x8de55a85d9177a 0x382c693857d0c35 0x82c4f34f039d32 0x140c43886071052) (w 0x382c6938f030b96 0x21ac34c4e0b9d32 0x15f436589e69d33 0x382e11b8e0a9e07)) (q (w 0x1a0c782c32f0c41 0x80475082491a52 0x15bc41f89e71d32 0x3a6455b85029d33) (w 0x8de11b8e0b0ade 0xbdc0ff8a5b1a4d 0x229c4ca85cb18fe 0x34a412b890a85ef))))) (q (q (q (q (w 0x17fc16a855f0402 0x20fc693854d1772 0x2c3c673823710de 0x181c4148a7510d6) (w 0x157a485c2f710e2 0x181c414890b0416 0x349a485c2f710e2 0x1e346a88d71161a)) (q (w 0xe7c69482571d6e 0x1f241b5839d1022 0x29d4437886b06da 0xbdc43886071052) (w 0x242c41f82370aee 0x33f41588dba873b 0x2adc0ff85030aee 0xe7428188a7132a))) (q (q (w 0xbde28082f683ff 0x21c43038ba71051 0x2dd21cec1ff05ee 0x11f2485c6210aae) (w 0x1abc4b789f90b4e 0x384485832f06ee 0x20fc437825710ca 0x242e3c6881110e2)) (q (w 0x242c1d78bad073d 0xb540f985230742 0x2ff452385ff0bae 0x349c2a18bbb1556) (w 0x181c4148ba9073a 0x8dc0ff82f710e2 0xf4428f41ff90d6 0x380441f42f79566)))) (q (q (q (w 0x127c06e8478873b 0x296e130858a9217 0x1d9a559c1810f19 0x2540af4b0d831e) (w 0x1c41b380249777 0x237646e815a80e3 0x13e26b8c3531bfd 0x1be42f9837d0b0a)) (q (w 0x198c46588df0d5e 0x380616a8dd49bff 0x232c35789e31289 0xac466649e382ba) (w 0x6cc0db826e999b 0x17fc266878e9c17 0x2cda74cc2d505be 0xd243f942fd85fa))) (q (q (w 0xc242ff4347868e 0x8f416243098bf2 0x246c04a8c1c847b 0x95c75b434984ae) (w 0x30761b68024966f 0x3074783c0bd0f95 0x3c2e1b68d769e13 0x34ec0ad811d1b69)) (q (w 0x204c42a87f10f96 0xcfc31581711e1b 0x1e3c31c817d0f5a 0xb7c16e82d70d16) (w 0x95c1f68245131a 0x14543f888791082 0x941b288130392 0xf3c0224f0f9e12))))))) (q (q (q (q (q (q (w 0x10a4169868d03de 0x964122868b0c92 0x6a416b83ec9e23 0x21044c6825d067e) (w 0x23ac35787f110f2 0x3c446d68259048a 0x3c3408e863f0c5e 0x35d405888550fe2)) (q (w 0x724122868b0c72 0x34ec06d80e90886 0x3c3c3b782591e12 0x9763e588130a2a) (w 0x263402984291b39 0x1eb40bf884107da 0x1f2c69d844304ba 0x145442a87f110f2))) (q (q (w 0x91434586390c92 0x724787876f04b2 0x2102029cf091026 0x5d43c78add02f6) (w 0x3c4432286c484bb 0x6c1e7810d08c2 0xb4c491868d09ee 0x97443b8429084a)) (q (w 0x252c324885510f2 0x91447586af0d16 0x6e0e4876f04b2 0x7bc1e78461044d) (w 0x1a342c584f70146 0x10a421282d31246 0x1c9c345894b0c92 0x7be12c824511d6)))) (q (q (q (w 0xa5c0f7825d10ed 0x14c00d82c5058e 0x1a1c47586350d5e 0x3c3c3b78259048a) (w 0x1fc443c81c91e12 0x9200dc81310aa 0xb7c297405386ca 0x2f44d441ef8f5a)) (q (w 0x204c3c7844305be 0x210412b8c1d0f96 0x28fc6c9422780a6 0x91408c81bf1482) (w 0x23ac28080bd02b6 0x1eb427986af1196 0x21ec6bd822702fa 0x30743e5801b10fa))) (q (q (w 0x2f6029884104ae 0x25f41cf8d8907d9 0x14046328a750642 0x6c43e887b004a) (w 0x89e44280531082 0x1e3c22182df1351 0x2d3212ec7cb1026 0x2a744e3856707ca)) (q (w 0x219412e818b10ee 0x3c240f586df0e62 0x1f2c42a87f110f2 0x14c4208257183a) (w 0x2f601280bd110a 0x2902169c0cd0521 0x320c6ba839f0232 0x6fc10088cb16ba))))) (q (q (q (q (w 0x13cc4c689d90d5e 0x35dc12b887b0686 0x21f41138da30a02 0x2f46bb825d0036) (w 0x14c4208257183a 0x10961578b16844f 0x159c50087f317fa 0x29a427d84170b16)) (q (w 0x89c6c28ba716ee 0x21f42c1887b004a 0x7ac398825d0036 0x1f2c43c80bd1aee) (w 0x95c3f88855183a 0x35d200dc0531082 0x1eb446580e91a12 0xcbc1ab89270d56))) (q (q (w 0x22143788621095a 0x18441e583910d8a 0x163423084010ace 0x248c2148aa10b16) (w 0x1cc4085801b10ee 0x35dc0f5825d0e06 0x210412b80bd0ede 0x9460e87cb00a6)) (q (w 0x204c42a87f110f2 0x2f61b288408037 0x204c3e5844312cd 0x14646be85ee844f) (w 0x1a744ae89070e7a 0x16f42b382068723 0x12b60f48b06840f 0x297a297c4c70c01)))) (q (q (q (w 0x179c420897d11c6 0xedc01d81168c03 0xe7c5f6825d08e2 0x295c29184031aee) (w 0x7e449c82490ca2 0x14fc6db81f103f6 0x21fc4f7887b0366 0xd4431043b78036)) (q (w 0x15bc5d387f30c7f 0x92429388e48de3 0x21041db86f091cb 0x140c2b0836d06ca) (w 0x6c43f856f004a 0x165c4728592876f 0x6c6de887e8de3 0x2c1e012831d11cb))) (q (q (w 0x943f9835111c9 0xede58383b6969b 0xdec1be834303dd 0xedc6c241ef9026) (w 0x2c1e4008378876f 0x5f43c782df1dc6 0x21e427484ed0f5a 0x307640988550fe2)) (q (w 0x366c3b78e530b35 0x1884420832f0646 0x21ec01289ef15ca 0x80400d887f0ade) (w 0x21fc6c289e710ca 0x2d32572c3b70036 0x1fc49c820b03fa 0x6c43f8d8513ce)))))) (q (q (q (q (q (w 0xede5728025076e 0x2c2426f8bdd0f95 0x2d363228ddc95cb 0x95427b89d5003d) (w 0x1dbc43b80871512 0x237c323894b10ca 0x105c2cd84310eba 0x1abc35886b30d6a)) (q (w 0x18641bc87ad0de2 0x215443c832f06ae 0x166200fc5bd10f6 0x152463046f18b36) (w 0x6c43f82d512fa 0x33925eec053076e 0x6c43f8ce586aa 0x26cc5f54d3b804a))) (q (q (w 0x16dc0fc846b0b2a 0x172c2a48c61132a 0x2fae0fc8cbe932b 0x45c0ca8b1b14d1) (w 0x35422b844d01a6 0x1dbc6bb8d6704ba 0x32fc124865103f6 0x21fc43d85b717d6)) (q (w 0xdb43e583b70036 0x1fcc5ee83570636 0x239469d802506a2 0x7a0cac0531082) (w 0x3b0443e401f8ba2 0x7c0ca85270a7e 0xde435889951106 0xc6c3f981dd17ba)))) (q (q (q (w 0x34ec472832f06a2 0x21ec40980531082 0x941db801b10fe 0x2cf455385b8803f) (w 0xb0428c827509fa 0x724357895d0e1e 0x152c4be887d06f2 0x21ec40985490a7e)) (q (w 0x149c00d887f076e 0x1c1c34841959082 0x14640598283037a 0x9760e482c1058a) (w 0x1c3c4ae859d1822 0x296459e8aa68637 0x326a2a5c53d0a02 0xa5427e87f30456))) (q (q (w 0x21f40e4825d0a32 0x149c2ce887b0a96 0x297c357870f12ba 0x1eb442088850616) (w 0xc746d4454b9ae2 0xb7c2fe878f098e 0x6542a582d512fa 0xedc43d88131082)) (q (w 0x9400d887f003e 0x170c12e4195865e 0x237c31a8a170bde 0x65602981948a97) (w 0x12442668b6310ed 0x25f416f85fd0f1e 0x210400f88851026 0x35c430087ac8b73))))) (q (q (q (q (w 0x266429f8883068e 0x6c43f802510fa 0x16f4293801f110a 0x152c3584347832a) (w 0x204c420897d06f2 0x22141db859d0616 0x1a464418025003e 0xd1c197852700a6)) (q (w 0x26e4201857e868f 0x17343f9839f0462 0x21ec1a385490a8e 0xad41db801b10fe) (w 0xc6c3574195832a 0x204c3008a5f0b86 0x7c44283b70616 0xad64208527004a))) (q (q (w 0x1ac418d88df1b49 0x5f43b7874b0d5e 0xc2c40982b50f5a 0x9400f8885076e) (w 0x1dba15ac8410a4e 0x1eb446c817d0e96 0x204c2f786010e8e 0x2104293801f110a)) (q (w 0x21f42808c9a8637 0xd1e2ce86b10a96 0x1d2c52f88e10edd 0xc9414387f3068e) (w 0x204c18d85bd056a 0x7c44283b70616 0x2104293801b10fe 0x2dc09242b5804a)))) (q (q (q (w 0x5640ae82c300aa 0x17bc3a386690d42 0x297c61086570c1e 0x2de1bc8bcb1b7e) (w 0x15401185c30e45 0x57416182c50bde 0x232c4ae88df02b2 0x110c05b86af0d62)) (q (w 0x21e41b687cb056a 0xc2c40988550fe2 0x7c44283b70b3a 0x21044418527004a) (w 0x97205bc05312fa 0xcf430783910e86 0x25f40e486910682 0x14fc43e83651082))) (q (q (w 0x21e444180b703ba 0x167418588130fe2 0x21fc00f8885076e 0x2de29380250036) (w 0x1a3c46c8c2106f9 0x2cc12e82830e2e 0x4960e482c50582 0x326c35784fd1969)) (q (w 0xcf43f983790416 0x37f40de425d852a 0x241c357851906fa 0x974092869d12ba) (w 0x72418587f110f2 0x9761f58d0a824b 0x17f42dc84c70f5a 0x1c544a5802510f6)))))))) (q (q (q (q (q (q (q (w 0x72437a84fd0a32 0xb5416f878f06e6 0x2dc2a48999024a 0x167400f88850a4e) (w 0x204c00d887f076e 0x102411d42b5804a 0xe7c10585730afe 0x21ec2e785cd0fe6)) (q (w 0xc6e1b684428477 0xedc11d82b50179 0x151c2a48195004a 0x8ee00d80b710fe) (w 0x8042b084d90659 0x146438b89790482 0xa1c61f8bc909fa 0xb5c4bc8eb8856b))) (q (q (w 0x1464092871705ba 0xc2c3f8887909fa 0x98c4208c9b0392 0xad43f98e090426) (w 0x21ec40989990392 0x7c44283b70b3a 0x9240ca8527004a 0x21fc11d858f03fa)) (q (w 0x2e2205bc0b70036 0x2dc1db887d0a02 0x6561b68f06824b 0x23ac09281c9048a) (w 0x6dc13681ef0d5e 0x7c44288130366 0x14c4208249004a 0x35dc49e8d7483df)))) (q (q (q (w 0x8ee196836d0232 0x1c3438f874b0781 0x23ac4008a170d5e 0x245c34181dd0d0e) (w 0x72411d82011c12 0x92443d87f110f2 0xad643f86510ede 0x49428081f10a41)) (q (w 0x49605b83b710fa 0xcbc1a3cf0b1319 0x21fc4428651056a 0x7bc0e488410492) (w 0x6c00f83b70b3a 0x204c0928053004a 0x17fc54d887683df 0xb0444182d51d32))) (q (q (w 0x1a2c31a894b1252 0x3c2c12286150d0e 0x9d41438d99068e 0x210409281c903de) (w 0x21ec409824900a6 0x21fc00f8885076e 0x14e05b80250036 0xb0444182d504e5)) (q (w 0x91434386351252 0x6c43f81950392 0x204c02980b7004a 0x307427b412584ea) (w 0x221435786f909f2 0x328c20841ef803e 0x1d740ad815d048e 0x21dc0f788cb11d6))))) (q (q (q (q (w 0xdb420b84370f96 0x1dbc43281950b32 0x494125825504a2 0x9418588550fe2) (w 0x14c05b801b10fe 0x9405e88130392 0x27c12a8346817b 0xb7c11341258392)) (q (w 0x5f41b688650f1e 0x2104092876f032b 0x185427687ad06ca 0x1c0c2cc841709ee) (w 0x6c43f801f110a 0x72402980b7004a 0x65401241259026 0x3c2c12241959026))) (q (q (w 0x940ca876f04aa 0x6564bc88130392 0x17ec3b785cd0de1 0xdec16a897d04aa) (w 0x6543d6834314be 0x22141db887b1082 0x2dc00d887f003e 0xd9409288d900a6)) (q (w 0x10dc2cc401f804a 0x2dc029801f10ee 0x2b9200fc01b10fe 0x1a2c11d86390ab2) (w 0x21c4c68245065e 0x1dbc12a859510ca 0x2f41b28841003e 0x2dc012801b10fe)))) (q (q (q (w 0x7e40981c900a6 0x21f42cc850105ed 0xedc05b8053003e 0x29aa00dc01b10fe) (w 0x202a00fc6af0e7a 0x11045a840258c0e 0x25bc05a8477071e 0xe9c27c86f90eba)) (q (w 0x87415189d080a7 0x2b408781e70032 0x2d60ae811106fa 0x105205bc4b71355) (w 0x3746ed40bd9d06 0xd441aa8012824b 0x2d605a8378832b 0x1cb20f3c8cf06f1))) (q (q (w 0x2092080c101020e 0x207a0f7c83905c2 0xb8448d421d9da6 0x89e40f884d116e) (w 0x8ee0d8857d1359 0x8da139c2570481 0x107c43842a397da 0x11f422e8444856b)) (q (w 0xd3c3bb434788f6 0x155c77a434f9246 0x23145928b750a16 0x2b7c455834f111e) (w 0xb8444f8491098a 0x213441b86051172 0x1ad44a5836d103e 0xda42f3836f044e)))))) (q (q (q (q (q (w 0x162c2b384248723 0x95c0bc84fb082e 0xdb441b86051172 0x89c35989b5109a) (w 0xede1b4836f1162 0x159c5908447162d 0xad4255858b0f36 0xedc447834f1af2)) (q (w 0x1ad44da894b0722 0x89c12b88b90d66 0x20dc1b788b10c0a 0x179c1b4884d06da) (w 0x2204590879a844f 0x11b44af84990956 0x188458b85bd065e 0x207c17085e713de))) (q (q (w 0x15bc1b4884d06de 0xad61b68e1d044e 0x38741a7ce5313dd 0xdb444f8cef02c6) (w 0xad444782270723 0x1c0c4f78edc856b 0x105c47884f90b7a 0x15bc70e43b78922)) (q (w 0x20dc1db840995c2 0xdbc40f82e106da 0x12441138369109a 0xdb420443b7856a) (w 0x21341b7881f05c2 0xad4248822706d2 0x10c42628e1c8813 0xad41db888f0812)))) (q (q (q (w 0x21341b6889f044e 0x2fb41c8422786d2 0x386444f8163147e 0x387215ac36d106e) (w 0x35c1b1439186da 0x188450082311806 0x15bc49c8cbf0806 0xdb444f853b17da)) (q (w 0xda411388b70722 0xede7818e4281af 0x35c204c50306da 0x10241c840d78722) (w 0x1abc1f28cbc8813 0xdf42b087770bee 0xacc12482290b36 0x15bc2ca859305aa))) (q (q (w 0x1aec29d8de9156a 0xe4406b82370812 0x213444f82b5111e 0x35e11388b706d2) (w 0x8c42938d6f0bfd 0x8a612b8db30d6e 0x17fc2a18c3904dd 0x223c20f822905aa)) (q (w 0x22e411388b702f2 0xdb441b88b10c0a 0xda406b8271109a 0x22dc44f8b8e8453) (w 0x2d044474237844e 0x1ad44a583eb1446 0x227c11b879b1dca 0x89c45b836f103e))))) (q (q (q (q (w 0x8de24880d71162 0x148c51c847f09b5 0x3824004854303e2 0x89c45b889f0422) (w 0x35c1b48e0b06da 0x2894291426f8c76 0x15842a181f10aea 0x8dc31d826f194e)) (q (w 0x227c7058229098a 0x181445c8227116e 0x21341b6883701ae 0x18dc54e422986d2) (w 0x1e6c4478ee504df 0x159c2ba84c71446 0x22dc1b7881f113e 0x22c430288b9044e))) (q (q (w 0x21341b6883701ae 0xf64054427186d2 0x148a026c39f009a 0x2e440268a3903ae) (w 0x25c2828063147e 0x22dc1b7889f0012 0x22e42628229044e 0x21341b688370c0a)) (q (w 0x8dc138856106d2 0x8dc2b08b9d0422 0x181445c861b0bea 0x22dc138836d106e) (w 0xcac359404d844e 0xcbc0268d551a06 0x181445c82710c42 0xdb441b80d71162)))) (q (q (q (w 0x338a026c369109a 0x35546cd86af0402 0xdea031c621065e 0x1cc446c89791bc6) (w 0x17dc03185670b16 0x181445c82570eee 0xdb441b80d71162 0x269204bc369109a)) (q (w 0x1cc446c837b18e2 0x95c2b385570b16 0x21341b680d71162 0x69c29b422986d2) (w 0x1184361856d0e3a 0x13e454c84010796 0x26d44a5858b0b1a 0xcbc6aa86b30d6a))) (q (q (w 0x5e444782290c42 0x227442f8735012e 0x181445c8257044e 0xdb441b80d71162) (w 0x14540268369109a 0x26945db8ca6809b 0x23642fe837b0bb2 0x1634717873105aa)) (q (w 0x2e2c55585270e6a 0x22e412b8227116e 0x20dc06b88b10c0a 0x1341b4884d06da) (w 0x1884115855e812f 0x25c1388bfb044f 0x20dc30288b9009a 0x245a026c87106da))))))) (q (q (q (q (q (q (w 0x23644bc837b061e 0x8a639a858a812f 0x2694310834b0ace 0x21c430288b9065e) (w 0x13445580970e62 0x213406b88b104ae 0x207c1b6883706d2 0x9c4114423786de)) (q (w 0x1a0c100855f0ace 0x21c404b8731046e 0x22ac0e48503106e 0x95c1b7881f009a) (w 0xda406b88b1109a 0x140c34c404d86da 0x3a842b7889f19c2 0x24cc06d823c81af))) (q (q (w 0x2e842ff879b05aa 0x1f5c2c3858b0a4e 0x8a61b3881f009a 0x60c3cd8d4b0f6d) (w 0x8a421487770312 0x1343eb86210ace 0x8a61c08367103e 0x8de497831113b1)) (q (w 0xc5c11ec94906f5 0x9c604a8237061e 0x21c441b804d0fae 0xad670e807f0492) (w 0x4ac6538b810bb9 0x21341c28e0d06fe 0x1fc49c81fd056a 0x265c2b542b59c3a)))) (q (q (q (w 0xcae04a841f02b6 0xdfe367805107d1 0x30d44c289c30356 0xfdc1df846109be) (w 0x104c27c84f707ca 0x232c4a886f90822 0x25420f815b0cca 0x1edc653811f10e2)) (q (w 0x217c1ae835906b6 0x20dc70d8ce9113a 0x2e44607435d809a 0x11b44f085e10a06) (w 0xfc474b89df09be 0xe460d9889f001e 0x140c2f0834b181d 0x30d45ec846d0272))) (q (q (w 0x6cc02684df09b6 0x3544fb88808697 0x1c9c0ae88fd0452 0x1d7424886690d42) (w 0xf942088e4d0dbe 0x207c0d983910696 0xd7439d861f06ce 0x386c0268ce9012a)) (q (w 0x345a114c41f106e 0x56c2c5818902fe 0x12ac33487270f36 0x104472686df0eba) (w 0x33a404a86210ace 0x107c41b8e1b009a 0x27543cd434b9162 0x198c3bb88df0312))))) (q (q (q (q (w 0x464195815b04b2 0x22dc1a583e509be 0x2541148e570bb2 0x33a41b3881f0c0a) (w 0x18842bb861f0b7a 0x386c02688b106ba 0x340a114c871106e 0x964773432b831e)) (q (w 0x19944a8832b0ad6 0x47c438809502b6 0x8a444781870f6e 0x13467486051162) (w 0x298c7084229906e 0x15bc09586210a06 0x386c1c1822901ae 0x25477e4229906e))) (q (q (w 0x35c4f78b1708da 0x35e20b88710ade 0x33a441b824904e1 0x21c4114884d009a) (w 0x33a441b8e1b01ae 0xdc206bc2b5009a 0x95c13842b58576 0x3b2a1a5c8710657)) (q (w 0x95c11b815b061e 0x35c1a588b086bb 0x1346748229109a 0x1b5c2c540d7906e) (w 0x8a61b282288697 0x29821c8c04d0fad 0x35521ecc46d13de 0x11c08b426f84de)))) (q (q (q (w 0x10961d38ed08813 0x7f603f81fd1271 0x38f428d82f111e1 0x20c439d839e8883) (w 0x33a46bc8e4c898b 0x49c1f28d631526 0x136c4148a6112aa 0x11b42eb846f09ba)) (q (w 0x188430f856f106a 0x131606b8607098a 0xe841d3890d1065 0x358c414841f19b6) (w 0x155c5238dc51af2 0x11ac22383d907ca 0x20c426e84df087e 0x18640a6856f106a))) (q (q (w 0x11b430d43d986be 0x13141ec814d09ba 0x28fa1ecc0d70c0e 0x13141ec839f029a) (w 0xf6606b86071062 0x101436d8bdf1069 0x1f84417860b1c26 0x4ec58b854d1052)) (q (w 0x182c4a383d9072a 0x53426f83e506be 0x10160a880d70c0e 0x116406380c1022d) (w 0x13c26383071282 0x13e2a683950726 0x232c13f8a8702b9 0x36c16f86af13f6)))))) (q (q (q (q (q (w 0x2642060c6071aae 0x116441a80ab150e 0x132425e8b6f1ac6 0x3044058bb90922) (w 0x2c5c2a6804f1c7a 0x181c3f088271062 0x2c6456140c1872a 0x31e72c8e3d0a36)) (q (w 0xf6409d80c10809 0xd7c3058947065e 0x137c41483e509ba 0x30606b8607029a) (w 0x31140198103007d 0x116402483b11722 0xe541c988310fc6 0xb543338afa8093))) (q (q (w 0x2ee42ff8d631016 0x2c646aa440582de 0x2dbc6b18835083e 0x38f420284910992) (w 0x1242298dc50a9a 0x251c1978395162e 0x5ac414843f0c16 0x53426e80c119d2)) (q (w 0x35c30383d906be 0x3060938ef08093 0x20a40be841f0881 0x53672c814f00f6) (w 0x18820b5c4411cb1 0x5f473740498092 0x3ec08b440594de 0x20a2220c4911af2)))) (q (q (q (w 0x107c4144405880a 0x11c2208404898b 0x13c40a6811912aa 0x11e1c980c119d2) (w 0x358c023817f1049 0x15bc41a8bb70302 0x18642de80d70c0e 0x178415b82b30092)) (q (w 0x5aa023c3d9072a 0xb9c687414d898a 0xd9c0c1880b1cde 0x20d428d814d104a) (w 0x16f406b86070ade 0x11c71e80491cb2 0x232c56c8828829b 0xbc41be81190d5e))) (q (q (w 0x1ec4128261029e 0x358c0c281871cde 0x33a40238e3d029a 0x39642f082b70182) (w 0xf641ca8bb70726 0x35c303856f106a 0x202a023c0490c32 0x2ee44148ce91766)) (q (w 0xe4c4188a2302de 0x95c6d9407b8a9a 0x17fc16a8303104a 0x1534303856f106a) (w 0x395c03d8d63083e 0x18640238bb70bb2 0x1242b7883507b2 0x39da0a6c0d70c0e))))) (q (q (q (q (w 0x2dd44cf8557074e 0x53425e83d31b8a 0x1ec6b1854d083e 0xe545db85d91cae) (w 0x1242b78835008e 0x38f406b860707b2 0x53606b86071052 0x49c06080d109b9)) (q (w 0x2edc1c9814d19d2 0x12430c83d9072a 0x33a2060c0470bb2 0x20cc4058dc5084a) (w 0x2ff45dc83d5024e 0x13c263830709ba 0x358c414841f0182 0x176472b854d00f6))) (q (q (w 0x2edc1c98831008e 0x1242b7883507b2 0x187c023c0d70c0e 0x358c137882880f7) (w 0x1ec19789470302 0x15bc41a85670c16 0x30606b86070092 0x31c2e083fb09dd)) (q (w 0x209c417851b1836 0xde435888df0c0e 0x31e71e8e5905e2 0x39bc27d826118e5) (w 0x31c6b18185096e 0xbc41bc86b3136a 0xef409d8a451cb2 0x384c4a240c79c7a)))) (q (q (q (w 0x32a412b860702a2 0xcbc4a3835f018e 0x20d42b383d90c16 0x35c30380490ade) (w 0x187c0608151008e 0x9bc6b14047808e 0x1ec197894702de 0x20d40238ce91052)) (q (w 0x181c02485670ade 0x254a023c60b01ae 0x7ac38140498402 0x1ee04a82571532) (w 0x30616f80db1351 0x2540f586df0ad5 0x31e44e885f0ffe 0x301a035c2e100d5))) (q (q (w 0x80449740d185be 0x53e20d83e8829b 0x13e41e18b4d0039 0x91420980a509ee) (w 0x23ac3ae86471296 0x108435786b30d6a 0xfdc10c8680803b 0x5ae20880a300be)) (q (w 0x5fe2d085a70ea9 0x1abc2d3896f15f5 0xfa20c1cadd13f2 0x106c1a486d500be) (w 0x350a159c2231a86 0x15d4297414f829e 0xade17f8ce70bb2 0x72404a88d313f9))))))))) (q (q (q (q (q (q (q (q (w 0xf0e16f82c486bf 0xacc77443d981b6 0x95c1be86af0eba 0x1c5c3a3859e8567) (w 0x3b476b88fc880b 0x109664688748837 0x1d8a220c72b0f99 0x3bba262c7d5191e)) (q (w 0x95c3e2452f8806 0xd0c35545378faa 0x212445787b30ee6 0x15ae72e888c8a97) (w 0xdea220c4410fa9 0x21422bfc84b1ba6 0x21ba2c3c8b504ae 0x265c6a1458f993a))) (q (q (w 0x2543e9459f9ac2 0x1dd43b8888c8b73 0x180630188508b87 0x18de4198605115d) (w 0x18ee0dc8daf0465 0x2d0a328c4230825 0x10c426943c7878e 0x37a4532846f1366)) (q (w 0x11ea32bcac11b42 0x1a4624d868181c2 0x219a34cc0c90341 0x2bbc42046b78316) (w 0x102235dc7c50f12 0x246a204c2fb098e 0x26cc67746d791c6 0x249439246f1873e)))) (q (q (q (w 0x1cee50e8cee8e6b 0x246a1f0c3e1022d 0x126427a474398d2 0x1d5604a81ea8e97) (w 0x3c023b7c44709b9 0x293456c4775874e 0x25448e47ad84c2 0x8be288822e8fe3)) (q (w 0x4f43f088270cb1 0x43c18880550032 0xde40ae80ad0222 0x1bbc46c86690caa) (w 0x6606e8a5108f2 0x4f62e8844d0b6d 0x132e1ed84cb09f5 0x13ea409ca0f1319))) (q (q (w 0xe645cd41138226 0x2196005898e9063 0x154a43bc3931d39 0x6d421545538e52) (w 0xd61cd80348857 0xa8a1cdc5070959 0x6d402742a3870a 0xade0dd82b6809f)) (q (w 0x72256c4230f59 0xdd42e3401d810e 0x32e2f380ca8b8f 0x2da394c39710ed) (w 0x3e420440b78972 0x102625d8d0681f3 0x8f604182550479 0x13fe23c84ff0be1))))) (q (q (q (q (w 0x17223d6c36510a1 0xb0c14d8469015e 0x38417386a9021e 0x1bbc3508655093e) (w 0x2d02057c96f0e7a 0x2c1423c429b9296 0x172624c88ec88d3 0x33f200cc49f0031)) (q (w 0x34a43bc35506a2 0x2d7c26e40d38296 0x3bac0ae414b8c32 0x21ee4f887c090f3) (w 0x1d2a441c24b0735 0x1f143e68379129a 0x233e0768d10918b 0x1c8a2a2c5450a45))) (q (q (w 0x2b3419d80550046 0xde447e8aa51a8e 0x234e46c86690d42 0x25416f8af31265) (w 0x1cee223873a91c3 0x2f0a1acc3591811 0x1f6a3b8c77102f6 0xe9c2cf48e39c72)) (q (w 0x243624d8a7891cb 0x24f63c382f11071 0x251e29f8de70a41 0x1c8a04cc64f0131) (w 0x21ec3ec4949852e 0x7be0f7880a92ab 0x207442582e11165 0x1e24477884a92fb)))) (q (q (q (w 0x210c41f8849109e 0x322c6b6892e931f 0x1f541308762932b 0x26666ae87cc932f) (w 0x1e344398e2b1aa5 0x1f524d2c86d10de 0xb9c47740cf819e 0x1e941a1883a91df)) (q (w 0x174c61b49a19342 0x26ae17089fa8ba7 0x8be2ae822f0ac9 0x26ce2098711134d) (w 0x1f4a4dcce2910dd 0xd8a4e8c81b01da 0x27c61588e570606 0x6ec0da81b91cad))) (q (q (w 0x28964b78eb093ef 0x35c3038cb90e01 0xd8a51cc7030cd2 0x2804036822b008e) (w 0x15d451f85610c42 0x2d02522ce1d07d6 0x2e446e284911472 0xd9c52284c71c7a)) (q (w 0x358c5f6883513ee 0x38741b38a451446 0x28e606b860713ee 0x20d471e80e10305) (w 0x2fb42638dc51ac6 0x20945228b911446 0x35c30389f71c3a 0x33a20c1ca3912b2)))))) (q (q (q (q (q (w 0xe1441a88f906d2 0x33440234a459c3a 0x15d45c840479c3a 0x11ac0368b750ac2) (w 0x11ae1f884db09be 0x15d43108b470ac1 0x3845224a4d87d6 0x2e442638dc51c7a)) (q (w 0x28e44ac849113ee 0x60e06b86070306 0x358a235c46b1499 0x38742358a230306) (w 0x29320c1cdf313ee 0x15d42b08a3f00da 0x33aa235c3eb1c3a 0x176670e85d90306))) (q (q (w 0x28342bb89f10bf9 0x38741cf8b0f0bae 0x11c235818313ee 0x387465b8e569473) (w 0x2a47374a458a06 0x2912526c07d010e 0x153472b85770d96 0x176470e8a390a82)) (q (w 0x395c2bb86ca9473 0x272365ce1d0bb2 0x2f8452b802b02ca 0x2a40318e6e8057) (w 0x8d420f8825149a 0x30e43108d6306b6 0x181c70e857709f6 0x60c1e883d701ae)))) (q (q (q (w 0x27dc2358b0f1c4e 0x176472b85771be6 0x1ff467640639c3a 0x75c622800b08b2) (w 0x60c01580630a46 0x2c3c1ca8a39008e 0x15841f889f708d6 0x176472b85770d96)) (q (w 0x293467f402b9c3a 0x8c411a85c31182 0x13ec3108ced02e2 0x389c02381830612) (w 0x18744ac8df31472 0x11646e283d707a2 0xe5401583bb0016 0x176472b8577161e))) (q (q (w 0x18e4fb846b1c3a 0x15dc031835b0c41 0x18e70e85d91cae 0x33a434e89511a85) (w 0x122406a80ff058a 0x18c1d881ad08a6 0x11ac58781830742 0x37cc1f883e513ee)) (q (w 0x7242bb86cb0ac2 0x25642ec8e571c3a 0xc22031c02b0c3a 0x18840d6835b01f6) (w 0x276246848508a6 0x2b442078bd11ac5 0x2a66f983a707ca 0x38f4182891b1099))))) (q (q (q (q (w 0xb044fe80e10b4a 0x23643508a17058a 0x371405486df0db2 0x18740e48063013a) (w 0x389c0c189590056 0x15846f983f11472 0x176472b85770d96 0x2092015c2d51c3a)) (q (w 0xcbc752406397ce 0x2760318e1d0c42 0x33a42818e251a85 0xf94167836f0abe) (w 0x1abc3ae85611be6 0x389c0158367013a 0x395c2bb86cb1472 0x17fc16a8e1d0bb2))) (q (q (w 0x37ca015ca390306 0x27a204ece1d1b72 0x10cc20b8e6f04c2 0x159c04e8d6309f6) (w 0xb540c18e270c42 0x6c44f88a0d073e 0x27dc2358e1d008e 0x17fc015830300c6)) (q (w 0x1882015c1831472 0x15bc5878b2b143e 0x11c2ec802b070a 0xae70e89f708d6) (w 0x385a031ca8f1045 0xe54327843517e2 0x1efc3a0409d8a8e 0xa1463240a98c6e)))) (q (q (q (w 0x5960d98ccd0aa2 0xf20c1c3df114d 0xdbc01e41ad954a 0x8d671d877a83af) (w 0x11f2167c45d095d 0x18144174305937e 0x145c31b435b914a 0x212a1c2c4fd0a02)) (q (w 0x12f445e40f381e6 0xe8447387bf00e2 0xfc45a443bb8056 0x10ce20f8c8487af) (w 0x1c221aca230bfd 0x6fc50c851d0f7e 0xbec67c44af8c6e 0x1efc45e8070897b))) (q (q (w 0x173c2fc45d98742 0x18760158547013a 0x8ba34ec41f1069 0x385a365c5011556) (w 0x1d060dd81b50372 0x1be44b787bf08ed 0x36a42e148bd89f2 0x105c2068079045a)) (q (w 0x10fc45e857907d6 0x1304038849109b6 0xac59884cd1932 0x1e63a084c707d6) (w 0x2de245ec5711d8d 0x118c31b8e15144a 0xfac03880090422 0x2de420f8d5a92b3))))))) (q (q (q (q (q (q (w 0x18dc70a87bf16c2 0x6ac098806d08c6 0xac45e8c8512b2 0x10fc26f8c3500e2) (w 0x2a20d5c3eb09b6 0x2e4c2b048bd9466 0x385c26f81ab080e 0x3264260849100f2)) (q (w 0x1d0426383eb099a 0x15441c28b3c80f3 0x2d0464241ab8a4e 0x241c0d585fa8aa3) (w 0x18dc3df8b790dd6 0x10fc01585cf0366 0x6ae70a83eb09b6 0x14042da8aaf0b5d))) (q (q (w 0xac2e784cf0356 0x1c403c82ff09b6 0x131c1f584910982 0x2abc37a40798e82) (w 0x27f403141ab8b9e 0x17ec3758d23120e 0x2a431b852716f2 0x10fc0d584fd0a02)) (q (w 0x38542e78491157a 0x1c7a4acc02b036e 0x108402181e30c8a 0x2d0427c81110746) (w 0x7140e685fb05aa 0x1be41c2851d0a4e 0x1bac4b78655120e 0x179c07086910dde)))) (q (q (q (w 0x173c67c849106b6 0x30f43df86371c2a 0x288c64c807908e6 0x6ac27e874112b2) (w 0x10fc45e40438056 0x10c0318abf1a46 0x173c24881ab09fa 0xac0db8959187a)) (q (w 0x2d82021c4730e82 0x105c0318c8d06de 0x8b427e840d13fa 0xfac70a89d7045e) (w 0x35520f1c5790362 0x5e40938dc31342 0x10c0f1422d96c2 0x2de4375890712a2))) (q (q (w 0x288c55e843f0c6e 0x78e3a08e150922 0x25411681770ee1 0x2cfc127824516c2) (w 0xa5c64286d30c66 0xb1459e870b0e1a 0x13f40ce81bd058e 0xac2ce89fd0392)) (q (w 0x28fc2788e1506b6 0x236467c80e107e6 0x254437786a112f2 0x10fc5bc86eb120e) (w 0x38542488a23157a 0x385c0ee874100f2 0x2d8409241778086 0x5dc031836f007a))))) (q (q (q (q (w 0x33e431b87bf03c6 0x10fc51f811900f2 0x4963a08a23157a 0xfac09285011729) (w 0x1d040158a23147e 0xa841b7828e824b 0x16dc31b8c91007a 0x134c226846f1866)) (q (w 0x10c67c8491024a 0xac03c84731c2a 0x72427e85d4824b 0xdbc0318c4d0d22) (w 0xf7c1dd84dd025e 0x33d431b8c91007a 0x385409284c91932 0x124403c8cf90056))) (q (q (w 0x8d404e855080f3 0x25bc4a886f90136 0x1e421f8b790dd6 0x326470a80430922) (w 0x49467a86370992 0x267c01e40438056 0x1c4514890e80f3 0x10e3a0802b0086)) (q (w 0x312c06181a50b75 0x2a4c1f8848909ba 0xf204dc90f08a2 0x59c04380630eea) (w 0x2742ff823505a2 0x10c04d80710a8e 0x6b403141258056 0x1c42ff82d102ce)))) (q (q (q (w 0x46401580430136 0x103c36f866909ba 0x17641f283e3082e 0x694016803b0086) (w 0x1d041f5839f07e2 0xac28085b70b9a 0x1b74568402d9c2a 0xe1427d87151932)) (q (w 0xb401dc52707b6 0x26c0388125190a 0x18dc26e8e1507ca 0x173c02185010bb2) (w 0xac2db85cd073e 0x1c2016c74107d6 0x38541f2809b0076 0x10c28085d90c6e))) (q (q (w 0xfac01585cd073e 0x1e467c403b8e82 0x72403182fb06de 0x2b4436c8a170a3a) (w 0x1c427d8c99083e 0x18dc70a83e50136 0x10c01585ff0bb2 0x37425e806280f3)) (q (w 0x5a401e815f01da 0x285c257803f00fa 0x103c36f86d90cd2 0x1e420b83dd07a2) (w 0xf9404d80710bfe 0x176426e81191c2a 0xac2e6839f0086 0x13f401d874107d6)))))) (q (q (q (q (q (w 0x16dc28083f1034a 0x26201dc02d0056 0x12bc031803f06de 0x103c36c8a1719fe) (w 0x105c1ee80871c2e 0x17fc11a824903f2 0x2745948b2b00ea 0xb401d8c850a8e)) (q (w 0x16dc2e685cf073e 0xf9404d80710e82 0x155c27e8e1507d6 0x176431b83f1034a) (w 0xb601580430a02 0x17f201dc90d19f1 0xac01685ad0592 0x1874219402d8086))) (q (q (w 0x21c27d82351932 0x10c2078415082e 0xea03ace1507ca 0xee64c8e1507ca) (w 0x321203cc0d301f1 0x108420f82350c3a 0x26c0388c990076 0xee70a802b0086)) (q (w 0x294c01f81610079 0xf4468980c50596 0x19a401d84fb07ba 0x26c03880750dbe) (w 0x33e408c802b0086 0x1efc2a083ba8077 0xac021809b00e2 0x68c03c803b00fb)))) (q (q (q (w 0x16ec626839f0b9e 0x1d040168be90b66 0x13741f883eb0056 0x13ec2168234805b) (w 0x29cc3fc8c99010a 0x26c038874119f2 0xf408c8e1507ca 0x3242db85cd025e)) (q (w 0xb45a585010bb2 0xee015804309ba 0x10c01d82fb07c1 0x17341cf80bf0186) (w 0x137401680c90b6e 0xee3a083eb0056 0x176408c8ecf00e9 0x17341cf8b4b0a02))) (q (q (w 0x1d041f580c90b6e 0x4bc01e803b00c6 0x26c03884dd005a 0x18a016c02b0086) (w 0x11f407080dd03ae 0x1c403a86d90dd2 0x1f421f80430136 0xac016844d073e)) (q (w 0xee67c874107d6 0xa4c31b8527123d 0x10c17d83010bfe 0x1504558863680f3) (w 0x10c04d80710a4e 0x95c41240998056 0x14ac3198277048a 0x7a40b985390392))))) (q (q (q (q (w 0x18bc38c808d048a 0xb04385870d0d72 0x84c0ce838d037a 0x385c4fe8ab10392) (w 0x173c16a83070c6e 0x2642fc85ff179e 0x3b407380ef007a 0x11f406a807900c6)) (q (w 0x25e435086e9142e 0xec03a86df0db2 0x11341cf83bd00fa 0x16742f3802d087e) (w 0x26c038874106b6 0x38541f5802b0086 0x11341cf8b95005b 0x241c1c287410056))) (q (q (w 0x136c21f84770dd6 0x326424d802d09be 0xac021809b00e2 0x2d9201dc52719f2) (w 0x1bac0de83f912a2 0x11dc0548a1119b6 0x385420f84db087e 0x15042a38637190a)) (q (w 0xb42ce85270076 0x26c0388c990936 0xee67c802b0086 0x1d63d286050f75) (w 0x2d04516861d1169 0x2d8c27c80431c2a 0x25bc09386f900ea 0x10fc5398477007a)))) (q (q (q (w 0xb426f84db0232 0x10c04d80710936 0x17341cf40758056 0x32142c985f90ae2) (w 0x1d040158417083e 0x10fc55140798086 0x385203ec49b09b6 0xec03a807d00f2)) (q (w 0x10c04d80711932 0xee67c802d0056 0x29423b810d08f9 0x5ec32586e91182) (w 0x194401e86df0db2 0x8d470a8087158e 0x1134677842d190a 0x136c20b8119087e))) (q (q (w 0x1d0401d84fb09be 0xac021809b00e2 0x1b2a01dccf9005a 0x1c43df85010356) (w 0xb401580430136 0x14ec5ca8af680eb 0x137c2ec850111ce 0x10c01d83a1005a)) (q (w 0x27845ec403b8056 0xb426f802b0a02 0x2d840768dda80f3 0xb45ec407d807a) (w 0x16ac02185fc8133 0x276015802d09b6 0x91c04381710469 0x72403e871712f2)))))))) (q (q (q (q (q (w 0x27417d806313fa 0x1c4100809909fa 0xec01580430136 0x10fc26f811900ea) (w 0x18dc70a802d09b6 0xe245c3407980f2 0x13dc04cc40f07ee 0x326424b84930842)) (q (w 0xf40b8823502ea 0x252c23b847d01da 0x1c41ad86dd0dda 0x10fc03a80430136) (w 0x3854015802d09b6 0x2a601d82fb00c6 0x1c541c285270bf1 0x1d4021809d0152))) (q (q (w 0xac01684db0b56 0x1e601680790aca 0x2a601684df16ae 0x27417d807d00c5) (w 0x10c04d80710152 0x46403a803b0056 0x1e409884db087e 0x8ba016c02d09be)) (q (w 0x23646aa403b8356 0x11e433386ba8087 0x136c2218119087e 0x31fc2ab8c7109be) (w 0xb5418182f906c6 0x6cc6dd832f0a66 0x2e4403884c70922 0x172c55b8575148e)))) (q (q (q (w 0x1d601689690056 0xf7c2ab8a37073d 0x288c03a8c611c82 0x25a452384c71722) (w 0xb455b85750b96 0x60c0b240758056 0x1d44c482b1199a 0x2adc6dd89690ade)) (q (w 0xae015802d0a66 0x11dc6498cc713a1 0xb623b8d1f08f2 0x361a03ac25718d5) (w 0x1e627a84f9083a 0x1f63bf82f10fb1 0x122204ec3c5028d 0x1c2054ca931a32))) (q (q (w 0x2fe24884991a0e 0x28aa062c5291cc9 0x33fa069c3a701da 0x291a07cc08704b2) (w 0xd8c310410d8b96 0x1eac19a883e824b 0x7e24f801e828f 0x2a120b0c18d0885)) (q (w 0x1b3429141659372 0x15bc4ce842a82cf 0x5de086898882d3 0x296a0c1c18b0f31) (w 0x95c2c541ab8846 0x1f6424f877e835b 0x78e4188a1c83af 0x33020f4cd9706f9))))) (w 0x167439b41f98016 0x3084153862a845b 0x13bc2d705ba 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073959),(9,1080962878159519856),(10,9150666050926625734753),(12,460550267830307604527801688089),(13,14362787926),(14,6510901100099409290624416715309073),(15,124528251687765581784162329),(18,102266796138550),(20,14942159955973921456143),(21,2039994),(22,103371643899066700337438802),(23,72846304000435343800713398),(24,62871485216815312027091079),(25,118761685377159),(26,9335169526510873321641),(27,3800385093794521145366),(29,1121529913046286504),(30,138550948642846),(33,238051851247676),(35,16241868957),(36,6309146804614532038670),(38,16241647730),(39,9187568535829147361433),(41,18943588268311194510422012578941386775),(48,126450682552335),(49,138550948839478),(50,1085497817962438868),(51,12483190862),(52,9150422813659485626426),(53,4464404830053416173606),(56,14362820694),(57,24846642980786600741089406530492738447876611489798),(58,1657452763561164865),(59,1085470326144606353),(60,1010265462141132823407404638274),(61,2292159902540341516345998072627231),(62,9150296712868308394014),(63,139104395854000),(64,82209907568657337390530567),(75,15975344274332178636848),(76,826974172819597133426425659462),(77,16309223639),(78,3166841946426044148030950735741819418986127386),(84,65289927304984464110731294),(86,86448526675474818955157523),(87,849264348114804446113095409689),(90,29233222134314316329596799643072931737703702249482),(91,139103322185943),(92,34457485285851971472023562),(94,100953275899578734174461966),(95,8965955363578688839769),(96,2398324453952106733582),(98,299615645461887276137289482254),(99,4908650167672002200412404893220895),(101,1035928528602734689),(103,131951999451151),(104,2398324455051618361358),(105,31435871731116144759070751),(107,16241868914),(120,1094501717406695558),(121,1080969470195408960),(124,34155954825249611701477393),(128,8855405529915917942896),(134,1139547611231617193),(137,123709018022039),(146,76473265818621481326051484),(149,9335169527061703049402),(158,139104530112690),(163,864776895597092923),(164,4612122915974116999197),(165,1139545409993547963),(166,770141926640009230),(167,827043686792081226203111088138),(170,36572035410387666129330190),(176,8301998709604642701335),(178,594280736224077410239720448026),(179,100953866267494516076961823),(180,9335147008512736460969),(181,55500785869713459686409080949446942734),(187,76473745663674070930456748),(191,4464630027627306311705),(193,1080987615358746648),(202,9335133469124001595504),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(212,14905419600110310195234),(213,13577312604387052888081),(214,1657386792527724609),(215,99515601338502),(222,23757471843),(229,1139543210836074669),(231,10847144912192706764806),(235,9150296712869919252510),(236,126456052383911),(237,9150679567770338803846),(240,1026919683100868776),(241,8892375604000980672727),(243,2398346976348290105366),(244,37783101264010968750817328),(245,1072086299601892661888010149902),(247,9150449853955188408377),(250,7489733916781627785230),(252,1094501167717859475),(254,139104395853993),(255,1139547609419481166),(259,7627097208897392872371151748735037),(260,1342104577746755594),(262,9150404799260976144438),(264,102266125508746),(270,86447125146319662665621518),(271,4612122915974116933661),(272,500916249596007452038377671161135122415682),(273,124836680667683414369124383),(275,139104060457133),(276,16241926258),(278,9298280541962477576307),(279,124258371403944),(281,1121528813870252205),(282,138550948528144),(283,2398342468351354462222),(284,1117024664621293736),(285,9335169526511208628397),(286,292766963208503313),(302,13758849181),(311,4169450602749730758716),(312,355820108649988127),(313,1360149214235279398),(315,7870322672226120327016601966919714),(318,8855274888140710928435),(320,11289920813158069854226),(321,11289920815357093109778),(322,1139544311891157173),(324,1008923974476701785),(325,13758849163),(326,1117015867252736089),(327,837769598330101906),(328,1089971177462849682),(333,1932106369059192911),(335,1116992773347090489),(337,9335174030110702010446),(340,1819518576525467666),(341,16980025523),(343,131955691233424),(345,279798327746274774686032478239),(346,105565599809591),(347,9335174025160148033689),(350,216195873938522126),(358,1932106369059225679),(359,103972048137830297382748184),(361,1089987120515678387),(377,1139543212044034234),(378,2434136757675242939008448914014232),(379,1044962122311319761),(382,1121529913448865973),(386,12618482758210296528918),(388,75264192533143952200892568),(397,963873136809541655),(400,1139544311555858619),(405,508950192964722719),(411,1441220604597854264),(412,7084252354570109820987),(418,2515266397298923014271456770277404),(419,103375628089502813068115986),(420,4169319980766807277599),(421,34156139261164601313984526),(423,139104395894938),(428,139104529948853),(429,16912957541),(430,4169256927071811354638),(431,31133455808771750302711839),(432,594245071879327059109264850984),(447,213864340357195),(456,16241279006),(461,277330306866150144393750085666),(462,1116998272918601785),(465,436896997912944662),(468,950361788171845811),(469,76473745654671270527770769),(470,12027736550504451858438),(475,139104396001466),(476,1035946125889290374),(480,7302553929377092452842147573727270),(481,11437274089914821189654),(483,297137347494756763937762803746),(490,1121514518809747640),(491,133605092466827),(492,11437274089914821238809),(500,181424519471114),(502,508942495779176462),(511,2398342468350616248334),(514,130568453148416927244681254),(516,1094498418938814599),(525,3210102802481504575502),(530,100954603655337670183878670),(534,1026944424327389329),(535,1360130522537607185),(536,1085492869623087313),(538,9187523509180333392056),(541,123159598211216),(544,594278924532538524417848369182),(545,963870386419859479),(546,1522279351851835410),(549,127004197142558),(554,86321931075600),(561,133606166577322),(563,16617236399593237087901235419493253126),(564,626434233131464576856293310486),(565,16242024634),(594,1441218405574606903),(598,34156139256653302219358225),(610,911196410293036462894704099358),(611,1121521666105114777),(613,128108205777049),(616,9335169526510806311126),(619,118761685704851),(624,238046347968526),(631,307039356319737415769300418588),(633,1441220607819128861),(639,511841506800300719987525046715560516452374),(641,16242229475),(642,15838961803),(645,133056813514957),(653,9150422813660022513722),(662,2454431560583041301546289728946210),(663,14027432106),(665,139104933011629),(666,13282160193960348811304),(667,1080969474288787486),(674,1040442028130115750),(677,623991300118711864744724389910),(679,1117024664621465768),(681,9150670557827942711496),(682,1117024664621220008),(692,2535581007851665260734022372622370),(693,8855446079355061403737),(694,37480722217142522764345388),(703,96723363809152957745594416),(704,1135039063399170220),(707,1135039060378615857),(711,131954280874033),(712,9335174030106943537182),(717,1085492868750647441),(719,355825057190371350),(721,7626953570371634206016490371997718),(727,1121529912039489715),(728,7416487435122425118868),(732,1035914782559559695),(736,13872496542212319518776),(737,131956428898385),(739,34712057819312087065533747433496562255796153753634),(740,4464634536726975143992),(745,139104529850525),(750,76473708765689469635887285),(751,9335169527061702738093),(752,1117027414004367540),(753,76171514204273961841918163),(754,9298276039463032750258),(763,133050571571215),(768,138551350943808),(772,307043587818360484003345612858),(786,14351864145614343323654),(787,4464580488031405129753),(788,14499438098204019736582),(789,14315123789751604543522),(790,2312442300355490579888528234397714),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3449143),(795,138553901662310),(796,3514655),(797,9187573055923462873261),(798,4169401058206027399182),(799,139104060137653),(801,3033037474736217297269997036726999103628779534),(803,3481873),(804,3514641),(806,14499591230488700059682),(807,1121528812594897041),(809,3449113),(810,3547417),(811,75264524642103368145567896),(812,163425615864559321056148537350),(813,188030850195478),(814,3416349),(815,1292595222442278960),(820,3547423),(821,14647165183078376472610),(822,14794739135668052885538),(823,14499591248083033849922),(824,217711624732730),(825,219910647988282),(826,3579082725451138383886),(827,3186983),(828,6044886001461046055642087851098151),(829,3186987),(832,12617969311017995788313),(833,292766964349485094),(834,132506721067057),(836,3481903),(838,4169432579003291844622),(839,3186995),(840,12618009843414642122777),(842,1089994814613504030),(843,1589801458478759958),(844,806238351946498182),(845,1035945574924869696),(846,8855274878243026100282),(848,3547447),(849,1654867),(850,2629947),(851,9150404801458388541468),(852,13872496542762075086873),(853,292766963208470545),(854,80273610948675),(859,84122371096654),(860,3187043),(862,222109671243834),(863,14647165200672710262850),(864,224308694499386),(865,14942313105852063088706),(866,15052993570294320398402),(867,3187015),(871,3187019),(875,4464634545523873292344),(877,2951834876848101343246),(878,3514703),(880,3187027),(881,133605830877331),(883,9150593972441799458873),(884,3449175),(886,3514711),(888,8892357587952331227312),(889,3318105),(890,1121530463943147702),(891,711649014735487006),(895,4169450602750603288641),(896,12281397278),(898,3252579),(899,3285347),(900,1035908187906162790),(903,3383655),(904,2941263),(905,1400676665629884454),(913,282270278373146871828672757766),(914,1089951383434608754),(916,118210990121095),(917,4169450606599229603919),(918,1080944184179867760),(919,1099011914909311159),(922,4908907689728908343665829107286130),(923,9298280542513911234761),(924,157782737469454),(925,8892357587952532611276),(927,1896081971361808440),(928,16913309882),(929,4169256925424154722342),(932,819717261098623030),(933,1585333595798208599),(934,67707852753721205614714937),(935,1441187618846343197),(936,1445717610041311280),(937,10588822942266880737311),(938,1072086300081512520750874247199),(940,3416445),(941,13023667059206975119382),(942,3383631),(951,14430150810),(954,3800421135786149404686),(961,684627416971264024),(982,138551015473216),(991,1135033562417520711),(1007,819735405792378934),(1009,837749804301860922),(1011,864771402066083904),(1013,133605831123122),(1015,80273610948686),(1016,355807462856843286),(1017,963869287847886934),(1020,2914918868503522131982),(1022,1720479),(1024,123617277192009961460531234),(1026,9187573055923462873301),(1028,1135006073687965820),(1033,8855085709465080872974),(1045,8265105217604838694970),(1048,132506722246861),(1059,864790096045736000),(1074,126458267099283),(1083,1139535512979595432),(1084,34155733428288628411514894),(1085,7084369466306188484638),(1089,277330306866150151540777033762),(1107,1139547611231617208),(1119,1639378441399271468),(1120,105562780868657),(1121,12322934001327489499206),(1122,4543735167950094162212434165039134),(1123,1360149212691685393),(1124,2941249),(1125,3383583),(1126,2629919),(1127,103366957998188231465033759),(1128,3247018808625449869326),(1129,71946777681974904421364665488796540957),(1130,9150621011627119288416),(1131,15369650290),(1132,3547457),(1133,2941215),(1134,2398328957551734112270),(1135,3449209),(1136,2914878330610928312345),(1137,9297870661063897899023),(1138,3800421135787424473110),(1139,133606233923782),(1140,1026940026482163865),(1141,3383599),(1142,4464634536726975152184),(1143,36574175471427284128686105),(1144,4464634536726706651192),(1145,1080966725309087856),(1146,3579082725447916797974),(1147,4169401060405050335254),(1148,4169401058206027079702),(1149,1116976274834137143),(1150,1288077325875011598),(1151,157786428866640),(1152,36573843430029008950460454),(1153,16309330098),(1154,5132066196407472442726687203328169),(1156,3579064711049407315990),(1157,12618117929806504124441),(1159,16309215434),(1160,34155991682700714220847121),(1161,13614057440757258764296),(1162,307042076661049923723839471650),(1163,1360143716006101034),(1164,8744526868602383892494),(1165,175929444278328),(1166,189172077151043598),(1168,8855301932278463569979),(1169,1585329197751664657),(1170,8412683683694915035271),(1171,124523824041332732282282032),(1172,11437526296992653131814),(1173,1080963972637270070),(1174,118211527385238),(1175,216195873938554894),(1176,216193674915266577),(1177,1288059732078305294),(1178,3800277004654282457102),(1179,100066161770511),(1180,139104396050640),(1181,14429937811),(1182,9150422813657874776121),(1183,216193674915266574),(1184,1121523864993988761),(1185,139104396001482),(1186,2398346971950243561486),(1187,1085497268072366249),(1188,282270278373169389826809610246),(1189,3514721),(1190,2892097),(1191,176478126571600),(1192,3481935),(1193,2951834876849242325006),(1194,9150449851754554531870),(1195,1134987379708313724),(1197,14094393501),(1198,3383607),(1199,4464634531777360658488),(1200,11843201539279130247199),(1201,2398324453952576495638),(1202,2810167),(1203,2914837795464362057750),(1204,2072805),(1205,2810143),(1206,3247018808625449877526),(1207,3383639),(1208,3088727),(1209,3209985700644520189978),(1210,18438295717155610424459286),(1211,1292563332980850710),(1212,3547439),(1213,2810191),(1214,9150666030035837517881),(1215,9150593984536427307062),(1216,3579064714901121007638),(1217,136904768684089),(1218,14315123807345938333762),(1219,118761685434515),(1220,76473745663674068514472104),(1221,133606502359210),(1222,292766964349452302),(1223,614090803521236679886690058296),(1224,4169401058206027431950),(1225,9298280537558256320614),(1226,72542633438249963730755610),(1227,8855148803290908991518),(1228,123155906297871),(1229,9298276039463033012434),(1230,139104530301141),(1232,1135009371148263485),(1233,8486340029205837258813),(1234,74962256289173873105682497),(1235,13208413754460270542886),(1236,2398328957551734079502),(1237,4464404832802530803734),(1238,9150670557827942449320),(1239,8486340030308973068315),(1240,16711983288),(1241,299615645461855750389538013198),(1242,3481969),(1243,1040432130444902538),(1244,1080990361923018823),(1245,837768498281513018),(1246,175926222979089),(1248,10335445067),(1249,837756402579759239),(1250,864792845160382608),(1251,12322934001327489499150),(1252,68916704763853643288092822),(1253,1026938926702100680),(1254,2029367051181713702926),(1255,2028404386284037923462673126735878),(1256,8486322015906839584791),(1257,1693488165703065656),(1258,13872496542762679066649),(1260,292766964349485070),(1261,14094393503),(1262,1612345298024710199),(1263,1103514963975757970),(1264,15167873163),(1265,8194341087530390353072911863169038),(1266,13872496541113814548536),(1267,139104396001450),(1269,1134992873239355453),(1270,10589570575541299847193),(1271,16980541681),(1273,4169450606597081743374),(1274,118211057508499),(1276,4169256924874063159318),(1277,2398346976349900914710),(1278,13208332681419566997559),(1279,14094393491),(1280,16980476085),(1281,16980082797),(1282,16979435581),(1283,1085497268072218825),(1284,1657386792527921217),(1285,108208048433055081740124230),(1286,139104932765884),(1287,131951059542065),(1289,1116998270905163831),(1290,133605092581515),(1291,3449191),(1293,1013412180471005208),(1294,1026944424662982860),(1295,7084401006900703273116),(1296,68917073725762763497234582),(1297,1121521666642092236),(1299,1094502268303753416),(1303,14094393483),(1304,1042418959786412277015595376678),(1306,139104060383445),(1309,238051851247672),(1310,133605160050838),(1311,1679514),(1312,16309199002),(1313,1585320401323089945),(1315,136905573990569),(1316,118211594494102),(1317,819734300642762767),(1319,1080982122229792827),(1321,1288077324264357913),(1322,1094498968359362743),(1323,127007620407462),(1324,134156727935186),(1326,2066283061724846407694),(1327,1441220604597829661),(1331,3579064714900986707990),(1332,1026944424662892697),(1334,3579064711049407315982),(1336,1288061931101593622),(1338,16980394189),(1339,15167996043),(1340,3579064711052628934726),(1341,1292563883072307222),(1342,2066283061724846440470),(1343,10589570575541366956088),(1344,3247018815222519611406),(1345,13577312604388730871887),(1346,3247018808627060531226),(1348,1585333595798102089),(1349,9298023790046486437952),(1350,226505905635408),(1352,4169401058206027432006),(1353,118761685926023),(1354,100954161410866409458188302),(1355,1035946675981140168),(1356,1585329197751697487),(1358,13577312604388260962369),(1359,136904298914000),(1360,1585329197751697425),(1362,1288077325875011610),(1364,13208413754460270772294),(1365,1121523315976634537),(1366,1121523315976364201),(1368,13208337187767973437495),(1369,123705594855448),(1371,139104933011692),(1372,61151262410712380121186711337651281934),(1373,15237406969485557424159),(1374,1720525),(1375,1121529911972389045),(1378,4464634540575601393744),(1379,4169319983513908494353),(1380,1121530461929537689),(1381,1135033558256771143),(1383,4464580488581832212536),(1384,100949475365906288218857546),(1385,125358554308808),(1386,1121528814205984976),(1387,4464634531777360658457),(1388,1288072926217846801),(1389,1504311682318065678),(1390,1441214007528054809),(1391,4464621029226359300152),(1392,72846488431799447537066040),(1393,4169319985712931749905),(1395,139101979893948),(1396,76473598058137451399487544),(1397,1261651),(1398,679963),(1400,1040449725516931207),(1402,139102516641946),(1403,9298253519815964197066),(1404,118761685827607),(1406,111230510470421426278826073),(1407,2434166482744992868098160277864488),(1408,4464503924087350042638),(1409,133053457252406),(1411,1012731670813146649329471389730),(1412,13557522591),(1413,127243907144476693860114454),(1414,1013416031513165840),(1415,9335174027361922941128),(1416,1720395),(1417,680011),(1418,16980517045),(1419,1139547061408858324),(1422,827042477460455760500823244872),(1423,931039717331005828323848421448),(1425,139104060055725),(1426,1139547061408858329),(1427,1085494518957547718),(1428,132506990485703),(1429,132506990485680),(1430,1085481872358776937),(1431,76171477315283916290687186),(1433,931043344219167655751412547668),(1434,1139544311555875029),(1435,4169256924873257902105),(1436,8296332496021207130562548075782162),(1437,103375628089503363965288518),(1438,16175087821),(1440,1585329197751664719),(1441,297137347494716231541116469282),(1442,36573585126071831024336951),(1445,133605830647955),(1447,1532043),(1449,1504313881341321230),(1450,1441220608087564344),(1452,1851531),(1453,1302667),(1454,127008761258150),(1456,138550948642831),(1457,1585335794821431325),(1459,72846488039968137544212536),(1460,118211593429015),(1461,1040450275608019079),(1462,1139543211306008777),(1463,139104395927753),(1464,133605092442251),(1465,1139544311555645621),(1467,16242098381),(1468,12618036865563303231567),(1469,1261643),(1470,9335169527060830519496),(1471,1139547061408899277),(1473,1139543212379734217),(1474,1040450275608092807),(1475,6774572421017909044438524787998786),(1476,1044962122311057576),(1478,9150666051479267508390),(1480,1121521666105204940),(1483,1040450275608289415),(1484,1044962122311344342),(1487,100949475365906288218857486),(1489,16308740243),(1490,139104060186781),(1491,16980074669),(1492,139104932552885),(1493,129757540229307),(1494,16980222139),(1495,9335174022963138322619),(1496,963853886832238615),(1497,557129238521819793298523873311),(1498,139104395567261),(1499,16979959965),(1501,1288072926217846806),(1502,1139547611097399465),(1503,9335137963375833579550),(1504,112713499369645),(1506,9187527987483609186358),(1507,1288059732078313497),(1509,1441220608355999797),(1510,3210026235790281293849),(1512,15101263953),(1513,13097638680886774136866),(1514,6715299469142836846608),(1515,9298276032309361516649),(1516,124258371453066),(1517,123616834470152191827386402),(1521,134156727894231),(1522,138549068783646),(1524,1121529913046376658),(1526,1139543212178481356),(1527,1085495067505270953),(1529,851282596369686674),(1530,62476231120297846563851675032787419202),(1531,1585333595798167632),(1532,4169432579004432842769),(1533,129757540204716),(1534,1121523315305160857),(1535,684613669787197518),(1536,4169432588351825379376),(1538,1139547609419415733),(1541,1139544312226742453),(1542,9335174030109963845837),(1545,74962367014717751138255046),(1546,116009685147786),(1547,247605539200120032794440384522),(1548,1441220604597764125),(1549,4464548965583463874585),(1551,123615100291544634567647238),(1552,14315123796898967068706),(1553,14905419607257672720418),(1554,819754099772031030),(1555,132506319282349),(1556,1013409982253023262),(1557,133605831155925),(1558,139104060137629),(1559,240186967199489090452912824335),(1560,1013415479945461784),(1561,133606166700245),(1562,1654931),(1565,86871082917903),(1566,8966158076695654613196),(1568,138548666589208),(1569,15975240682192081371148),(1570,972895730300936330),(1571,571996609764109550677863374870),(1572,1008921229120831632),(1573,98416425255046),(1574,8966135548799832473746),(1575,1013396787307986972),(1576,1896081971361939512),(1577,133605831139506),(1578,8966135551548611543186),(1579,3579064711051689263121),(1580,1040455772025569414),(1581,968361341193633816),(1582,73450766964290252902662348),(1583,1080966174814453809),(1585,11031603344631304355874),(1586,1139547611231740086),(1587,128107534688406),(1590,1040450275608436886),(1591,118210788769881),(1594,133051108532248),(1595,1035951071812124711),(1596,1094500067468443802),(1597,1121528813870399654),(1598,9039449580055466311736),(1599,1139547611231699126),(1600,16980541645),(1601,15168282794),(1602,138554572750960),(1603,1135039057291722886),(1604,138551350526011),(1605,10604380175),(1606,12322888959833724805134),(1607,13577312602188029493265),(1608,3800425643785433899033),(1609,12617969311018801094687),(1610,837756402579128347),(1611,8855274911783164182555),(1612,138553499009120),(1615,1400971),(1616,105563719991311),(1618,3209985700644520189966),(1619,1089970077414260850),(1620,7896044219949998620695),(1621,810742502202261534),(1622,1040455773099180166),(1623,133606166544550),(1624,74962256293718157952106630),(1625,133606233923750),(1628,1288077327485624345),(1629,8892375604000980631728),(1631,139104396050608),(1633,1026944424662982810),(1634,1139547611231781052),(1636,65289927304997658451706002),(1637,138554706690072),(1639,9150296691430516383774),(1640,1286283),(1641,13577348635934797389872),(1642,13577348635934797389889),(1643,1085494518957547689),(1644,8892141388778314014750),(1645,26599578134329822517215302),(1646,111232982460225891686948912),(1647,1135039062660710570),(1648,1121528814205984944),(1650,139104395681965),(1651,1139547610761617589),(1654,945858186933665938),(1655,1085492869623120084),(1656,139104597450940),(1657,139104932790453),(1658,133606166700233),(1659,1116991675178483832),(1660,138550948593688),(1661,6715326496793754263686),(1662,124806650757288),(1663,31133049948876931300982798),(1664,1080982122230399088),(1666,13872496542763753201720),(1667,133605160050823),(1668,123615100178952994481725446),(1669,13557522589),(1670,106393736979063258691002398),(1673,136903225057464),(1674,122407429003676895716900930),(1677,8523413693229625057414),(1678,13208413754460270772262),(1679,1035914781552861214),(1680,138553968541726),(1682,1026919682631098536),(1683,98967590600782),(1684,126456051646503),(1685,837768498281513075),(1686,1135006073687965811),(1687,9187564043226314096808),(1688,963870386016215063),(1689,837749804301860979),(1690,1121522214183026840),(1691,8486186851288941322263),(1692,1035926881885814886),(1694,1117019163639873575),(1695,16309215386),(1696,133605092892873),(1697,1504245711217672223),(1698,12322888959833657655327),(1699,11437373169657520111647),(1700,411077715929231053555777610326019267510278),(1702,1441187618846277677),(1703,1121530462130839705),(1704,1139547609419391129),(1705,4464621029226359300121),(1706,175929444278332),(1708,11437247068317056942099),(1711,355810761391726614),(1712,157235464626198),(1714,1441187618644877327),(1715,292764764185214993),(1716,8855256872091256086551),(1717,16711983320),(1718,131954281414705),(1721,1139543210836107409),(1727,122408351372412926619615298),(1728,8560329705972183736487),(1729,11143175525098584375334),(1733,1445717610041507888),(1734,1589895470011703334),(1735,1000352270272777460028016967709),(1736,123617129618052973334986786),(1738,50180425894265383714990096123265630242),(1741,355820108717047825),(1743,117570471193471488694116358),(1744,1121530463808970936),(1747,15839371434),(1748,16174915754),(1749,13577312602188029632529),(1752,9150404794861318774800),(1754,117570471175457090184601610),(1755,1139543212379472041),(1757,139104933011644),(1758,16980517052),(1759,11807033199947460124720),(1760,2398346975798534291481),(1761,105562780467215),(1763,1396207697464320050),(1764,139102785282236),(1765,76473450286063868091662492),(1766,1139543212379414673),(1767,11142698198518026551334),(1768,1121528814205984849),(1770,4169401060405050613816),(1771,9187564043226314383574),(1772,30225580726326077035995175),(1774,123314123386407213708361757),(1775,138553498427488),(1776,138550679396406),(1778,8892393617298837471376),(1780,1121528813870317752),(1781,26296534905579585715617823),(1782,4612231005115496538168),(1783,11807051246232075247672),(1784,8928926761944420720733),(1786,355821206282387470),(1787,1121529912375025817),(1788,113643491624268673533354039),(1789,13208332681419566997542),(1790,13097638688034136662050),(1791,86744892178375571109584952),(1792,6825804267362915573825),(1793,74960116241692341310070841),(1794,105565599457344),(1795,138551351525440),(1796,1026919682966642856),(1798,1139543762806513837),(1799,931005871798895159290219675704),(1800,1139535513248047272),(1801,102265185058831),(1802,16912957518),(1803,1135009372759752872),(1805,16913416251),(1806,16913416378),(1807,16913416331),(1808,133057082081485),(1809,111611772813446),(1810,127558852329543),(1814,972895731106586825),(1815,508963937866752056),(1816,1116998272919207993),(1817,86445059002893715792060474),(1818,69520318997307479908810774),(1819,9298275991627162722397),(1822,133053390454808),(1823,9298122867041077305433),(1825,1139543212044009644),(1826,9298276039463033053394),(1827,1089950282312065105),(1828,138555109081147),(1829,138555109621880),(1830,4169401058206027431967),(1831,16912375886),(1832,138552827338838),(1833,16443416730),(1834,124258371461259),(1837,163425616196627736531044589574),(1839,133605092483211),(1840,12322861933837510909966),(1841,123157785501792),(1843,5608458783280471924752),(1844,9187573055923462799541),(1845,102265185525790),(1846,102264246001680),(1848,102264782872600),(1849,15680196381248863199246),(1850,9150548933144977547322),(1852,100949475365900790123339790),(1853,26599578120813522855338001),(1854,9298167937122211668057),(1855,138554572169328),(1856,138555109081203),(1858,1135030814108516368),(1859,8966153573096564121800),(1860,34155069304961331884171281),(1861,126456320385126),(1862,131953878524016),(1863,9150666047630171045977),(1864,136351925076083),(1865,9150593984536695742522),(1866,75264524538501884481355806),(1867,1720459),(1869,34155733486838173957087257),(1871,2066283055127776673814),(1872,139104395796656),(1873,1080950778497736734),(1875,15938495843622852100113),(1876,1035927979517337616),(1877,1040450275608043655),(1878,8892168412026620747834),(1879,1288072927828500505),(1881,1080990366620844071),(1882,8855473083354800594983),(1883,2398324453952576544793),(1885,91280762281330790537576490),(1886,72542633375177581198311462),(1887,2914837795464362057753),(1889,3800385094344746721305),(1890,4464467880447393914905),(1891,1121528814205796521),(1892,58034268863941053086089230),(1894,1117016410699268112),(1898,132505111445677),(1899,1292580927314640918),(1900,1288072926217814033),(1901,1508749307958968337),(1903,100953275899579284265820174),(1904,34155069282443883503075345),(1905,123314123386405014953541657),(1908,1504246261309030431),(1910,9187505471138766872729),(1913,1445717609303179343),(1915,1013415479005937688),(1916,139104395894995),(1917,139101845553323),(1918,945799907514769422),(1919,9187564043226314358984),(1922,16980475965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89a149c0e71ab1 0x244c2c642278aee 0x28a150c3cb079a 0x19244a58aa10282) (w 0xac44c440a38852 0x36ec453810d1ad6 0xa9e2808b4a8283 0xac622484b50911)) (q (w 0x10840428e730cc9 0x2dfc5f642c99db2 0x214449c80f28597 0x27542f985bf0a4e) (w 0xb4620b84ab0e8e 0x8c04483c908cd 0x564088810f058a 0x19a432a86a11266))) (q (q (w 0x13e427a83fb05a2 0x12ac3f2883d108a 0xa4154402381b6 0x2b416189d50b82) (w 0x195435088df1266 0x8c38186fb0cd2 0x12ac3f2883d01b6 0x38c4406884f0f12)) (q (w 0x3d407d87e68047 0x1fc0fe826c815b 0xaa61b5802a8223 0x502168c41b1019) (w 0x7c469741418a66 0x159217ccc7b19c2 0xe7a17dc55d1232 0x136a180cc3319ea)))) (q (q (q (w 0xc0e6a084511892 0x7aa1c2cef71085 0x1f5c3bb83bb8106 0x9541dd43c990be) (w 0x22bc1a187b28777 0xf4624c8476879b 0x21f44568bf71115 0x2d604480b487bb)) (q (w 0xf7e2f98a3b0e8d 0xf7a1f0c2571801 0x2b5a1efc2f1093e 0x25bc23b42898512) (w 0x10362b9856087f3 0x2d52215ce451525 0x13d4219c70311b2 0x10cc47644678b92))) (q (q (w 0x3bcc48d443389ea 0x31642418c4c895f 0x4467e8c7a897b 0x15245f785fe8993) (w 0x12cc2248a9689a7 0x38b454b44b3872a 0x10602080808a57 0x20543c886271121)) (q (w 0x24bc051868a8103 0x28e0418259118e 0x36c5e382e714f5 0x252c5a088708a73) (w 0x2134178891b0d6a 0x27ba2a8c4ab0452 0x37b445c856f15d2 0x183c67888b88ae7))))) (q (q (q (q (w 0x306c2bcc5bd065e 0x1544458857311da 0x21343cd82f10956 0x2d449945738452) (w 0x207c0b687d701b6 0x22e40a487b70552 0x213444e885f0ffe 0xeac03f40b58452)) (q (w 0xdf412480b50ade 0x2d6114884d113e 0x2d42d6c2df1605 0x2d60158229109a) (w 0x184c11286330d81 0xbb417488710dfe 0x2d4458891b1aaa 0x1c0c46c86690caa))) (q (q (w 0x213444e87ff09ea 0x2d6015830b0452 0xb7c4998d6507b1 0xdac026881f0fae) (w 0x213446c86690d42 0x21c2176c02b0452 0x36c45581c912ce 0xc243eb82df0a76)) (q (w 0xdac269804d103e 0xc263cd8229109a 0xc244588a9910e1 0xbb438184f7082e) (w 0x1e6c01580b50922 0x35a05ac573116e 0x342c6f842ed86d6 0x338465f85571172)))) (q (q (q (w 0x724455853b18f6 0x3afc1c84309837e 0x1f5c4658eae87b3 0x9241be804d0d5e) (w 0x213416f83d90612 0x21c4026c8b70452 0x2d4176881f0056 0xc263cd8573116e)) (q (w 0x100425184a90c11 0x107c54e8b4103d2 0x213412b889d10be 0x26d44a588710452) (w 0x22c456e86b30d6a 0xbb440f82df0612 0x22dc05a802b0616 0x8a4426879b0ae6))) (q (q (w 0x8a42d6884c816b 0x191c0b5824283d3 0x1abc35988eb0eba 0xc2c0f489bd1baa) (w 0x21c2a888b70056 0x8a442682550f36 0x21c405a87770852 0xbc42558c5682d7)) (q (w 0x252c02684f683d3 0xac16f89bd0d6a 0x213421081e9116e 0x22dc0158b030452) (w 0x21343bb842103d2 0x5ac45888710452 0x207a026c79b016a 0x5ae16f80b585da)))))) (q (q (q (q (q (w 0x213412a80c10721 0x17dc05a87770452 0x3abc34a41e98f36 0x1abc46582ed103e) (w 0x1e6c114884d06fa 0x21c40f4804d111e 0xbb4757881e8613 0x1edc52f86af1196)) (q (w 0x21c40bc81850fae 0xc24124807f1172 0x1e6c026888f086e 0xc260f48229109a) (w 0xe8408c8cc315f1 0x3584159815b1102 0x217c3ff80951972 0x246c35788cb113e))) (q (q (w 0x13444783091162 0x1a54114884d0f36 0x21c4026888f03d2 0x8a4426879b02d6) (w 0x29a425d8b76809b 0x27bc1a188b882d7 0x46422389df047a 0xf9426f8c3509b6)) (q (w 0x33bc43884170822 0x6043db816b09f6 0x1f5c1dd86df0106 0x1ffc42f889d02ea) (w 0x62c3bb8229109a 0x2820f4c04d113e 0x8240d38219008a 0x1c314867d0c82)))) (q (q (q (w 0x204c01380b1023a 0x20c4638945047a 0xf3c052404584ae 0x1acc4758647008a) (w 0x13cc1a1858d0d5e 0xf243db80830e62 0x5d40c084170fae 0x386c0c584fb0eee)) (q (w 0x227442f87ff1172 0x227c026816b0216 0x21340f488b104ae 0x31c43840458452) (w 0x5d427d87d7082e 0x22c412b80450c16 0x5ac114884d03d2 0x31a022c89f009a))) (q (q (w 0x1ffc20f807b09da 0x114447889d10be 0x21c4114884d04ae 0x1edc0be804c8143) (w 0x17a427a40a18142 0x1abc37c861706f2 0x232c27683430eb2 0x4b40ad87b70cc2)) (q (w 0x15742b384df0232 0x8a44268045111e 0x22e42818871012a 0x272444040a59c3a) (w 0x13643fc83a1074e 0x254026889f0232 0x22c42818b3d1156 0x1cd2063c3e50142))))) (q (q (q (q (w 0x2a5a0d3c04d113e 0x23a40d383b11396 0x69e392804d113e 0x7a66a2897b16f1) (w 0x145a10cc49915d6 0x6f425084190a5a 0x35fc35c807909ee 0x308c6108a890c66)) (q (w 0x1be45e5824b04a2 0x1b7c3ae88d90eaa 0x227442f87ff082a 0x8a44268045111e) (w 0x114c0d342b3812a 0x105438882b2834f 0x23a40d384870742 0xfc406382191102))) (q (q (w 0x227c45c80a507ca 0x2540268045111e 0x140c59e88ab10e2 0x3822052c0a11162) (w 0x15bc09589e70c7e 0x227c052807f03fa 0x28445885030bce 0x92410082bc814b)) (q (w 0x11ea063c07f13ce 0x39520d3c3a70932 0x3d4392821987e2 0x38740d3888101f6) (w 0x358433186e9018e 0x22ac28180a501aa 0x22c4022888f009a 0x29643880950142)))) (q (q (q (w 0xa64125839b0bdd 0x29741bc837d0af2 0x28445887ff05c2 0x237c0528515012a) (w 0x1be454486af0cc6 0x21c44478d611196 0x2d4114884d008a 0x10ca063c0d5016b)) (q (w 0x36a2159c2e11bda 0xebc392839f041e 0x12345b58453088e 0x387415984910912) (w 0x114447889f1172 0x3b44408229109a 0x22c406382ed103e 0x2d605280b50142))) (q (q (w 0x281c06b83510bb9 0x7f42b78265194e 0x22c405280b500fe 0x3bf2052c5e70142) (w 0x2d4c26f40b59df2 0x29b437c81190eba 0x111c440849909f2 0x166c20b8045111e)) (q (w 0x2944388095113e 0x2a32063c0a11162 0x56c3db88cb09da 0x31c26e8119025a) (w 0x25405a88b91c3a 0x29420b859b10e2 0x22c4022888f113e 0x2c4436d40a58142))))))) (q (q (q (q (q (q (w 0x139c30440b58232 0x31e44e885f09da 0x7f41328ba9194d 0x2741bd40d780fe) (w 0x31c27a834314be 0x232c32e86af0df2 0x4b40ad87b70cc2 0x227442f87ff0232)) (q (w 0x8a44268045111e 0x105c06b88b90616 0x22c405288b70056 0x106420e84dd0142) (w 0x11444780951dfa 0x38841cf409d90e2 0x130422387370bc6 0x31e45b889f1102))) (q (q (w 0x22ac64984910bc5 0x106c33183a70dd2 0x207c0a880c7043a 0x22dc026802b06d6) (w 0x10fc05088b1014a 0x1364388095013a 0x1342b783ab01ad 0x22c405288b70056)) (q (w 0x3452026c89f0142 0x13dc35e83bf08c2 0x1c0c730841309f2 0x182c43883bb0dbe) (w 0x223c44e885f0ffe 0x20c114884d008a 0x27620b804d0eee 0x8f44ec80271cb5)))) (q (q (q (w 0x13b430a898d128a 0x9541dd870309ee 0x27445c80278106 0x227442f87ff0616) (w 0x114114884d111e 0x27620b804d0eee 0x20dc1ff80470f6d 0x8a44268255013a)) (q (w 0x27602687770106 0x15b4277821b0145 0xa8423086110802 0x10a44918aa1035a) (w 0x442050c08304aa 0x28e2b7807f1646 0x28c45c8e1b004d 0x1cc405088b1013a))) (q (q (w 0x1ddc3ff83bb0e06 0x2134022888f009a 0x391c42f889d0452 0x9e0268045111e) (w 0x11608881cb0bbd 0x2bfa013c0270721 0x1360f683cb0bd6 0xb1204ec3fd1229)) (q (w 0x127c34040a185ce 0x29617f82b88147 0xbda05cc0550171 0xfa2063c2330a76) (w 0x1b3c1d68b1d0002 0x8844c28b870d8e 0x13dc54484a109d6 0x1d744da894b09f2))))) (q (q (q (q (w 0x107c35786b30d6a 0x446372834681af 0x72e3ca84b71d0d 0x72c3ca8b7d1995) (w 0x72e25c84b1096e 0x1e2210ec5011679 0x9241b583831b7e 0x17b43a388d91ce2)) (q (w 0x9c5be879f0b7e 0x1e7425b8491043a 0x165c41885270972 0x12c42188a1d0ae2) (w 0x2cba10ec1cb0f2a 0x182c63a8c1308fe 0x12c425b84b90f2a 0x84210ec21d0396))) (q (q (w 0x262c11383ef063a 0x15d431085010aba 0x12c410e879f16fa 0x1e5450e84b90396) (w 0x26c01341cb896e 0x33bc224852a843b 0x111c77e422189f6 0x2a4c06187828453)) (q (w 0x111c3b78e970912 0xa860e5879519de 0x4c41b68b711c79 0x316c51e8e3c8567) (w 0xace0e5836d0566 0xae671e81cb0135 0x10b43c680950451 0x13ec20b877f0f2a)))) (q (q (q (w 0x1cc2114c2b30396 0xbb6130858b0776 0x105c17683571405 0x8a427d875f0322) (w 0x1e243c9878b0f02 0x1e6415c82b30efe 0x332a0c8c1cb0542 0xd940e581910136)) (q (w 0x21476f8ed88323 0x8a60c882b88397 0x15bc5b78a3509a9 0x140459e8c3c8543) (w 0xae665780268567 0x9a176cc7f004d 0xc0404d42ff98a6 0x1de404288728137))) (q (q (w 0xe0e3ae8ee88613 0x222c44685290101 0x299a040c89118ee 0x9121c8c3a70842) (w 0x18d40e08d4703ca 0xeae33286890cc6 0x64622180db0321 0x1d821dfc0db0451)) (q (w 0x16ec01343c9831e 0x10fc27e85a9079f 0xfbe0bd87c087b3 0x1fe2200cd810a41) (w 0xf9402444338742 0x2412024c55d0abe 0x2ec225bc9b11722 0x2e4460243bf877e)))))) (q (q (q (q (q (w 0x145e0428e7889ab 0x3b6207cc42301f1 0x7e4013452b92ee 0x8cc73484c883f3) (w 0x66c0cb89cc8467 0x2aa4419419b8332 0x262c01344c9906a 0x15461b2802a8a5b)) (q (w 0x9a228c451004d 0x173c0134287850e 0x15b62da80268abb 0x9a2b9c5b7004d) (w 0x16742f045018a02 0x16a62d580268af3 0x9a148c59d0521 0x174401345ab8b96))) (q (q (w 0x112622480268b5b 0x1162226c44d004d 0x115c01344598b3a 0x16ce2e6802688af) (w 0x140a2dac59d13bd 0x295401345038b3a 0x16ee52080268b6f 0x9a2dfc99b004d)) (q (w 0x2afc01345c1956e 0x17364ce80268b97 0x2c5a2e7cb2f004d 0x201401345d18b3a) (w 0x176659a80268bab 0x9a2eec8e7004d 0x16745bb45e18fd6 0x17ae2ce8b7c8bd3)))) (q (q (q (w 0x2dfa2fbc59d1649 0x304c01345f98b3a 0x182661580268bf7 0x9a190c321004d) (w 0x315401346179746 0x18a637a80268c3b 0x9a31fcaf7004d 0x30f4013464198f2)) (q (w 0x17962f280268c8b 0x9a324ca27004d 0x2f8c013464b9a0e 0x177e2ce85de8ca3) (w 0x9a32ac72f004d 0x3134013465d998a 0x199e50a80268cc3 0x9a340cd3f004d))) (q (q (w 0x2dcc01346959a82 0x1aee6dd80268d73 0x9a142c285004d 0x118c01346bd98ca) (w 0x1b1e52c802688c7 0x9a365c59d1c39 0x167470646cd9d0e 0x1bd62ce8e1e8da7)) (q (w 0x9a37fce5f004d 0x167409546e38dc6 0x142e2ce850a8257 0x9a0edc1db004d) (w 0x243c01347119696 0x1cbe73480268e4b 0x9a39acc5d004d 0x16bc01347379462))))) (q (q (q (q (w 0x178e2ce85e28b5f 0x9a3acccb3004d 0x167402742fd85fa 0x18ee31d8026809f) (w 0x9a09ec13d004d 0x2fa4013475f9206 0x11ae2ce846a8ec3 0x9a299c533004d)) (q (w 0x5a4013417782ee 0xd661ac802682d3 0x9a2e9c5d3004d 0x1674023410d821a) (w 0x2fe05f8026808f 0x9a1ebc3d7004d 0xa9c013403b8076 0xc061808026854f))) (q (q (w 0x9a022c59d0089 0x102401344bd897a 0x5ae2ce816a8813 0x9a0a0c141004d) (w 0xac40134771947a 0xc0e18180268563 0x9a169c59d05a5 0x12cc013442b8856)) (q (w 0xb2e2ce82ca8967 0x9a078c0f1004d 0xacc01342218442 0x26e04d80268567) (w 0x9a2cecc0b004d 0x37dc01342338466 0x1dde4608244804f 0x20d23c0cdb10ed1)))) (q (q (q (w 0x25dc0af47839242 0xefe0c683be8f27 0xf1e2c583c70b11 0x2eba3cac6031045) (w 0x369a3cdc7951032 0x23a410087b78aea 0xcec19f8dbf1b2a 0x20346aa82571236)) (q (w 0x208c1658365103a 0x1c0c30188d912f2 0x20643ee881709ea 0x14543cd87a30922) (w 0x14c42138c008faf 0x363c06b8810884f 0x203412b84270d86 0x205c1658365103a))) (q (q (w 0x124440c880f0fba 0x139c411882108e6 0x1e8c3eb84ed09d6 0x2eb441144278f36) (w 0x109c40a8a1d0c06 0x17e441144279032 0x12446a98603103a 0x109c40d879b1042)) (q (w 0x206450e84bb0452 0x1f5e1b2880c8a63 0x2fb440e45318a62 0x206447487851aa6) (w 0x1fae40688210922 0x95c29487491801 0x208c3f585f9103a 0x20541b2880d0c06)))))))) (q (q (q (q (q (q (q (w 0x2084213881b0a62 0x109e01284910f36 0x2fb2268c4f109a2 0x206440e84d1181a) (w 0x134624884f9082e 0x12442688b411021 0x107c12b8cdc89a3 0x20742f48bec8a63)) (q (w 0xd9440688110a62 0x236430389b51016 0x206426887030dfa 0x5ac18d44d1884e) (w 0x134440a8819004a 0x5643e0431b884e 0x10fc26e89db0232 0x203471889ed08d2))) (q (q (w 0x208400d802506ca 0x17dc2858a690f0a 0x134440a84911032 0x288a18dc31b084e) (w 0x134440a831b0bd2 0x38c218dc4271032 0x1e52213c17502f6 0x142c616431b8636)) (q (w 0x206425c8a23008e 0x134630188230636 0x2bd422c80cd0659 0x342c05b895b0ab2) (w 0x11c2fb8357025a 0xc6c301882309a2 0x32e424d88fe88b3 0x12c45f6843889a3)))) (q (q (q (w 0x1a54201839f043a 0x38c419b44038e4a 0x2146144337901a 0x6c46887c08873) (w 0x206c55e83008a17 0x142c58083a7087e 0x116424888190036 0xfac392450b8f82)) (q (w 0x20642858a1d0a63 0x2044410878508b2 0x6143b2843902de 0xd2c40844399022) (w 0x342c2b383e51496 0x98401283570c42 0x13ec3b2880d082e 0x20743ca8185030e))) (q (q (w 0xd2e22c816f0f82 0x33bc4ad8ef91045 0x116440c80250c06 0x604221434b8696) (w 0x232c3ae81ca8a17 0x203416a89a88397 0x157417e84431b42 0x7c41198c25099a)) (q (w 0x148c2188cbb0492 0x206c5e285d50c76 0x1f0440c83a1074e 0x8820f8c01b0b06) (w 0x88625c8cef0baa 0x1d92119c1851495 0x137408c8ad9030a 0x5bc3e0801b08a2))))) (q (q (q (q (w 0x8cc3e042fd8696 0x142c0ae423382de 0x1f0417e84730466 0xcda119c81102de) (w 0x8cc46586af0302 0x8ce0c3880b0056 0x1e1422189ed1db1 0x204441084730302)) (q (w 0x5bc3e081850eca 0x8cc4118187101a 0x100c27d42fd8056 0x8cc411834b0872) (w 0xbf400d88190056 0x72c35742338302 0x72e27d8417137a 0x20440e584431acd))) (q (q (w 0x5bc3e084391c62 0x61c40681850eca 0xf9468541cb8302 0x19944a88233082a) (w 0x8840f884431db2 0x1f0440c88111496 0x6040c2876502de 0x3b6a0e5c34b0396)) (q (w 0xf9422884110886 0x8cc1a58d0b12b6 0x204421187c11496 0x6143b281cb103a) (w 0x33fa0e5c18102de 0x8c411d41f184aa 0x8ac296857d0c42 0x886299857d0c42)))) (q (q (q (w 0xdc2119cce50055 0xaec11985df06aa 0x11b43fe82210da6 0x27bc59585f9073e) (w 0x177c11881b90afa 0x2c9a110c2210466 0x95c6c542319652 0x1c4434042339aaa)) (q (w 0x208a19bc61d05fb 0x207437c8bed16c6 0x20446b088f91196 0x256c3d1849101aa) (w 0x205422889db0f82 0x192c40c8531143a 0x204449b87f88697 0x1f041a5848f0742))) (q (q (w 0x46439283e513b6 0x18a1a5c45109ba 0x107c21cc81d17da 0x1b341f5881514f2) (w 0xe841d883b51022 0xf942288819091e 0xd2c32584910e4a 0x20445a084388a17)) (q (w 0x1244392881907d6 0x33b40e588150c96 0x56446586f90016 0x3541a581030f82) (w 0x114426e81190a16 0xf4c2378ad28697 0x32424787710ae6 0x1bc1a587df0186)))))) (q (q (q (q (q (w 0x114440c872509ba 0x1e8c744876480df 0x25fa064c1cb0316 0x1f74029834b8056) (w 0x13c4037801b101e 0x25fc1fc43d3883e 0x111454c82ed0df2 0xfcc1c783f70c7e)) (q (w 0x16436a86e507d2 0x230c2098b3907ca 0x1bc00d880f0fba 0x140420f858309e2) (w 0x1be41a58b4080b3 0xf4c40d80590eba 0x309202cc4f100de 0x31ec0638de903e6))) (q (q (w 0x25ac0ad40c78e5e 0x18c4370808b1676 0x3ac3628985183e 0x2e0c411434b81ca) (w 0xd2c22d84e5073e 0x2a2427c83fb082e 0x203c3ee88170e96 0x2cf4037801b1032)) (q (w 0x8c41cf434b8a02 0x140459e856f0b9a 0x149c1ca86488463 0x16f411885ed0b7e) (w 0x237c23b843f0d8e 0xd2c37c86fb12de 0xacc063882112fe 0x1bc00d88190a02)))) (q (q (q (w 0x13f450540c789e2 0xe3e2b785c08697 0x92413582711019 0x105c210807f0eca) (w 0x18c1c7897f00a6 0x16440e80c71036 0x202c40787dd09e2 0x166037801b01ca)) (q (w 0x8c41c7823b1b95 0x9246f0856f0c42 0x634525880d07fe 0x54422188190316) (w 0x202c0e587a300de 0x31c064881c818f 0x110c4058059102a 0x188a02cc06f02a2))) (q (q (w 0x1b1c2b6845717e6 0x1cac56285670b7a 0x17ec2658815083e 0x207403186bd1042) (w 0x11d40a884431032 0x206c2ee85270a02 0xe84037801b074e 0x2c62c40c780b2)) (q (w 0x14f41cf844d0cc2 0x14042ee80c7167a 0x1641d083a71036 0x166037801b1032) (w 0xd12063c71d163d 0xf8411281ed053a 0x107c54e891b1aaa 0x1bf44da870311b2))))) (q (q (q (q (w 0x2fb440e87d71682 0x181c30188231022 0x1f7440b8491004a 0x205418d813b1032) (w 0x97401240c988b2 0x8b2064c0c90636 0x1f8a09dceff1bae 0x2142098c12f0262)) (q (w 0x34b20f6c9a10672 0x183c5a2431b92d2 0xd1610d82088673 0x6ec16a89b11c05) (w 0x35aa1c7c1b9036a 0xc6a1cacd35099a 0x19440dc81bb036a 0x225a1e9c50d0a26))) (q (q (w 0x24a40df81c90eb2 0x34b44ae875f04ea 0x211c28784a50d5e 0xfe60dd81b9036a) (w 0x9d4652809510d5 0x6e40da8d2d0ebe 0x1ec40b78cab0376 0x25a440483f90686)) (q (w 0xaec1c783951146 0x6e41e987f3108e 0x19521c7c1b50376 0x6e4289850d0636) (w 0xe3c40c81b50376 0xc6c4b48e168637 0xc6e0dc81bb036a 0x1f421c7c3250abd)))) (q (q (q (w 0x95c67f809506da 0x1fcc40c841f1a72 0x194432a886b0c92 0xe5c2868d2d0e82) (w 0x6d4423850f0a26 0xc6c44481b90376 0x25e4202431b9136 0xc6a1cac529122e)) (q (w 0x2eac678431b92d2 0x14340dd8d2b1a5a 0x14440dc8513036a 0x25a41c78740872f) (w 0x143418d83970ebe 0xea446b431b8a22 0xd9469581bb0ebe 0x6ec0dc831b06ce))) (q (q (w 0x6043d041b5836a 0x6ee4b885f28373 0x209218dce7d1175 0x1f120f6c1ed1342) (w 0x6942b240238046 0x6d41cf41a18342 0xe5e0da88e8871f 0x28721cfc1b51249)) (q (w 0x6d451043a9836a 0xfe60da89ca87a7 0x288a1ffc1b50861 0x6d45344431836a) (w 0x11160da85ce8873 0x2c3a006c1b50019 0x6d45c84459836a 0x11d60da8bec88b7))))))) (q (q (q (q (q (q (w 0x131a272c1b50bd5 0x6d40f044c7836a 0x142e0da864083c3 0x10b2286c1b50c89) (w 0x6d4677442d836a 0x14460da8d248a1f 0x1cd2289c1b50d99 0x6d47764533836a)) (q (w 0x15ce0da859a8abb 0xa8a2bec1b51c11 0x6d400842a3836a 0x166e0da873a8023) (w 0x10d20bbc1b502ed 0x6d40f14435836a 0xc060da830083c7 0xb2a0b5c1b502d5))) (q (q (w 0x6d437842cb836a 0x26e0da809a8b7f 0x1352159c1b50565 0x6d420144d5836a) (w 0x6d60da82308807 0x3afa050c0e10141 0x3b432d423185be 0xcbc6de45cf90aa)) (q (w 0x390a2efc4a50bab 0x140430288630442 0x26a2f5c6070616 0x144204dc501167a) (w 0x15bc4f38947162a 0x92417083768bdb 0x36f46db8861065e 0x17b45008cfd177a)))) (q (q (q (w 0x8842b78bad08ea 0x236404d860310c6 0x20f44298d430dbe 0x209c1c4838706ca) (w 0x2d741c743778bd6 0x17ee6a188528bdb 0x18ee375861d92a2 0x18fe42a80ed0cb6)) (q (w 0xdde1c4838706ee 0xddc320c36d0f8d 0x1916280833686ef 0xdde2f58377104d) (w 0x17ae3c5817510ad 0x2182328c60510c5 0x274c4f746558056 0x9042b782490b2a))) (q (q (w 0x1814189886110c6 0x1902120c8270056 0xe1c42985959a86 0x90438a86dd0712) (w 0x1c3c39e86a10582 0xe3428e871712f2 0xddc42d81c9070e 0x1c5436e85948483)) (q (w 0xe1c42981c90a3a 0xddc42d838d0712 0x196e17086548b2b 0x105c0438d730ed5) (w 0xe241c3840f082a 0x181441e886310a6 0x147438a86dd0cb6 0x9042ca88270392))))) (q (q (q (q (w 0xddc42d838d070e 0xe341c389dc8483 0xe241c3861c86ef 0x217412b837d0d66) (w 0xb84320840f8482 0xe1c2fd451d90c2 0x214a2cac75d0712 0x132c2c68857083e)) (q (w 0x2eb44a0838f0a4e 0x283431f860310c6 0x2b7416a832f0f16 0x180c431840f06f6) (w 0x217412b8389070e 0x165439386af0482 0x14741b6883d0f8e 0x1364231440f907a))) (q (q (w 0x14041938329079e 0x106c3408854879f 0xe1c1e78853012a 0xdb420787c70716) (w 0xb7410b8c16879f 0x245c1be837b05ae 0xddc38b88d912f2 0x1fa442c83cf10b6)) (q (w 0x20f412b830b000a 0x215a002c24110ba 0x230c043876b02f2 0xf3e6a187c7082a) (w 0xf3a002c3650009 0x216c1bb87150dba 0xe241c383370a02 0x14120885d0576)))) (q (q (q (w 0xdde00288270c0e 0x28c24c85eb0f8d 0xe2c1c384770b9e 0x25441e7440f90aa) (w 0xac430840f0dd6 0x21741c4838706ee 0xf42002c0050482 0x214a120c38b070e)) (q (w 0x5e43e34005800a 0x2af41d4821c86ef 0xe3c2d68650879f 0x209c35681d516ba) (w 0x1b1c55e85b71d2e 0x1440785010dc6 0x103e1f58bd887a3 0x7545ae836b071e))) (q (q (w 0x203c28086e30d5a 0xf442268b59000a 0xddc3b543d18a02 0x163442984231a86) (w 0x1c5438786dd0e4e 0xe241c38aa90a52 0x20f412b885b071a 0xdde002880f06ce)) (q (w 0xf441bb82a910c1 0x16fa1bbc005101e 0x37d41248119147e 0x203c1b3883d04e2) (w 0x15bc2e68095000a 0x209c429860510c6 0x21741b787c706d6 0xdde002880f06ee)))))) (q (q (q (q (q (w 0xf46002836b101d 0x107c66d84990ca9 0x214c1c58389070e 0x21541bb885707a2) (w 0xfc4117438b90ba 0x14043718aad0d5a 0x203c22885cb15e2 0x29c43d443d1800a)) (q (w 0xdac1eb87c7104e 0xee435680d5020a 0x14407886508a2 0x192c2488a908a3b) (w 0xddc42b8389070e 0xe2a2cac85d0716 0x230c36f86690a3a 0x21741c4837710ae))) (q (q (w 0xe2c1e88595070e 0x199c1f8846287a3 0x2bc428086e30d5a 0xf444308aa910b6) (w 0xe1c46186d9142e 0x14407838d0712 0x114442e837710ae 0x1fe21c5c8530716)) (q (w 0xe241c38119012a 0x1bfc42986810f8e 0xbc42ab8ae0871b 0x2184215878b082e) (w 0x11d41cb86ad14f2 0x214c432849108b6 0xe1c04d821d07d6 0xe2c1c684510712)))) (q (q (q (w 0x144078367107a 0xe2e392837710ae 0xe36002836f101d 0xe241c3863b0481) (w 0xe343e3838b10aa 0x203a120c37710ae 0x90443080050552 0x181c1b588268483)) (q (w 0x161208005101e 0x16040d885550c91 0x44631881108483 0x369a154c5730b2d) (w 0x11bc31143778652 0x19dc33d8678870f 0x85c17582ef0c56 0x3aec48d8d55048a))) (q (q (w 0x384c41787e104ae 0xe2e782837a8713 0x34ac1f2822b0819 0x165c20b8b150db6) (w 0xe2c12486211b6e 0x1abc1c488350ade 0x56c33288cb0d12 0x19c3658e911c26)) (q (w 0x181c0a8802b1c0a 0x8ae28a83670576 0x20241c4c5db071d 0x140c2a48c27167a) (w 0x37a411685fd0bfe 0x148a1c6c6030d96 0x2dac60a83f90a7a 0x31421e8ca93076a))))) (q (q (q (q (w 0x56c0aa86630b42 0x3a041738a3f0232 0x103662086030fb6 0x2a7c51f840706ed) (w 0x25441d68b8686ef 0x24cc33786650d92 0x224c20f84a90946 0xfcc206899306ee)) (q (w 0x145445286cb08e6 0x310430187db10ea 0x5721bbc0050a4e 0x3a041738b0b0cc6) (w 0x2541bb838f0a82 0x3ec2918c410a4e 0x30543ed882301aa 0x2e145cb8b6b088e))) (q (q (w 0x255c00b8a93076a 0x2d3c301849110ea 0xdde365893b0d96 0x1eb21d6ca3f071d) (w 0x3ec3ed8c41166e 0x208c36589570206 0x167a1f9ce7f0c06 0x138c3ed83a107ca)) (q (w 0xfcc22980ff090a 0x72424880d510ea 0x180c4118377115e 0x1036248848887e7) (w 0x124424683b10759 0x114c4ab840d088e 0xeb630183f3081a 0x102c24680330061)))) (q (q (q (w 0x9642b1852f0ef6 0x91c12282010492 0x12440ad86650d12 0xddc45781c90a06) (w 0xec41c740318c06 0xc4244848d088e 0x21d404a8e7f0922 0x10cc24340318c06)) (q (w 0x124401883e509b2 0x1f6c43a80950232 0xc630186cb0266 0x259c293898317ad) (w 0x198c2d28a170a32 0xc406a815f0f26 0x255c3ed8875012a 0xeb408c81350266))) (q (q (w 0x12443658e7f0392 0x180c4118377115e 0x3a0416a838c8063 0xe3c22384888067) (w 0x140c59e8c6f0762 0x259a0afc49106ee 0x1f6c43a87ad05be 0x35407d81031882)) (q (w 0x1b2c4ab81c902be 0xc43018823115e 0x24ec365403186ee 0x140c36582190062) (w 0xc6365836b06ee 0xe3a0afc2510c65 0xea40c9421987d6 0xdac3654377873e))))))))) (q (q (q (q (q (q (q (q (w 0x1d7405e8d60871b 0xca05ec0951196 0x2f43578379094a 0x23843cf839707ca) (w 0xfac1c6882310ea 0xdb442887db0c06 0xce30186cb06ca 0x2f43578d550f59)) (q (w 0x2544c888930752 0xfac1f280310d96 0xcc73f860310ea 0xdb43ed4033865e) (w 0x1b2c3018033017b 0x168446f86a88067 0x3abc0aa83ad8cc6 0x116c6208e81012a))) (q (q (w 0x13644ab8a93072e 0x208c0188119026a 0x21d41f883eb071a 0x180c365836d0fb6) (w 0x2a4c39483f882ab 0x255c22984dc87e7 0x3443cf839707e6 0xcb44288275012a)) (q (w 0xdb43ed815506ca 0xfac1f888750066 0x180c1c688230d96 0x295c0178dee8067) (w 0x1594428850305be 0x180c41186cb06ca 0x4b45dd88cb0d5e 0x40c3ed84df0232)))) (q (q (q (w 0x3114620887501aa 0xe3c1d88729091a 0x1bd44ab8a93088e 0xcc4fa8603071a) (w 0xeb429c402f8d96 0x46409987db178e 0x137c0aac6cb0c06 0xe5c22d8c411d02)) (q (w 0xe344118031005e 0x29b2017c0330c06 0x464449841f012a 0x12ec27d43ad8fb6) (w 0x2a7c74081550f3e 0x137c5848875075a 0xc46d4852f1cfe 0xcc301838d1046))) (q (q (w 0x1a5a017c02f0d96 0x36c47684f50b42 0xca426f403385ce 0xeb601786cb02ab) (w 0x105c2118de51cfd 0x156c42882550092 0x21d401780950ab2 0xd94301877b075a)) (q (w 0xe5c1e840498d96 0x3abc0e4879f115e 0x2544bc8669048e 0x149445743d190ea) (w 0x1e7a205c1bf0392 0x102c48e80db073e 0xf4436f84150742 0x208c0188e4d1cfe))))) (q (q (q (q (w 0xf941078201071a 0xbc04a855b07d6 0x180c1d688750d96 0x167c1d0840a8063) (w 0x224c0c58191123a 0xe3441180490062 0x5442ad83e50402 0x21d4365802f012a)) (q (w 0x255a018c603075a 0x1b2c10780311276 0x1b2c05e8603005e 0x35c731402f8c06) (w 0x3a343b3891b02f2 0x319c7028939010e 0x19c1b481ef125a 0x1dbc51f836f071e))) (q (q (w 0x3a4401784730c06 0x11c3d2882f0056 0xc6002836d0c0e 0x4ac1658b6b0a05) (w 0x246a024c02b005e 0x3a443018e6301ae 0x181c3d2882f0056 0x3a340bc80051c0a)) (q (w 0x19c04387670092 0x11cc380836903de 0x4c4023802b02a2 0xc6303836d0062) (w 0x12626f8c350271 0xc405ec6071c25 0xc7c6e4838e8263 0x83e24484dd1492)))) (q (q (q (w 0x11043e98ccf0fa9 0x155c28f89a5012a 0x11fc4cc85f70ace 0x124405b839708b6) (w 0xe3665083eb005e 0xeb63f780950ded 0x24e41c6848d0762 0x83c1fc892d18ce)) (q (w 0xc401783651276 0x64a107c3eb0262 0x16e4694438d86ca 0x83c0aa856487a3) (w 0xddc5b541558262 0x2eb40aa8503076a 0xc40178d0b06ca 0x27d40d08131041e))) (q (q (w 0xeb2018c131041e 0xca098c36d1276 0x30c26e40338956 0x4c430387e308a6) (w 0x111c66441318062 0x2c05b84fb085a 0x686155829082ab 0x3ec64581550719)) (q (w 0x4c401881070206 0x64a0aac12d005e 0x4c4018810301f6 0x83e017835706ca) (w 0x83c155c42d09f5 0x4c43b781031916 0xc40aa84dd0902 0x15640d0832c841f)))))) (q (q (q (q (q (w 0x2c26f820f0c42 0xbc0aa8031020e 0x9fc29c41558262 0x6860028d090c62) (w 0xce0028ddd0065 0xcc41680b70555 0xe3c3b383bd0342 0x1dbc51f80850116)) (q (w 0x1f0c73880670f4a 0x20bc02389c3004a 0x5540158e910fc2 0x5c083810301f6) (w 0xbc30380310262 0xc45ad80bc8063 0x2522018c031169e 0x23f41638d4700aa))) (q (q (w 0x1433486a1154a 0x2f628085e48067 0x15b2098c451079d 0x6fc280875913a6) (w 0x237c16182c504ea 0xc0463641558c6a 0x114424741a1871e 0x12221bbc3b5041f)) (q (w 0x68618081a10892 0x199c340869905fd 0x14041bb81a11906 0x24c04686248343) (w 0xe844d3438d800a 0xf3e2ac85d0875b 0x65c0ce8dfb0fed 0x7f458a8d2687f3)))) (q (q (q (w 0x3d426089868817 0x1e0c64b81e6881b 0xac45983d705e2 0x3a32215c84b0faa) (w 0xdac215442d86d6 0x41406a8367085a 0x3f607e87990202 0xe3c30485570b99)) (q (w 0x1dc452484db07d6 0x3f41b58c851a02 0x24ec39640fd885a 0x2d3c3964101945e) (w 0xae2080c10108a6 0xdde1bb8039076a 0x92c152c2a50735 0x10b609a8e8c8857))) (q (q (w 0x122219c1190455 0x26e406787f907ca 0x3c07e887f10de 0x4bc3ea81350232) (w 0x30c0fc400f8252 0x22c04881108253 0x198c374886f1372 0x4a443f80ed154a)) (q (w 0x1f5408c87fb0156 0x10b4007881d025e 0x1dd44374111800a 0x4a40fc887e8253) (w 0x4bc3ea80c30222 0x10b4007881d1152 0x3e09a8e8d054e 0x1372061c17d192d))))) (q (q (q (q (w 0x4a622b8111801e 0x26e2066c0cd0221 0x155c2cf83a118b2 0x137c30d83e510de) (w 0x2074076800f0016 0x21fc1b6836b0faa 0x4a473f89ff08a6 0x32b42ad84de825f)) (q (w 0x3b448e81bf1d66 0x2c1b5881d10fe 0x1f5404a832d0402 0x21bc00780cd06da) (w 0x2072005c00b0202 0x13c3cc88e106d6 0xdb43ea85e9071e 0xd442bc884b0026))) (q (q (w 0x39fc097834d06aa 0x2c197886f0252 0x3a34088844f08a6 0x104039400b8252) (w 0x3fc0d0400f800a 0x1ce0e480a08083 0x33625288cd11f9 0x1a07fc0f50911)) (q (w 0x143174007800a 0x44600286308203 0x1afa094c00509dd 0x14361412f800a) (w 0x10b60028984869b 0x1892220c0050d89 0x142b44449800a 0x11d60028bf488df)))) (q (q (q (w 0x35fa23fc0051a11 0x146a44481800a 0xa60028028890f 0x273a251c0051b69) (w 0x146cf44a9800a 0x138e0028dd88957 0x171a277c0051bb9 0x1432c451d800a)) (q (w 0x149600287228a3f 0x3b8a0f5c00503d5 0x141114555800a 0x1ee002807a8447) (w 0x234a029c00500a5 0x143aa4559800a 0x76002801c8ab7 0x13203cc00500f1))) (q (q (w 0x141dd404d800a 0x1600280d68777 0x13d206bc8f30d01 0x194c37c810f028a) (w 0x37045e386631196 0xe5a087c2df01b6 0x43c3cc8145957a 0x1a0408c812d0f6a)) (q (w 0x124444683651096 0x11441b5881d0c96 0x43c1b687d4821f 0x13206bc13101ae) (w 0x5440c8404d8a0e 0x64624d8c90821f 0x2a9227ac1511329 0x1f622b1c0ed1dae))))))) (q (q (q (q (q (q (w 0x1e822b4c955118a 0x13ce3e287db09e6 0x118a2c0c27f058d 0x38fc1c8406d80da) (w 0x22143cf80e1110a 0x21e04381f08723 0x1be427c802b0635 0x21420f8c4f10eba)) (q (w 0x10841c88173010e 0x3b41644087910a 0x21e44280870fb6 0x238c646836b03e1) (w 0x208c4428421013e 0xdbc411409f810e 0x168a043c09f010e 0x4cc015409f85c2))) (q (q (w 0x264a099c43f09ba 0x2b2c1d3852311f2 0x224c09987db10ea 0x6fc16f879f099a) (w 0xe8424882c70586 0x131c23985e88267 0x4cc1b5882282e7 0x198c36585a70c6a)) (q (w 0x2540ae88d11502 0x5cc3cf88750922 0x5ce12b855a8267 0x11e20f8ce331051) (w 0xb0e357896f15d6 0xb2643982e70f19 0x19821c8c4490c55 0x33f411744638a02)))) (q (q (q (w 0x11ce20f8efc845f 0x28a266c49911fd 0x2072278c7991372 0xf2c5a1427d84fa) (w 0xdec1be8b41053a 0x30922cac6af0df2 0x15c41c74597962a 0x168e11487908b3f)) (q (w 0x35422d6c5011711 0xebc1c745b78982 0x16e61cb8770875f 0x68e0d281a30bc9) (w 0x7e22dfca49071d 0xa4419640f581ea 0x68e0d781a283f3 0xfa20d7c5750b81))) (q (q (w 0x45a003c0070da2 0x9d41ec411788e2 0xf660e489fd058e 0x299a011c0231085) (w 0x50c05c447180a6 0x19a4529815d0622 0xa24476874708be 0x10fc36385bd0be2)) (q (w 0x2e606e82f10032 0x299a144c60f0b91 0x28a2e3cd1f1d46 0x27c23c45c992d6) (w 0x27e46f86350dd2 0x2a022e5c44d0ec1 0x1b8421645cf887e 0x1abc2ef45db9676))))) (q (q (q (q (w 0x6640cb82468bcb 0x17de37d874a8bd7 0x3b402cc0591021 0xde413087808bf7) (w 0x1d2c439460986f6 0x6bc263461d9532 0x10842668ed8835f 0x18963a988fc899b)) (q (w 0x18be0de81110e19 0x1c2318c4a10881 0x18ee06a80ed0342 0x20fc43985df1021) (w 0x19060c080688c7f 0x174e5da85d319f9 0x1632328cbb5108d 0x12922cac41f0b2a))) (q (q (w 0x5540ac86b10622 0x15dc29646539bfe 0x74413980110402 0x13da0e8c285037e) (w 0x1e2142c41909d2 0xba431984e98aaa 0xd3c1c742e9850a 0x17421a7c5f91d42)) (q (w 0x1b2c2b780450876 0x11458a8eac808b 0x1b2c1158119069e 0x36dc4dd443b8c0e) (w 0x15561108b151d5a 0x11421d880b0d96 0x50c03d443b8c0e 0x20d411580470f4a)))) (q (q (q (w 0x2fda32ac82f0fc2 0x1635a80051296 0x11c3d286551aaa 0x20b420f8839105e) (w 0x195630588351052 0x1382002c41f0009 0x128c22487030122 0x50c08e811b1532)) (q (w 0x242425384ee8287 0x129c31844e191ea 0x22c36d8a6d07ce 0x18ac0a184e10946) (w 0xcfc19d825f17b6 0x1e9400284a506fa 0x195440581ef008e 0x20e43f0882f0c16))) (q (q (w 0x20d4414882d083e 0x1652045c6cb0876 0x181c04541438e4e 0x183424080c68117) (w 0x1c0c3a38a890e96 0x73c02d8246818f 0x3ac07286770892 0x35840ad82511842)) (q (w 0x25e4334855b1796 0xaec70980c711b2 0x1f84417851502a2 0xcee41d85831072) (w 0x17ec6f681550bed 0x20ec19d880b03de 0x26c0da80711d26 0xcee41688390116)))))) (q (q (q (q (q (w 0x7ac1f286df138d 0x384c17dc25705f6 0x107c3f0882f02a2 0x20b419d883507cf) (w 0x392219dc08b0a02 0x173c222443b836a 0x46425585bb01d6 0x2c7c232874a8893)) (q (w 0x237c37c834d094f 0x198c465841d0832 0x1c6c224815b14da 0xbac6118c210c9a) (w 0x94424c80950a2a 0x14d4599434d8496 0x1ac42e283bd11be 0x1c64399862b071e))) (q (q (w 0x11242dd837912be 0x201c28a81190622 0xa941bc44498c0a 0x237c35785f10be6) (w 0x29b433188cb083a 0x92c1a6844902b6 0x1814138880704a2 0x10ec04a849906b6)) (q (w 0x2cf42c1833b0a2a 0x6d404d80710a02 0xc44552409b8116 0x5543588663094a) (w 0x107c17d42a585c2 0x25445088031166 0xd362ec853285f7 0xd82061c1510185)))) (q (q (q (w 0x106446f86f9094e 0x29b433188cb083a 0x193438d80c302b6 0x145417882eb0f32) (w 0xd340388499012a 0x1fec2808a750602 0x30e12582511132 0x142c5ae8cd1136d)) (q (w 0x29d43718119192e 0xcc41cd43618a02 0x237c35785f306f2 0x29b433188cb083a) (w 0x92c061836102b6 0xcac13887fb141e 0xc041a680710932 0x140428a815114ea))) (q (q (w 0xcac64240c3812a 0x22c28082fb0186 0x50a061c09b0676 0xbea198c6af1a9a) (w 0x10fc23442fb8a02 0x1264005897d08c6 0xd36280833700e2 0x107c4c08aed1211)) (q (w 0x1c417d8499069a 0x2d021a6c501066e 0x18c64282e10eb6 0x17ec17d8499069a) (w 0x26c061833700e2 0x26e19d808b0a02 0x26c04581b51931 0x30c195888c8187))))) (q (q (q (q (w 0x385204dc33b0136 0x278434040c3836a 0x6841bb82ff1896 0x5f427a42fb8a02) (w 0x51e188830f028e 0x24285817d0271 0x2fdc0788b5d0b86 0x1ad4475894b03a2)) (q (w 0x5440a38d550d5e 0x29d4371886f10e6 0x30c17d80711c2a 0x26c280882910ce) (w 0x2e43c641398116 0xbec03884990272 0x22c04d886710e6 0x1c424c86528173))) (q (q (w 0x20441ce83370c76 0x219c061886f0172 0x140404d882910e6 0x3b404f408b8116) (w 0x2e62b785d08137 0x3222061c08b1c09 0x20940618139836a 0x6fc6e741478116)) (q (w 0xe8418b89790572 0x2fdc31e8a6d0e06 0xbec65080710932 0x3cc427882502a2) (w 0x20fc0a3884b1086 0x136a045c0c30116 0x842061c50f088e 0xffc6d485051daa)))) (q (q (q (w 0x12c41d484df00ca 0x34ca032c0c303c6 0xfc41d484d7172e 0x137a032c06507d6) (w 0x67c5c640c38866 0x135c5cb8e23034a 0x30c1f583f10752 0x394a032c08b00ca)) (q (w 0x8ac05c89ef0232 0x10e427d40b98d96 0x104448584170f0e 0x95c2ad86df0dde) (w 0x8ac08c84dd087e 0x1f844148835012a 0x2e474885e9105e 0xf94045806500e2))) (q (q (w 0x5441b886070186 0xfc460a8a5680cb 0x137c26e83d309ca 0x2de05b84fb0ede) (w 0x2d205ccbb303d9 0x13ec2dd844d082e 0xacc70a80950a1e 0x22c03282fb036a)) (q (w 0x346c0c289c2816b 0xf6c11c850b087a 0x29d418084fb05ee 0x2fea061c2fb0a02) (w 0x2d745c682410362 0x2f6464383eb03aa 0x2d6428086e305f6 0x22c05a80c38186)))))))) (q (q (q (q (q (q (w 0x2d6032850102a2 0x16ec22682a708c5 0xcdc159850e828f 0xbda0cfc1470a02) (w 0xc041c784fb07b6 0x1ac20e8c50114ea 0x78e25281d582aa 0x20d440581ef0172)) (q (w 0x78a05cc8291072 0x39240f6806305c2 0x78c15281ca83c7 0x67c0e880b91c92) (w 0xcdc03885fb028e 0x22c03280b50a02 0x209205ace0500cb 0x54404580c30272))) (q (q (w 0x2e605a850100ca 0xcdc0a381d11911 0x22c05a85010172 0x20b2032c065104a) (w 0x22ca045c8390e96 0x2a0a05ac74b0c3a 0x1e205cc5070a12 0xa1454484410942)) (q (w 0x3a6074815c8187 0x1fea09cc68100e1 0x283a0cfc19704e6 0x29fa0c1c2570306) (w 0x1a60f88069127a 0x1940f1c5030255 0x20a428183e683e3 0x181c03281f1106a)))) (q (q (q (w 0x2720f8c6cb1cc6 0xdd4669858d044a 0x27629482eb05de 0x36f450f823b06c5) (w 0x24f436b4211962a 0x3a2c74685290c0e 0x896365861f0b7a 0x214398813f1885)) (q (w 0x108c1308c8f095a 0x159c112818b0ece 0x11c3d2832f0c42 0x14a430386cb1052) (w 0x17ca09fce8b1d1a 0x237c4da8d0515fa 0x14a41bc86b10d66 0x1d9c1dd8ea6844b))) (q (q (w 0x24f4178818b0306 0x3a34294813f044a 0x20bc3f088290422 0x181c0238e8b0d96) (w 0x38140f880651d22 0xd601a8168827f 0x5a631082070c3d 0x32a0f8c5df00dd)) (q (w 0x4643404107820e 0x2de44bd8d42840f 0x137426f843f07ca 0x20a41d381190932) (w 0x8ae419820700e2 0x1d9c6a183bb0dbd 0x137c034818b07ca 0x4640a8822b105a))))) (q (q (q (q (w 0xe9c41d87e1105e 0x20e410380711052 0x1a60328833027e 0x126420f8c2f0c79) (w 0x27640a982c28457 0xbca11dc11906f6 0x15bc4f786210b52 0x464152c4dd0483)) (q (w 0xb0e4a88d448567 0x137c21f83e503d1 0x1a0405f807109ba 0x385445781190196) (w 0x6146cd877a85e3 0x1eec70a82f11126 0xc4408f82b31176 0xcac45942f1862e))) (q (q (w 0x54c4c042f390e6 0x22a217bc991083e 0x8ea0f4c2f703d2 0xbac17781a904b6) (w 0x1fb42948101159e 0x7a4437886d10d2 0x137426f843f07ca 0x1a0405f801700e2)) (q (w 0x48409181190196 0x7a619588a8802f 0x239444680dd0305 0xf940f4832b04e2) (w 0x14a41ef8ab283d3 0x21bc43687ab10ce 0x114426f807103d2 0x464179801709ba)))) (q (q (q (w 0xbc418b8311023e 0x5e034813f00ca 0x27ec09cc0ed0271 0x8ee35387a303d3) (w 0x22ec03182e103d1 0x22444a88ad083d3 0x1de423e818b0dd6 0x21cc3ce8ee1074e)) (q (w 0x22cc4108bcd01da 0x2fda12dc3e5115a 0x1be425282f19256 0xb4377896f11b2) (w 0x72c40a42f38932 0x96c17985fb1356 0x137c340843f00e2 0x8ec0f484dd054a))) (q (q (w 0x47c18a8311002e 0x1940a8811900d2 0xcbc0b44017827e 0x1abc04e837a80d3) (w 0x7a62148bf882d3 0x8ee48d87370d61 0x222c3cb818b0ee5 0xa964ba81e684b7)) (q (w 0xbce2b78b6d0aa5 0xbde17984171df9 0xfac2ab83870b7d 0x1dc425284db065e) (w 0xc06228806f066e 0xc46228809505ed 0x11cc416818519d9 0x19944da8dab0ece)))))) (q (q (q (q (w 0x14a4709815102b6 0x11444328311106a 0x20a4419883902a2 0x1584124814c8623) (w 0x3ba420b856f00fe 0x1fe433283e512a2 0x1c41d3809502b6 0x53641988290622)) (q (w 0x13240de87070ce5 0x384c0ad8663142e 0xc4403883a7029a 0x54441c88331052) (w 0x312412084da829b 0x3a8403f82a907fe 0xdea03fc56f0b9a 0x1fa11bc237061e))) (q (q (w 0x232c35782370492 0x102a120c13f02b6 0x1fc2e682650ae6 0x90404a8c8b0ade) (w 0x4fc00b814d02a2 0x2af42df424180ca 0x21cc4d281070562 0x4c4195835d1332)) (q (w 0x3f60a8845101fa 0x3a3a158c35d1165 0x10fc48584770306 0x26e454a83e509b6) (w 0x1c4158832b046e 0x254433186e901fa 0x56c46586af0cca 0x8dc1ae886e846f)))) (q (q (q (w 0x232c4da8168846f 0x1a9418c41698cca 0xa0419982031aaa 0x39401486930352) (w 0xbac177816902b2 0x266400a80bf15be 0x322c1ef878d0316 0x21a43f6852904ae)) (q (w 0x254439886f10da 0xaec07e8071046e 0x194120814d02a2 0x1c92014c13f002e) (w 0x41c24783a103ea 0x4c444940fd88a2 0x2de2083ce1501fa 0x53606580bf0d46))) (q (q (w 0x9c40c582550ef5 0x534449801f0f3e 0x32343fc841707ca 0x25440838071074e) (w 0x198c33288cb0dd2 0x3854457883b02b6 0x22d200fc15116c2 0x22ec70a801f0656)) (w 0x4fc03280291076 0x1f802e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,794794986386243217567349596189),(3,2804242887868810346502),(5,16107331696),(6,98967590600839),(7,24846642980788760736582557018786207138197924880398),(8,98967590600871),(9,1080962878159519856),(10,9150666050926625734753),(11,74960485203569018073767963),(12,460550267830307604527801688089),(13,14362787926),(14,794787731945728663275046109201),(15,74960485203601457626488863),(17,614085966415816501892018495552),(18,102266796138550),(19,1121515066619011186),(21,2039994),(22,103371643899066700337438802),(23,16913195123),(24,14429347855),(25,8782565635006407006921443971874822),(26,9335169526510873026674),(27,3800385093794521145366),(29,1121520565586559090),(30,138550948642846),(32,1040449722094084210),(33,238051851247676),(34,74962293155662418966347891),(35,12483534963),(36,909829389914701962),(38,4132543599405718667321),(39,9187428918740993122419),(41,2312449739784081361135499582128151),(44,6863008513227921547287),(48,126450682552335),(49,138550948839478),(50,1117019714067316767),(51,12483190862),(52,931042140052608011589479047229),(53,4464404830053416173606),(54,1040442575000002674),(55,118209714733110),(56,14362820694),(57,11437526317885521584153),(58,1657452763561164865),(59,1085470326144606353),(60,123323420671525002857349199),(61,279804675603069032757012480031),(62,9150296712868308394014),(63,1139543209359573106),(64,614090803521236674389132181591),(67,76170222400688170847559697),(69,106394622720056504598847546),(75,15975344274332178636848),(76,826974172819597133426425659462),(77,1042382087327481035551121268767),(78,61147003124512628422653508916955521058),(79,1042382087327481035551121268758),(80,11437526309087280939033),(81,12618117929805699014681),(82,75264635128894884081246356),(84,65289927304984464110731294),(86,7932964726946336424000),(87,849264348114804446113095409689),(90,12987624852547017867351),(91,76473708716141078648143987),(92,1657386792058101839),(94,9298276032862875959410),(95,6862796847897752903769),(96,2398324453952106733582),(97,123323420671536547930841167),(98,299615645461887276137289482254),(99,71780847373201256789206015135735013455),(100,119309226369078),(101,1035928528602734689),(102,36573216069578322816000014),(103,131951999451151),(104,2398324455051618361358),(105,31435871731116144759070751),(107,1080982120619196528),(116,1288059732078215175),(120,1040449172807925874),(121,1080969470195408960),(122,1035946122064060530),(124,4169428079254035685393),(126,38219666050003745045912666190123319310),(127,972895731106128019),(128,1823976541990764550),(134,1139547609419292786),(135,68008977255345157205909527),(136,1841990940500246534),(137,123709018022039),(139,74054676404203765445607560),(146,76473265818621481326051484),(148,37480390175749196260900892),(149,9335169526510940274803),(151,1787984033285242952),(152,15101255794),(153,5111783779848586090797310050295830),(156,6862882412438422282263),(157,76171514199764864320847987),(158,139102516559986),(159,1116998273187340319),(160,139104932790386),(161,68457675951880885720917222853313921058),(162,119311441739929),(163,1040448624394682482),(164,4612122915974116999197),(165,1139545409993547963),(166,465544497350229943294314907421360540803151),(167,827043686792081226203111088138),(170,127247965455200005283831830),(175,123616354697173141394128930),(176,8301998709604642701335),(178,594280736224077410239720448026),(179,100953866267494516076961823),(181,123709622001779),(185,130870389387847664329310239),(187,9335174016363585175666),(191,4464630027627306311705),(193,1080987609989521432),(200,3800466176182080233497),(202,9335133469124001595504),(205,30238918754318),(207,1360219033223643171),(208,127008022642802),(209,9298275986130812846194),(210,124804368777350),(211,103367622153040725921095702),(213,13577312604387052888081),(214,1657386792527724609),(215,1139547609486270578),(218,139104396042354),(220,1013396787844857884),(221,1544801199621603384),(222,23757471843),(229,123707273224246),(231,10847144912192706764806),(232,9335092956520376860786),(234,97024819964834275916177430),(235,9150296712869919252510),(236,126456052383911),(237,9150670508343744839794),(240,98968060395688),(241,9335169526511208710259),(243,2398346976348290105366),(244,4169432588350281678865),(245,130869909614858716412370958),(246,1135012671697158205),(247,9150449853955188408377),(248,792358098593033018742307438657),(252,465521978768795551508016021619),(254,139104395853993),(255,1139547609419481166),(259,14429339675),(260,1342104577746755594),(262,9150404799260976144438),(263,118210788769906),(264,76473708761179822157676700),(268,14228742344),(270,14497276018),(271,4612122915974116933661),(272,139104395567159),(273,15238852620565614968863),(274,626465666420376771214849835064),(275,16980394157),(276,123709487775768),(277,299615645240526346702414929947),(278,9298280541962477576307),(279,111062755410088),(280,2914878327861008392217),(281,508966138500620348),(282,138550948528144),(284,1117024664621293736),(285,2454453846526800978787399683727398),(286,292766963208503313),(301,1035883995830878224),(302,13758849181),(311,4169450602749730758716),(313,1360149214235279398),(315,7870322672226120327016601966919714),(318,8855274924974552252467),(321,11289920815357093109778),(322,1585335794821357645),(323,102816485367922),(324,37783396411922746649845816),(325,13758849163),(326,1117015867252736089),(327,837769598330101906),(328,819754100241612915),(329,11437373171306787553299),(333,1932106369059192911),(335,1116992773347090489),(336,9335169526510336524440),(337,1139547611097301070),(338,19647221536770239599165462),(339,127003996086386),(340,1085497266796888209),(341,123709555376273),(343,131955691233424),(345,1139543209359065115),(346,105565599809591),(347,9335174025160148033689),(348,127006881923186),(350,216195873938522126),(353,15680196381248796049439),(356,1116976275706552375),(357,1139547061341593715),(358,1932106369059225679),(359,103972048137830297382748184),(360,475423984420481293670821388302),(361,950359589014364275),(372,479138343840596640478417246265181223534617),(374,1139547610090487922),(376,106394327382964407104102454),(377,76473708761179823701377232),(378,2434136757675242939008448914014232),(379,5132063720829625268319692618194958),(380,9187564045975429071030),(381,15503908978),(382,124259243548786),(383,124259243802738),(384,6490997535815038750901561136660545),(385,1008924528057909362),(386,12618482758210296528918),(388,1116971880478400527),(397,9298276029016866521177),(400,1139534964834394226),(408,68457675951880885720917222854052151330),(411,1017931725769457778),(412,309521584144363424252579815479),(418,1342132616232787978),(419,103375628089502813068115986),(420,4169319980766807277599),(421,108208048433061136637419590),(423,9335169526507584569459),(428,139101174407282),(429,16912957541),(431,31133455808771750302711839),(443,127008022519922),(447,213864340357195),(449,1860030631871299615),(450,864770849491124248),(452,1121531011081502901),(453,1441290984817696816),(454,1751943688038268943),(455,14228750536),(456,247603725516224686323537100806),(458,2454456322406842444385121481343014),(459,119311441690777),(462,1116998272918601785),(463,968386083359498375),(465,436896997912944662),(468,123709622509772),(469,10588822941716185341966),(470,13208765039629923311654),(471,1040449725651321031),(475,139104396001466),(476,1035946125889290374),(477,15975330763531618607121),(479,1013416022721683479),(480,7302553929377092452842147573727270),(481,11437274089914821189654),(483,61146921975065661993044060364001869858),(484,1013416029499654160),(486,9298194926832661831741),(487,9335169510566478045299),(488,8486322015906839191567),(490,1121514518809747640),(491,118208037216370),(492,886458763679773548575596142614),(494,106394622747099001271402576),(496,4169432588351825379393),(500,181424519471114),(502,508942495779176462),(503,1013416031244697630),(505,972895730703474823),(508,1612415116274950179),(512,1044962122311057585),(513,139102651031666),(514,130568453148416927244681254),(516,1013428123927109746),(518,136903627317395),(519,124258572779658),(525,3210102802481504575502),(530,100954603655337670183878670),(531,1117016414861123641),(533,2373319253934111589753369781477410),(534,1747451636638908488),(535,1360130522537607185),(536,136904298930380),(538,1121523865665241272),(540,123709622419609),(544,1837523629186318408),(545,963870386419859479),(546,9298276032865023705202),(549,127004197142558),(552,14430134386),(554,86321931075600),(555,14161174642),(556,1139547610761756872),(557,136903762043084),(561,8523341620242357043314),(563,309521583406471141107037642808),(565,13758840947),(567,309519165997517732022256468002),(568,2312449739784081361135499582423074),(569,7748141471047520346126),(570,7626493056676983223126425174900808),(575,15089589791726120427526),(576,14942425704640249831496),(579,50180385232885341968700090921890496518),(593,14351814606019314769930),(594,1441218405574606903),(596,247605841542286926641138581510),(599,4169401058206027358264),(601,1121522765482598514),(603,626472924366146531271154008233),(606,4685796232327918672635962653196402),(610,911196410293036462894704099358),(611,136903761952921),(613,128108205777049),(614,36573585103549432558960657),(616,3579060207453001211929),(617,1121528812863619241),(618,9335174015815440072885),(625,3689614557359917850663),(626,1139547059395297395),(628,1010265462141132823406800633881),(632,846823530906563873359207784503),(633,96723363592961483934146590),(639,511841506800300719987525046715560516452374),(640,15504007282),(641,15436898419),(645,112163609067634),(646,1040450825297166450),(647,132506252411092),(648,98967590625448),(649,1035951623783383154),(651,100949475365900790123454481),(653,9150422813660022513722),(654,4237311745521495003116912528498490324432592930),(655,17530678889124769464139782),(658,34456525915544701768908806),(661,23878314304437908421132305),(662,129757875617906),(663,14027432106),(664,14430085234),(667,1080969474288787486),(668,4464359791307088150553),(674,1040442028130115750),(677,623991300118711864744724389910),(679,1117024664621465768),(680,2040001),(682,76473450461702601539272759),(684,8782565635006665274859172003045405),(685,130869909677918457983942687),(686,1121498023584948377),(689,3210102802481504575514),(692,5030592236878368783466428287647774),(693,8855446079355061403737),(694,134155586650226),(697,132505379938449),(700,1117027411990839411),(702,98967926169768),(703,96723363809152957745594416),(704,11437499269896189689875),(707,1135039060378615857),(711,131954280874033),(712,9335174030106943537182),(714,560846487607681651636061299331575784505378),(715,9335137968874331635766),(717,1085491219684548812),(718,1139540460714762354),(719,132507057684680),(721,118207701319704),(725,139104933027954),(726,1044962119358152818),(727,1121512317907263602),(728,7416487435122425118868),(729,136905641074802),(730,1103499570611110003),(731,1139547609352282265),(732,968386080339574898),(733,14295449714),(735,968390482211733654),(736,139104932954226),(737,131956428898385),(739,594280737921218397969548820502),(740,10588976081697648336921),(741,136904366006386),(742,139104060350578),(744,1139547061006008435),(745,9335137993613074735218),(746,16980516925),(749,6936866365004220860874691359342662),(750,127558852591730),(751,11807055750379109621815),(752,124259109585010),(753,76171514199764863649734771),(754,15201256659941667119159),(756,14362976371),(757,20267163662),(758,1040455772965273766),(764,1139547061341495411),(765,6863008513230136139799),(768,138551350943808),(772,792356585627828941553341571132),(779,10537295986),(786,3209985700643714883598),(787,4464580488031405129753),(788,1121530462801936498),(789,14315123789751604543522),(790,2312442300355490579888528234397714),(791,4206303523861793161222),(793,15089887040847405711394),(794,3449143),(795,138553901662310),(796,3514655),(797,8523233494260357783575),(799,96723400738696842635034702),(800,74961702688696026457104442),(801,3033037474736217297269997036726999103628779534),(802,1040449723906310258),(803,3481873),(804,1044962121505898610),(805,118761685311602),(807,1121528812594897041),(808,76473450286058919081254976),(811,75264524642103368145567896),(814,1139547610761625714),(815,1292595222442278960),(820,3547423),(821,14647165183078376472610),(822,14794739135668052885538),(824,217711624732730),(825,219910647988282),(826,3579082725451138383886),(827,3186983),(829,3186987),(832,14429667442),(833,292766964349485094),(834,132506721067057),(836,3481903),(838,4169432579003291844622),(839,3186995),(840,12618009843414642122777),(845,1035945574924869696),(846,8855274878243026100282),(848,3547447),(853,292766963208470545),(859,84122371096654),(860,1139534963089514610),(861,139104932561010),(864,224308694499386),(869,16912957555),(871,3187019),(877,2951834876848101343246),(878,3514703),(880,3187027),(883,9150593972441799458873),(884,3449175),(886,3514711),(889,3318105),(891,711649014735487006),(898,3252579),(900,1035908187906162790),(903,3383655),(905,1400676665629884454),(914,14430060658),(916,118210990121095),(918,1080944184179867760),(924,157782737469454),(927,1896081971361808440),(929,4169256925424154722342),(933,1585333595798208599),(934,67707852753721205614714937),(935,1441187618846343197),(936,1445717610041311280),(940,127558852329586),(942,3383631),(951,14430150810),(952,118761685434482),(954,3800421135786149404686),(955,11142698190821445124110),(960,9150449851753615007760),(969,16624574865262352122691598),(970,138550679855158),(987,16980222122),(991,1135033562417520711),(1011,864771402066083904),(1015,80273610948686),(1016,355807462856843286),(1020,2914918868503522131982),(1024,123617277192009961460531234),(1028,1135006073687965820),(1045,8265105217604838694970),(1059,864790096045736000),(1083,1139535512979595432),(1084,34155733428288628411514894),(1085,7084369466306188484638),(1089,277330306866150151540777033762),(1119,1639378441399271468),(1124,2941249),(1125,3383583),(1127,103366957998188231465033759),(1130,9150621011627119288416),(1132,3547457),(1133,2941215),(1134,2398328957551734112270),(1135,3449209),(1136,2914878330610928312345),(1138,3800421135787424473110),(1141,3383599),(1142,4464634536726975152184),(1143,36574175471427284128686105),(1144,4464634536726706651192),(1147,4169401060405050335254),(1148,4169401058206027079702),(1149,1116976274834137143),(1150,1288077325875011598),(1152,36573843430029008950460454),(1156,3579064711049407315990),(1157,12618117929806504124441),(1160,34155991682700714220847121),(1163,1360143716006101034),(1165,175929444278328),(1166,189172077151043598),(1171,124523824041332732282282032),(1172,11437526296992653131814),(1173,1080963972637270070),(1175,216195873938554894),(1176,216193674915266577),(1177,1288059732078305294),(1178,3800277004654282457102),(1179,100066161770511),(1180,139104396050640),(1183,216193674915266574),(1185,139104396001482),(1186,2398346971950243561486),(1189,3514721),(1190,2892097),(1191,176478126571600),(1192,3481935),(1193,2951834876849242325006),(1194,9150449851754554531870),(1198,3383607),(1199,4464634531777360658488),(1200,11843201539279130247199),(1201,2398324453952576495638),(1202,2810167),(1203,2914837795464362057750),(1205,2810143),(1206,3247018808625449877526),(1207,3383639),(1209,3209985700644520189978),(1212,3547439),(1214,9150666030035837517881),(1215,9150593984536427307062),(1222,292766964349452302),(1223,614090803521236679886690058296),(1227,8855148803290908991518),(1228,123155906297871),(1233,8486340029205837258813),(1234,74962256289173873105682497),(1235,13208413754460270542886),(1236,2398328957551734079502),(1238,9150670557827942449320),(1239,8486340030308973068315),(1241,299615645461855750389538013198),(1242,3481969),(1244,1080990361923018823),(1246,175926222979089),(1248,10335445067),(1249,837756402579759239),(1250,864792845160382608),(1251,12322934001327489499150),(1256,8486322015906839584791),(1258,13872496542762679066649),(1260,292766964349485070),(1262,1612345298024710199),(1265,8194341087530390353072911863169038),(1266,13872496541113814548536),(1267,139104396001450),(1269,1134992873239355453),(1270,10589570575541299847193),(1271,16980541681),(1273,4169450606597081743374),(1276,4169256924874063159318),(1278,13208332681419566997559),(1280,16980476085),(1281,16980082797),(1282,16979435581),(1284,1657386792527921217),(1286,139104932765884),(1287,131951059542065),(1289,1116998270905163831),(1291,3449191),(1293,1013412180471005208),(1311,1679514),(1313,1585320401323089945),(1315,136905573990569),(1316,118211594494102),(1317,819734300642762767),(1319,1080982122229792827),(1323,127007620407462),(1326,2066283061724846407694),(1327,1441220604597829661),(1334,3579064711049407315982),(1338,16980394189),(1339,15167996043),(1342,2066283061724846440470),(1346,3247018808627060531226),(1348,1585333595798102089),(1349,9298023790046486437952),(1356,1585329197751697487),(1362,1288077325875011610),(1365,1121523315976634537),(1368,13208337187767973437495),(1372,61151262410712380121186711337651281934),(1373,15237406969485557424159),(1374,1720525),(1379,4169319983513908494353),(1380,1121530461929537689),(1381,1135033558256771143),(1386,1121528814205984976),(1389,1504311682318065678),(1390,1441214007528054809),(1391,4464621029226359300152),(1392,72846488431799447537066040),(1393,4169319985712931749905),(1395,139101979893948),(1402,139102516641946),(1411,1012731670813146649329471389730),(1413,127243907144476693860114454),(1414,1013416031513165840),(1417,680011),(1418,16980517045),(1430,1085481872358776937),(1435,4169256924873257902105),(1438,16175087821),(1440,1585329197751664719),(1442,36573585126071831024336951),(1447,1532043),(1449,1504313881341321230),(1453,1302667),(1454,127008761258150),(1456,138550948642831),(1457,1585335794821431325),(1459,72846488039968137544212536),(1460,118211593429015),(1468,12618036865563303231567),(1469,1261643),(1476,1044962122311057576),(1478,9150666051479267508390),(1484,1044962122311344342),(1487,100949475365906288218857486),(1490,139104060186781),(1491,16980074669),(1492,139104932552885),(1494,16980222139),(1499,16979959965),(1502,1139547611097399465),(1503,9335137963375833579550),(1504,112713499369645),(1509,1441220608355999797),(1510,3210026235790281293849),(1512,15101263953),(1513,13097638680886774136866),(1514,6715299469142836846608),(1515,9298276032309361516649),(1516,124258371453066),(1517,123616834470152191827386402),(1522,138549068783646),(1531,1585333595798167632),(1534,1121523315305160857),(1535,684613669787197518),(1536,4169432588351825379376),(1548,1441220604597764125),(1553,14905419607257672720418),(1554,819754099772031030),(1555,132506319282349),(1560,1013415479945461784),(1565,86871082917903),(1568,138548666589208),(1570,972895730300936330),(1571,571996609764109550677863374870),(1575,1013396787307986972),(1580,1040455772025569414),(1583,1080966174814453809),(1585,11031603344631304355874),(1595,1035951071812124711),(1598,9039449580055466311736),(1600,16980541645),(1602,138554572750960),(1604,138551350526011),(1605,10604380175),(1606,12322888959833724805134),(1607,13577312602188029493265),(1608,3800425643785433899033),(1609,12617969311018801094687),(1610,837756402579128347),(1612,138553499009120),(1615,1400971),(1616,105563719991311),(1618,3209985700644520189966),(1620,7896044219949998620695),(1621,810742502202261534),(1622,1040455773099180166),(1624,74962256293718157952106630),(1636,65289927304997658451706002),(1640,1286283),(1642,13577348635934797389889),(1643,1085494518957547689),(1644,8892141388778314014750),(1647,1135039062660710570),(1648,1121528814205984944),(1651,1139547610761617589),(1654,945858186933665938),(1657,139104932790453),(1659,1116991675178483832),(1660,138550948593688),(1661,6715326496793754263686),(1662,124806650757288),(1663,31133049948876931300982798),(1669,13557522589),(1670,106393736979063258691002398),(1673,136903225057464),(1678,13208413754460270772262),(1679,1035914781552861214),(1680,138553968541726),(1683,98967590600782),(1684,126456051646503),(1687,9187564043226314096808),(1688,963870386016215063),(1691,8486186851288941322263),(1692,1035926881885814886),(1694,1117019163639873575),(1697,1504245711217672223),(1698,12322888959833657655327),(1699,11437373169657520111647),(1703,1121530462130839705),(1704,1139547609419391129),(1706,175929444278332),(1711,355810761391726614),(1712,157235464626198),(1715,292764764185214993),(1716,8855256872091256086551),(1718,131954281414705),(1729,11143175525098584375334),(1734,1589895470011703334),(1736,123617129618052973334986786),(1748,16174915754),(1752,9150404794861318774800),(1755,1139543212379472041),(1758,16980517052),(1761,105562780467215),(1763,1396207697464320050),(1766,1139543212379414673),(1767,11142698198518026551334),(1768,1121528814205984849),(1775,138553498427488),(1781,26296534905579585715617823),(1782,4612231005115496538168),(1788,113643491624268673533354039),(1790,13097638688034136662050),(1792,6825804267362915573825),(1794,105565599457344),(1795,138551351525440),(1799,931005871798895159290219675704),(1800,1139535513248047272),(1801,102265185058831),(1802,16912957518),(1809,111611772813446),(1810,127558852329543),(1815,508963937866752056),(1816,1116998272919207993),(1818,69520318997307479908810774),(1819,9298275991627162722397),(1829,138555109621880),(1831,16912375886),(1832,138552827338838),(1841,123157785501792),(1843,5608458783280471924752),(1845,102265185525790),(1846,102264246001680),(1848,102264782872600),(1850,9150548933144977547322),(1853,26599578120813522855338001),(1855,138554572169328),(1856,138555109081203),(1858,1135030814108516368),(1861,126456320385126),(1862,131953878524016),(1863,9150666047630171045977),(1864,136351925076083),(1865,9150593984536695742522),(1866,75264524538501884481355806),(1867,1720459),(1869,34155733486838173957087257),(1871,2066283055127776673814),(1872,139104395796656),(1873,1080950778497736734),(1876,1035927979517337616),(1877,1040450275608043655),(1879,1288072927828500505),(1881,1080990366620844071),(1882,8855473083354800594983),(1883,2398324453952576544793),(1886,72542633375177581198311462),(1887,2914837795464362057753),(1889,3800385094344746721305),(1890,4464467880447393914905),(1891,1121528814205796521),(1892,58034268863941053086089230),(1894,1117016410699268112),(1908,1504246261309030431),(1917,139101845553323),(1918,945799907514769422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568070 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2014c45105ed 0x22b409f80290eea 0x25400f882100ca 0x20540e58210820f) (w 0x177c2fd881b034e 0x7c403886630dd2 0x19409f88cb0d5e 0x6a618182f282d3)) (q (w 0x41c0b4809502b5 0xbca083c01f002e 0x1c20b4c4510806 0x5a60b481f18bf6) (w 0x18fc35788cb02b2 0x5c09f8065020e 0x124410e4107803e 0x5143ce41f59682))) (q (q (w 0x56406a80db0ee2 0x22440fa87030cd2 0x80e09884511166 0xa9441681f51069) (w 0x1abc37c830101aa 0x8de03782e10262 0xfac2ab85cd071d 0x56406a8a4909b6)) (q (w 0xcdc10182371196 0x262101c45100de 0x224405a83a3083e 0x284c6d8845d0316) (w 0xa9428b8563150a 0x20e44598821074e 0x7c03288a1115a 0x1be43328951020e)))) (q (q (q (w 0x2d600b81591196 0x12640d38b411151 0x205437382a4846f 0x62c3044241905a) (w 0x206c40e878500d2 0x1b0414c8bda80d3 0x25cc1be882f106a 0x1a417084a5054a)) (q (w 0x2d411b824113da 0x26d435786f907f2 0x232c46f86e9142e 0x17ec0ac86630cca) (w 0x5c032820300e2 0x1a6083813f003e 0x36c3b881450f19 0xb8441482a501aa))) (q (q (w 0xa9205ac45100de 0x2044414839d0bf6 0x21cc05a8071027e 0x4fc00f801700d2) (w 0x2d646c874e80d3 0x1dc4083c531072d 0x3b406d80710f3e 0x208c17082a501aa)) (q (w 0x7c034883b1176 0xb0a00bc13f002e 0x69c26f86eb07ca 0x10541f2814c803f) (w 0x198c33286e912a2 0x1204611837a80d3 0x2f2c0458a890c2a 0x1f8441786af0df2))))) (q (q (q (q (w 0x5363058c991072 0x25bc20a89c116f1 0x7c0a9814d0eba 0x20cc41c8c991d26) (w 0x1a0403887bf1052 0xc1200fc60b0232 0x239433183e50dd2 0x1efc41488331ac2)) (q (w 0x182c08c868100e2 0xfd402e8006829b 0x8d2003cc8d082a 0x1c36f83bb0316) (w 0x2c40a98ca901d6 0x1c43df801f029a 0x54430581190d02 0x20a441987e1105e))) (q (q (w 0x54470980fc803f 0x4c464c405d9072 0x7c414860b00ba 0x176032813f002e) (w 0x32645b0806902b5 0x20a4419883902a2 0xd1a07ec0710f7e 0x1b3c37083e90006)) (q (w 0x1fe464683f5085a 0x19944a886630dd2 0x127424a8b6102b2 0x20cc417815112da) (w 0x53630587bf1052 0x62c0f6823d0ecd 0x534654860b0302 0x7c02e807101fa)))) (q (q (q (w 0x5c30580651072 0x1a00fc151027e 0x181400f400781d6 0x4fc340401f802e) (w 0xce4476405d8232 0x20b474980fd9bda 0x33e20a6c0711072 0x137421f80190302)) (q (w 0xd1c23f86e48033 0x25746a387bf039a 0x46c2ac86af0dde 0x640f687a5094a) (w 0x17403880ed029a 0x4fc00b860b0232 0x19441988390fc2 0x6600f81ef1016))) (q (q (w 0x2ac248864b03b5 0xf5c31685f11c1e 0xd0430781c511be 0x29f433181ed067a) (w 0x182c0ac81e71d3e 0x20e43f0882f002e 0x640f7880b1066 0x176032801f027e)) (q (w 0x36c3b881070f0d 0x202c09f805d01aa 0x190427f405d803e 0xd040e288df0dd2) (w 0x79c74f866303da 0x5340768aa512e6 0x7bc00c805d00e2 0x182c41c88331016)))))) (q (q (q (q (q (w 0x1814032801f002e 0x17342874017802e 0x7e22881a88033 0x56c038869b00d1) (w 0x212442780950052 0x181442882b300ca 0x4fc00b8825107e 0x5c421815106e2)) (q (w 0x1c434d822a8053 0x17608c8681107e 0x5442288ca108e5 0x5c41f884b027e) (w 0x1264029890880d3 0x14c034807080a7 0xa442580f300ba 0x213c3f2813f107e))) (q (q (w 0x5c42180651092 0x2c5432882108053 0x1944128c89006a 0x14e014813f002e) (w 0x1e243b4849f1cf5 0x47c3d38181030a 0x37424f896c80bb 0x2b1c3b4818b0f12)) (q (w 0x4c4038869b00ba 0x144a02ec83f104a 0x172034c4511492 0xa4032884f027e) (w 0x5e00b80531096 0x15bc0fe85cd0ae5 0x186c2eb85728053 0xe3a029c56f1272)))) (q (q (q (w 0x17ac0f5405d8bae 0x97c1be40dd92f2 0x4fe34e8828820f 0x3a2083c2dd020d) (w 0x131c3c640918122 0x104c1d2812e81d3 0x19941f489510da2 0x5a097c15d10f2)) (q (w 0x28144f9414d8056 0x14a0a9c25713b2 0x15041c740538a76 0x7160428b0c8353) (w 0x9e413f8259001d 0x36f432381c104fa 0x199476285391cda 0x63c20b83810232))) (q (q (w 0x13ec05b815d1ce2 0x1b2c01887a5031a 0x20bc1b383bf008e 0x181c41488390fc2) (w 0x3c23583a8801f 0xb9c0e28ca4801f 0x20a40c6878702fe 0x3c03886071072)) (q (w 0x1912007c367004a 0x71600781c186ce 0xf9426f806d0091 0x61c27d84170822) (w 0x61c1538cec80db 0x1244649843f09ba 0x1994374895100da 0x54404a8d610cc6))))) (q (q (q (q (w 0x742036c07101da 0x1b470a81cd828e 0x1b60078367038a 0x1b403781cd00c5) (w 0x3e0158367001e 0x2dec6a1406d9cc6 0x111c1d741c58742 0xe5c0f3c489091a)) (q (w 0x181c3c3846b0407 0x35407680db00e2 0x10842aa8e6c8483 0x12212fc6cb027e) (w 0x139c1f2842d06fe 0x97c27b841109d6 0x232c4a886f91512 0x1e946b08e130cca))) (q (q (w 0x181c4178839008e 0x19c0a8806d0482 0xb1a033c63b0093 0x103a036c2470626) (w 0x2d74656838f0012 0x51c19b806d037e 0x11d2004c3670a02 0x4fc22f80c7165a)) (q (w 0x2d041fd8767082e 0x22c2668bf708f2 0x2a240e080711d26 0x244178839105a) (w 0x18d437486890df2 0x1994465866911be 0x14546b080950cc6 0x260338049001e)))) (q (q (q (w 0xd643f781d30021 0x1b65db861719a2 0x3a7c2e181890591 0x6fc0368c951212) (w 0x1c41c7849916ba 0x51c0da833714ea 0x21cc4338e150a02 0xd9c02480670012)) (q (w 0x26015800f02a2 0x164024c367004a 0x207202cc3670012 0x16403181b511f2) (w 0x2044007881512fe 0xd9c004804900de 0x16cc56440098056 0x1265ff8872801f))) (q (q (w 0x16618480851ccd 0x19e29e8cd70b59 0x1e4c0ab83130e71 0x19e280806680db) (w 0x14040a38b3d071d 0x94c12784a88117 0x392c0d38e14818f 0x245a0abc02b0c6e)) (q (w 0x67431740c7818e 0x70608c8138833b 0x21b437486f9046d 0x24d433188cb115a) (w 0x14a4389424191fa 0x34a4439819d058e 0x25404780cf10da 0x1a0403881510482))))))) (q (q (q (q (q (q (w 0x70418a81190056 0x181c0918121062e 0x222c4cc89348243 0xc5418b81c10242) (w 0x1e7a090c60702a2 0x2af42ab8397174a 0xee2091c4510e4a 0x1dc4091c1231386)) (q (w 0xd9c09c833708a2 0x35406d800902a2 0x181430380ed00e2 0x3acc0fa8d288273) (w 0x21b443480c68383 0x23c04480cf0626 0x31e03682c7012a 0x18d430381510382))) (q (q (w 0x1be433286890cc6 0x34a20e0c1591196 0x5440638d3d046e 0x1a2433186e90c6a) (w 0x56446586f90cca 0x31e01581c100e2 0x23c044827b0339 0x235403682c70a32)) (q (w 0x181c445888d18ee 0x198c31a8a17018e 0xd9c090813902b2 0x23e2063c02b0012) (w 0x1c44bf88110bf6 0x31c40a881d00de 0x31e1b386070056 0x7c2090c5470b3d)))) (q (q (q (w 0x24d209cc367040e 0x70631b806316c2 0x26bc3d1835f1929 0x1fc5d284fd0492) (w 0x1c40e0856f076e 0x240a88367040e 0x47c18a83170272 0x36c09141398c0e)) (q (w 0x1dc4037833708a2 0x240a883670d02 0x7c4303860501aa 0x1b2091c60706ce) (w 0x54431b8b610392 0x7c135807e8383 0x241b3806f0382 0x706063802b0c0e))) (q (q (w 0x98c708859d19f9 0x15bc1db807f04ce 0x704038815703e3 0x198c37486070012) (w 0x31c09c812302b2 0x26640b4806c8247 0x2e943d7811f18ee 0xd9c40a8c990ade)) (q (w 0xac303800902a2 0x1492036c123018e 0x23c16382c5052e 0x317a02ac0550392) (w 0xc409f868d0312 0x20e441a8529105a 0x2441981c90056 0x36c3c380ed00e2))))) (q (q (q (q (w 0x31e03683671016 0x384c4d983a1041d 0x1c40638829027e 0x20b40a880d501da) (w 0x72441a802b1072 0x1b441983671016 0x1540ae40c78012 0x15633486a102b2)) (q (w 0x11841fb805f025d 0x23dc47c891d10f2 0x31c414813f1c26 0x20d4416882f02a2) (w 0x20cc1b3880b0392 0x1b2a063c00900da 0xac091c5030256 0x8046d485b88257))) (q (q (w 0x56c3328689048e 0x4ac10381c91c26 0x3b406d80710f0e 0x24419815101aa) (w 0x1b406383671016 0x8240018282825f 0x18d433d868f058e 0xb6c17286630c56)) (q (w 0x259c6b0891d042a 0x4ac0e48e131abe 0x20bc0a88829025e 0x202c00488330fc2) (w 0x1b4015883906ce 0x31e1df806d818e 0x28a095c3671016 0x286c62f40a38376)))) (q (q (q (w 0x20a40e48d5f1d8a 0x202c01588390256 0x1b400483671066 0x4be0c6806c8257) (w 0xd9c063806f02c1 0x4c2063c15100da 0x4e6036812b0c0e 0xf2209fc18700d9)) (q (w 0x32544d78775010a 0x5440368009023e 0x1244f24085827e 0x21bc43688730592) (w 0x242c5898ae2827f 0x22a445687970ee6 0x1dd402c896c82a3 0x1ba40c78151074e))) (q (q (w 0x56433188df027e 0x4e40388085025e 0x181c063802b0012 0x1d9202cc06d0256) (w 0x47c1d38ac7031e 0x204403787a300e2 0x16440d881d0396 0x181c036800906ce)) (q (w 0x2409140598256 0x324208fc02b00b2 0x20cc41487871cea 0x48e038802b0012) (w 0x662b782a10031 0x48c04285c902b1 0x1efc67c806300e2 0x4c403880191c96)))))) (q (q (q (q (q (w 0x241b380c7031a 0x47c015805900da 0xe9c05c80988013 0x125c249841f1532) (w 0x1b622980fe80b3 0x2160fa8d8d066d 0x1c468f849908e1 0x1f243de8529010a)) (q (w 0x1f5422587d306ce 0x1f6204cc0091d46 0x1f4c0e480990056 0x243e680090896) (w 0xda40f8803c8133 0x2661b480990012 0x2641b480091cd5 0x2e61d384708133))) (q (q (w 0x28a063ce6b0895 0x4c4038849f1a3e 0x6343bf82e71cd6 0x1f643ea87d30a52) (w 0xac04c817b0012 0x3fe004803c8147 0x1ce03985290f31 0x2c5465586070069)) (q (w 0x5ec00487c30442 0x5ec07f80990146 0x24063802b0132 0x3fe0d28cb08147) (w 0x17f208fc547071d 0x1f0202ec54100ba 0x2641b3800906d2 0x2640bd80a28133)))) (q (q (q (w 0xd9c004809907de 0x17cc14d87448013 0x2415a40998a52 0x48e0048e048147) (w 0x7a473881711cd9 0x20d4414852911de 0x48c170882d1066 0x78c74880a30c0e)) (q (w 0x7bc11d88248247 0x20e429480090576 0x16400d412b8392 0x126405c412f83ea) (w 0x14a40e480851082 0x210c42580f3107e 0xaec00487e51092 0x245c1898742810b))) (q (q (w 0x23ac12b81c90256 0xf72095c91b0d5e 0x4ac436841f03ea 0x48c48d86b51296) (w 0x1ed405a87168273 0x13741d0812713ba 0xcdc081848f09fa 0x1cb441a82bb149e)) (q (w 0x259427840b58016 0x170c0b888a900e6 0x6c1d380b91202 0xb8439680bf016a) (w 0x3acc454800b0ff6 0x4e45ad886f0576 0x48c04282e10146 0x222c095888c80e7))))) (q (q (q (q (w 0x48c04282e100e6 0x1cc40978b4080e7 0xaec04b86df0e06 0x95c45688731072) (w 0x2244004884f1166 0x2fda039c12300e6 0xbca042c49916ce 0x173400f84510ae6)) (q (w 0x117c21640b58ade 0xa4c5bc874b071a 0x252c20c841d048a 0x2e44bc86a10dda) (w 0x27f424c87170e2a 0x1fc12480b50036 0x213c42181c9107e 0x20943f288451092))) (q (q (w 0x13f409182bb0012 0x2d2081c073076e 0x219a093c0730246 0x6c042888b13fa) (w 0x1ad4387894b024e 0xaec2ef82e10d5e 0x1cc1db84fd0ade 0x1c5c4fe41278206)) (q (w 0x2d4124801b012e 0x20e4456887300fe 0x48c15d8103024e 0x1ce03983b709fa) (w 0x1cc04bc0091c0d 0x48e0b681ec8207 0xaec00d882b01f9 0x2da44ee40fd85c2)))) (q (q (q (w 0x7244ae870f058a 0x30c1a0815e824f 0x1be4252837d1796 0x114427e81270d5e) (w 0x1f8441d80fd066e 0x1b2c08182e10576 0x1cc31b8e1506b6 0x7b40b682348187)) (q (w 0x49c35784a5137a 0x2419b845109fa 0x3f636582e10576 0x1abc232896f0bb5) (w 0xb842528b4512be 0x8d420c841d0246 0xc6c0438acb0172 0x181440380fd0036))) (q (q (w 0xd6c70a86370186 0x28c15d80090d96 0x1cc64c810300e6 0x2442039c0731c96) (w 0x1e840c28763132e 0x1f542948225066a 0xd42e98210810f 0x39ac3e48087076e)) (q (w 0x1f143e18073007a 0x5c3e982bb12aa 0x189c61840a38012 0x72429481310036) (w 0x24424884b1c0a 0x67468e40c38576 0x8402b80b3106a 0x1ac12282c50626)))))))) (q (q (q (q (q (q (q (w 0x257447581c9122e 0xb841be86af0e1e 0x246c46c84048043 0x1ae74680578a52) (w 0x1ac0108179141d 0x8606182e10392 0x2845e684e3085d 0x5d40bc87970ee6)) (q (w 0x6c4d188eb12ba 0x246c098816f0d5e 0x22544548e8b10da 0x30c17080211066) (w 0x8603980a30576 0x84035c16f0421 0x8605180730012 0x257405081310035))) (q (q (w 0x33e40f684a50d5e 0x25c0e4817502de 0x2401086cb0c6e 0x8605180730576) (w 0x1abc18988eb122d 0xcd43a78bcd04c2 0x109c3dc879d0ef2 0x5bc00d817502f2)) (q (w 0xaec4598e910262 0x1f64427883900e6 0x844568009002e 0x2840358e4a8143) (w 0x5c03980210fb2 0x12dc42340218012 0x86015802080d7 0x17fa039c34b0c51)))) (q (q (q (w 0x286263800f023e 0xaa2026c4930099 0x1db4050800f0ae2 0x4842cc40a38f1a) (w 0x212059c5730552 0x20a2061c5df129a 0x20e4417882d000a 0x2de0b180b681fb)) (q (w 0x6c73a80e1013d 0x3f40ba8e71016e 0x11c30186b10f4a 0x7bc41a891b0d96) (w 0x39ac15d8839104a 0x181c004802100ca 0x2de58a8846808f 0x112070c22103fa))) (q (q (w 0x1b2c00480210aaa 0x492022c0470c0e 0x8842b7816f162a 0x1943e18045008e) (w 0x181c36580090042 0x11e28e84f6808b 0x146c3c38483188d 0x10406a80f708c6)) (q (w 0x19422582bb0342 0x8402285010012 0x12bc41440f79072 0x20d441680f71d26) (w 0xaec004882503de 0x840228501076e 0x68402084bc81ef 0x371a020c50106ee))))) (q (q (q (q (w 0xe3c2b68b5d04ea 0x51c53a85bd0d42 0x3cc5a088f10e06 0x14041db884b107e) (w 0x10400d88430932 0x11400480650896 0x1dda07ec2bb0042 0x2d740df81711b86)) (q (w 0x51c53a8979071e 0x38c441f8b410e06 0x212c421849901fa 0x10400d8501076e) (w 0x8400480650896 0x1a0a07ec0450576 0x95c3a1830d0626 0xfec23281288207))) (q (q (w 0x13e43a5874f0be2 0x25744a586af0e7a 0x31f42b6411f8d3e 0x47c4948275061a) (w 0x40c44c888d1d1e 0xe3c1de8b5d037e 0xedc305814714ea 0x112c020801b0a02)) (q (w 0x84022800900ca 0x3f417080f70576 0x29d40df85ec81ef 0x20e415d8103028e) (w 0x11428083b71166 0x3f6004884f0042 0x9dc149838d0489 0x2d74475895d037e)))) (q (q (q (w 0x29d41ce838f0662 0x224412b80fd028e 0x213c40188a11166 0x6c28a80f71072) (w 0x24032844b0082 0x840228501076e 0x112c02081cd0576 0xaec010800900ca)) (q (w 0x12bc70a40f7808a 0xaec00d8499190a 0x10404b82e11932 0x194022844b0576) (w 0x392c00480f70042 0xa3c05e409781ee 0x14f422b8b890366 0x14040a3808b088a))) (q (q (w 0x1d5c023837a8117 0x25a023c6af0df2 0x8402280f70116 0x8e427d40978576) (w 0x2d741d981d30bba 0x68c1f5850d071e 0x111422b8b5b17b2 0x10404b81470116)) (q (w 0x24032844b01ee 0x11415d80210a02 0x6fc29387588043 0x1162638d508083) (w 0x176263805d0bfd 0x1962a18b991555 0x33cc50085750861 0x175c52b838e8117)))))) (q (q (q (q (q (w 0x10d452384fb03e6 0x8204bc5430862 0x5343e140218056 0x178c26d40bd8012) (w 0x3f62638d4e81ef 0x3892081c567078d 0xe84246411f837e 0x9bc2b385c08243)) (q (w 0x48c19786ba8247 0x1f343ea87c90247 0x116c32b41258f8a 0x15ec5de81f300ba) (w 0x148417c8d2f0802 0x5343e041298a76 0x84012412b8012 0x4e60c58762825f))) (q (q (w 0x1c209fc02100c5 0x4aa0a8c0bf0172 0x181c05e412b8042 0x91408f8412817b) (w 0x240a687c4823f 0x14a405f8c0082af 0x1f2420f87d9002a 0x2f9200ac7d30faa)) (q (w 0x112c12b8015024a 0x5343e187d50f9a 0x2405e812b02ae 0x4bc05ec36f002b) (w 0x496010806e817f 0x53600a80bf06de 0x2e409f812312fd 0x1f74408892b1036)))) (q (q (q (w 0x2fc0108009101a 0x541b7814d00e2 0x49408281a08173 0x41605c80bf002a) (w 0x84004836f1019 0xc3c1394123802a 0x23643ac8d55037e 0x249c381852711d6)) (q (w 0x25fc4108b4107c2 0x8440588111256 0x95c08280b9017e 0x2e601580bd0246) (w 0x8405c836f1039 0x2f440a4015802a 0x89200ac021002a 0x4fc0158821084e))) (q (q (w 0x1e8c19a881b0256 0x24406880b0396 0x2e600a8021103a 0x54c398830f0085) (w 0x1f40c58c8b098a 0x2f942948257010e 0x1f0c3e287c90faa 0x2400b87d90fa6)) (q (w 0x2e41b7802b002a 0x51c03781d08087 0x54010813f004a 0x5c06340158086) (w 0x10c00a836f0012 0xa42e940158056 0x54735803d076e 0x542012c009002e))))) (q (q (q (q (w 0x10840658e6b003e 0x1f043ec80150f9a 0x1f4c3e487bd0042 0x1f0c3b186050fb6) (w 0x6200fc009002e 0x7c0c08e6b0262 0x1f0c00a86050fb6 0x31c0048017004a)) (q (w 0x1f3200fc009002e 0x84401e40258316 0x2400b801f002a 0xac0048017018e) (w 0x7e14284e8802f 0xf600b836f025d 0xa41328a0119f9 0x1d9403f856f076e))) (q (q (w 0x25fc1d384710842 0x1f7400a806f00e2 0xf401088151022 0x18a014c02100c6) (w 0xa40e580150422 0xdbc01080091036 0x6d409f4009802e 0xdbc00a8009007a)) (q (w 0xc2c004c02b002e 0x5e1b28008802b 0x22010c2870011 0x82c004402986a2) (w 0xf609b80088057 0x22021c1350011 0xcb40044063825a 0x1f61ab800880e3)))) (q (q (q (w 0x2203fc0150411 0xdb4004408786d6 0x2f619280088173 0x2205fc3270011) (w 0xc7400440c78652 0x41618f80088197 0x22091c3550011 0xc8c004412586a6)) (q (w 0x4b65a780088257 0x19ca097c0150ce1 0x543604135802a 0x4fe5d68008826f) (w 0x220a3cba70011 0xc84004414d9752 0x54e673800882a3 0x220abc0151b05))) (q (q (w 0x2f0400441598d72 0x58600a851e82bf 0x2203bc0770011 0x342c00441638516) (w 0x5b600a84fe82d3 0x220a5c14b0011 0x54316416f90ee 0x5d6613800882e3)) (q (w 0x2ba0bcc2b70011 0x43c00440af802a 0x5ee00a8344821f 0xca0c3c25d0011) (w 0x6540044033802a 0x35e06b80088313 0x152004c1f90011 0x3bec0b44015802a))))))) (q (q (q (q (q (q (w 0x2b9c26d405580fa 0x126404c418d8b7e 0x1f243e987d912aa 0x233c43940998faa) (w 0x25fc24c87d9115a 0x2d02016c01b005a 0xf3c26f405980b2 0x1e8c60c8822831f)) (q (w 0xe720cac80d0396 0x1a846a380330122 0x12e43b8403381da 0x17420d2c0d50886) (w 0xe420ddc4dd089e 0x129445940918122 0xde20e0c81d1096 0xb8431241cd92c2))) (q (q (w 0x1abc2c6857e83c7 0x7a633288cb136a 0x328434d82d10f89 0x15e430f41ed8036) (w 0x34a0f7c0cb15ea 0x21445eb887505c2 0x39fc41187db115e 0xbc7408e510c06)) (q (w 0x90c48b83d083e3 0x7c20f9c25704e6 0x269a0f7c1ef002e 0x6c50b83970242) (w 0x36c07686870f12 0x72448e8dcf01aa 0x2124427880d1942 0xb4c26e41218f8a)))) (q (q (q (w 0x35540fcc32f00e2 0x81e0f988eb0d5e 0xd244ec87310139 0x208440889370ab6) (w 0x81c3ee88171036 0xe52103c2570c16 0x1f043ec887b0392 0x48412b82070fa6)) (q (w 0x81e0f780170f6e 0x23ac19786af0381 0x2c06782470012 0x7bc00b82071d66) (w 0xe8420f89b28383 0x62c1cb848d1086 0x259c3c4801b01aa 0x20340e48ebf01a6))) (q (q (w 0x16c36d40d38a52 0x388c423405f80be 0xe7c1cb806d0aca 0x1c41d081ed0246) (w 0x107c21f82d31366 0x38c40c5884308e6 0x7242948ebd01a6 0x213c4068ca1107e)) (q (w 0x5c3db87c51092 0x6aa103c50303de 0x1433f825b02f6 0x5844da88950202) (w 0x7240e380e300b6 0x26a446e86b31a52 0x182c170891b07da 0x1612b80c10332))))) (q (q (q (q (w 0x34f4080c1f91319 0x37aa0b0c257000a 0x8fc04a801b073a 0x7bc00b81610062) (w 0x58610382570382 0x105c49584fb1029 0x7ac29487310b1a 0x206c0648821126e)) (q (w 0x7040cc8161102e 0x15a0b0c20704ae 0x1f043ec887b0392 0x5c10381610fa6) (w 0xe5c1f98e2280af 0x1e640c4801b0aca 0x33c118800903c6 0x2c459884b10de))) (q (q (w 0x15c3ea881d1d66 0x7bc00b85030f6e 0x121a02bc01703e2 0x55a055c0090156) (w 0x12da0abc21718c6 0x1e240b0c01b0aba 0x328448e80db01da 0x15c100802b108e)) (q (w 0x21240e487c5147e 0x211a0e0c017101a 0x241c78123009e 0x131c206876f0912) (w 0x36c07687890036 0x71e4068a3f01aa 0x1c40f6812300d5 0x18d416382750b4e)))) (q (q (q (w 0x35844b3866305aa 0x7240e0883f038e 0x5c3e28849101a 0x1e32035ca3f00ae) (w 0x23f404a81ff099e 0xe3c16a84b70036 0x18e43578af51236 0x1a0c34588eb065e)) (q (w 0x28fc0e48917166e 0x474048412384ae 0x24bc16b833f0236 0xd243d9863913b2) (w 0x21b402a868b012a 0x48c3fb889503e6 0x804015851103ba 0x1ac12b8057002e))) (q (q (w 0x24229818c80ab 0x3b4197801b15ea 0x2649f898d01aa 0x2404a80e903fd) (w 0x2612b8a3f166e 0x95c1a482bf0579 0x29dc3844091812a 0x1dbc206838f0e52)) (q (w 0x3a651f85030036 0x17fc1c784cb18ed 0x85c16a8af50b2a 0x232c4a289a9065e) (w 0x24407488fd01da 0x3743cb8731098e 0x72404a88950182 0x15400481971a52)))))) (q (q (q (q (q (w 0x28fc02b85e7002e 0x3092004c06b04ae 0x17fc2a68055844e 0xb541978af5071e) (w 0x95c51f834913b2 0x53c20940919022 0x88c24686d50742 0x237435780d500b6)) (q (w 0xb5412b891b1352 0x16e3ee801b096e 0x2e7c6468bd11029 0x1b7c048805500b6) (w 0x32440889370ab6 0x243ee88171036 0x95c51f80570a06 0x13c26e400980d6))) (q (q (w 0x2bd456e838f0efe 0x32ac475832f0d5e 0x80401589170d06 0x1ac12b8a3f00ae) (w 0x243e087d30392 0x15612b8100809f 0x2b7402c80250efd 0x1b744a586af0e4e)) (q (w 0x95c48b868b11d6 0x169438789dc804b 0x72448d87430d5e 0x86c631817a8123) (w 0xcbc4bc80aa81d3 0x3a40d6826f0e62 0x1dfc0c587cd1d46 0x24416b82dd05be)))) (q (q (q (w 0x24c00d8d1f004a 0x1540188c8b011a 0x1f040e4804f0f92 0x243de87cf0fa6) (w 0x582004c06b04ae 0x8c448e879901da 0xac009886f019e 0x20743ea80570402)) (q (w 0x28fc00b884b1d66 0x131c52340258012 0x8c42af87990c32 0x94038886f0312) (w 0x140c51f800b0522 0x3acc40e87d500ae 0x2600b80091096 0x22bc43a80ed006d))) (q (q (w 0x180c41185870fb6 0xb02012c02f1ca2 0x9201bc27905ae 0x1882004c0170012) (w 0x964f3856f0196 0x23f433289510849 0x1562818024809f 0x394442881e31d01)) (q (w 0x15e3018055005e 0x15c04a802510e9 0x254a02bc6030a06 0xf9475084170492) (w 0x116410085111d8e 0x279c2b782a31286 0x1a1449f406b82ea 0x2024076804f0a92))))) (q (q (q (q (w 0x2cf4035802f1ca2 0x13e0e481750c06 0x13c04a82a310e9 0x2cf40e4801700ae) (w 0x208a027c5030c06 0x15e004860300aa 0x180c0278055115d 0x13c01287da809f)) (q (w 0x140c004860300ae 0x1e5c29381788013 0x6dc66f40259412 0x3f41168388809f) (w 0x38c2c04055898e 0x304398802480af 0x54c424856701ba 0x9645488950aa2))) (q (q (w 0x1abc47580050485 0x5c42482e11236 0x2c544548025115a 0x2122012c7d300c2) (w 0x36f44548257002e 0x964578029004a 0x39440768d5f10e9 0x2c54030c603005e)) (q (w 0x17943e2406b8392 0x80448b801711d6 0x1ac3ed8bbf13ce 0x213a035c603036e) (w 0xe5c6a8848d075a 0x1232049c84b0f12 0xa403882ad0b62 0x13543ce8397031e)))) (q (q (q (w 0x24c1be82d505c2 0x1abc00d876f071e 0x35406d80ed142e 0x24fc00b868711d6) (w 0x7240308a3f048a 0xe7426381fe8127 0x20fc59b878d1bd6 0x25400d801710de)) (q (w 0x18451f80930062 0x159c03a40618392 0x25543bf815302f2 0x5c3e283ed15ba) (w 0x91447586af0e4e 0x255203ac7d50392 0x347c3e28091029a 0x1d4018801b002e))) (q (q (w 0x1ac03087d50fb6 0x140c0048603004a 0x22ec02a8c4080c3 0x180c31281e305be) (w 0x21d202ac02f1ca2 0x180c4288055012a 0x15659e8017162a 0x3b410087f110e9)) (q (w 0x180c0178e51009e 0x62c0798842809f 0x34c03f8a1300be 0x534427883f0242) (w 0x94c127866b0cfa 0xa5442587e5108a 0x1ae00b8d6d147e 0xec401f80a707c5))))))))) (q (q (q (q (q (q (q (q (w 0x12fc02580510e5a 0x259c3cc80d50946 0x1dbc1c7886f0462 0x22cc4be81e30036) (w 0x2c315814d0a9e 0x94412587fb1132 0x76414a806b04ae 0x28fc01281c90366)) (q (w 0x163a01fc0171ada 0x13c00b803f012a 0x180c01281c900aa 0x9603085030012) (w 0xa400b8dbd0a6d 0x2403080250fb6 0x280c66a40258c06 0x2074014814d1042))) (q (q (w 0xfe40b80dd0e62 0x180c4118017101a 0x95c00b880c8097 0x2c5440e89370096) (w 0x9440d87c11046 0x11f2004c0090c06 0x2b2c23e402587b2 0x18d437482c70b4e)) (q (w 0x3b40e48aa50cc6 0x394445787db1046 0x2408c8603005e 0x15bc09586208097) (w 0x40c2af404f93ce 0x80400282d7067e 0x7cc48d8d5504ae 0x26d445488490f66)))) (q (q (q (w 0x232c35786650d12 0x11f412b89b8800b 0x1e4c12285a703da 0x18c0cd80050392) (w 0x140c025804f002e 0x1a2433186e901da 0x46400d8aa50cca 0x15c24340558012)) (q (w 0x355412b8107006e 0x328469488690fda 0x15404a808f019e 0x232c31a86890d5e) (w 0x6c55286630cca 0x12c02780170232 0x350a01bc5030012 0x116c0ff84850742))) (q (q (w 0x3541cb848a80ab 0x25f41188e9f0f32 0xe7c50940579096 0x95c42787e701a6) (w 0x163c6a183a100ae 0x15941f284d900aa 0x9141238d6d0402 0x25442f580050392)) (q (w 0xc40ad86650d12 0x18c08c8a75006e 0x13c00b803d0086 0x1628180090096) (w 0x41c13981571aa9 0x4e43e6403784ae 0x6a02acb9f01f2 0x29d41c780550e52))))) (q (q (q (q (w 0xcbc36e8a0d0efe 0x2634345895505be 0x1f240e4824507da 0x1d4202ac7c504ae) (w 0x95c139803701d2 0x252c3938058806f 0x1a2c47580578dba 0x62c3e68ea3006e)) (q (w 0xb7416f82d70efe 0x23400d8d1f0122 0x1f2402a80311916 0xf402786f70faa) (w 0x72400b87c50086 0x143de87cf0fa6 0x1602580090a06 0x16a01bc503009d))) (q (q (w 0x208461283e51a8a 0x204404e82270aca 0x80435787b71aaa 0x237446586df0e62) (w 0x56c0f5892f007e 0x205c3ee860b0a06 0x207412b881b0192 0xdc00b880d126e)) (q (w 0x46402580050f82 0x67c3f240058012 0x105c56d40098332 0x149c0df89390a46) (w 0x79c06a8b0b058a 0x105c5a984da806f 0x143c4f784fb08da 0xdc3e580850f9a)))) (q (q (q (w 0x15bc3e485f90596 0x1d744ae86b10b22 0x177c35a894b0d5e 0x5c3e28221177e) (w 0x32ac66c8db6806f 0x1f2401b8c3b162a 0x5c110859112aa 0xea46864037800a)) (q (w 0x3a5c054403d8922 0x149c291848309ba 0xf40f380d51616 0x246c35a894b0d62) (w 0x343201ec0170f8a 0x2fda01fc4910872 0x159c2e840439d46 0x1d8c15781ab0097))) (q (q (w 0x1f5401f818b09f6 0x5fc4fc403f8f92 0xfc027c77f0886 0xf43e580430f9a) (w 0x252c12182010f6e 0x1ad40df88eb136a 0x246c1f686af0d66 0x1f5412b89550fb2)) (q (w 0x1400b87c5006e 0x25c655403d8f92 0x47a01fc08b028e 0x1abc29388eb0eba) (w 0x15612b891b1c5e 0xb5416f805d0efd 0x1f34751805500b3 0x1f2401e813f007e)))))) (q (q (q (q (q (w 0x5c3e280370faa 0x62c027403d800a 0x1ad44a580430f9a 0x1f144aa87d91236) (w 0x5c01887cb1916 0x10e01e80370faa 0x5343bf8bfd1955 0x12bc248849b028e)) (q (w 0x266402c80170f8a 0x1f2c2f48043007e 0x5c3e287c90062 0xf401b87d5000a) (w 0x17e416581e6806f 0x36f40148cf6807b 0x177c1c582491b6e 0x57401fc8cb0d5e))) (q (q (w 0x15bc110803d01aa 0x13e2ea83788087 0x10c00d803f11f9 0x158201fc56f0442) (w 0x27ba021c3f1193e 0x8c2cd86210296 0x17e400b803d015a 0x2da011c56f0086)) (q (w 0x38202cc0171b6e 0x15841f28411082e 0x16412482430402 0x23f4332868912a2) (w 0xfc41f80230036 0x88401b8005002e 0x373469340238ade 0x2546458dbd0052)))) (q (q (q (w 0x88401b80050046 0xe3c065852e8047 0x27142eb8dbd1a26 0x338456a80530c36) (w 0x5c110856f0046 0x28fc1014023800a 0x198c2de873e8053 0x3aac0ad86230922)) (q (w 0x1edc39681190256 0x80c2ba8163147e 0x80a01fc7990016 0x8042d180538f6e) (w 0xfc02a8349083e 0x220a01fc0d501b6 0x237c58585f10796 0x198c12b85a104f2))) (q (q (w 0x5740cd89a914ba 0x14a01fc515007e 0x26a4100879d01aa 0x22cc12b83490182) (w 0x3a41e3403f807e 0xaf44a28051042e 0x3aac03680d501fe 0x1cc409f83970406)) (q (w 0x95c40188a103d6 0xb8416e82d711f6 0x5c28a803f12fa 0x46406a8028807f) (w 0x30446e8ec90f1a 0x5c01f858f073a 0xa600280370046 0x17c42f7849d1105))))) (q (q (q (q (w 0x246c2d082791166 0x237c0768ca51352 0x23f446586af0cc6 0x85c50183c6807f) (w 0x95c6aa82bd065e 0xfc4be82e105ae 0x199446589b50d5e 0x6c07688fd0336)) (q (w 0x1400b85150052 0x1392014c023006e 0x1e2410183930732 0x14e00b80d501b6) (w 0x6fc293858502cd 0x110202ac9671616 0x21e454484a107ee 0x62c42188f711f2))) (q (q (w 0x93c02a8a131b22 0x212c42287e51ada 0x25443318017109e 0x57446586f90cca) (w 0x33ec089884280ab 0x71420b841f03ce 0x148c08f8491076a 0x2c2c2d085270be2)) (q (w 0x198c46f801714ba 0x57433289510d12 0x8043db893f037e 0x1660028037057a) (w 0x284c101812d0159 0xaf410087b700b2 0x20fc01b805300aa 0xa442780231096)))) (q (q (q (w 0xe12029c005002e 0x32940b6817f0932 0x198c37488df01da 0x3cc5fb405591fa) (w 0x62c509805480b3 0x213c4258d6d049e 0x1da420b864280ab 0x1e24248818b09f6)) (q (w 0x168413c817f0be2 0x198c46f8845194a 0x16e47e86650c8e 0x108c157804b0b15) (w 0x62c0b5878109f6 0xaf449f805b1426 0x1be402c884300aa 0x199446583ab136a))) (q (q (w 0x14c00d80ed11fa 0xa441f884b109e 0xa60118037002e 0x27c02484990d6d) (w 0xdf400d86b101da 0x163c439839d0062 0xa404a8ca11916 0xa60118037002e)) (q (w 0x4c39685770085 0x2c2db8bfd1d56 0x111c0d485228087 0x42466483b50072) (w 0x116c0f3800b0086 0x1740a185a28017 0x2b7415e82d5042e 0x2c12b891b1aaa))))))) (q (q (q (q (q (q (w 0x5740cd88cb0d5e 0x116c0ff81e701aa 0xdc00b8515027e 0xa400285e70046) (w 0x2ff40a380128017 0x15aa009c4c7008a 0x324c50684910556 0x34447085a7065e)) (q (w 0x163c12b80130f32 0x17a400d80171ada 0x150421a87908027 0x1e343cc838f0b2a) (w 0xcbc10b805d141a 0xdf41bd82bd05aa 0x1abc2f480130182 0x199446586e9136a))) (q (q (w 0x3b447e819b0cc6 0xdc28a800b0036 0x1401485e70046 0x25c0a388468017) (w 0x4e00b88430116 0x8bc1c78c450a89 0x120c0a6812d028e 0x21e423983e5088e)) (q (w 0x116c0f380d50026 0x2ff41174039827e 0xf943c4814d028e 0x23e443c84d10922) (w 0x3b42f4801301e6 0x20fc42580390036 0xdc00280170016 0x2aea005c0290046)))) (q (q (q (w 0x2b744fc86af0b4e 0x124426380ed0f1a 0xc40ff85e90036 0x2c04a8ca1019e) (w 0xdc00b80230052 0x17fc50681a88017 0x26a44a282d5065e 0x4fc0f380d50027)) (q (w 0x5c40682570192 0x2ff40a38c248047 0x4fc0a680131a62 0x203406482570046) (w 0x5bc3104013802e 0x20742b78129177a 0x1f0406489370026 0x1fa009c0050016))) (q (q (w 0x18ac07f867b00a2 0xbac10b8eab00da 0x251415e81df053e 0x79c06a8d5f1352) (w 0x1fa011c257027e 0x19dc33d81cf0002 0x77c17582170c56 0x357c4d48945057a)) (q (w 0x13ec15785d08003 0x62c3b281ab0ace 0x469882f1102a 0x1c0c39880230036) (w 0x145440e825703d6 0x203440b87dd0192 0x8e4088821002e 0x9241a781051b79))))) (q (q (q (q (w 0x35401e40018002 0x2014c5150002 0x36dc2cb40018a2a 0x6ec2da89ee8063) (w 0x15bc46e811909ba 0x105c0fe8596806f 0x7ec08b403997ee 0x2c542878c2513de)) (q (w 0x924064803705aa 0x51c00d8039102a 0x9240f587031042 0x406a8d310062) (w 0x24dc01181470052 0x205c3ee87c11022 0x20840028017101a 0x2142000c00b0026))) (q (q (w 0x17a005c603002e 0x1c8407488bf07fa 0xb5c10b866b078e 0x161c48d8d550486) (w 0x1a2435788a510ea 0xeac3018e7f136a 0x23f40cd86651196 0x6a009c37301da)) (q (w 0x179c0058013005e 0xc6c5a040138a2a 0x2ae2011c8751bbe 0x8c74282590846) (w 0x254437c885110ea 0x232c3018e7f136a 0x6c07688fd0cca 0x140008013005e)))) (q (q (q (w 0x2214170803e8047 0x180c0178e81100e 0x1428a80130046 0x140008d210002) (w 0x155c6e884108027 0x21d409980f707ca 0x23f433289510c06 0xbc00d813b01da)) (q (w 0x2a011c0170c02 0x9e4441400b8002 0x32944d48b0b093a 0x198c74082e10136) (w 0x6c07688fd0336 0x8c2c18515005e 0x4c00080050016 0x2e00080051a42))) (q (q (w 0x2c00080951c9d 0x1600080051a42 0x1e8a005c493008d 0x2a6427683e502d2) (w 0x4e38186df138e 0x21c00080050f29 0x160c289ea8003 0x92c12882e9160d)) (q (w 0x1abc37c8023803e 0x35844b581a68053 0x2c41d38006805f 0xc60c283cc800f) (w 0xae015812500e1 0x34a2000c0b90001 0x1a0c35a8c77059a 0x1e3201bc2571aaa)))))) (q (q (q (q (q (w 0x9201ecd290786 0x1f40c9403f874e 0x10c00086ba8087 0x10c64084308087) (w 0x10e00085ab0282 0x422022c0010d01 0x11e28081a105fa 0x11c67d84510771)) (q (w 0x21b2022c0450002 0x6f409387d30446 0x1bc09781370e0a 0x23ac004800108a2) (w 0x263c12b891b0d5e 0x406b804506ee 0x260218e310c16 0x19a4019893702b9))) (q (q (w 0x6fc1d0847b0dde 0x140422580f118b2 0x1892019c01b0002 0x1f54067881d1d66) (w 0x263c04089a5095e 0x17cc43940459c62 0x25bc334873d1ac2 0x149c1d0847b0dde)) (q (w 0x340e987590572 0x112c0198159044e 0x110c14680450a02 0x38c400080090036) (w 0x405a40098086 0x1161bb8046801b 0x2122006c001001a 0x210c41f87890322)))) (q (q (q (w 0x1abc02740478f8a 0x6d2025cd611196 0x2bc348404f8002 0x1f343e08d1f0fb2) (w 0x2b82028c60b0efe 0x1db443985cd0ae6 0x11c0288d670096 0x6c221828d009e)) (q (w 0x4004856f001a 0x742004c0431c62 0x428081510262 0x20fc7618848801b) (w 0x2cda023c7c5101a 0x4c2025ceaf1a52 0x1e22027c0090002 0x3ad44d44047808e))) (q (q (w 0x124106809512ce 0x25401e404983ae 0x1abc4d4895d126e 0x78a01ec91b04ae) (w 0x33c459881d1d66 0x2b7c3ec4051807a 0x12402887d50fa6 0x110c00c8e31008e)) (q (w 0x24006804f0036 0x2604380430002 0xa744da81030a59 0x19940cb8201042e) (w 0x35846af82bd128a 0x95c28a8001012a 0x1e3416f88108033 0x35840aa86628087))))) (q (q (q (q (w 0x112c406883f109e 0x150410c40498002 0xee03285ad0076 0x13e00085010b96) (w 0x95c45981551039 0x2546b089a90cc6 0x75448d40518002 0x144437881110e6)) (q (w 0x126000844b0092 0x14fc2f0802103c1 0x2cf40338649071e 0x13c718804902ea) (w 0x428080450886 0x31dc00988228043 0x236404a83ed1a6e 0x12c40840459236))) (q (q (w 0x1abc46580450f1a 0x1f3201ec03d1236 0x252c01e87c903ea 0x24023891b0d6a) (w 0xf600080d70042 0x3a6c54580630d01 0x210c406883f0f12 0x11600080d70f8a)) (q (w 0x232c63b86f903e9 0x12e0008d611abe 0x11443b884730e99 0x95c000804b01aa) (w 0x10c00080d7012a 0x1dfc16f87c08097 0xf4022804b009f 0x7a01ec0210012)))) (q (q (q (w 0x247437c82150c66 0x36c0e488cb1c6a 0x11c49982e305b2 0x1e244288ca11092) (w 0x2114421880d107e 0x22ba022c7c50fca 0x7243cb88950046 0x2544d4896718ee)) (q (w 0x358446586f90d5e 0x1e1401188228097 0x17ac0258817102a 0x232c34486af0df2) (w 0x2544d48d610cca 0x18c0a4877c8047 0x1e7c3b886810922 0x35400080db0f22))) (q (q (w 0x12e011800100de 0x92412a80b30ec9 0x1c7c4ea83c080a3 0xde4400860f0e1a) (w 0x94438b87470d5e 0xb1475b801512ba 0x34a4436887501b6 0x1fb4433878d1022)) (q (w 0x160c000804b10d2 0xb144ae80288097 0x13f417f405392c6 0xb042288275024e) (w 0x1ef4000802912ba 0xa60e487db0f9e 0x91400f808d0221 0x1abc35a88eb1296)))))))) (q (q (q (q (w 0x36406f802906fa 0x1f4c3ed81c900a6 0x1dfc3e487cd0f82 0x7e02587bd0f9e) (w 0xf541008da9071d 0x1e5c0e48451123a 0x1bc16a800105be 0xa604a829f0002)) (q (w 0x1a042df80c71b51 0xa406a804b88a2 0x10c259804f0002 0x401e801f053e) (w 0x7e0048021008a 0x73438186151485 0x34a44368875002a 0x8c433878d1022))) (q (q (w 0x72402940238002 0x1f343e087d30fb6 0x1ef43e7877f0f92 0xfc3cb40238046) (w 0x285c374863505be 0x1e140c8881a8053 0x35843318029102a 0x110c0118043009e)) (q (w 0x24022801f0036 0xc03f401f8042 0x19ac163867d02e2 0x198c48e82150c6a) (w 0xb6475781c91c6a 0x212402382e3021e 0x203441f87891942 0x43e287e5108a)))) (q (q (w 0x72c52f87a28007 0xc475440239046 0xde401189670392 0x35846b388cb0d5e) (w 0x43c0378d308047 0xde2011c0010046 0x25743b686af000a 0x34a408782c51ace)) (q (w 0xc00480231022 0x313a002c021003e 0x25743b186af14be 0x1f6c4b182c504aa) (w 0x47 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,69521536527465541461540928),(2,7084369466308268851231),(3,6774579849564802025256273381089294),(4,139101107110040),(5,37635061093974723831717571074884807135890411806754),(6,16980435169),(7,1121513417552896114),(8,98967590600871),(9,1069635204679556001657189220366),(10,15975393834818532007958),(11,193),(12,571964570093754106645510873110),(13,14362787926),(14,794787731945728663275046109201),(15,1008911881862365336),(16,1040437079253958808),(17,41875245800594371147347270250291994646),(18,7261949482789720653150695157325846),(19,1121515066619011186),(20,8539463941497815758053089005199382),(21,97868145991834),(22,6937198172229856566662895749570642),(23,36573806509518714615095318),(25,5030609574688379829674889622257686),(26,9335169526510873026674),(27,569520124632297145857447788586),(28,7140034650989762412958432333848630),(29,75264155684703897696780402),(31,886468442723354571917809344534),(32,127001244278823),(33,819738700300165177),(36,614090803557986047348877754390),(37,1085485721924583538),(38,33853797202363193859080249),(39,6715326495138647580702),(40,75264524556517375052529713),(43,129672494779749104909738063),(49,1286299),(51,1085494517279670386),(52,1035951623782973554),(54,118761685459091),(55,118209714733110),(57,886440332763587273046881001542),(59,132502762266769),(60,123323420671525002857349199),(61,279804675603069032757012480031),(66,871582634144947686614732644408),(67,183),(76,5030631862444790244978352022282270),(80,9187564028380088311922),(81,616566984133945673644469583888),(82,75264635128894884081246356),(92,159),(94,1466539),(95,1466523),(97,5132046388153896076777111945674807),(98,299615645461887276137289482254),(99,1400987),(101,1548459),(102,36573216069578322816000014),(103,131951999451151),(116,32946918167524209728962570),(122,1035946122064060530),(124,4169428079254035685393),(127,9150666051473898553478),(134,1139547609419292786),(136,1841990940500246534),(152,15101255794),(154,26844561522),(158,139102516559986),(162,119311441739929),(163,2072749),(172,139103388999794),(175,13758972077),(178,594280736224077410239720448026),(183,139103456174248),(184,282280554021248159845097685010),(185,130870389387847664329310239),(187,9335174016363585175666),(193,1080987609989521432),(195,1679517),(202,96723363741598965079392304),(205,30238918754318),(206,513464784553852934),(209,9298275986130812846194),(210,75263934125585839225192471),(215,1139547609486270578),(220,1013396787844857884),(222,23757471843),(229,123707273224246),(230,26296534923594534450675743),(237,9150670508343744839794),(241,36573216069575572896079886),(244,710653753731745931708030648368),(246,69521130699095919850831936),(270,14497276018),(271,4612122915974116933661),(275,16980394157),(276,123709487775768),(277,299615645240526346702414929947),(281,508966138500620348),(286,292766963208503313),(324,37783396411922746649845816),(335,1116992773347090489),(340,1085497266796888209),(359,103972048137830297382748184),(374,1139547610090487922),(378,2434136757675242939008448914014232),(381,15503908978),(449,1860030631871299615),(455,14228750536),(462,1116998272918601785),(465,436896997912944662),(469,10588822941716185341966),(477,15975330763531618607121),(486,9298194926832661831741),(516,1013428123927109746),(525,3210102802481504575502),(533,2373319253934111589753369781477410),(545,963870386419859479),(546,9298276032865023705202),(549,127004197142558),(552,14430134386),(554,86321931075600),(555,14161174642),(563,309521583406471141107037642808),(567,309519165997517732022256468002),(569,7748141471047520346126),(576,14942425704640249831496),(611,136903761952921),(617,1121528812863619241),(633,96723363592961483934146590),(640,15504007282),(645,112163609067634),(661,23878314304437908421132305),(677,623991300118711864744724389910),(685,130869909677918457983942687),(692,5030592236878368783466428287647774),(697,132505379938449),(702,98967926169768),(727,1121512317907263602),(729,136905641074802),(733,14295449714),(737,131956428898385),(739,594280737921218397969548820502),(741,136904366006386),(742,139104060350578),(750,127558852591730),(752,124259109585010),(786,3209985700643714883598),(793,15089887040847405711394),(794,3449143),(805,118761685311602),(807,1121528812594897041),(814,1139547610761625714),(815,1292595222442278960),(820,3547423),(822,14794739135668052885538),(826,3579082725451138383886),(836,3481903),(838,4169432579003291844622),(845,1035945574924869696),(853,292766963208470545),(883,9150593972441799458873),(884,3449175),(889,3318105),(903,3383655),(933,1585333595798208599),(942,3383631),(955,11142698190821445124110),(1124,2941249),(1125,3383583),(1133,2941215),(1135,3449209),(1147,4169401060405050335254),(1148,4169401058206027079702),(1150,1288077325875011598),(1165,175929444278328),(1166,189172077151043598),(1173,1080963972637270070),(1176,216193674915266577),(1179,100066161770511),(1183,216193674915266574),(1186,2398346971950243561486),(1191,176478126571600),(1194,9150449851754554531870),(1198,3383607),(1203,2914837795464362057750),(1214,9150666030035837517881),(1215,9150593984536427307062),(1222,292766964349452302),(1228,123155906297871),(1236,2398328957551734079502),(1238,9150670557827942449320),(1242,3481969),(1244,1080990361923018823),(1256,8486322015906839584791),(1260,292766964349485070),(1262,1612345298024710199),(1265,8194341087530390353072911863169038),(1269,1134992873239355453),(1278,13208332681419566997559),(1291,3449191),(1317,819734300642762767),(1327,1441220604597829661),(1334,3579064711049407315982),(1338,16980394189),(1348,1585333595798102089),(1349,9298023790046486437952),(1368,13208337187767973437495),(1381,1135033558256771143),(1392,72846488431799447537066040),(1438,16175087821),(1454,127008761258150),(1457,1585335794821431325),(1478,9150666051479267508390),(1513,13097638680886774136866),(1514,6715299469142836846608),(1553,14905419607257672720418),(1554,819754099772031030),(1595,1035951071812124711),(1605,10604380175),(1607,13577312602188029493265),(1616,105563719991311),(1621,810742502202261534),(1644,8892141388778314014750),(1647,1135039062660710570),(1662,124806650757288),(1663,31133049948876931300982798),(1679,1035914781552861214),(1684,126456051646503),(1692,1035926881885814886),(1694,1117019163639873575),(1706,175929444278332),(1711,355810761391726614),(1712,157235464626198),(1715,292764764185214993),(1716,8855256872091256086551),(1718,131954281414705),(1748,16174915754),(1758,16980517052),(1781,26296534905579585715617823),(1782,4612231005115496538168),(1788,113643491624268673533354039),(1790,13097638688034136662050),(1792,6825804267362915573825),(1818,69520318997307479908810774),(1819,9298275991627162722397),(1866,75264524538501884481355806),(1867,1720459),(1873,1080950778497736734),(1876,1035927979517337616),(1881,1080990366620844071),(1886,72542633375177581198311462),(1891,1121528814205796521),(1894,1117016410699268112),(1908,1504246261309030431),(1918,945799907514769422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568070 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x8c06a80690885 0x1dfc3e087d30392 0xc0048001000a 0x1e3a002c021003e) (w 0x8e16f80290452 0x14421b84c309f5 0x95c12a881d17aa 0x232c3578023032a)) (q (w 0x69414f8d610cc6 0x10c004829f0002 0x7c0108003000a 0x840018005009e) (w 0x672001c087003e 0x2e40014005811a 0x1f3406187d88007 0x4f2004c56f0f82))) (q (q (w 0x41c7850b017e 0xe00b8002803f 0x400184c10439 0x21c2e5803b0043) (w 0xbea011c0010a02 0x126471b40298002 0x1b9c1ce88f911ee 0x4225804912fa)) (q (w 0x16ec05f85e08063 0x126400c884e8077 0xcc4be86e7073a 0x6c000844b0092) (w 0x24ac1158a6c8067 0x25fc40e89371022 0xcc07688151042 0x7dc0e985dd0742)))) (q (q (q (w 0x56400f8b5d0022 0x1404225822714ea 0x46014801b0002 0x25fc40e8257043d) (w 0x20343d188151046 0x112c008803101da 0x7e014801b0002 0xec59e8067071d)) (q (w 0x35a2018c0010a02 0x35b42e1893f0d1a 0x6fc293817d1916 0xe3c1d98b5d0bba) (w 0x137c1f883eb01fe 0x7c222806308ae 0x6c01d80310022 0x112c28080230052))) (q (q (w 0x460018001010e 0x5dc0b785770cb9 0xc0008027021a 0xc00082ed035e) (w 0x13cc46489dc803f 0x3b44e88d1f0faa 0x223412b893e8067 0x1f344218c771332)) (q (w 0x20fc54588f68077 0x26a404a8d28807b 0x236c4ee40439bd6 0x33c4dc88a911fa) (w 0x87c43a40458faa 0xf447c82570f56 0x107c4f58d54808f 0x95c46581e90d5e))))) (q (q (q (q (w 0x27ac2378232809f 0x13c6b087ed10ea 0xb7416b85ff0a4e 0x125c249804305aa) (w 0xf601e804704ae 0x13cc75184ed129d 0xf601e87db0f42 0x24fc0de82d71bf9)) (q (w 0x3acc44c80450c4a 0x1f5442580cf0ff6 0xf6000803b007a 0x67412b808d19fd) (w 0x1f343ea87c91d46 0x39c07780330f8a 0xce00080ed13a2 0x4642e3804702c9))) (q (q (w 0x124426383eb09be 0xc019803b007a 0x4400f80210036 0x2044276807a8067) (w 0x1e8c40a8823103a 0x1f043ee8817101a 0x11ca019c01f0066 0x328441f81ed087e)) (q (w 0x358420f865e807b 0x184c0748036808f 0x22439885890c22 0x1fb443a893f002a) (w 0x11c694886d10d2 0xb7416b85ff0a4e 0xf412b804305aa 0x4400d801f0002)))) (q (q (q (w 0x1c543878056806f 0x17fc2408e00808f 0x2ac40de85270e16 0x1f241d1804713fa) (w 0x1f3c3e287db0fa6 0x6c000803b006e 0xde008801f0042 0x11c67f800513f9)) (q (w 0x1f343e48ea304ae 0x274407380ef0f8a 0x44000803701da 0x2f4a002c0210036) (w 0x259c0de821505ae 0x23f41d5891d1abe 0x3acc44c804501da 0x212c06787fb10de))) (q (q (w 0x1401bc0010faa 0x131c00880210036 0x160018033030e 0x24dc40881730025) (w 0x203440a8823103a 0x143e087dd102e 0x31c2b04005803e 0xc263840709be)) (q (w 0x1c5c31a80248027 0x23f400a86630dde 0x328441f88490d36 0x297a012c0ed0002) (w 0xf342768b630016 0xfc44a88af0f66 0x1ba450b86af0df2 0x66c33188cb0c6a)))))) (q (q (q (q (q (w 0x3b404a83a31ac2 0x9a42be8da88017 0x1db416a80a30142 0x34a44f586ab039a) (w 0xc08580010016 0x2e010801b01da 0x72475480771a71 0xcc4b384548067)) (q (w 0x28416a83071ace 0x3b40018001030e 0xb3a019c0210036 0x11ec77486f3078a) (w 0x278c36f86ef0836 0x219c1a18015074e 0x1ebc449888b1332 0xcc00588870fea))) (q (q (w 0x42c00080ed004a 0x8400d85e70006 0x3a5420b86748017 0x1ca019c98d0492) (w 0x13dc2d986f90e1e 0x336474a84170ae6 0xd0c27680331916 0x1f240008003004e)) (q (w 0xac2d784dc8067 0x61c05083071956 0x72401987a100c6 0x347c3ed87cd0fa6) (w 0x4013800b0f8a 0x6c002801f0006 0x2e00880870042 0x33f42fa81150149)))) (q (q (q (w 0x2f40658ec70b26 0xfac6d4815f0026 0xc2638b3d0ae2 0x1cc4648a5e8027) (w 0xc00785b305aa 0x134c612400f8002 0x1d92019c64f0ae6 0x1441bd8033003a)) (q (w 0x9c0858343001e 0x3e40b80010006 0x16bc3b284211df9 0xc1c612802b00ee) (w 0x1e8c03181870142 0x208c49b83a7001e 0x203440a88111036 0x4c013800b0f82))) (q (q (w 0x7c00280210036 0x440018001010e 0x514000821c800b 0x2e001800108a2) (w 0xe741708d3d1abd 0xec01e82570086 0x1f32007c01b01da 0x6c01b800f0132)) (q (w 0x2e00280110016 0x95c49580c50035 0x2074408881b126e 0x203440a806f1042) (w 0x1400880010016 0x3ec25a804a8017 0x3d474b81db0c96 0x3e001800108a2))))) (q (q (q (q (w 0x20fc427802f1091 0x10c21585f08027 0xb8424c80cd1bf2 0x2540cd83a3115a) (w 0x3b46b0866311be 0x259c026847a803b 0x740e483a71562 0xb421f8efd0832)) (q (w 0x358433186e9142e 0x7600d80ed012a 0x11ec6de860f1595 0xcbc37787470be2) (w 0x21cc0e680150932 0x741ce8d2910da 0x3b42c180010026 0x14005800f0036))) (q (q (w 0x259c43340138022 0x3b400986e718ee 0x14005800f0036 0xa242b440138022) (w 0x2424c87db1bda 0x1f144aa87cd0fb2 0x2c007801b0026 0xe0a004c011000a)) (q (w 0x21457086f9082e 0x95415487648027 0x84c01c40158492 0x156c09a87030cda) (w 0x4c17782eb002a 0x4305856f0b9a 0x119a009c8170fba 0x1c0ad40159bda)))) (q (q (q (w 0x1c0c37c86690eba 0x308c10289d8803b 0x120430a81110c66 0x74544874b00f2) (w 0x208c00a82ef05d6 0xe9c07280eb0026 0x204440d8937005e 0x203440a882112fe)) (q (w 0x243e087dd102e 0x14008800f0036 0xbd2002c0870016 0x26a40e1833d0682) (w 0xc085893f128a 0x34f46af88728013 0x257469482c48017 0x246c4d486af012a))) (q (q (w 0x2e12b800b05c2 0x8400d80251019 0x6042a540118046 0x24fa009c0030316) (w 0xc0c58d6d1916 0x36a40504015800a 0x189448e82d50402 0x4c0e480151916)) (q (w 0x62c011800101da 0x2042009c0050006 0x2436f823d000e 0x1e8c12a83bb0686) (w 0x72c40d87651496 0x4c3ee88171046 0x62c01185e70022 0x6c002801f0006))))))) (q (q (q (q (w 0xb6c33640098042 0x18940f2824d026a 0x3b40e480831262 0x203442788490ed2) (w 0x4600087e5108a 0x15bc01a826d1359 0x34001818b0002 0x3b400580368027)) (q (w 0x204421180c48017 0x208440d8765103a 0x4c0c18c8b0016 0x6c0a3800d0022) (w 0x4305818b0262 0x2400280030216 0x1ddc0208c8e8017 0x212c00087691ada))) (q (q (w 0x1a2441f80030316 0x32846b08665136a 0x6c40680ed107e 0x3600280310052) (w 0xb841ce801912f9 0x4600480ed0092 0x8045c681b119bd 0xd0c4c689d9037e)) (q (w 0x207449b87a304ae 0x3400888230396 0x1404014801b0062 0x2c00480050002) (w 0x14a40c58ebc801b 0x21240e480031096 0x2ec0b84011901a 0x14ac1d582db049a)))) (q (q (q (w 0x3b447e86251c6a 0x62c00d81ed0ed2 0x20fc6508011001e 0x1f9400280030002) (w 0x724004884f108a 0x3e406800d1092 0x11440368e970345 0xc00084090976)) (q (w 0x24fc12a8ecc8023 0x322c2a581c903c6 0x42c07681810316 0x1b7c00340158006) (w 0x1d941dd86ab047a 0x20443d183430316 0x208c0e5881b126e 0xc00a87dd102e))) (q (q (w 0x3400780110036 0x1e00480050016 0x322c4c683430371 0x1d8c12a81c90006) (w 0x3e400987d48013 0x1d8c00f801b028e 0x1f04001818b0262 0x1f24000844b0fa6)) (q (w 0x1f6c0c580088017 0x1f1400280030016 0x1f04000844b0fa6 0x5c05c8087000e) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h80 h95 h97 h103 h109 h110 h117 h123 h125
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568070 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4012,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,(R u34 Z1922 34),(R Z3123 u128 128)⟩,⟨⟨Z307,Z4121,Z307,Z307⟩,Z1259,Z2200,Z3525⟩,⟨Z554,Z1437,(R u117 Z2525 117),Z3763⟩,⟨(R u80 Z816 80),(R u95 (R u80 Z1635 80) 95),Z2805,Z3920⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1089 18),Z2020,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z374 u16 16),Z4149,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u18 Z1303 18),Z2235,Z3579⟩,⟨Z630,Z1479,(R (R Z2642 u119 119) u123 123),Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R u61 Z2919 61),Z3940⟩⟩,⟨⟨⟨Z146,Z4068,Z146,Z146⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2068,Z3352⟩,⟨(R u65 Z441 65),(R (R Z1363 u31 31) u59 59),Z2259,Z3637⟩,⟨Z680,Z1515,Z2681,Z3861⟩,⟨(R u23 Z922 23),(R u34 Z1802 34),Z2968,Z3964⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1202,(R u34 Z2128 34),Z3462⟩,⟨Z522,Z1401,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3697⟩,⟨(R u80 Z752 80),Z1546,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3896⟩,⟨(R u18 Z973 18),(R u98 Z1841 98),Z3015,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1048 u53 53),(R u98 Z1944 98),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨(R u23 Z314 23),Z4134,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1274,(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨Z559,Z1441,(R u34 (R u18 Z2560 18) 34),Z3771⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2881 u55 55) u64 64),Z3925⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4053 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),Z2031,Z3319⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,(R u82 Z1316 82),Z2241,Z3596⟩,⟨(R u109 Z651 109),(R u95 Z1487 95),Z2652,Z3828⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,Z2932,Z3947⟩⟩,⟨⟨⟨Z177,Z4073,Z177,Z177⟩,Z1182,Z2093,Z3397⟩,⟨(R u65 Z449 65),(R u95 Z1368 95),Z2266,Z3644⟩,⟨(R Z695 u16 16),Z1528,Z2691,Z3865⟩,⟨(R u23 Z935 23),(R u34 Z1812 34),Z2990,(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4106 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1227,(R u34 Z2137 34),Z3467⟩,⟨Z529,Z1406,Z2343,Z3719⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1589 95) 127),Z2767,Z3903⟩,⟨(R u18 Z983 18),(R (R Z1877 u45 45) u53 53),Z3087,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4038 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1070 u87 87),(R (R Z1982 u47 47) u55 55),(R u61 Z3185 61)⟩,⟨⟨Z318,Z4139,Z318,Z318⟩,Z1285,Z2223,Z3559⟩,⟨(R Z590 u16 16),(R u61 Z1457 61),(R u98 (R u82 Z2586 82) 98),Z3787⟩,⟨(R u80 Z824 80),(R u34 (R Z1729 u2 2) 34),Z2901,Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),Z2054,Z3327⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),Z2250,Z3616⟩,⟨(R u109 Z659 109),Z1501,Z2664,Z3832⟩,⟨(R u82 Z906 82),Z1781,Z2958,Z3954⟩⟩,⟨⟨⟨Z194,Z4078,Z194,Z194⟩,(R u23 Z1187 23),(R u109 Z2102 109),Z3428⟩,⟨(R Z509 u66 66),(R u95 Z1373 95),Z2270,Z3665⟩,⟨Z724,Z1533,Z2696,Z3870⟩,⟨Z952,(R u98 Z1826 98),Z2997,Z3974⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4111 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1232 u87 87),(R u98 Z2163 98),Z3493⟩,⟨Z534,Z1413,Z2435,Z3729⟩,⟨(R u80 Z808 80),(R u95 (R Z1600 u87 87) 95),(R u117 Z2782 117),Z3909⟩,⟨(R u82 Z997 82),(R u117 (R u109 Z1898 109) 117),(R (R Z3094 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4043,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1082 18),Z2013,Z3221⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4145,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,(R u18 Z1293 18),Z2229,Z3574⟩,⟨Z618,(R Z1468 u31 31),(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R Z2058 u103 103),Z3337⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1337,Z2255,Z3620⟩,⟨Z665,Z1510,Z2673,Z3849⟩,⟨(R u82 Z912 82),(R (R Z1795 u97 97) u103 103),(R Z2963 u125 125),Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4087,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1192 23),(R Z2114 u97 97),Z3445⟩,⟨Z515,Z1397,(R u109 Z2320 109),Z3683⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1539,(R u117 Z2736 117),Z3874⟩,⟨(R Z965 u87 87),(R u98 Z1836 98),Z3004,Z3979⟩⟩,⟨⟨⟨Z289,Z4116,Z289,Z289⟩,Z1239,(R (R Z2193 u47 47) u59 59),Z3506⟩,⟨Z546,Z1429,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3758⟩,⟨(R u80 Z812 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u117 Z2789 117),Z3916⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4013,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u23 Z1025 23),(R u98 Z1932 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u23 Z308 23),Z4122,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1260,Z2211,Z3536⟩,⟨Z556,Z1438,(R Z2538 u97 97),Z3764⟩,⟨(R u80 Z817 80),(R u95 (R u80 Z1640 80) 95),Z2859,Z3921⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1093 18),Z2021,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨(R Z377 u16 16),Z4150,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1305 18),Z2236,Z3582⟩,⟨Z632,Z1481,(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),Z1751,Z2922,Z3944⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4070,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2085 u45 45),Z3357⟩,⟨(R u65 Z443 65),(R (R Z1364 u31 31) u59 59),Z2261,Z3639⟩,⟨Z681,Z1516,Z2682,Z3862⟩,⟨(R u23 Z924 23),(R u34 Z1803 34),Z2978,Z3965⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4101,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1223,(R u34 Z2132 34),Z3463⟩,⟨Z524,Z1402,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3704⟩,⟨(R u95 (R u80 Z753 80) 95),Z1547,(R (R u117 Z2751 117) u125 125),Z3897⟩,⟨(R u18 Z974 18),Z1850,Z3016,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1058 117),(R u98 Z1950 98),Z3177⟩,⟨⟨Z315,Z4135,Z315,Z315⟩,Z1277,(R Z2220 u123 123),Z3542⟩,⟨Z565,Z1447,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨(R u80 Z821 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2883 u55 55) u64 64),Z3926⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4054,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),Z2051,Z3321⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,(R u82 Z1319 82),Z2242,Z3602⟩,⟨(R u109 Z653 109),Z1490,Z2654,Z3829⟩,⟨(R u82 Z901 82),Z1768,Z2946,(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z185,Z4075,Z185,Z185⟩,(R u23 Z1184 23),Z2094,Z3399⟩,⟨(R u65 Z450 65),Z1369,Z2267,Z3649⟩,⟨(R u80 Z698 80),Z1529,Z2692,Z3866⟩,⟨(R u23 Z936 23),(R u34 Z1813 34),Z2992,Z3970⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4107 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1228,(R u98 Z2145 98),Z3488⟩,⟨Z530,Z1407,Z2344,Z3721⟩,⟨(R u80 Z804 80),(R u127 (R u95 Z1592 95) 127),Z2768,Z3904⟩,⟨(R u18 Z984 18),(R u117 (R u109 Z1886 109) 117),Z3091,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R (R Z1983 u47 47) u55 55),(R u61 Z3186 61)⟩,⟨⟨(R u23 Z319 23),Z4140,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1286,Z2224,Z3560⟩,⟨(R u80 Z598 80),(R u61 Z1465 61),(R u98 (R u82 Z2587 82) 98),Z3789⟩,⟨(R u80 Z826 80),(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z3932⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z2055,Z3328⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),Z2252,Z3617⟩,⟨(R u109 Z660 109),Z1502,Z2665,Z3842⟩,⟨(R u82 Z907 82),Z1782,(R (R Z2959 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4079 u103 103),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u23 Z1189 23),(R u109 Z2103 109),Z3434⟩,⟨(R Z510 u66 66),(R Z1391 u123 123),Z2271,Z3668⟩,⟨Z735,Z1534,Z2697,Z3871⟩,⟨Z953,(R u98 Z1827 98),Z2998,Z3975⟩⟩,⟨⟨⟨Z249,(R Z4112 u103 103),Z249,Z249⟩,(R Z1233 u87 87),Z2170,Z3495⟩,⟨Z541,Z1415,(R (R Z2456 u47 47) u64 64),Z3730⟩,⟨(R u80 Z809 80),Z1606,(R u117 Z2783 117),Z3912⟩,⟨(R u82 Z998 82),Z1905,(R (R Z3096 u59 59) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1083 18),Z2014,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4146,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u18 Z1297 18),Z2230,Z3575⟩,⟨Z619,(R u95 Z1474 95),(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R Z2911 u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R Z2059 u103 103),Z3339⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1341,Z2256,Z3632⟩,⟨Z671,Z1512,Z2678,Z3854⟩,⟨(R u82 Z914 82),(R (R Z1798 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1197,Z2117,Z3449⟩,⟨Z518,Z1398,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3684⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1541,(R u117 Z2745 117),Z3875⟩,⟨(R Z966 u87 87),(R u98 Z1837 98),Z3007,Z3980⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4117,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1247,(R (R Z2195 u47 47) u59 59),Z3517⟩,⟨Z547,Z1430,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3760⟩,⟨(R u80 Z813 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2793,Z3917⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4014,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u23 Z1026 23),(R u98 Z1937 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z309,Z4123,Z309,Z309⟩,Z1265,(R (R Z2217 u111 111) u123 123),Z3538⟩,⟨Z557,Z1439,(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨(R u80 Z818 80),Z1643,Z2878,Z3923⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4050,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),Z2025,Z3317⟩,⟨⟨(R Z378 u16 16),Z4151,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1306 18),Z2239,Z3589⟩,⟨(R Z643 u45 45),(R u95 Z1484 95),(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),Z1752,(R u61 Z2930 61),Z3945⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4071,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2089 u45 45),Z3359⟩,⟨(R u65 Z446 65),(R (R Z1366 u31 31) u59 59),Z2262,Z3641⟩,⟨Z690,Z1525,Z2683,Z3863⟩,⟨Z926,(R u34 Z1810 34),Z2981,Z3966⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4103 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,(R u34 Z2134 34),Z3464⟩,⟨Z525,Z1403,Z2341,Z3706⟩,⟨(R u95 (R u80 Z758 80) 95),(R u127 (R u95 Z1583 95) 127),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3901⟩,⟨(R u18 Z981 18),Z1852,Z3017,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u117 Z1059 117),(R Z1955 u110 110),(R u61 Z3183 61)⟩,⟨⟨(R u23 Z316 23),Z4137,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1280,(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨Z574,(R u61 Z1454 61),(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨(R u80 Z822 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2884 u55 55) u64 64),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1108 82),Z2052,Z3324⟩,⟨⟨(R u1 Z411 1),Z4156,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1322 82),Z2247,Z3613⟩,⟨(R u109 Z654 109),(R Z1498 u125 125),Z2655,Z3830⟩,⟨(R u82 Z902 82),Z1770,Z2947,Z3950⟩⟩,⟨⟨⟨Z186,Z4076,Z186,Z186⟩,(R u23 Z1185 23),(R u109 Z2096 109),Z3403⟩,⟨(R u65 Z452 65),Z1370,Z2268,Z3651⟩,⟨(R u80 Z700 80),Z1530,Z2693,Z3868⟩,⟨Z937,(R u34 Z1814 34),Z2994,Z3972⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4108 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1229 u87 87),(R u98 Z2151 98),Z3489⟩,⟨Z531,Z1411,Z2345,Z3722⟩,⟨(R u80 Z805 80),(R u127 (R u95 Z1595 95) 127),(R Z2778 u53 53),(R Z3906 u103 103)⟩,⟨(R u18 Z985 18),(R u109 Z1887 109),(R (R Z3092 u59 59) u64 64),(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4041,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),(R (R Z1984 u47 47) u55 55),(R u61 Z3187 61)⟩,⟨⟨(R u23 Z320 23),Z4141,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1288,Z2226,Z3561⟩,⟨(R u80 Z604 80),(R u61 Z1466 61),Z2594,Z3791⟩,⟨(R u80 Z827 80),(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z3933⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),Z2056,Z3333⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1332 82),Z2253,Z3618⟩,⟨(R u109 Z663 109),Z1503,Z2670,Z3847⟩,⟨(R u82 Z909 82),Z1792,(R (R Z2960 u123 123) u125 125),Z3957⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4081,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1190 23),Z2106,Z3439⟩,⟨Z512,Z1394,Z2273,Z3670⟩,⟨(R (R Z745 u16 16) u31 31),Z1535,Z2699,Z3872⟩,⟨Z963,(R u98 Z1828 98),Z3001,Z3977⟩⟩,⟨⟨⟨Z261,(R Z4113 u103 103),Z261,Z261⟩,Z1235,Z2179,Z3496⟩,⟨Z542,Z1418,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3745⟩,⟨(R u80 Z810 80),Z1617,(R u117 Z2787 117),Z3914⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),Z3111,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1087 18),Z2016,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4147,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,(R u18 Z1299 18),Z2231,Z3577⟩,⟨Z620,(R u95 Z1475 95),(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),Z2912,Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1135 23),(R Z2060 u103 103),Z3341⟩,⟨Z429,Z1344,Z2257,Z3633⟩,⟨Z677,Z1513,Z2679,Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z2965,Z3961⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4095,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1199,(R u34 Z2119 34),Z3452⟩,⟨Z519,Z1399,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3686⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1542,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3881⟩,⟨Z970,(R u98 Z1838 98),Z3010,Z3983⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,Z1248,(R (R Z2196 u47 47) u59 59),Z3521⟩,⟨Z548,Z1433,Z2488,Z3761⟩,⟨(R u80 Z814 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2794,Z3918⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),(R (R Z3120 u123 123) u128 128),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4015,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z1037 23),(R u98 Z1943 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u23 Z310 23),Z4133,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1268,(R Z2218 u111 111),Z3539⟩,⟨Z558,Z1440,(R u34 (R u18 Z2557 18) 34),Z3769⟩,⟨(R u80 Z819 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2880 u55 55) u64 64),Z3924⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1095 18),Z2028,Z3318⟩,⟨⟨(R u80 Z388 80),Z4152,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u18 Z1308 18),Z2240,Z3591⟩,⟨(R u109 Z648 109),(R u95 Z1485 95),Z2647,Z3826⟩,⟨(R u18 Z890 18),Z1763,(R u61 Z2931 61),Z3946⟩⟩,⟨⟨⟨Z176,Z4072,Z176,Z176⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u109 Z2091 109),Z3395⟩,⟨(R u65 Z447 65),(R (R Z1367 u31 31) u59 59),Z2265,Z3642⟩,⟨(R Z694 u16 16),Z1527,Z2690,Z3864⟩,⟨(R u23 Z934 23),(R u34 Z1811 34),Z2989,Z3967⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4105 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1226,(R u34 Z2135 34),Z3465⟩,⟨Z528,Z1404,Z2342,Z3716⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1586 95) 127),Z2753,Z3902⟩,⟨(R u18 Z982 18),Z1856,Z3071,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1069 117),(R (R Z1979 u47 47) u55 55),(R u61 Z3184 61)⟩,⟨⟨(R u23 Z317 23),Z4138,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1282,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨(R Z588 u16 16),(R u61 Z1456 61),(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨(R u80 Z823 80),(R u34 Z1723 34),Z2898,Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2053,Z3325⟩,⟨⟨(R u1 Z414 1),Z4157,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1323 82),Z2249,Z3614⟩,⟨(R u109 Z657 109),Z1500,Z2656,Z3831⟩,⟨(R u82 Z903 82),Z1780,Z2948,Z3952⟩⟩,⟨⟨⟨Z187,Z4077,Z187,Z187⟩,(R u23 Z1186 23),(R u109 Z2097 109),Z3422⟩,⟨Z455,(R u95 Z1372 95),Z2269,Z3661⟩,⟨(R Z722 u110 110),Z1532,Z2695,Z3869⟩,⟨Z941,(R u34 Z1815 34),Z2995,Z3973⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4110 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1230 u87 87),(R u98 Z2157 98),Z3491⟩,⟨Z532,Z1412,(R Z2354 u45 45),Z3724⟩,⟨(R u80 Z807 80),(R u127 (R u95 Z1598 95) 127),(R u117 Z2781 117),Z3907⟩,⟨(R u18 Z986 18),(R u117 Z1888 117),(R (R Z3093 u59 59) u64 64),(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u18 Z1081 18),Z2011,(R Z3203 u64 64)⟩,⟨⟨Z328,Z4142,Z328,Z328⟩,(R u18 Z1290 18),Z2228,Z3572⟩,⟨Z615,(R u61 Z1467 61),(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R (R Z2909 u119 119) u128 128),Z3934⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),Z2057,Z3335⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1334 82),Z2254,Z3619⟩,⟨(R u109 Z664 109),Z1504,Z2671,Z3848⟩,⟨(R u82 Z910 82),(R (R Z1794 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4085,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1191 23),(R u109 Z2109 109),Z3441⟩,⟨Z513,Z1395,Z2275,Z3680⟩,⟨(R (R Z746 u16 16) u47 47),Z1536,(R u117 Z2732 117),Z3873⟩,⟨(R Z964 u87 87),(R u98 Z1829 98),Z3003,Z3978⟩⟩,⟨⟨⟨Z287,Z4115,Z287,Z287⟩,Z1236,(R (R Z2191 u47 47) u59 59),Z3498⟩,⟨Z545,Z1424,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3756⟩,⟨(R u80 Z811 80),(R (R Z1628 u31 31) u64 64),(R u117 Z2788 117),Z3915⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z3112,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1088 18),Z2019,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,(R u18 Z1302 18),Z2233,Z3578⟩,⟨Z621,(R u95 Z1476 95),(R (R Z2641 u119 119) u123 123),Z3800⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2917 61),Z3939⟩⟩,⟨⟨⟨Z139,(R Z4067 u103 103),Z139,Z139⟩,(R u23 Z1141 23),Z2064,Z3351⟩,⟨(R u65 Z437 65),Z1349,Z2258,Z3635⟩,⟨Z679,Z1514,Z2680,Z3860⟩,⟨Z917,(R u34 Z1801 34),Z2966,Z3962⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4097,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1200,(R u34 Z2122 34),Z3460⟩,⟨Z520,Z1400,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3688⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3895⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),Z3013,Z3984⟩⟩,⟨⟨⟨(R u23 Z303 23),Z4120,(R u23 Z303 23),(R u23 Z303 23)⟩,Z1251,Z2198,Z3524⟩,⟨Z551,Z1436,(R Z2513 u53 53),Z3762⟩,⟨(R u80 Z815 80),(R u95 Z1634 95),Z2795,Z3919⟩,⟨(R u82 Z1011 82),(R u34 Z1918 34),(R (R Z3122 u123 123) u128 128),Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
