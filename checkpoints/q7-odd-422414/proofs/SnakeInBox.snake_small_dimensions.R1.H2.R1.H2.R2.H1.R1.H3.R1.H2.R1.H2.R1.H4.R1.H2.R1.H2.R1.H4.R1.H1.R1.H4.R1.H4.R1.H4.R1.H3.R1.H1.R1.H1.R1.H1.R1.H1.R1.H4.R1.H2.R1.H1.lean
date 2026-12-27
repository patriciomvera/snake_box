import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2538128 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1679561) (lf 139104664527069) (lf 141838208024582)) (node (lf 12282159251) (lf 13893165199) (lf 3539279) (lf 12282159251)) (node (lf 15637881001) (lf 12765570287955625001034) (lf 138550143057966) (lf 15637881001)) (node (lf 16443220149) (lf 1630361895557480490) (lf 16443220149) (lf 16443220149))) (node (node (lf 13355901063) (lf 963883583378350214) (lf 3416479) (lf 13355901063)) (node (lf 6107389979) (lf 133605361361107) (lf 3162467) (lf 6107389979)) (node (lf 1053937981860438154) (lf 8389369947) (lf 117661569302606) (lf 1053937981860438154)) (node (lf 3825655849) (lf 130307833036972) (lf 3825655849) (lf 3825655849))) (node (node (lf 368653) (lf 50033081278475) (lf 3359023) (lf 368653)) (node (lf 160532187676712) (lf 1761367) (lf 3309933) (lf 160532187676712)) (node (lf 11745452199) (lf 1777873) (lf 1785946) (lf 11745452199)) (node (lf 1414163272303001642) (lf 133605898215603) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 1204243) (lf 14832738507) (lf 3506491) (lf 1204243)) (node (lf 100617059360903) (lf 118211594469526) (lf 3359103) (lf 100617059360903)) (node (lf 102816485367955) (lf 15504007367) (lf 138554706460786) (lf 102816485367955)) (node (lf 8389107771) (lf 1135043461982617780) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 9799024774) (lf 1630279) (lf 139104597409980) (lf 9799024774)) (node (lf 14429642887) (lf 14027448525) (lf 3424599) (lf 14429642887)) (node (lf 58827026571307) (lf 121510733439179) (lf 119858981978166) (lf 58827026571307)) (node (lf 1396146674501828630) (lf 15772442827) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 13423149193) (lf 1646665) (lf 3547567) (lf 13423149193)) (node (lf 14698111115) (lf 133605092909203) (lf 3457383) (lf 14698111115)) (node (lf 7315234829) (lf 14832853197) (lf 1687630) (lf 7315234829)) (node (lf 466997) (lf 1892559) (lf 466997) (lf 466997))) (node (node (lf 5301723147) (lf 120410282221707) (lf 3506479) (lf 5301723147)) (node (lf 12081004712) (lf 12617996333166656897094) (lf 3391859) (lf 12081004712)) (node (lf 1450033) (lf 194620672491619) (lf 1884262) (lf 1450033)) (node (lf 103916399648939) (lf 133605831098546) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 10403111059) (lf 15906611405) (lf 3408193) (lf 10403111059)) (node (lf 1035927981128999046) (lf 8120901719) (lf 3473791) (lf 1035927981128999046)) (node (lf 133603213631667) (lf 1621353597059530792) (lf 133603213631667) (lf 133603213631667)) (node (lf 1024061) (lf 13872528070709319761976) (lf 1024061) (lf 1024061)))) (node (node (node (lf 2617434119) (lf 118211393167559) (lf 25636634718) (lf 2617434119)) (node (lf 3825393685) (lf 50033618231379) (lf 3359067) (lf 3825393685)) (node (lf 10994520702001000833034) (lf 120960977617098) (lf 133053121708086) (lf 10994520702001000833034)) (node (lf 101717107957911) (lf 1062978719843958954) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 10403029131) (lf 14564335817) (lf 3522841) (lf 10403029131)) (node (lf 981886983751221386) (lf 1089990970819895442) (lf 3342697) (lf 981886983751221386)) (node (lf 15906250925) (lf 16980353237) (lf 119861129461846) (lf 15906250925)) (node (lf 136901614297269) (lf 1990771) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13892706443) (lf 981897982156300426) (lf 3408183) (lf 13892706443)) (node (lf 30239724199943) (lf 12617996332616565440534) (lf 3539315) (lf 30239724199943)) (node (lf 11879694508) (lf 1892455) (lf 1917034) (lf 11879694508)) (node (lf 103366643826858) (lf 136905641320661) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 14161240211) (lf 12322848423588720623630) (lf 3547567) (lf 14161240211)) (node (lf 3825606697) (lf 136903762043093) (lf 113261375242286) (lf 3825606697)) (node (lf 1089971177462849682) (lf 136904835670185) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 138551150198964) (lf 136905574121688) (lf 138551150198964) (lf 138551150198964)))) (node (node (node (lf 10134610055) (lf 118210990497927) (lf 3187075) (lf 10134610055)) (node (lf 3959644179) (lf 63228026183699) (lf 3490139) (lf 3959644179)) (node (lf 102816082649227) (lf 120410617757850) (lf 1523770) (lf 102816082649227)) (node (lf 101167352037526) (lf 139104127639757) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 11476885643) (lf 8560262142083443769480) (lf 3309861) (lf 11476885643)) (node (lf 1269911) (lf 16443416787) (lf 3457387) (lf 1269911)) (node (lf 1360113478899417126) (lf 6376087631) (lf 136353804124246) (lf 1360113478899417126)) (node (lf 136351858475176) (lf 1666395090623021106) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 927837190347636870) (lf 6241755211) (lf 3522871) (lf 927837190347636870)) (node (lf 100617059377319) (lf 118211661586583) (lf 3187075) (lf 100617059377319)) (node (lf 63225610002451) (lf 1612345298024710182) (lf 1982578) (lf 63225610002451)) (node (lf 102816283967642) (lf 139104933028053) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 5838659603) (lf 14027448523) (lf 3408207) (lf 5838659603)) (node (lf 12416589993) (lf 16711885013) (lf 128654538260526) (lf 12416589993)) (node (lf 12685058227) (lf 1925227) (lf 12685058227) (lf 12685058227)) (node (lf 175930450870328) (lf 2072701) (lf 175930450870328) (lf 175930450870328))))) (node (node (node (node (lf 1138823) (lf 1745097) (lf 139104664395965) (lf 1138823)) (node (lf 14429642899) (lf 936862535504150670) (lf 3162451) (lf 14429642899)) (node (lf 15637749897) (lf 12765570287955625000986) (lf 102266795671606) (lf 15637749897)) (node (lf 1499191) (lf 15906726115) (lf 1499191) (lf 1499191))) (node (node (lf 13356032135) (lf 1035941177416278150) (lf 3449251) (lf 13356032135)) (node (lf 12550627475) (lf 120410819158163) (lf 3359079) (lf 12550627475)) (node (lf 1053944579064422538) (lf 8389369941) (lf 119860592590926) (lf 1053944579064422538)) (node (lf 466999) (lf 1925351) (lf 466999) (lf 466999))) (node (node (lf 630797) (lf 58829979607051) (lf 3408175) (lf 630797)) (node (lf 1417385) (lf 52232775721043) (lf 3342701) (lf 1417385)) (node (lf 11745452175) (lf 14765719760) (lf 133055537627226) (lf 11745452175)) (node (lf 1414163272303001626) (lf 134156727894226) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 3422740499) (lf 15906480331) (lf 3522875) (lf 3422740499)) (node (lf 127005875364007) (lf 1777753) (lf 3383707) (lf 127005875364007)) (node (lf 133603213615283) (lf 15504007335) (lf 138555109113976) (lf 133603213615283)) (node (lf 4094124085) (lf 2039929) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 1105927) (lf 47834058006599) (lf 139104597278908) (lf 1105927)) (node (lf 14429905047) (lf 14027448521) (lf 3473751) (lf 14429905047)) (node (lf 58827831877675) (lf 121510733439131) (lf 126456051843126) (lf 58827831877675)) (node (lf 1396146674501730326) (lf 15772442795) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 1138699) (lf 14027399367) (lf 3383707) (lf 1138699)) (node (lf 14698373275) (lf 133605361344659) (lf 3506535) (lf 14698373275)) (node (lf 12684992683) (lf 16980353243) (lf 133054732320846) (lf 12684992683)) (node (lf 8120639541) (lf 1892527) (lf 8120639541) (lf 8120639541))) (node (node (lf 3154239495) (lf 129207314800843) (lf 3522863) (lf 3154239495)) (node (lf 1368103) (lf 12617996333166656897046) (lf 3424627) (lf 1368103)) (node (lf 401455) (lf 15705358563) (lf 133056342933606) (lf 401455)) (node (lf 103916399648923) (lf 2007157) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 12013723795) (lf 1695823) (lf 3440961) (lf 12013723795)) (node (lf 1384489) (lf 8120901717) (lf 3506559) (lf 1384489)) (node (lf 133602945163411) (lf 1621361843598065704) (lf 133602945163411) (lf 133602945163411)) (node (lf 139100906021045) (lf 136905641238713) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 9597689991) (lf 127007486189767) (lf 1056893) (lf 9597689991)) (node (lf 5972877321) (lf 63228026200147) (lf 3391835) (lf 5972877321)) (node (lf 102816082665643) (lf 990912328639266970) (lf 136351656640566) (lf 102816082665643)) (node (lf 100617327796375) (lf 1941613) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13624254603) (lf 15638077641) (lf 3391773) (lf 13624254603)) (node (lf 6241345557) (lf 1089990970954113170) (lf 3359083) (lf 6241345557)) (node (lf 15906349229) (lf 16980353229) (lf 128657222615126) (lf 15906349229)) (node (lf 136901614297257) (lf 1666395641519816786) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 11745222791) (lf 1053955576194228362) (lf 3424567) (lf 11745222791)) (node (lf 56628540203047) (lf 119311441748167) (lf 3375481) (lf 56628540203047)) (node (lf 11879694504) (lf 57731273482279) (lf 133056611369066) (lf 11879694504)) (node (lf 103366643826842) (lf 136905641320629) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14161436819) (lf 12322848423588720590862) (lf 3178821) (lf 14161436819)) (node (lf 7046766601) (lf 14564384969) (lf 117659421818926) (lf 7046766601)) (node (lf 1089973376486105234) (lf 136355080093896) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 138551150198956) (lf 136905574121656) (lf 138551150198956) (lf 138551150198956)))) (node (node (node (lf 11208351879) (lf 127007083520135) (lf 3293443) (lf 11208351879)) (node (lf 6107127827) (lf 12470404365078758055954) (lf 3539291) (lf 6107127827)) (node (lf 129205167055019) (lf 1810525) (lf 133053390143546) (lf 129205167055019)) (node (lf 100617260679318) (lf 139104127639725) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13624369291) (lf 1663051) (lf 3326245) (lf 13624369291)) (node (lf 1269903) (lf 14832836821) (lf 3506539) (lf 1269903)) (node (lf 1360113478899417102) (lf 6376054863) (lf 138552827412566) (lf 1360113478899417102)) (node (lf 136351858458792) (lf 134706483716307) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 1225023082331226124) (lf 7315529805) (lf 3359035) (lf 1225023082331226124)) (node (lf 96218610196615) (lf 118761685926086) (lf 3375485) (lf 96218610196615)) (node (lf 11289920813158069854226) (lf 15638257891) (lf 2031736) (lf 11289920813158069854226)) (node (lf 1548349) (lf 139104933028021) (lf 1548349) (lf 1548349))) (node (node (lf 3691175943) (lf 14027448519) (lf 3440975) (lf 3691175943)) (node (lf 11879653513) (lf 16711885001) (lf 1425454) (lf 11879653513)) (node (lf 16443154611) (lf 59930564976683) (lf 16443154611) (lf 16443154611)) (node (lf 175930450870320) (lf 14020102025498824900668) (lf 175930450870320) (lf 175930450870320))))) (node (node (node (node (lf 1204359) (lf 1745101) (lf 139104127525053) (lf 1204359)) (node (lf 118209782145171) (lf 1712209) (lf 3359063) (lf 118209782145171)) (node (lf 8560118009301034123400) (lf 12765570287955624935450) (lf 113261912113206) (lf 8560118009301034123400)) (node (lf 30239992635415) (lf 15906726091) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 7305658333200028598407) (lf 1035945575462789254) (lf 3482023) (lf 7305658333200028598407)) (node (lf 14698111123) (lf 133605361377491) (lf 3408231) (lf 14698111123)) (node (lf 1417261) (lf 8389369933) (lf 126457662455886) (lf 1417261)) (node (lf 8120639543) (lf 1925327) (lf 8120639543) (lf 8120639543))) (node (node (lf 13691363466) (lf 120410416455883) (lf 3440943) (lf 13691363466)) (node (lf 1482921) (lf 52232775720983) (lf 3482023) (lf 1482921)) (node (lf 11745419407) (lf 1859683) (lf 138553095848026) (lf 11745419407)) (node (lf 1414163272302936090) (lf 134156727894194) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 3422773267) (lf 14832771277) (lf 3350935) (lf 3422773267)) (node (lf 127005875298439) (lf 5973401685) (lf 3408255) (lf 127005875298439)) (node (lf 133602810945683) (lf 1044962122311188646) (lf 133602810945683) (lf 133602810945683)) (node (lf 4094124077) (lf 13872528070710125199416) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 1543626759) (lf 56630687948871) (lf 139104060407996) (lf 1543626759)) (node (lf 118209782145159) (lf 114912791199944) (lf 3490135) (lf 118209782145159)) (node (lf 58827831894059) (lf 121510733373595) (lf 128655075131446) (lf 58827831894059)) (node (lf 1396146124410372118) (lf 15772246187) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 1812062219) (lf 14564270279) (lf 3457297) (lf 1812062219)) (node (lf 120409073868947) (lf 981902380739747986) (lf 3539303) (lf 120409073868947)) (node (lf 15906218155) (lf 139103053766869) (lf 136353267253326) (lf 15906218155)) (node (lf 466985) (lf 1695919) (lf 466985) (lf 466985))) (node (node (lf 5301985295) (lf 120410416439435) (lf 3162419) (lf 5301985295)) (node (lf 30239724216359) (lf 12617969311018801217558) (lf 3473779) (lf 30239724216359)) (node (lf 401453) (lf 16242229475) (lf 136354877866086) (lf 401453)) (node (lf 103916399583387) (lf 68727597867123) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 14161207443) (lf 43435743043599) (lf 3473729) (lf 14161207443)) (node (lf 2751782921) (lf 8120901705) (lf 3539327) (lf 2751782921)) (node (lf 133603213598867) (lf 136904835915977) (lf 133603213598867) (lf 133603213598867)) (node (lf 139100906021037) (lf 136905641107641) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 11208302727) (lf 113812943986823) (lf 1056889) (lf 11208302727)) (node (lf 1261056277933637652) (lf 63228026216531) (lf 3440987) (lf 1261056277933637652)) (node (lf 102815948431499) (lf 120960977617050) (lf 138550679928886) (lf 102815948431499)) (node (lf 101167352135846) (lf 1639370194860736556) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 11476787339) (lf 14027399305) (lf 3522845) (lf 11476787339)) (node (lf 1279072875734843412) (lf 14564368595) (lf 3391851) (lf 1279072875734843412)) (node (lf 8707709976289488486540) (lf 1135028616763703500) (lf 1753174) (lf 8707709976289488486540)) (node (lf 101717040857256) (lf 1666395641519816754) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 13892706439) (lf 1053962173263995018) (lf 3473719) (lf 13892706439)) (node (lf 56628003266567) (lf 119311441748119) (lf 3424633) (lf 56628003266567)) (node (lf 1466419) (lf 1612345848116297798) (lf 136355146301546) (lf 1466419)) (node (lf 103366643761306) (lf 139104664576213) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1237015) (lf 12322848423038629232654) (lf 3293509) (lf 1237015)) (node (lf 12416524455) (lf 16711885015) (lf 119858445107246) (lf 12416524455)) (node (lf 3557187605) (lf 128108541313192) (lf 3557187605) (lf 3557187605)) (node (lf 138551150149804) (lf 136905573990584) (lf 138551150149804) (lf 138551150149804)))) (node (node (node (lf 13355835527) (lf 118211393151111) (lf 3326211) (lf 13355835527)) (node (lf 3959644171) (lf 120410953392339) (lf 3318163) (lf 3959644171)) (node (lf 129205167022219) (lf 6241869909) (lf 136351925076026) (lf 129205167022219)) (node (lf 1515577) (lf 139104127393965) (lf 1515577) (lf 1515577))) (node (node (lf 13624500363) (lf 50033081294923) (lf 3309863) (lf 13624500363)) (node (lf 1237135) (lf 16443449557) (lf 3539307) (lf 1237135)) (node (lf 1360113478899384334) (lf 1810649) (lf 126458467762266) (lf 1360113478899384334)) (node (lf 1531963) (lf 134706483716275) (lf 1531963) (lf 1531963))) (node (node (lf 1225023082331226120) (lf 7315628109) (lf 3391803) (lf 1225023082331226120)) (node (lf 100616656707719) (lf 118761685926038) (lf 3391869) (lf 100616656707719)) (node (lf 102816619602099) (lf 128108608643271) (lf 2064508) (lf 102816619602099)) (node (lf 4094124085) (lf 1117027414004367540) (lf 4094124085) (lf 4094124085))) (node (node (lf 5838659591) (lf 113813078204559) (lf 3457359) (lf 5838659591)) (node (lf 15637815465) (lf 1117012018962530504) (lf 133052584837166) (lf 15637815465)) (node (lf 12685090997) (lf 1630362445917470794) (lf 12685090997) (lf 12685090997)) (node (lf 175930450837552) (lf 14020102025498824769596) (lf 175930450837552) (lf 175930450837552))))) (node (node (node (node (lf 1204363) (lf 14228750536) (lf 139104597410012) (lf 1204363)) (node (lf 12282159239) (lf 5436465225) (lf 3408215) (lf 12282159239)) (node (lf 1400875) (lf 12765570287405265141786) (lf 117659958689846) (lf 1400875)) (node (lf 1396146674501828646) (lf 15906726059) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 11275411590) (lf 1035945575865442438) (lf 3514795) (lf 11275411590)) (node (lf 12550627467) (lf 120410953375891) (lf 3424615) (lf 12550627467)) (node (lf 7315234859) (lf 14832853205) (lf 128656685744206) (lf 7315234859)) (node (lf 8120639543) (lf 1925295) (lf 8120639543) (lf 8120639543))) (node (node (lf 1171471) (lf 129207314784459) (lf 3457327) (lf 1171471)) (node (lf 1482925) (lf 52232641470487) (lf 3359091) (lf 1482925)) (node (lf 792729753094504590) (lf 63229100089443) (lf 128658296356966) (lf 792729753094504590)) (node (lf 1414162721943142426) (lf 134156727763122) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 5570453523) (lf 15906513101) (lf 3375425) (lf 5570453523)) (node (lf 1035923583082487942) (lf 5973401673) (lf 3441023) (lf 1035923583082487942)) (node (lf 102816619585683) (lf 1908841) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389107771) (lf 13872528070710125068344) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 2617368583) (lf 47834057990151) (lf 1056863) (lf 2617368583)) (node (lf 963870385950048390) (lf 1728595) (lf 3539287) (lf 963870385950048390)) (node (lf 58827026554891) (lf 120410684874907) (lf 1490998) (lf 58827026554891)) (node (lf 101717107957927) (lf 129207851638955) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 9597722763) (lf 15638012103) (lf 3522833) (lf 9597722763)) (node (lf 120409073868939) (lf 1089988771796639890) (lf 3309929) (lf 120409073868939)) (node (lf 12685025453) (lf 139103053766861) (lf 138552290541646) (lf 12685025453)) (node (lf 991289) (lf 128658297176238) (lf 991289) (lf 991289))) (node (node (lf 11745222795) (lf 129207314768011) (lf 3359031) (lf 11745222795)) (node (lf 56628003282983) (lf 12617996333166656798742) (lf 3506547) (lf 56628003282983)) (node (lf 401449) (lf 16242262243) (lf 138553901154406) (lf 401449)) (node (lf 102816351084699) (lf 139104933028083) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12013756563) (lf 12322848423588720623686) (lf 3522881) (lf 12013756563)) (node (lf 7046766631) (lf 14564384981) (lf 100067235512366) (lf 7046766631)) (node (lf 837769598330101906) (lf 136904835915945) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 103916332548268) (lf 136904835801273) (lf 103916332548268) (lf 103916332548268)))) (node (node (node (lf 13355786375) (lf 127008023060679) (lf 3162371) (lf 13355786375)) (node (lf 1269787) (lf 50033618214931) (lf 3473755) (lf 1269787)) (node (lf 129205167038635) (lf 120960977551514) (lf 113262180548666) (lf 129205167038635)) (node (lf 101167352135830) (lf 1639378441399271468) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 13624270987) (lf 15638143177) (lf 3178789) (lf 13624270987)) (node (lf 1279072875734794252) (lf 14832804051) (lf 3441003) (lf 1279072875734794252)) (node (lf 1433647) (lf 6376087639) (lf 133055269191766) (lf 1433647)) (node (lf 136351858475188) (lf 1666395641519685682) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 13892968591) (lf 1679437) (lf 3506487) (lf 13892968591)) (node (lf 10847144912192706764806) (lf 119311441649815) (lf 3449251) (lf 10847144912192706764806)) (node (lf 63225878470707) (lf 1612345848116068390) (lf 138554169589866) (lf 63225878470707)) (node (lf 846779546229620890) (lf 139104664576181) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 3691175955) (lf 114912858300615) (lf 3342661) (lf 3691175955)) (node (lf 15637749927) (lf 136903762043081) (lf 126455514972206) (lf 15637749927)) (node (lf 12416622771) (lf 136355079848104) (lf 12416622771) (lf 12416622771)) (node (lf 175925887434800) (lf 136904768684216) (lf 175925887434800) (lf 175925887434800)))) (node (node (node (lf 11208417415) (lf 127008023044231) (lf 3350935) (lf 11208417415)) (node (lf 6107127819) (lf 133605092925651) (lf 3514795) (lf 6107127819)) (node (lf 837765199746654346) (lf 6241869901) (lf 138550948364346) (lf 837765199746654346)) (node (lf 3825655861) (lf 138554371817676) (lf 3825655861) (lf 3825655861))) (node (node (lf 106507) (lf 58829979639883) (lf 3309867) (lf 106507)) (node (lf 10335993998) (lf 16443482325) (lf 3178861) (lf 10335993998)) (node (lf 1360112928808026126) (lf 1810641) (lf 128657491050586) (lf 1360112928808026126)) (node (lf 32439015923739) (lf 134706483585203) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 1225023082331209736) (lf 14027432139) (lf 3440955) (lf 1225023082331209736)) (node (lf 127005875314855) (lf 118761685827734) (lf 3416479) (lf 127005875314855)) (node (lf 133602945179827) (lf 15638257863) (lf 136355683172466) (lf 133602945179827)) (node (lf 499771) (lf 1135041812513849524) (lf 499771) (lf 499771))) (node (node (lf 5838921751) (lf 13893197967) (lf 3490127) (lf 5838921751)) (node (lf 12416524425) (lf 1794139) (lf 136351119769646) (lf 12416524425)) (node (lf 16443187381) (lf 1630362445917274154) (lf 16443187381) (lf 16443187381)) (node (lf 178126521466952) (lf 14020102025498287898684) (lf 178126521466952) (lf 178126521466952))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128a2b2c2a505b5 0x138c23344a389c6 0x15a603481d28acf 0x1352237c42908dd) (w 0x15ae23584d589ae 0x10422b6c4e30881 0x1384208456f89d6 0x15c626984e18856)) (q (w 0x116a2b9c4e309a5 0x127421c457589c6 0x10e60ff80c108ea 0x12a22b8c57107cd) (w 0x15e61ac8577884a 0x11022bdc0f5032d 0x15cc22744418ace 0x15f612583108ae7))) (q (q (w 0xc422bfc19d032d 0x5a40e84581854a 0x1616086813a8b07 0x11322c3c16d0011) (w 0x3040ad843709b2 0x113604580be82b7 0xf822c4c1a5030d 0x8c416f458b82fe)) (q (w 0x5dc0b7458d8456 0x4ac09684088b1f 0x164e2ba84668b23 0x165621284470279) (w 0x11fa23ec4c508f9 0x165e224847f893e 0x11a2211c42308a5 0x1242229c4dd09be)))) (q (q (q (w 0x109c230449189c6 0x166626f845c884f 0x1042213c4270931 0xcc410344e789ce) (w 0xcec298459b8666 0x1094223459d8672 0x16562ca846c888f 0x222cfc289040d)) (q (w 0x168e05285a18152 0xf9a2d2c4e3089d 0x1694233456b8ad6 0x12222d4c18b0b4f) (w 0x138c242448989ae 0x16b627084668b57 0x10a422545af83f6 0x16c6244847a8897))) (q (q (w 0x13722d9c32f040d 0x3dc06444dd89be 0x10ac22d81c28b6b 0x16de0fd845b88ce) (w 0x7fa242c5670909 0x107c21d456788e6 0xf3c1fa441f8182 0xfdc1e985b48877)) (q (w 0xd40ec45b587ea 0x16ee05580be8b73 0x222dec2a705b9 0x2fa2dfc0a70146) (w 0x170e05385c1809e 0x11422e2c057017d 0xf3c1e245998b32 0x17260aa81d28b8f))))) (q (q (q (q (w 0x121c249c4df0925 0x17361e783f08b97 0x14f22e7c24d0621 0x16ba2e8c54b052a) (w 0x7a428045d383d2 0x175e0f485568bab 0x12ca275c49f09d5 0x4340e244b389c6)) (q (w 0x3140db45d983ce 0x52c0fe41b78372 0x52c2ca81fc8373 0x135c2654595881e) (w 0x131a22fc45f0bb7 0x114c0fc44e389c6 0x16522eec3fd08a7 0x5540e845df81a6))) (q (q (w 0x5f40e945e1820e 0x119c0fc45e382ee 0x116e22d81f88bcb 0x74c0ec812b0241) (w 0x14402a85bf0bcf 0x17ae26c84168bd3 0x17b60608001086e 0x1322087c109021e)) (q (w 0x138c26945ef89be 0xf9c16281888be3 0x10ac21084d308a2 0xb1620784c70992) (w 0xb0c0c4857307cd 0x103c16283b7058e 0x4fe086813e8587 0x1292162c1670bd1)))) (q (q (q (w 0x7ea163c4c909be 0x784210c13b0882 0x2228c40f0296 0xeda20bc419082e) (w 0x10ac2f24419879a 0x110a252c18b089e 0x132622e84c789be 0x13fa269c1db03f1)) (q (w 0xc522b9c51d021a 0x34c0c545e58156 0x10a621484628bd3 0x1152231c075017d) (w 0x77c22d4425884a 0x76c205445b881e 0x16640c345f38796 0x17d60ab845a830f))) (q (q (w 0xc622d9c32d0b65 0xf722fbc0ad054e 0x169c0c445f9857a 0x5ec20545fb83f2) (w 0x17fe18581d48bfb 0x12e2300c0ad0629 0x6042034603898a 0x10942544605881a)) (q (w 0x101c0c083dc884b 0x55c0e144a9881a 0x182626f84b48c0f 0x12da305c2b9055d) (w 0xecc1be84cb09ae 0x132e21481c0896f 0x76225ac4c70969 0x136424144c78156)))))) (q (q (q (q (q (w 0x13ea306c4730907 0x184609b860f8296 0xb7410882ef040d 0x84416f461385c2) (w 0xa9418c461585e6 0x129e26b84a68c2f 0xc5a26bc57b01cd 0xca4103457b8652)) (q (w 0x186e19483108c33 0x187600f802305c1 0xa0a30fc2bb040d 0xb7a310c01b0046) (w 0x98418a46238046 0x189e05280be8c4b 0x81a314c2790685 0x18b6177862b85e6))) (q (q (w 0x81a317c21d05c1 0xd0c16f825f0456 0x81c15d83148c63 0x18d617d82068c67) (w 0xeda31bc0c30375 0x17c61e683e70be2 0xf7a31cc2b7040d 0x18ee1f883f702fe)) (q (w 0xf9a31ec3270c31 0x30c0a8463f85d2 0x9dc16d415182a6 0xd5c212818a82a7) (w 0x10961b383f684ef 0xdd2320c1770369 0x190e1f883f50202 0x167a322c0b9062d)))) (q (q (q (w 0x135c0cd46478516 0x42f584728c93 0xe9c1a5447383fe 0xf82325c3ab0bd7) (w 0x66a326c4030302 0xcdc290464f82d2 0x7622cec59d0a46 0xaf4203465182d2)) (q (w 0x13c419d84f28ca7 0x14d419d852889e3 0x152c06984fc8cab 0x113c0c4818b02ae) (w 0x103c0fe84670856 0x113e1b883f08857 0x152e29a83370a81 0x185c32bc06d011d))) (q (q (w 0x8b411046598632 0xcbc12383168443 0xc5415f83c28cb7 0xcac205465d8542) (w 0xdc417b83f08cbf 0xfc408083f48cc3 0x6242d381fc8cc7 0x189631283188b4f)) (q (w 0x1392332c1690791 0x104418086678926 0x8f412084728cd3 0x19ae17a82dc847b) (w 0xc54188803b04a5 0x104c0f481f88cdb 0x10542b581f88cdf 0x19c605581d28ad7))))) (q (q (q (q (w 0x6fe1c081bf0771 0x11ca1c7c38f03b1 0x18d2148c2970522 0x131424b429785f2) (w 0x12e61c083010972 0x18d60bd818103a1 0x12641d9849f099d 0x19d60b483c48ce7)) (q (w 0x194233bc155078d 0x13ac2464679823a 0x139420844eb8822 0x11de23b81fe89cb) (w 0x104233dc051017d 0x127c24644e989d2 0x19f61468342891b 0x10440e3842909d9))) (q (q (w 0x116623884588cff 0x1a06208818909da 0x1a0e16d802105b9 0x1a16341822305b5) (w 0xd0a343c2f50c85 0x7c073468985ea 0xd0a345c195032e 0x65a346c26904ce)) (q (w 0x137c272468f80da 0x1a460e2845d88ba 0x186a349c3cf080d 0x3dc1ba461b848e) (w 0xf1a34ac3f701ef 0x7fa34bc3d302be 0x5ec1f0447588ea 0xdaa34cc3c30792)))) (q (q (q (w 0xdae1aa835901de 0x7fa34dc2f50d09 0x127c24c41ff8c1a 0x127e05783188933) (w 0x101a306c2050519 0x11740e1469d8662 0x1a7e177868488bb 0x199e20886670605)) (q (w 0x19f2350c59b080d 0x22416f467d856e 0x1a9602c80be8d47 0x66a353c1af0ad5) (w 0x7c0ca46a98046 0xafc32646ab832e 0x174e20985d28c9b 0x220dc41b0001))) (q (q (w 0x10dc0604001883a 0x104627684108183 0x10b220ec4df0865 0x11c4217442d898a) (w 0x10c62388430885f 0x1282219c4710869 0x127420d443589b2 0x10de24e84748837)) (q (w 0xb12000c4650001 0x9841a1405780ae 0x11962498478858b 0x19a2238c1df03f1) (w 0x1cc1e24475847e 0xe4090449d855a 0x1403686488943 0x136609581f4898b))))))) (q (q (q (q (q (q (w 0x137e00380710bcd 0xd0a276c249062d 0x11640c4466985fa 0x16c62d882748d5b) (w 0x1abe1e282b90791 0xe82358c5cb060d 0x1a74359c40b0266 0x21c04080088d3b)) (q (w 0x1ade03682ac8d6b 0x2c235cc28f078d 0x5542bf40b1800a 0x1aee12f83108aff) (w 0x8f235ec21f05c1 0x126425542998532 0x8fc10683550602 0x16b62d681f88d7f))) (q (q (w 0x12c2360c2b90815 0x17bc1d944b18002 0xe5421b84c08d87 0xdf4301848a872b) (w 0x8fc10683470592 0x2ac18b44c1852a 0x1a0c03480088d8b 0xc4418a803b05ba)) (q (w 0x1b2603c823c8d8f 0x101a353c1e90d4d 0x1b2e1ec86b38d66 0x1b3611d8097062d) (w 0x1b3e147823b0621 0x1722262c0730989 0x19cc18045c9812e 0x1b4600e82e08ce7)))) (q (q (q (w 0x130a369c46f0901 0xaec329441f883e 0x1b415844c38952 0x9d2329c2df05b6) (w 0x3610782cf001a 0xa6a36ac3d70789 0xa6e1da83b300ce 0x235ec08d0d79)) (q (w 0x85c16d40498092 0x7fe0ff829a8daf 0x1b660ec81ed0241 0x1b6e20583bf03a5) (w 0x5c236ec21f05bd 0x1b860ea86df82f2 0x86410346e383b2 0xf5c0b183c48dcb))) (q (q (w 0x1b9e23381fc87af 0x1ba618b8071055d 0x81419482470c36 0x1bb610682c88dd7) (w 0xabc26fc07309bd 0x80c11586528ddf 0x80c10b86528de3 0x80410183348de7)) (q (w 0x1bde12983168deb 0x19b4157800700e2 0x1bee0b481948df3 0x17ce2b885f303f1) (w 0x18ea37ec0890db9 0x86416f46ff845e 0x6640bb81728e03 0x6741f947038336))))) (q (q (q (q (w 0xbdc17882068e0b 0x47e01c811e85e3 0x18ea36ec08d0db9 0x1ba41884707857e) (w 0x1c260f081f88dd3 0x1032385c1e103f5 0x102a386c39b03da 0xe42387c3db03d6)) (q (w 0x196c1cc840d039a 0x1bc0b8465b848e 0xd32388c1d103aa 0x8cc31d47138746) (w 0x176c1d947158406 0x59c0cd471789ce 0x1c6e0d883f48e33 0xfda38ec18107bd))) (q (q (w 0x1c861b7871f8366 0x1c8e12f82610d11 0x1c961ba80c507bd 0xa62393c23b0721) (w 0xa5437642938526 0x11ca275c4eb0533 0x1c6a18ec09f063a 0x45c0e846ed87a6)) (q (w 0xaac1e4471b82d2 0x1cae2d986928e53 0xc42396c1330815 0x1a4a397c26904c6) (w 0x1cbc1784731865e 0x9941034733854a 0x1cd60b481d284cb 0x1cc617887330e61)))) (q (q (q (w 0xf0a399c0ab03a9 0xad4374449d893a 0xad42be47378afa 0x1ce613184068afb) (w 0x190a39dc2450dd1 0x102239ec20307b2 0x1b2c103473f8736 0x81c1cc84a88d97)) (q (w 0x80c10886528e83 0x15f615d857c8e87 0x1d16154808505b9 0xb723a3c3d10785) (w 0xf2c1e347498552 0x18e613086388e97 0x1d36170827d0625 0xac2151c2a30629))) (q (q (w 0x1234267474f856a 0x1d4e10283a08ea3 0xb223aac2950595 0xf342b54757852a) (w 0x109e21381c48eb3 0xb6a39dc3290e75 0x1d023adc2a50422 0xf6c1fa47418b36)) (q (w 0x1b0e36184868ebb 0xf7a3afc289052d 0x2841814761857a 0x7c03680088ec7) (w 0x1d9e10e82de8ecb 0xc623b4c11903a9 0x9f615382e104fa 0x7623b5c1af0a25)))))) (q (q (q (q (q (w 0x77c0fd476d8236 0x1dc608e81d88edf 0x7e212dc25b072d 0x7620eec1dd0352) (w 0xf0a3b9c1d502f2 0xab23bac2bd056a 0x19c0ad4777856a 0x1cde125873680cf)) (q (w 0xc4215dc2bb0c31 0x1ada30cc31700e2 0x16c414c46b7856a 0x1ac414c45b1841a) (w 0x172c16446b1852a 0xf4c1e245cb860e 0x1bc0e8477982c6 0x1d4356477b83aa))) (q (q (w 0x16ce2d983148d5b 0x190a383c70707e1 0xeca392c63b0e4a 0x5ec0b842c7858e) (w 0xb6c3b282de8efb 0x1dfe225813a8ecb 0x18ca228c10d08a1 0x68c2fd46338c4a)) (q (w 0x5e40fa45fb881e 0x17ea3c1c12f0f03 0x64c0ec478583be 0x169e0d185a68f0f) (w 0xb7a2d4c5a903f9 0x1ac00447898e9e 0xc5c15b82648f17 0x5ec0b742658632)))) (q (q (q (w 0x12923c6c3c90786 0x8b411144a58346 0xa9c3c7c2e105ba 0xf0c0bd83c88f23) (w 0x4643714793854a 0x169e20785a68f2b 0x16a2252c40f0949 0x13240e247978346)) (q (w 0x18bc15a82de8993 0x55c2fd4799843a 0x61e0c381c28f37 0xd620e1c4b506fd) (w 0x85c10344b58412 0x3d40b981968f3b 0x1e7e38180e7018a 0xeda22fc45f076d))) (q (q (w 0x112c09c47a18bde 0x110622081388f47 0x1e9611b822f05bd 0xd2a3d3c04d0279) (w 0x5f40da436186c2 0x1c723d4c3f50cc6 0x9a41c847ab8806 0x18ca3d6c247062e)) (q (w 0x1ebe17082dd042e 0x1c2a1b9c7a506e5 0x11442ae470b8296 0x1ec628c84fb0aa2) (w 0x1ece052806d017d 0x74a3dac3cf0785 0xadc18b46d98db2 0x127e24f87b7855e))))) (q (q (q (q (w 0x1ee60018007011d 0x1e2a3ddc6b5017d 0x1ef60cc8195010e 0x80c19686c10b65) (w 0x103c03f87968d83 0x1efe1d4859c8f2f 0x1e123e0c39d0819 0x8bc112478582ae)) (q (w 0x89611682248f87 0x10601f80410bd9 0x19d21dac3470769 0x7240b745ed879e) (w 0x102413081790722 0xe423e2c399080e 0x101c20483090392 0x101620285fe8393))) (q (q (w 0x101420581cb062d 0x163c0e48385070e 0xbc411b849d07e6 0xf0c03987c5040e) (w 0x7263ba83cf078a 0x3241cd81ed0811 0xfd4331858f02ee 0xf141e180730392)) (q (w 0x83413941c9879e 0xe1e17a849c85e3 0x1dd411b82070af6 0x3140b781cf071a) (w 0xf0c039823706ea 0x1eb41c34405878a 0x17fe3ba8237040e 0x943d6c0a70011)))) (q (q (q (w 0x127416a82d30176 0x1cc062816f0eea 0x5bc05583c50786 0xf141e18073018a) (w 0xdd42ff810301ee 0x15ea081c237080a 0xa5c055816f848e 0x1cc08183f30b1e)) (q (w 0x1dd41c383c3078a 0x19041fa41038746 0x40c1c3c3c50cc6 0x152410682748207) (w 0x132c20844058a52 0x44420d843e8997 0x51c1d580e88223 0x10fe232827081d3))) (q (q (w 0xf722bdc0a703a9 0x163e2068409057e 0x17fe1e286af0b15 0x1c423e2c0730631) (w 0xadc15647c783da 0x102413483a08f93 0x1f362c887cb8816 0xafc206812d0741)) (q (w 0x51a3e6c7cd040a 0x1cb420347cf80a6 0x3e407a81468e5b 0x1f4e17a81ba8fa3) (w 0x1e3a3eac64b0789 0x8fc13747d78756 0x1f6e3e880e88fb3 0x1f7618c862504a5)))))))) (q (q (q (q (q (q (q (w 0x1f7e0448053017d 0x7623f0c0e10335 0x5c40e947e380e6 0x1a963c586a48fcb) (w 0x1f923f3c365075d 0xf3c20447e58bc6 0x1fae0f581d08fd3 0x3da35cc3cb0d71)) (q (w 0x3de1f983f5046e 0xf7c15e82030d29 0x166c206469581ee 0x1fbe225848e8fdb) (w 0xd523f8c23f0609 0x166c36542c7858e 0x40411b83768fe7 0x31c0f9423787de))) (q (q (w 0x15e427441f183e2 0x80c30641f3868e 0x15e60bd819486ef 0x183616d822f0d09) (w 0x6640ca806b02e5 0x1d543a883b88feb 0x16fc2264751852a 0xb6c11783f68fef)) (q (w 0x75408c878a8ff3 0xb5435b47fb83a6 0x1eae15f87aa8d6f 0x1f823aac3370ea9) (w 0x8c437847e1811a 0xa6619c82988de3 0x13aa3fcc2f70ff1 0xcec00644eb8672)))) (q (q (q (w 0x177620985dc801b 0x172a358c3390d61 0xcec35f45cb866e 0x1d5e19b87568d7f) (w 0x1f5a17bc2f70e85 0xcbc32d4743875a 0x196e209870a865f 0x11d2385c0070f29)) (q (w 0xcec2d844758672 0x130619d84c08b63 0x1e5601d830d04a9 0x1f5e35783e10789) (w 0x1c0a00cc0190da1 0x7a42ee46d181c2 0x118a3ffc51f0ffb 0xc0584801808e))) (q (q (w 0x5ca401c0bf0163 0x88c16f480580de 0x65c0bd8804900f 0x81433e4805817e) (w 0xd8c1e2467d8406 0x202e07381989013 0x20363de80e10011 0x2fa407c1ef0815)) (q (w 0x8fc1c048118102 0x205615c82dc9027 0x17fa250c4a103a5 0x11409a481782d2) (w 0x3221cfc39f1033 0xae41ef481b82ba 0x15741e68558903b 0x91414b8342903f))))) (q (q (q (q (w 0x14441e685129043 0x208e1d5834a8a23 0x74a15fc2bf0e49 0xf22056c0ad0f8a) (w 0xa941e147c580e2 0x209e1528682904b 0x762389c7130721 0x7c0cb406980d2)) (q (w 0x65a414c1690df6 0x7e00f80dd1036 0xb74170822d0c3d 0x20ae17487548c3f) (w 0x1f2c2c7875307b9 0x8cc11883f68ea7 0x85610a8282905b 0x4c63a981310b1d))) (q (q (w 0x206a417c085032d 0x20c60cb819901be 0x136c18186b907f9 0x1ae62b784e10932) (w 0x20ce1f9876107ed 0x1a0a41ac1570311 0xf7e3b083df0572 0x185a3b0c1eb03a5)) (q (w 0xa0a30bc039007a 0x103c2d44837817a 0x20e60ce87fc8b53 0x137c1e3483b8796) (w 0xa3c22f81c6907b 0x71e18b8311012e 0x117e29280d30a09 0x70e08681c30b09)))) (q (q (q (w 0x14aa40cc1231031 0x34c13b483f809a 0x4ec2cb827084ef 0x1e8e3d184108b2f) (w 0x210628980d30a99 0x210e11582310ac9 0x151a422c0811019 0x9cc138820d047e)) (q (w 0x211e20a855a8a8f 0xe4419783a7023d 0x192c1c58120823f 0x18de0638636865f) (w 0x22213c4270609 0x114c1fd4849806e 0x7fe27181fe87f7 0x12cc0e286cd0701))) (q (q (w 0x25c05f44538aea 0xf2435782ac8967 0xffc1bd8304855b 0xffe102873a86f7) (w 0x17f2366c6470685 0xf3c20545fd82f2 0x3060f280c08e77 0x1e9a0f2c10d0995)) (q (w 0x52c09c44cb81a6 0xe8c1a783649097 0x70608681c0909b 0x3de07b817b0d29) (w 0x5ee0bf817d0811 0x1b5234ac3470771 0x107c1cb415f82be 0x107e1ed87ca872f)))))) (q (q (q (q (q (w 0xd1c27286090701 0x5e40be81948c13 0x1ca60b58728909f 0x132608684c90b09) (w 0x762428c04d0275 0x7f226cc1d309b2 0xfda0d0c1a1029e 0x1eac1fa485386e2)) (q (w 0x138423381b890ab 0x1dae0d1876a90af 0x1d5a42cc3cf0939 0x12840e8485b8412) (w 0x52c02684208943 0x21760f4855c8843 0x66242fc15508b9 0x4f40fe80cb033a))) (q (q (w 0x218e42e81f890c3 0x1d86064881b0ec1 0x222b9c5730aa9 0xfca432c34b01ca) (w 0x4342a843bd877a 0x93c00448678a32 0x21ae106854890d3 0xef2436c04d0a45)) (q (w 0x4342ab43bd86b6 0x8c3cf486f8a3e 0xf0a438c4c50e06 0x1ade1e7843b0d6e) (w 0xf741ce82b90cd9 0xf72439c40b081a 0xed240ac5f9102a 0x21d62ac8551103e)))) (q (q (q (w 0x1ef243bc24d0011 0xd9243cc00901ca 0xdc02c43c18782 0x1e56130879490f7) (w 0x1f62178c33b05e1 0x1ac2b447d98672 0x15a6198869c80d7 0x20f233ec2b50cf9)) (q (w 0xcdc2a3469d82da 0x1fc619c87f08a8f 0x1c521eac3d50ad1 0xcdc3a842318462) (w 0x47e1cc811e866f 0x15222b4c037093d 0x1bda38ac55b10ea 0x1f7415782b7040a))) (q (q (w 0x14d440f863e8def 0x743c4463f8ab6 0xcac1a140198032 0x1e261a383368ea3) (w 0x94638983a504a1 0x2229ec20d0a79 0x18b4342483d82ce 0x66a43ac2a50c36)) (q (w 0x81a1e0c2370782 0x2142de46d78dae 0x1bec0a086348b7b 0x192c3ea88170fae) (w 0x135c327414182d2 0x9341d747d782d2 0x214324487d849e 0x135c38c487f82ce))))) (q (q (q (q (w 0x100c18b44d782ce 0xd2c01e8675055a 0x19e633c81d303b2 0x1c660ea81ed0ec1) (w 0x1d8233cc1690cf1 0x19e238cc719022a 0x20f40e94679800e 0x110622081fa8ec3)) (q (w 0x1712440c04f0899 0xad440348838102 0x1a52403c2b10406 0x201c3c74695852a) (w 0x138423385f2900f 0xf4003849e8be7 0x1d82442c7330ec2 0x93c24f47618ed2))) (q (q (w 0xd42264769800e 0x1a3e039868e806b 0x2fa443c08b05b9 0x128c25a4889806e) (w 0x12d603787c48947 0x1cca3e2c3471025 0x1b7201ac885006a 0x1efe3df881385ea)) (q (w 0x222e19d845b0a2d 0x6740cd853502aa 0x2ac1d48879010e 0xc07288130f7e) (w 0xfd23dfc097000a 0x7c41cf4805900a 0x1b2c1458342873f 0x6c4064839f0656)))) (q (q (q (w 0xe940918297100a 0x1438180dd0006 0xeb4043805502a2 0x191c310412387fe) (w 0xf240cd86af061e 0xe7e3df83a50696 0x16de0ef840f0b6d 0xf3c195872d101d)) (q (w 0x5542db8518900b 0x48c307839f101f 0x19541d68097010e 0x1a343f641238156) (w 0x1c0a1cfc2070e4a 0x72c0cd4813800a 0x8c10c839f1026 0xb7441382df053a))) (q (q (w 0x1efc091808d05ea 0xfb439c86208247 0x152a310c1970336 0xae434347398246) (w 0x864058864f0562 0xbd416e82df0046 0x1efc0918739011a 0x5540e04123800a)) (q (w 0x32c233819b0aea 0x434207844103f6 0x1efe12282968e73 0xc5a409c821062d) (w 0x15432a46298c52 0x20860918087017e 0xbd416f801d0f75 0xc0918821011a))))))) (q (q (q (q (q (q (w 0x208644585348247 0xaba39cc1df0e71 0x1ce428c488b8cfa 0x2ac30787398aa2) (w 0x1541d284fb017e 0x19541d680870caa 0xd1c2298466911b 0x103c2af81df0ede)) (q (w 0x1dbe40b882888a7 0x10343de863703dd 0x18b415d83e10e5e 0x199430e82ef05e6) (w 0xa944138793104a 0xaee44681230006 0x1a0c16f829d0dc9 0xc3c141472f8c5a))) (q (q (w 0x15416f844d0682 0x2234046821d0c5e 0x1c0c055844c861f 0x23400280e100a6) (w 0x223418783af0f27 0x146a15dc34b0576 0x116c28f481788b6 0x103c40b85f108b7)) (q (w 0x13fc0a584528be3 0x14742a685550ae6 0x158441f845088a7 0x1d622a6c51b0aa6) (w 0x154e27e85010baa 0xd3c1b282370331 0x1af436e821f054a 0x223404682bb01ca)))) (q (q (q (w 0xa9430d872e846f 0x14740d785f08577 0x1e9c29445738b6e 0x119c2b685530b6f) (w 0x1756307840f03fa 0x14b427f804d0b29 0x5540cb819d0baa 0xb7c06582e30ae6)) (q (w 0x2ac14788710e06 0x5bc30d8741012e 0x183c3978201040a 0x48c002830f0f26) (w 0x223404682370576 0x152c11bc2370746 0xb7c14f86e48577 0x322187c62d0d06))) (q (q (w 0x193c31b86d501ba 0x2c441481690ede 0x8dc0918055089a 0x11322b9c2bb011a) (w 0xaec11b80b18162 0x14c32780b08b2b 0x8dc2b983af01c2 0x2c61a582bb011a)) (q (w 0x143cc82b10c5d 0xaec04683af0ae7 0x1400c45d5846e 0x73c3e880c88033) (w 0x20343f0863702ba 0x6422685950baa 0x48c00280030162 0x6615d808d046e))))) (q (q (q (q (w 0x2c610083990d41 0x48e2a083390a51 0x6600c8237074a 0x23400183c110f1) (w 0xbbc158821f01ca 0x1af400282370dba 0xa0a00cc2bb0032 0x24116824d00a2)) (q (w 0x70210fc3ed05fa 0x10c05b41c183be 0x56c000817508ee 0x71402580cf0132) (w 0x21bc2c281c10272 0x153c280855703be 0xb943ff81df0bba 0x15d42b68535059a))) (q (q (w 0x11a420e84670b56 0x1942000c40f03fa 0x3240928001022a 0x6cc11480090056) (w 0x183c2c582070412 0xcac19483090506 0xd0c05c80bd0636 0x60c0ce817f043e)) (q (w 0x20403a83b10032 0xf141e586af0c8e 0x61a583c9051e 0xcac19e85b507c1) (w 0x168c06280c3062e 0x40ca88770d16 0xf1435780810032 0x164c0e040018696)))) (q (q (q (w 0xae2b1851d0cb6 0xba40fe84850599 0x13fa025c40f035e 0x8242a8804b0056) (w 0xcac19e828307ea 0x183c323828f077e 0x14432e8319062e 0x64429a80a9049a)) (q (w 0x40aa81690012 0x20403a834b0032 0x2a433d4001875a 0xac00c80088057) (w 0x61a587290002 0x1952025c11903b1 0x632a83a50002 0x184c00483290b9d))) (q (q (w 0xa9439480190116 0x2dc045878e816f 0x221a05bc2a50032 0x2dc1a5861b0c5a) (w 0x152a000c001054a 0xd0a05bc0010116 0xaa41e440cf8b36 0x183c407415b82d6)) (q (w 0x25c3fb83ad0c92 0x56c0048051089a 0x2dc00c80010a96 0x5d61d2834a816f) (w 0x60008123016e 0x1aca05bc1670db1 0x2bc24f41c18c16 0xeb43cf421f800e)))))) (q (q (q (q (q (w 0x8de3db8318845b 0xc4414e82d50d99 0x54e0a983108553 0x8b215dc3ad0989) (w 0x9341548317015e 0xaa619580070032 0xe84063813310e5 0xcac336829d0952)) (q (w 0xf0601382388673 0xb6a1f0c2490621 0x17e432f441d84f6 0xcac26180c70266) (w 0x121439b83a0890b 0x127e1ff832b0986 0x183c27d80b90e71 0x424f83ad0c52))) (q (q (w 0x2ac314458b8656 0x29415145938656 0x127c2c9858a8547 0x222c5c3a50002) (w 0x168c15487bb04fa 0x9f600080190116 0x9e437442a98b16 0xaa414b873d0686)) (q (w 0xcac000827d07fe 0x81413186e884fb 0x18642d082368553 0xaa41c283a087ff) (w 0xcac1ff84c3090a 0x1be2154c0190002 0x97c1bb84a9070a 0x9f41ff82a90686)))) (q (q (q (w 0xaa600c80010656 0x14e41c2c33b0a59 0xc5c1538848890b 0x22c2d1878f017e) (w 0x29434787dc8b17 0x924203800907da 0xffc14b86eb04c6 0x189a2c9c0190656)) (q (w 0xe9c00480590102 0x1cf412f86f9049e 0xffc15485930686 0x64195827d0b16) (w 0x15c3d8427d8002 0x29444180bf008e 0xaa613e83a50102 0x24054824d046d))) (q (q (w 0x8de00080190552 0x13142de833d0e99 0xac2e280bf0012 0x6411b808b0b46) (w 0x202a154c655046f 0xd43c080c30c6e 0x24440879f0c92 0x22c2d1878f054e)) (q (w 0x400c82370552 0x8c4146403584fa 0xa7437f822287ff 0x22c17a878f05be) (w 0x9f401a82370552 0x152c01ac0010032 0xa04037844c846f 0xaec1d682e10c92))))) (q (q (q (q (w 0x64004808b0032 0xae4392406f846e 0x1443fb822c84fb 0x8dc045806f000e) (w 0x1132037c0010032 0x1314038819b028a 0x22c3c7880700e6 0x401a806f0b3a)) (q (w 0x2a427640018032 0x14b41e686a6806b 0x14d419d852b0a5e 0x14d4174838480df) (w 0x2143c8406f80de 0x5161d48000810b 0xa9c300422d8caa 0xa061f0866c846f))) (q (q (w 0xc5a154c1e903f5 0x113415dc3ab10f6 0x40a2822d0b46 0x1e7416f40198032) (w 0x641948327067a 0x48c11680010116 0x29c2dc4001828a 0x130a00cc7f702d2)) (q (w 0x51617a862d04ce 0x19b2116c40f07f5 0x1a3419c43858d76 0x41c38943398952) (w 0x71e12f868d038e 0x81c26886ad0b19 0xf340ab81c70832 0x69406985a8838f)))) (q (q (q (w 0xfee126821e87c3 0x113632182b90839 0xb6a261c2630985 0x9ee13d86b30572) (w 0xbd434481530709 0x428744c5854a 0x18b43ad820689db 0x164e18482828b17)) (q (w 0x190a108c2110b35 0x114428142bf857e 0x428a850d09de 0x428284ef009a) (w 0x144c28886a688a3 0x22277c0010a2a 0x21742b545118492 0x55c28f4595903e))) (q (q (w 0x154c1f3854d079a 0x116a2d0c451081e 0xf9c2d0854d079a 0x11ac26a855b0aa6) (w 0x2ac22881a303fa 0x1146307840f012e 0x11ac26a83e90ab5 0x13bc1b381a303fa)) (q (w 0xb4c15d801b06ca 0x183c2288625017e 0xd3c171840f075e 0x157c2fa851c8037) (w 0x143c0d185950577 0xfa600080970156 0xc5c15380530a21 0x6c1f48625017e))))))))) (q (q (q (q (q (q (q (q (w 0x2e4319401b85c6 0x17d428c43e985aa 0x2ac27681a30ab2 0x12a41318317012e) (w 0xbbc31683e90036 0xb841b0878c8037 0x18cc1f480ab014a 0x6e000801b054a)) (q (w 0x48a170c5f50a2d 0x21d42ca401b8036 0x186a1b0c2e30746 0xbbc3a0862d054a) (w 0x25c05582ba87d3 0x144c30d816f054a 0xbbc1f483610c56 0x48c000801b0ed6))) (q (q (w 0x48c31e8343067a 0x167431e86688037 0x19dc41042bb8036 0xc543b580970156) (w 0xd0c15d82a1057a 0x6c2ce863d0002 0xd8619d852e85df 0xaec10282b50cd9)) (q (w 0x6c2ce863d0686 0x14ac17085048577 0x2ac3b585350676 0xd0c15a8315012e) (w 0x1bac103859d0002 0x167431e82ef0576 0x34c2a4401b8036 0x21741fe42bb8b12)))) (q (q (q (w 0xaec28742e1881e 0xf2c1e281550577 0x169426e82e105df 0x183c0fe846708d2) (w 0xea41d6834b09f6 0x1dac18d801b081e 0x19ba1f4c55d0002 0x156a228c0010ed6)) (q (w 0xf9a1f4c59b07d2 0x11ac2d284d505de 0x13ec30781fd08ce 0x103c1d4834b075a) (w 0xd0c3b582e30036 0xbbe2ad800107d2 0x15741f4c81f0ff9 0x116e000876b0636))) (q (q (w 0x116c1a182e30b29 0x156c17780010ed6 0x119c25182828953 0x34c2ef81b9008e) (w 0x143c20783ad09f6 0x15241a384c30002 0xea43b585590aa2 0x42cd80cf0c5a)) (q (w 0xbbe25482ef0036 0xfa2251c0830e91 0xfa62ae85410642 0xbbe17783a50035) (w 0x152a254c4a30011 0xd0c31e84c385de 0xbbc3ba82fc89df 0xe941d4834b09de))))) (q (q (q (q (w 0x165422945118036 0x1dac15a83150156 0xb8c000833d05fa 0xea41d283ad0a22) (w 0x130c27782ef0036 0x15f415e86b288a7 0x114c19582fd040a 0x130c27782ef0036)) (q (w 0xaf61d4834a8037 0xa8432e80ab0f19 0x22418742ef8002 0xbf617984a90402) (w 0x427d83e10a1d 0x13fc42085a8861f 0xc3c1f0c0010a26 0x185403a860f0a92))) (q (q (w 0x1dac09183ad0752 0xc3e2a580010036 0x157442e881f07f9 0x15643c2851888a7) (w 0xd861b0853a8987 0x13be29b833b0a55 0x2a41a583890cb1 0xbf430f8699042e)) (q (w 0x415288270aca 0x116c17982030402 0xc3c17987510686 0x195400dc55b0036) (w 0x55415d84fa8403 0xb84101c3cb078a 0xcac2ae834b0002 0x80c1f342178636)))) (q (q (q (w 0xc3c10b834305c6 0x137423385a50696 0x7f423584d508d2 0x183c20780010ed6) (w 0x8041d483a5075a 0x144c03f83e08407 0x85e000876b0a72 0x7f423584d50c7d)) (q (w 0x80c20780010ed6 0xea41d6860f042e 0x1d4215dc01b0402 0x85c10182bb093e) (w 0xc3c1d483ad0c1e 0x159200dc01b0402 0x1e32100c6550f3a 0x7d41a586170e66))) (q (q (w 0x6d406188690012 0x2e41f8865907a6 0x1a6c30f860d0ff2 0x415288270946) (w 0xcf419483270402 0xcec28242018caa 0x1952101c0010a0e 0x48c10082178d12)) (q (w 0x68c28742018036 0xb8600087fd0577 0x87435142fd8636 0x2fc053886e843b) (w 0x15b403a80090272 0x119c2d4821d008e 0x68c0dc80d30bbe 0xf2c17e85150a9e)))))) (q (q (q (q (q (w 0xeb4307864309f6 0x103c25183a9074a 0xcf437a82010002 0x152a09cc54b0036) (w 0x6c09c81b98d12 0xc9c194858a8273 0xbf60698796843b 0x145429d854f0a02)) (q (w 0xd2c1c383cb05c2 0xcf410e83a90c1e 0xeb41d280010636 0x876100801b0272) (w 0x1fc28685d90a05 0x42ba85ab059a 0xb3423382a8859b 0xbf42a742a9881e))) (q (q (w 0x183c10482a90a2a 0x14d414183a9051e 0x25c05580bb0622 0xb8c27d88130f7e) (w 0xeb410e86890686 0x6c1008139074a 0xe0c1d041398002 0xe1c0da8409018e)) (q (w 0xccc21d86630f52 0x85c1e78001067a 0x5d2100c1390036 0xcf41c381758752) (w 0x4e400d83cf0002 0x5d424e42178402 0x20140bc85c682eb 0xe9440980ab057a)))) (q (q (q (w 0xd0c39d82f902ea 0xf3c10082170d12 0x143a09cc01b0272 0x1ea20bac0010986) (w 0x1fec0ba41798e3a 0x1d404480b9075e 0x1c1c31e836d0f4a 0x48c195832702f2)) (q (w 0x5d632a8001067a 0x10ac0aa81d30a31 0x183c000850f0b4e 0x1d405c83a70576) (w 0x1c1c31e836d0f4a 0xcf4195832702f2 0x195409181750002 0x145a0bac1390036))) (q (q (w 0x14d419d807f0f0a 0x50c0ec42018406 0x1cc3d984df042f 0x8040558315055e) (w 0x13bc17c82970dd6 0x5d434483430b3a 0xafa0bac1390036 0x4e417b80cf0752)) (q (w 0x152c00d833d02ea 0x2405687b0843b 0xa0c023805500a2 0x1c1c392822f02f2) (w 0xc9c00083a50752 0x6c19e821d0656 0x2b60ba83ad0272 0x169c0aa81d30985))))) (q (q (q (q (w 0x9fc18680bf00ea 0xeb430784ed015a 0x4e400d800102f2 0xc9c195833d02ea) (w 0x6c0dc80ad843a 0x5d43df86e882f3 0x2b41a182f90d12 0x6e0bc81390036)) (q (w 0x1ea439d40ad867e 0xfa42ad4139879e 0x18b414f841c82eb 0x48c00d82890c8e) (w 0x43b5817482f3 0xf54323417582f2 0x9ea0bcc01b0512 0x2b40ba81230512))) (q (q (w 0x6c323801b0682 0x48a0bac54b0246 0x191c145844d0752 0x6c091817505ea) (w 0xa0425441758a96 0x6c19f8341054a 0x1ec02441b982ea 0x3cc252805d00ee)) (q (w 0x12bc1b480ef029e 0xf94192843708ee 0x207c22982ed05d6 0x137426a842d0b2a) (w 0x1144234846b08da 0x14a4287855b10ba 0x43b58285081e 0xd0437e81b906a2)))) (q (q (q (w 0x209c0dc40498036 0x1de00d834102ea 0x1ff4233832503fd 0x11441a382ed05d6) (w 0x15642a48595103e 0x5d417f80490ab6 0x1dc000876b0582 0xce2024c55d0aa2)) (q (w 0xe14152829d028a 0x5d400d80490656 0x6c145863c8093 0x18b414e815280ef) (w 0x6c1458289040e 0x1240ba807780ee 0x18f442182308093 0xa3203dc01b0656))) (q (q (w 0xb7405c83130e46 0xbd403d80770036 0x81c12f864481df 0x6c11880ef053a) (w 0x1240ba807b098a 0x3cc1af82de81e7 0x3bc14e87250c76 0x1ec262801b0462)) (q (w 0x3be02482f502ea 0x6d407a87d10fcd 0x1acc119882d07b6 0x1c8c129803d051a) (w 0x2e405e82d9062e 0xe14262834f0002 0x1ec03b801b01de 0xfda079c1750092))))))) (q (q (q (q (q (q (w 0x240da86fd06ea 0x101c0c081ef0186 0x99c01a80ab0fda 0x163431886cb062e) (w 0xe141bb82a701e6 0xbd403b807b01de 0x5d400d80010092 0x1d2a03bc6550093)) (q (w 0x16542b581550542 0x1fc17481e90bf6 0x12429a81750346 0x81c000850f0ab6) (w 0x6c2ae82890516 0x694287407b80ee 0x2ac28c40ef8002 0xae416185b302ae))) (q (q (w 0x1acc07785590796 0x143c103807b02f2 0x5d400085350ab6 0xa2c14480ad0092) (w 0xc5a03dc01b00ee 0x1fc3cd40ef84f2 0x143c28c885d0ab2 0x3ce02485350002)) (q (w 0xbbc1f8835b0c85 0xd0432382a307a2 0x6c1458175067e 0x3ce03b80f300f6) (w 0x97c12987b91111 0x6c000833f062e 0x1260ba80ab0092 0x2ac02480ad01dd)))) (q (q (q (w 0x1260ba801b01e6 0x6c144828b0d95 0x1dc0ba832b00f6 0x80427740498092) (w 0x20b441d83f080ef 0x12a203dc01b0466 0x91c127862d104e 0x48c32a80490b02)) (q (w 0x71c2ac40ef815a 0x6c02480010a1e 0x53e1d1804881e7 0x1b1c14e828f01e5) (w 0x48c2ad801b0682 0x1dac077806f015a 0x24c02f40f38002 0xe540c5814d0252))) (q (q (w 0x120c14d834906a6 0x9742b383e5086a 0x169427184d5085a 0x1ffc11682eb05da) (w 0x1d64233846b08da 0x146c0f4866f079a 0x103c079851d0a06 0x1241bc801b050a)) (q (w 0x1bc160812305fe 0x17e000876b01de 0x138c147881f076d 0x7e404b8467062a) (w 0x15840ef81570bea 0x17c2b185150a3e 0x3bc0568123081e 0x1b1a02fc0010ed6))))) (q (q (q (q (w 0x2b432a82a505ea 0xe7a037c05f0246 0x1b1c0a781f1053a 0x1dc00d82f50462) (w 0x2b4091805f00de 0x210c152868480bf 0x474004406f8036 0x12400086df03b2)) (q (w 0x16341c680890e66 0x81c02480ab0036 0xa7402480ab02de 0x2ac18b8315054e) (w 0x46c21084f08127 0x10640aa81d9020e 0x119c17484e30a42 0x103c0f484510ad6))) (q (q (w 0xf3410181a70092 0x24c1b084ef090a 0x2ac0568315051e 0x24e02f80ef0246) (w 0x1ee18d807b0c79 0xe240ec83bf0205 0x1ec18a8317071a 0x5bc14b806f06c2)) (q (w 0xe8c00081230156 0x6024805f0126 0x8c4321827d0d35 0xe8c00d859d05ea) (w 0xffc00d406f8092 0x403780ab02de 0x6024805f0126 0x402fc3a50091)))) (q (q (q (w 0x1be02a80be8003 0x2e40448869062d 0x1ee00080490656 0x99c08f812b0e25) (w 0x1d041468265073e 0xddc0a2858d0c62 0x124091832b0036 0xa9c03d834d0002)) (q (w 0x6c0a283a30d8e 0x402481230656 0x1f8c445407b81de 0x2ac3748315071a) (w 0xcac00d807706ee 0x602480010246 0x6e41a85990c0d 0x17c077807b0001))) (q (q (w 0x442f86b88003 0xfd40ce87088093 0x2840f0804880bf 0xf2c02f40498636) (w 0x104c024405f87fa 0xfc41ae83c28093 0x1242a0407785b6 0x43b140498aba)) (q (w 0x24e00084e080f7 0x1044237876b08e1 0xa3c3b140ad8002 0x124c056808b05ba) (w 0x211c000831b09ca 0x23438040ad8a82 0xf140c8838681df 0x166c1b687a50696)))))) (q (q (q (q (q (w 0x3ce1e783f10876 0x5ea081c049015a 0x22c0e481b50706 0xfc42cd811f8f4a) (w 0x40c21d83cf0cc6 0x166a056c049015a 0x124056810385e6 0x2b63b581fc8093)) (q (w 0x158a091c0010b5d 0x16b2094c413082a 0x1dac2d641458002 0x2174094814f8002) (w 0x5be00c800882a7 0x14640a987450dba 0x54a0bac33d0092 0x14640ba83af0282))) (q (q (w 0x7a429741418092 0x5d615b869e82a7 0x2b20bcc0490a31 0x5ee000841108de) (w 0x22c32786230fad 0x13ec094861102f6 0xe8c0bc833d074e 0x20e41fb41298282)) (q (w 0x1dc16d83cb06be 0xc0411f855080ef 0x7a40fd84670922 0xa3c20986110002) (w 0xbd42ae80770a52 0x4a418d83ab09f6 0x104c27240778a82 0xc0c249855d0002)))) (q (q (q (w 0x428c84d9012e 0xefc1e9869b051e 0x150434d82f50c86 0x1bd4024831b00ee) (w 0x7a421040498252 0x13ec2ae84130a52 0xeec1c883a7020e 0x18e419a82690c86)) (q (w 0x1241d1869b02ea 0x12637a812905ea 0x74c0b181130191 0x1a0c2c3407783aa) (w 0x104c2ae41298792 0x58e08c80088283 0x5d62a480d30a1d 0x10ec330811f07e1))) (q (q (w 0x5ee00084e6823f 0x6962a884750a81 0x40c36b828f108e 0x14a419883330636) (w 0x29c3fd41a78092 0xf0c34181290c9a 0xa3c0d241298c3e 0x211c19983af0252)) (q (w 0x12418d81030696 0x4a60d3852902f2 0x15b40d2c4cb0a91 0x68c30781fd08ce) (w 0xe9c29484fb108e 0x4a628781290746 0x3ca0d3c0010ccd 0x6e6024812905ea))))) (q (q (q (q (w 0xf3c17a811f0b35 0x47e02481290372 0x411f843f0601 0x1cd401c85828253) (w 0x1d14077816e8373 0x5e4024859b0206 0x41644049823e 0x47e00083048207)) (q (w 0xc020bcc0010605 0x416741c78002 0x7c600082d08393 0xc1a0fec0010595) (w 0x413841ff8002 0x80e00082728403 0x9d210ec00104dd 0x42e9422d8002))) (q (q (w 0x91e00086808463 0x1042127c0010ae1 0x427242538002 0x996000856e84bb) (w 0x19ca133c00109d1 0x433f42698002 0x9c600084b884df 0x7ca139c0010809)) (q (w 0x438b41f38002 0x9e6000859684eb 0x109a13dc00108b9 0x41bd427d8002) (w 0x79600081e484ff 0x1e8a14dc0010c11 0x4348429f8002 0xa9600088568547)))) (q (q (q (w 0x9da000c0010be5 0x72213bc07f0346 0x89c1e042a9891a 0xafe0458087044f) (w 0x4e00e80130471 0x7611f85470a65 0x13ea160c8550685 0x15e41fa42c38756)) (q (w 0x8841b242c98362 0xa32110c36f0e42 0x1d9a165c40d0d1a 0x1e1c0a342cd811a) (w 0xdd2167c119015e 0x112c43042d18f4a 0x29c3b842e188de 0xbb6237825285d7))) (q (q (w 0x2137c10d04dd 0x59c0344001882a 0x1cd433c81f480d3 0xcac0e0828085df) (w 0x6cc0cb41c183ea 0xc061d387dc85fb 0xc0e14183a50f29 0x1e043c180c301d1)) (q (w 0x1adc398843a81d3 0xc1e14a81a6860b 0x1afa186c29503fd 0x1bbc2f2430f868e) (w 0xc4e3d982ae8623 0x118a19cc7ef03e1 0x12240bc81f1012e 0xcee23c847b0926)))))))) (q (q (q (q (q (q (q (w 0x123410e86cf03e1 0xcfe22a845708fa 0xcac1d280f30ca5 0x50442386470686) (w 0x50432383430422 0x5041d4873c81e7 0xbd40798349908e 0x4ac06440f3908e)) (q (w 0xd461fa817d0cc6 0x50414582890fe5 0xa542a04353908e 0x44258435d8a6a) (w 0x12341ac836b03e2 0x133426782430aee 0x15241a383b304e2 0x4629a85410aa2))) (q (q (w 0xfd4121c17d0191 0xd7e22785910f96 0x26c14182090021 0x126409d8179008e) (w 0xecc26884cf0896 0x9c411d835f0796 0x15442a48229068e 0xf8c1ae82070a82)) (q (w 0xccc198831b020e 0xeb427d81410686 0x9c642c85588023 0xeb427d86110022) (w 0xd4c1a183310696 0xea40a080f3108e 0x14640ef827c8023 0x28428c427d8a82)))) (q (q (q (w 0x4213ec27d0a82 0x1f0c1414011874a 0xea4001802f0066 0xfdc20081351032) (w 0xd0c19983f50582 0xc4022402f8876 0x7541fa8401026a 0x3cc0a8802f03da)) (q (w 0x211c1a183330022 0xbe1d283ad0282 0xbc0648853040d 0x50442383330662) (w 0x504423875d0686 0xc0c0ea8518805f 0x4f40fb804703be 0x11542d2844708ce))) (q (q (w 0x13ec30780d30316 0xdb41178549075a 0x6c4287807f07e2 0x4442383db02fa) (w 0x3cc29a802f033a 0xd0c1988333040e 0x11642f440338282 0x7c41d6848f09f6)) (q (w 0x84c2ac854906ba 0x8e42e6807f0412 0x6cc07f81010a1e 0x14d410380330192) (w 0xccc198884701e6 0xbc0ce81410686 0x5540e885188067 0x7dc1dc81db03be))))) (q (q (q (q (w 0x126c24a846f0bb6 0x14640f681d48427 0x84c0bc807b012e 0x12742ac835d068e) (w 0xc6c07983ad0c1e 0xe942a885410662 0x15241d2834b0282 0x4442383f106da)) (q (w 0x81c019802f033a 0x5041a183310666 0x1464109807a8607 0x15240188719068e) (w 0xe941d480450aa2 0xeb40a8860f026a 0x100c2ac835d036a 0x150418183cf0802))) (q (q (w 0x67401980c70186 0xd0c18d8333005e 0x4442380f30282 0xa241a482068023) (w 0x90a008c0110516 0xbe33183f50e5a 0x5041ec832d0816 0xc419586cc8063)) (q (w 0x4642380110282 0x44018c2fb108d 0x91414b88468067 0x17f41e240458022) (w 0xe7436282bd03de 0x1cac1e7873b0162 0xcac17c86e9040e 0xcc00880f3108e)))) (q (q (q (w 0x216a022c0450282 0x11c2308283091a 0x2840ef84c9038a 0x2c62a8851910ce) (w 0x34c0aa86210a1d 0x15dc2f783590772 0x1d5c010848b090e 0x15241718209044a)) (q (w 0xcda09ac535052a 0x2dc0aa850f00fe 0x2ec02880090bce 0x2c409a828300aa) (w 0x13ec42c8559068e 0xeb4307834b0aa2 0x15041d483a50a92 0x167c10383330a6a))) (q (q (w 0x3cc0a0884705f2 0x114019801105c6 0x6a408483968163 0x180c0fb8381035a) (w 0xecc26884cd08de 0x154414a8347096e 0x76c29a85410a92 0x984203840d0796)) (q (w 0x81c2ac825704c6 0xd2c30882f910b2 0xeb41d284fb108e 0x44079814107f2) (w 0x2c411d80450066 0xa542ac40118752 0x14d40a0854110b2 0x11624c87f08067)))))) (q (q (q (q (q (w 0x7da058c32b0df1 0xa3c1e383bd033a 0x12ec2378499038e 0xd141a5837d097a) (w 0x1cec42c839303b6 0xccc17a8693079e 0xc442382f9040e 0x8fc17f83790282)) (q (w 0x35c07580c881e7 0x106c0ea843d03da 0x11c09e813b020e 0x50404b809f017e) (w 0x2d404881f681af 0x17841db409183b6 0x102c1c983cb06fe 0x1c3c06b8091081a))) (q (q (w 0xc417c82070666 0x112c23786110282 0x125c301849b0866 0x1fc03c80750bb6) (w 0x71c24a84890eaa 0xbd429a82e3052a 0x43413e4091908e 0x3414c80910a32)) (q (w 0x125c24a847d0912 0x3cc2ac8295038e 0xbd429a82e30c22 0x24611f82ff108e) (w 0xa6405ac3ab0a91 0xa540e384950912 0xbd429a82e30ab2 0x208c42c40d7908e)))) (q (q (q (w 0x24427d80d701d7 0x50442382f905ea 0x24611f82ff06f2 0x211c17c82f501d5) (w 0x35e17f83790282 0x49c00780650221 0xb419b8381037e 0xd1c10684c106b2)) (q (w 0x15dc23e854904e6 0x7fc2f7848b0c06 0xa540fe84870926 0x441d5800f847e) (w 0x35c2ac813705c6 0xb642382f50a6a 0x16c435880470965 0x15640168075016a))) (q (q (w 0xbd429a82e301ae 0x20c2016c23f108e 0x7640f6881b0366 0xfbc1b2406583aa) (w 0x172c07288790412 0x25c2df80a3014e 0xb8c083886700ca 0x1961d8834f052a)) (q (w 0x110c249831d03fd 0x95c13c813b050e 0xbe401882070c22 0x143c032804d108e) (w 0x1d403c807d00fe 0x24411f83790282 0x14d414a802d09f6 0x252032c84705ea))))) (q (q (q (q (w 0xf2c059836f0e0a 0x5540f683b70192 0x123c21881d903aa 0x14d40fe84870bde) (w 0x1c3c04b82e305ea 0x211c17c82070666 0x43428c81410062 0xb427d8091020e)) (q (w 0x7f4243849303fe 0x14d414a82e300ca 0x24611f884705ea 0x112c048861110a1) (w 0xa5403281fd091e 0x211c17a853505c6 0xfca032c02d09f6 0xf3c0fb819d06b6))) (q (q (w 0x504199873b03b6 0x211c01882f9040e 0xdf425e846f0c22 0x1a4c42c8393068a) (w 0xccc17a80650ab2 0xc442382f9040e 0x13ec11f82ff0282 0x16c41384065805a)) (q (w 0x1941a58549009a 0xbfc11f802d09f6 0xbe417a853505c6 0xb61bc8141108e) (w 0x146404b81db0991 0x1ba436283170e76 0x504199861105ea 0x211c17c8031040e)))) (q (q (q (w 0x12fc006841680cb 0x112412d848908fe 0x49404c809d088a 0x13240e1858504f2) (w 0xfe428c886703de 0xbd429a82e30282 0xc440ed8379108e 0x98c3498605081a)) (q (w 0x184402680650476 0x15041bc82f5026e 0x81c0a08333005a 0x3642382f90062) (w 0xabc1898073042d 0x179405582630d26 0x1b0c08140658d8a 0x68c0ab81868123))) (q (q (w 0x20340a3850f0196 0x189404b80a50176 0x8341a38091051e 0x4ac09783ab0a92) (w 0x7bc1e583ed03b6 0x1814203840d0ab2 0x14d417182630d26 0x13ec0328519006a)) (q (w 0xccc0168541001a 0xbd417c8031040e 0x1f52048c141108e 0x1ba41e788050bfa) (w 0x3427d80650122 0xbe4103833305ea 0xb42a08031108e 0x44294400d8282))))))) (q (q (q (q (q (q (w 0x1961d384fa805b 0x32c0aa81950a1d 0x7dc09e83b70346 0x121c237844b0bde) (w 0xe8c2a44091891e 0x183c02680910532 0x150414a83a709f6 0x1bac1e583ed03b6)) (q (w 0x1a4c203840d0ab2 0x14d417185510732 0xbe4103833305ea 0x340a08031108e) (w 0x11940e3400d805a 0xc61068295043a 0x24611f83a30aa1 0xfc14840958a82))) (q (q (w 0x124c02d81ff0086 0x8042408479085e 0xeac27d860f009a 0x15041a18285012a) (w 0x8342a4820b041e 0x6a4020403f801a 0x17402d81f701da 0x112c21781db027a)) (q (w 0x41c24081d508de 0x8fc02682790402 0xeac2a884fb0c1e 0x28404d85190746) (w 0xd0c142803f012e 0x15241078541001a 0x134032403f841a 0x1063ec82030aa2)))) (q (q (q (w 0x404021c1330191 0x1a4c39d81390d2e 0xa542ac843b0b9a 0x344238141051e) (w 0xc7c239405b8a82 0x8f40ff81c7013e 0x1e403e82e705ca 0x122402d81f10206)) (q (w 0x10423c847b0926 0x341a18285007e 0xe8c26f403f8a82 0x2440ff405b8756) (w 0x124c02d85190142 0xd0c142804108f2 0x88c1478541001a 0x1a3434982b1000a))) (q (q (w 0xb7c2c682dd051a 0xfc29a88470282 0x341a1801106ee 0x8fc026827880b7) (w 0x154427d860f020e 0x14641d183ab03b2 0x1bc441a81550446 0x68c0c485590ca6)) (q (w 0x1204287813908b2 0x10405c80890116 0x5041bb805b00ea 0xd0c14288470022) (w 0xfc29a8541001a 0x1bb40d9804280b7 0x10ec349873b0272 0x16c10486530087))))) (q (q (q (q (w 0x50401f853506ee 0x341a188470022 0xf6c0be865e807f 0x5cc35485a280b7) (w 0xc5c346840d03da 0xb7c2c68631051a 0xd0c00885bd0116 0x32439683cf001a)) (q (w 0x211c0a0803f00b6 0x211c01f805b036a 0x1b4c178405d8282 0x183c2a4804d03ee) (w 0x77c1d383a309f6 0x97c37c870d0a32 0xf3c02e85350dd2 0x67402d80c90e5a))) (q (q (w 0xfc14288470022 0x16e00683430282 0x1ba401a86fd0011 0xa341ba825f0c32) (w 0x16c21d83f7105a 0x50401f88470022 0xb2a02dc00d0686 0x1b1405c81ef0b1a)) (q (w 0x341a18011062e 0x1f6c3f3405d8282 0x3e407a834f007a 0x8cc41688690012) (w 0x20c05e80890456 0x97c31882070116 0x30c062801100ba 0x211c0a08663079e)))) (q (q (q (w 0x16c01f800d0686 0xe9c06984fa80bb 0x1524106833f0316 0x67428783a300fe) (w 0x1be4119882d0e3e 0x14d4374825f040e 0x16c33183cf00ba 0xd0c14288470022)) (q (w 0x16e0a0803f001a 0x16c1ec802f0cbd 0xfc423800d0282 0x4a402682c2805f) (w 0x17341a780330aa2 0x8342a4836d0746 0x166c18d8847001a 0xbc19585410662))) (q (q (w 0x8f2019c5350282 0xb94031803f80fa 0x1d5c1db81c703e2 0xfc42ac83cb06ba) (w 0x8a418d800d0b9a 0xbc19585410b36 0x16e42385350282 0x7c4172809b007d)) (q (w 0xd743ab803102f2 0x15042cd82290636 0x14d40a0802f0656 0x15241aa834504e2) (w 0x129c02d836706da 0x11ec24985ef0912 0x211c019804108f2 0xcac2a083310b36)))))) (q (q (w 0x1462018c141005e 0x77c28781070b06 0x7dc0d2813b03b6 0x12b4026846f0896) (w 0xe9c1aa84fb0c1e 0xdb41a2834b0a92 0x17340ce885906ce 0xcac2cd88470876)) (w 0x504017800d0662 0x67 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139531660124684344),(6,1777793),(7,38219483339953234749107726690451570710),(8,1695873),(9,8560262142083443318919),(12,8966085996559346000006),(13,34758831188952601950634006),(14,6774904233079173723743311811403790),(15,6899911046515666509959),(21,120410416005259),(22,1056846),(23,14765006927),(24,117656401870927),(25,1094492365852893254),(26,120960977576075),(33,1139547611231650008),(34,15827788350986566361114),(36,1094496220117393614),(37,842270998598467723),(43,8634008574435555172495),(47,7708108006276379245455877534613563),(50,1925166),(51,34457448261756137867935784),(52,842273747041968275),(53,103366643605651),(55,113809789468807),(59,8965964399368870363290),(61,1558296054712647739),(66,69521315270132644193656966),(73,3383424),(86,1441288232415264816),(88,626470808524551736640463814860),(91,626468388938756412872705859722),(96,1747430194484248616),(103,139102718132424),(116,623978908260229533159916683398),(119,972895730502393991),(123,76171514204267911373545639),(129,1540279456911474758),(135,32340684347767820887670790),(143,1558296054712582170),(145,8590426160),(152,76473708765685620539818161),(156,9335174031209676865718),(159,11142315338119445266446),(160,2064513),(162,8590426168),(167,136351656706108),(169,138552290164797),(173,1094498968694874259),(175,1139544311555612853),(177,842269349062525062),(183,8966085996559346057350),(186,126456051392551),(188,1558296054712647706),(189,3440768),(208,175930450829353),(210,11142869291869265068079),(211,576511335945879578),(219,16644513974),(220,1094478076094898315),(224,329432215540722745225565854967342843445387),(227,1558296054712647754),(228,1540279456911376406),(238,175930450862133),(242,4722848401019082522671),(248,1540278906820018198),(249,4722884455657577693222),(254,1540279456911474710),(255,1558295504352788506),(256,1504246261309063182),(257,1504246261309030414),(264,1139532216189706439),(266,7674777890850203615367),(271,8929210537655118815371),(272,5050891987919620723782104919621766),(274,1035947225669755014),(275,4706088545755149215797724698706054),(278,1504245711217672206),(280,1024048),(283,990912328974688403),(291,576491542320398358),(295,576527280542253112),(296,73148720008353628869181578),(297,3539072),(302,3408000),(306,3506304),(307,3473536),(308,35063091961364546388115530),(311,4722848400468722704410),(312,76473745587107379573063794),(313,12323460982407812431886),(314,576524531696156754),(315,3837386685926659776559),(317,576493741612089370),(319,63145347830456800377835441619514777626),(320,8634067138824709456011),(329,34759974995184208725999622),(331,16711885004),(333,4722884455657577725994),(335,576487143736950822),(337,576493741612023834),(338,8590393391),(340,1932092624492609558),(342,8966135553199758000274),(349,1491001),(351,4706088545754927845858890942316695),(352,9187568538578396356792),(353,1892398),(354,118761216123083),(355,35063091988392191936053318),(356,1121515066753458342),(358,972895730905047175),(359,542274261241364605049249054859),(360,1049465171444301974),(368,130872972157224901929197582),(373,129205167079563),(374,2629760),(375,4929195050789858443869563278016651),(379,9187568539678377894089),(382,1121496924475957398),(384,8080619773467974385802),(386,76473745663672971351752855),(387,4722884447410435317786),(390,12765664862997775466522),(391,2332742055024220923773504356761679),(407,124806113878154),(411,34760233285634986286137366),(412,1364638521352568854),(413,101252776682423326230593606),(424,1121530462130905259),(430,119861129666643),(441,1117020816129319062),(443,14295900366),(455,8670992143371883397274),(474,13651113095330943262770),(490,1139544312092729548),(491,1139544311555645621),(495,9298262528113656627335),(509,8929210537655454359691),(523,213856219643910),(527,9335174026259726770348),(529,3449143),(530,136903694680169),(532,3547451),(540,3099395317540793450536),(544,4722636725238720970790),(547,3481903),(549,3547439),(556,3547447),(559,8486430115490425069607),(567,3547457),(568,175930450862136),(569,3099395317538511470598),(574,3481935),(575,3514703),(580,3449175),(582,3514711),(588,3514715),(590,9003105606939157643476),(592,8633923006042299809964),(595,3449191),(602,133605830647955),(611,120409074057386),(617,175934545068088),(619,69520134534379144305860742),(620,1135009922515615898),(623,1053958323832209555),(629,38689869442725882091987023),(670,8486484108109022879815),(692,599229175598796675348692066443),(694,3383599),(697,8929206034605582499975),(699,3481959),(701,103366643761291),(703,100615380738099),(705,1094478076094898346),(706,11142315338119512449038),(707,1094477525801844870),(711,9335169527061367193780),(712,139104596893867),(713,66801232157986431163744398),(717,16980353224),(721,14698111110),(731,1360200340385161254),(733,120409073827982),(735,12550627462),(736,96217603424395),(737,102816082477195),(738,113811198787734),(739,1139547611231699122),(740,103366642786331),(742,1139547611231748312),(744,8929260079443331440723),(747,138554169442365),(749,3449203),(753,102816753819802),(754,120960977617083),(755,8633918497494601515146),(757,15436898479),(758,9335174031210079281335),(759,3416435),(763,986406529451647123),(764,1117027414004408500),(767,9298276039463032791218),(768,990912328639144083),(769,3481963),(773,1103514963975757970),(775,1425457),(776,401455),(778,118211393167510),(782,118211594215559),(783,995413729243398294),(786,120410617782426),(790,14564384972),(794,134702725243050),(795,16644513965),(798,14832853192),(800,101717040849064),(801,1121530463070650568),(803,14228791503),(805,1859759),(807,1094477526070509718),(808,1094477526070542490),(809,8929206035155875692742),(811,963886330949066886),(817,136905573990569),(818,1094498968359362743),(821,136903627784342),(823,21475860536),(824,120409141239986),(826,1099011914909311159),(829,113809789468811),(830,14295916750),(833,118761685926023),(835,1121530463070642376),(839,116010826260627),(841,1139547611231781084),(842,111829881547431942942285874),(844,9298276039463033012434),(846,9003105611335123452051),(850,7600864798369482096774),(853,101167352135815),(857,1139544861848600780),(858,12282159242),(863,2170475350252355925755882562535503),(864,1139531116543705242),(868,225331384385924658206475476998),(869,9335174026261874442440),(872,73146875099735434166681735),(874,1139544311555596466),(876,76473192009122789901680778),(877,76473524199153047258488986),(880,73146911988722182323912850),(881,8929066404872709161106),(883,226507985715248),(889,8929264583050610270409),(891,599233709255209296722970951818),(893,1094477526137757862),(894,127008090284167),(897,8929061901822569136274),(900,1441222257891827768),(901,8929066404873044705419),(902,1139539913106481325),(903,1139547609687875765),(904,8929070911221921120426),(906,111834936590392112474538034),(908,9334894775043940892811),(909,8966176069101918019757),(915,1062978719843696715),(916,1094498968963309715),(918,139104597278893),(921,120409141239978),(922,1094478076094898330),(925,1139547611231649980),(926,1139547610359202005),(927,1139544861915447469),(929,968389380350853254),(931,1121529913046376658),(935,1089990971155439762),(937,76473708765685620539818156),(939,12618090910408166268998),(942,1139547609419415733),(943,136903761993935),(944,6936818045462168944774),(946,972895730300936330),(948,73148683042805687247913099),(949,16644489273),(950,1058448728716075162),(951,76171477315281164759916679),(953,102816485294234),(955,981904030141407378),(956,1121529913046163637),(957,103366643761299),(958,1103514961828012178),(959,1950085030084952078),(964,284758551601751309691830812694),(965,98416425255046),(976,1878064824006098994),(980,1121530462130905270),(981,134706416558269),(982,102814740267142),(983,8523382168583801094294),(985,120410684416142),(986,1139547611231699154),(988,117659959222411),(990,101167352037514),(992,1139531665762648237),(993,1049465171377447046),(994,109412029908202684592807978),(995,76473487157030168680571050),(996,995415378779332754),(997,1139544861848338604),(998,1139539362880913579),(999,792729753094504583),(1000,833262149740863630),(1001,977399329055998120),(1002,134156727500975),(1003,73450729886136376067539078),(1006,8634062630277010899082),(1007,118209245298823),(1008,968374537145409671),(1009,950362337122140307),(1010,73146948904731627220058258),(1012,1139547611231781052),(1013,1139513522210095274),(1018,8929061902373466046630),(1024,10334953487),(1025,981886983415644295),(1027,599232500292500697545736077446),(1028,1099011915244781735),(1030,828762948495360138),(1032,100615649910926),(1034,9150688575523980214422),(1037,842273747646120104),(1038,1135041812513841332),(1044,1094477526137757831),(1045,12618117945200271351830),(1046,136903225057464),(1047,968375087236792467),(1049,9298280542513306992820),(1051,936862535504150679),(1054,842273747645841542),(1058,828762948495401098),(1059,2031745),(1061,166029410254886),(1062,1089998668676251814),(1063,103916131229862),(1070,2064445),(1073,175938772926520),(1074,8634098644228005576842),(1075,128655343083563),(1077,126449676312647),(1078,981897974504611855),(1083,986402131471908998),(1084,1040432681274458250),(1086,1035948324442980491),(1087,69521167570066619963170950),(1088,968374536943911051),(1089,932345739924947091),(1090,599229175598801197092744413318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538128,get4 s2538128 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538128 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc06481db0e7d 0x11bc0ce81b10c1e 0x154425683f5074e 0xb1c35f83550796) (w 0x3419585410636 0x166c423837106ce 0x1b2201fc141005e 0x1d5c0f880d505ca)) (q (w 0x11fc246813d04e6 0x10625684ab0896 0x8ec01b833b0459 0xccc18d839104a2) (w 0x504017832b0a82 0x45c1f587f4806f 0x3241cd80370b22 0x1041ab80cb0592))) (q (q (w 0xe9c27d860f009a 0x4401f83470aa2 0x3419585410452 0xd9c1a685490ab2) (w 0xbc2cd884706e2 0x9dc287403f8282 0x15441d3803f09f6 0x150418d8367061e)) (q (w 0x15640a0802f0656 0x4c401403f8a92 0xdc11380c9022e 0x14d442381b3057e) (w 0x166c0188285001a 0xbc195855906ba 0x4e1a680110282 0x143c03f83390349)))) (q (q (q (w 0x13ec307804d0026 0x10041ed83f7074e 0x15641ae803f07e2 0x211c29a80330656) (w 0x4e0a0802f001a 0x154411f834704d1 0xfc1f883cb0026 0xc6c423800d0a92)) (q (w 0x15641ae85350a82 0x504017832b0066 0x8b402684fa8027 0x71c24b847d0756) (w 0x4c1d18551047e 0xc6c019855906ba 0x504017832b0a82 0x3fc00a80268027))) (q (q (w 0x17341fb8239109a 0x824106854906da 0x3401882850026 0x504017859b108e) (w 0x41c39340138a6a 0x183c026813b045a 0xd1c2a883a709f6 0x112c23e85db0766)) (q (w 0x5624d8497092a 0xe9c0e9811d0d49 0x146411f81d50aa2 0x5e403d81c7012e) (w 0x15642a0831b002a 0x824379834d0a92 0x100c20083cb0432 0x124329822f07e2))))) (q (q (q (q (w 0x166c198832b0022 0x3401788470026 0x28400d40158282 0x143c3f2851903be) (w 0x1d404580830172 0x67400a828f0c3e 0x8bc1f883f70806 0x4c02485590ca6)) (q (w 0xcac19883330a82 0x504423802f0b36 0x36016800d0022 0x1c62008c0930dcd) (w 0xa540bc4013814e 0x6e24681f0802b 0x802013c1ed0f81 0x1e8412e401d803a))) (q (q (w 0x48a017c295005b 0x92c18c4031801a 0xde30182668067 0x191a01fc07302e1) (w 0x1061a1840b07b2 0x7fa02dc0c7083d 0x14142868295047e 0x77c151405d8a12)) (q (w 0x77c01840638142 0x1ee154826480f3 0x16fc3b0407d841a 0x7b4064409181c2) (w 0x364048809583d6 0x3240be81968123 0x16fa04dc0d91036 0x3dc38a409f81c2)))) (q (q (q (w 0x7e40ce819702aa 0x5ec12985db08de 0x27c32883a703b6 0x38c04d812b001a) (w 0x3843b040918122 0x24607085bf0122 0x176c38a409b8332 0x1d4a04fc13102f6)) (q (w 0x26c0ce815d09a6 0x176c38a809308ce 0xe9c1d5800d02f6 0x2ce0aa80910c9e) (w 0x44c0f6809f0f9d 0x5ec2ed87150166 0x24432783ab074e 0x59c004815d02aa))) (q (q (w 0x1f3a04fc00d0b86 0x67400680110292 0x27c0d980c90226 0x59c004815d0136) (w 0x2440cd80910b86 0x242df804a8123 0x12e0488081010e 0x70204dc0910322)) (q (w 0x4bc2a0821f0492 0x13c1748147001e 0x154404587bd0a6a 0xeb41d583a70a52) (w 0x156c04d8075026e 0x2440c9815d00d2 0x3e02581690ab2 0x1a4007857b1019)))))) (q (q (q (q (q (w 0x1ad2007c09b0122 0x3e048800f0232 0x129c171842506a9 0x8341a3817b00fa) (w 0x26c4228090813f 0x2440c9804a8167 0xcdc14085408097 0xfcc171860b0f56)) (q (w 0x4bc06480fd07ee 0x15441d6834703aa 0xe9c0a3815502ba 0x15642a4804b032a) (w 0x13c29a86510756 0x24403a808b0b7e 0x1c001800f0136 0x155a007c0b30232))) (q (q (w 0xdc1c0404b8642 0xbac08e86e0806f 0x26e006825c8123 0x1ef2059c2ed0e11) (w 0xee0ea87110076 0xfd205ac11d0af5 0x34e40e82af056a 0x356323875f0e79)) (q (w 0x3242cd80270d95 0x35e426836f06da 0x14fa013c333004d 0x13d2075c543076a) (w 0x13cc27c84f70f12 0x76c01840ed89fa 0xf41a0828281e7 0x184409181db03aa)))) (q (q (q (w 0x8940538051001a 0x3e604586b50006 0x184409180d510b9 0xb0401d40fd801a) (w 0x57407e8283007a 0xee1fb87c300a2 0x64c1d680ed01f2 0x6440aa816900ea)) (q (w 0x14604586b50006 0xea076c00d04c9 0x1ad400181930322 0x14417181690116) (w 0xee1d483ad09f6 0x1461db829501d5 0x14a2075c00f075d 0x15240068551013e))) (q (q (w 0x156403a81910076 0x183c091409f82d2 0x3f60ed80f9801a 0xeac064811503aa) (w 0xd3c001809f0442 0x1ad4045803b014e 0x14d40b4815d0326 0x3f405a403b8116)) (q (w 0xee35a803b074e 0x34c1b6863d0bc9 0x21f411080131066 0x64c0c8815d02ce) (w 0x29c3b4834f0006 0x5a404583fb043e 0x70204fc6b50076 0x92404f82cf025e))))) (q (q (q (q (w 0x22142b4821f07f6 0x22c053803b0ed2 0xc0ae816702d2 0xae4158403b8d6a) (w 0x3d42f180c8813f 0x3f603f81c881a7 0x66207fc2d70449 0xa3c08141018076)) (q (w 0x8c010864e8213 0x4460068010821b 0x456034812b00d5 0x34e328812b01a5) (w 0x199208ec06b0011 0x1a40368115065e 0x34c39a4069800e 0x34e0b481970336))) (q (q (w 0x12d432583630fad 0x14034819b01a6 0xe94294406982d2 0x5a40cd83630696) (w 0x48e05582ac822b 0x7b43b783ed05be 0x32408680d300d2 0x65c07a83c502fe)) (q (w 0x48a092c1690336 0xfb40dd412382d2 0x1c6c1d78123059a 0x1a407280c9024a) (w 0x5fc0cd80f501a6 0x1eb40b48197078a 0x39608a80d300d2 0x34c07280e10f59)))) (q (q (q (w 0x39603481690336 0x136405380870011 0x1a40b480c703da 0x1f5440480e6822b) (w 0x39e0628181109e 0x22091c3a90a51 0x39c09187ad05de 0x1a40b480870116)) (q (w 0x472073c0e5022a 0x39407381b9010e 0x66c065884a81cb 0x94c22581070d6a) (w 0x7440e98039001a 0x104058403989f6 0x1f1a058c32b052e 0x4040ca40e7818e))) (q (q (w 0x42610681088203 0x37408ac1b30201 0x1ae03580be823b 0x21fa091c20507a9) (w 0xca401a4125800a 0x2160028084806b 0x62093c00509ad 0x1c05b40198006)) (q (w 0x2460038090816f 0x3fa094c00d03f5 0xeb427d40ff8042 0x80c29e8530825f) (w 0x1442e8401d803a 0x1a4a028c02d0bde 0x147a098c73b0266 0x40a099c1df03d2))))))) (q (q (q (q (q (q (w 0x84416d4103841a 0x5064358528826b 0x142a077c0ef0011 0x40e08181fd00fe) (w 0x5460dc81210b05 0x99a0b9c00d060d 0x524088417d801a 0x5fe1b6859a8293)) (q (w 0x14aa0c0c3cf0cc5 0xbe2908523005e 0xbe01782970081 0x8d4004818f0049) (w 0x2ec146882d0456 0xbc13582970686 0x30c04f866b0026 0x1cb41e58027001a))) (q (q (w 0xec0ea81550ef6 0x7b4206812d03a2 0x1b2c14b80ee805f 0xf6401780af0162) (w 0x1dec386872d004e 0x7b4206812d03aa 0x10340968732805f 0x1a542a4404183da)) (q (w 0x14d42ac85410aa2 0x2bc1d48376815f 0x554006817b0bb6 0x1034386812d03a2) (w 0x17e41a183dd03da 0x104063872d005e 0x10405c88148083 0x75439680c7005e)))) (q (q (q (w 0xbe0f6840d025a 0x5ec020c5db015d 0x7440aa800d015f 0xcac1d4812d03da) (w 0x22c30f40b1805e 0xcc415880270162 0xcac09681ed0ef6 0x55402040b1805e)) (q (w 0x27c09a803902f6 0x34017832b024e 0x163c20483ad052e 0xea40f680c70162) (w 0xec01c4041804e 0x2c42c783ad0082 0xe61d281ed018e 0xe6c08b80b504a1))) (q (q (w 0xbc19581ed004e 0xe601c80eb0083 0xb204fc62d0de5 0x7b414a83070b92) (w 0xbc1e5800d0636 0x35c31b402d8a6a 0x21e4004818f0436 0x16440e8877b0026)) (q (w 0x7b406180c7005a 0xbc2cd80410072 0xbc19585410ab2 0xb404f859a805b) (w 0xbc19580270072 0x1fa431b8828805b 0x6e4034812d0012 0xb60f6802d0b06))))) (q (q (q (q (w 0x4c439d85ed03dd 0x21c037402f82be 0x7a42a740398156 0x441d6860e8083) (w 0xa9204fc19d001a 0x14412e40b1801a 0x341d480ae80a3 0xe601c826b01ca)) (q (w 0x27c01c81550d55 0x183c0084039874a 0x27e00286d08023 0xab4038806d01a5) (w 0x4ca038c1690cca 0x3f2057c1db0372 0xb407340c385d2 0x36408a40d78226))) (q (q (w 0x74431a881b0ea6 0xcac18b40d98f96 0x10c0bf85cc81cf 0x3ae006814e8087) (w 0x143a02fc1e100bd 0xcac18a407f80fe 0x3f61e4855881df 0x91a089c00d04a5)) (q (w 0x117a08ac00d00ea 0x1342944117809a 0x49e0b28558809b 0x1562098c3c70ab1) (w 0xec40b841358b0e 0x57e1d882b0829f 0x15620b2c3cf0ab1 0xec415741718542)))) (q (q (q (w 0x61e1d882b282ff 0x15620c7c2ab0ab1 0x341fe4191877e 0x5a60b485588327) (w 0x15620b6c16d0ab1 0x340fc416b82d6 0x69634c8558832b 0x15620d4c00d048d)) (q (w 0x48c2ac41ad8c9e 0x24e00680928247 0x5ea0dcc00d049d 0x12742ac417b801a) (w 0x70636d8558837f 0xbda0e1c00d09d5 0x340ee41c78762 0x7761d887028393))) (q (q (w 0x1c2a0f7c7790ab1 0xec43d541f78762 0x7ce00681f283f3 0x15620fdc00d04e9) (w 0x171c2ac42018bfe 0x8163ea85588407 0x1562104c6750ab1 0x1bec2ac420b8b06)) (q (w 0x84636a8558841f 0x1d4a109c3b107bd 0x3413d42178762 0x8761eb85588437) (w 0x9fa10fc69d0ab1 0x340f24221801a 0x88e39d855883cb 0x3da112c2ad0ab1)))))) (q (q (q (q (q (w 0x3414d40f78762 0x8ae006829e844f 0x1c420d0c00d0341 0x56c2ac422d8762) (w 0x8be394855882b7 0x15ca119c00d0881 0xec440342358762 0x6600c85588473)) (q (w 0x156211ec3b107f5 0x3405640498092 0x1de03b8558815b 0x69a0b7c16f0ab1) (w 0x4e42ac41a7801a 0x90e1d886f68273 0x1562122c00d05c1 0xc142ac42478f6a))) (q (q (w 0x92e1d8877c8493 0x1f2127c00d08e1 0x3401b407d801a 0x94639a8558806f) (w 0x1ea048c3b10121 0x3942ac407b801a 0x34e069855881cb 0x1d3a129c3b10dc5)) (q (w 0x1a42ac42578762 0x96e006886280d3 0x1562086c10d0ab1 0x5442ac425d8e8e) (w 0x18e006806282a3 0x9ba0a2c00d0289 0x6042ac425f801a 0x2be05785588303)))) (q (q (q (w 0x142008c00d0021 0x27a028c3b1001a 0xec401f409f8762 0xbe0178558807f) (w 0x35a038c0710ab1 0xec406c40d78762 0x2ce00680b281b3 0x17a021c0430ab1)) (q (w 0x77c28c400d801a 0x12c11f815280bf 0x15040bc81ff028a 0x18b20bcc0ed0932) (w 0x5e410e80c9004e 0xa3c12b82f50ed6 0x8c06d87650c3a 0x25c002800301c2))) (q (q (w 0x2ac1d383ad0c96 0x6e42ad40238fbe 0x51c0e782050796 0x1dac012802901f6) (w 0xb8c17a82f305a6 0x3240a48104804b 0xdcc3b5828d004e 0xd0c10c8017036e)) (q (w 0x87401282df0272 0x1433e815f0092 0x2ac1d683ab0c96 0x14c04480230fbe) (w 0x1dac000855a802f 0x1a0c33582e3067a 0x362000c089002e 0x1f8401681cb039e))))) (q (q (q (q (w 0x2243ef8001035a 0x6ea000c023074e 0x1f4416887d307e2 0x1f840bb81cf0426) (w 0xeac3ef8199035a 0x402980890046 0xaec42e8144802f 0x600080170047)) (q (w 0xf2c0c9809309b5 0xc8402280ec802f 0xa60008008804b 0x512022c0a3014e) (w 0x1f8c3a140898346 0xa404180bf0286 0x3a2014c001008a 0x4640ea81d9009e))) (q (q (w 0x402280291102 0x1f4412480ea8003 0x1dcc0fb864b0192 0x22042e1804f03b6) (w 0x4640ea800103da 0x712000c0450052 0x28419081e70442 0x1f7c2e080088053)) (q (w 0x13e3b58110808b 0x97a06cc44702f9 0x12240bd40db82ae 0x3a6068810e81c3) (w 0x2c207dc0a703ed 0x68c0584105835e 0x6e00d80ec821f 0x8d204fc08d013d)))) (q (q (q (w 0x8f40c3408d811a 0x7f208cc26b01ca 0x164c1a140e181c2 0x51e30781288273) (w 0x4e614e86470271 0x52614182c504a9 0x190c0bbc76b0021 0xad415c828b0752)) (q (w 0x9220bcc647075a 0x5dc10181810c82 0xd2c0af8261066a 0xeb415b82830272) (w 0xb641a180bd0752 0x2f60bc806d05aa 0xa0c1a183090291 0x4e417180e08273))) (q (q (w 0x195c00180550042 0xa3c03a80bd0a6a 0x3e2010c3a502f2 0xcac07283ad0266) (w 0xd0c15b87c902fe 0x84045806d04d6 0x3fc43b883680ab 0x1b402a87770752)) (q (w 0x156010808b010e 0x61c09180af01f1 0x2408c8132815f 0x2f607c81db0d82) (w 0x191c05e80af0011 0x15405c83a5075a 0x1b401080870116 0x1260af80488043)))))))) (q (q (q (q (q (q (q (w 0x8ac08981170efd 0x105c0f180c080ab 0x55c04e809903ca 0x26606680d101b6) (w 0x31c0d8801f0201 0x7c08e80c8803f 0x2760078518803f 0x1faa057c12304e1)) (q (w 0x4ea05ec0c91036 0x13627d804d0c1e 0x179a060c05f0289 0x49c0da40c9801e) (w 0x5c09883f50cc6 0x3bc14b855d03ce 0x29418a831b0c4a 0x3ba066c519031e))) (q (q (w 0x1572068c18f014a 0x14643b580d10166 0x78400b40b38306 0x15740c7816b0262) (w 0x143c06680b2802f 0xcac00b85188167 0x2cc05283150636 0xe3c07e4017831e)) (q (w 0xc6400b8005026a 0x2ce00380a5031e 0x3f41a583ab0bcd 0x5c00281350166) (w 0x5e00380a5031e 0x1cc00380a50601 0x29400380050d4a 0x1e2c3d780848167)))) (q (q (q (w 0x2940398005000e 0x89c433812e819b 0x5c01985510a92 0x29403983190476) (w 0x1712059c0b30752 0x1c3c580d1814a 0x67c07440db800a 0x2c40d0813b027a)) (q (w 0x119c2dd80470c22 0x13ec0be84470126 0x184019855101b6 0x143c00280070f16) (w 0x29403980b302ce 0x8b40ed814680c3 0xe9c0498467002e 0x1843ee816702c2))) (q (q (w 0x29400380730166 0x5f4223804c81b7 0x1f7406d81070236 0x294039800700c2) (w 0x42429a404d8166 0x14a417185f70632 0x7641d28351071a 0x3b4246854903a6)) (q (w 0x2ce052804d0746 0x36e0f9818503e1 0xee406d85c50281 0xc6429a828f00da) (w 0x12342f7823b0bee 0xd1c076809b006e 0x179c28783ab0a92 0x1c05985510192))))) (q (q (q (q (w 0x1340ec8107002e 0x59c064409b814a 0x220c27d40b3800e 0x15241a3803710ce) (w 0x5c05280330aa2 0xc6411d80b30752 0x34201bc0a50066 0x76c07c806d80da)) (q (w 0x1eca039c0730ce2 0x3642c240c9808e 0x18441d284fb0aa2 0x1cc28c806d09f6) (w 0xde01b806d8192 0x26409f88010319 0x108c01b850f02ae 0x13ec0be817b088e))) (q (q (w 0x1b40198551002e 0xde1d68519014a 0x7e40a2809b0ed5 0x180400b81d303b6) (w 0x29403680330166 0x74a00bc061006e 0x16ea019c0a5009a 0xde003800500b2)) (q (w 0xdc35a80890a1d 0x5c01981db000e 0x1db43ee4033826e 0x5c003803309f6) (w 0x1fc00d4033814a 0x16400783ab0282 0x14d41478007000a 0xcc3d98017054e)))) (q (q (q (w 0xd1c2a84033809a 0x1360ce80c0806f 0xcc00b80cd105e 0x1c002805880c3) (w 0x20405280bf002e 0x8ec347831880db 0x3040ce83ab04e6 0xcc076847f002e)) (q (w 0x18429a80bf008e 0x5e04080a500da 0x143c030c1a3049d 0x14640498467002e) (w 0x15fc10d40178066 0x6f402f80a1049e 0x182019c09308ce 0x143c030c09308ce))) (q (q (w 0x80c10881ba80db 0x1504040803280e7 0x156a00bc06d002e 0x143c0d7808105fa) (w 0x76c04a8089028a 0x5c28c80a303a6 0x143c04e81468067 0x2174049808908ce)) (q (w 0x14d2019c0170066 0x6a427d807f0002 0x20f428781a3021e 0x1c002803302aa) (w 0x62a00bc0170a32 0x13ec0ba811308b2 0x400840338a1e 0x1b628781a30023)))))) (q (q (q (q (q (w 0x6bc00840958116 0x1b2008c2f50ab6 0x5bc0364099821a 0x4416f80170132) (w 0x1b604984668023 0x1f22008c0950021 0x8418c40498092 0xae12680a90056)) (q (w 0x158a04ac19d0289 0x5c412e4099835e 0xf2c0aa80508137 0x29613186b2813b) (w 0x14b2054c5eb048d 0xa42ae40b385d2 0x30e06185548053 0x162029c05309f5))) (q (q (w 0x4dc0904059826e 0x33607184fa8193 0xeba068c14309f5 0x192c27d40d9826e) (w 0x38609b84de81b7 0x1b62071c1f709f5 0x203427d40e9826e 0x3fe09b821e81fb)) (q (w 0x13ea084c1370249 0x1dc27d410f8b86 0x45e09b85e680ef 0x128205bc137016d) (w 0x3c27d4119826e 0x46e09b8150801f 0x13ea07cc13701f1 0x58c27d40d781ae)))) (q (q (q (w 0x11602284fa823b 0x13ea000c00109f5 0x4dc01940fb81f6 0x2a605484fa8067) (w 0x152204fc09f09f5 0x18428c4037806e 0x119c30880ac80c3 0x76c07c40ad8126)) (q (w 0xbec2cd82230243 0x35406740438086 0x1e2067c2f5038e 0x302092c5190c22) (w 0x4940974127835e 0x8430a86868263 0x48c1a58247037e 0x184287413382ca))) (q (q (w 0x2142d18044826f 0x77406682390116 0x116098809f0116 0x772042c131010a) (w 0xba403e409f802e 0x7cc065809f00ea 0x14d40a080650aa2 0x4c42948137010a)) (q (w 0x70a03ec55b0a92 0x1504022853505d2 0x14a42a4855b00fa 0x1f60988137002e) (w 0x1ec171804d07ed 0x32c1b3809f00ea 0x154401b81f306aa 0x14d42bb80650282))))) (q (q (q (q (w 0x5c2a4804502fa 0x4c4030807d0a1e 0x116195802e806f 0x10e2026c1270ab5) (w 0x8a40a683250646 0xd414b8207001a 0x136c07880fd0392 0x1e40ce855d08de)) (q (w 0x30402281130126 0x26c09b822f0a32 0x3601b804d01b6 0x19a01ac0f500e5) (w 0x6ac0ff821b0216 0x3c411f80a100c6 0x15042ad85510252 0x17c06085190a52))) (q (q (w 0x1264089846f00c2 0x34098806501da 0x56c0244045806e 0x2a4091802f015e) (w 0x1542017c0650696 0xbc28c85410052 0x4dc006803700ca 0x24c26d81130852)) (q (w 0x11409880ed0932 0x3609282c3024a 0x1f72014c24b0f95 0x1dcc0ec80e3007e) (w 0x574006402f801a 0xfe0f5800c806f 0x32022c1350019 0x29c00640498156)))) (q (q (q (w 0x17e0e5800c809b 0x32030c0a30019 0x754006406383a2 0x1ce0eb800c80cf) (w 0x3203cc1d30019 0x5a4006407b83b2 0x2160b6800c80fb 0x3204dc1ed0019)) (q (w 0x16fc006409f839a 0x15e02b800c8143 0x32051c1ad0019 0x1c3c00640a781c2) (w 0x2ae0e0800c8153 0x32060c77b0019 0x3a400640cd83de 0x38e104800c81c3))) (q (q (w 0x32074c20b0019 0x3fc00640f1841e 0x3f6084800c81eb 0x3207fc10f0019) (w 0x1364006407780ee 0x42e08b800c8213 0x32087c22d0019 0x2dc006411785d6)) (q (w 0x4e009800c816f 0x3208cc1190019 0x944006400f801e 0x246048800c8247) (w 0x32013c0270019 0x8dc00640b5816a 0x396072800c824b 0x32080c1010019))))))) (q (q (q (q (q (q (w 0x1ac006403b8076 0x34e069800c80d7 0x32093c2530019 0x1a400641318ce2) (w 0x436086800c80d3 0x32016c02d0019 0x1c4006411b8236 0xe601c800c80e3)) (q (w 0x3206bc0d70019 0x131c00640198032 0x47608e800c826b 0x32000c0010019) (w 0x20f400640fb81f6 0x7e00f800c826f 0x3209cc5bb0019 0x4400640bd817a))) (q (q (w 0x17c1858222801b 0x26e04d80bc8023 0x141207bc0f70201 0x4fe28585090f8a) (w 0xa6060802900c5 0xc52060c15500f1 0xc5a0a0c32702e2 0x2961958407014a)) (q (w 0x4a628a81e90251 0x4a209fc13f0a19 0x44123406d80da 0x76c06040118406) (w 0x1e404e87ca8183 0x59400880a4813b 0x1eca008c0db00ca 0xbc3ee824301a2)))) (q (q (q (w 0x3ec0248001025e 0x3aa052c065005f 0x35c04e80d183b6 0x29400080650a6a) (w 0x44c237876b04b6 0x9b411f80c2813b 0xd0c2948285003a 0x1740b9830d0636)) (q (w 0x11fc29a809d012e 0x15040768499091a 0x40528065025e 0xb8c0818528803b) (w 0x12342a08295003a 0x294097853501da 0x344055401d8002 0x14d204ec32b01de))) (q (q (w 0x83402040a580fe 0x6c0fe80b3028a 0x2740d2828f014a 0xd2c0a080ed091a) (w 0x12409780650ed6 0x6e0008535003a 0x55403c81db0329 0x1dac052850f0312)) (q (w 0x4089846f08b2 0x6240aa82248083 0x44c22c853500fe 0x74000876b0a1e) (w 0x184032834b0036 0x1ea403b401b8082 0x1d40fe82e30cc6 0xa3c0c880530272))))) (q (q (q (q (w 0x429a87dd008a 0x43dc80fe803b 0x4400e81088083 0xd2c00d802f019a) (w 0x4bc076848d0082 0x30408a401180ca 0x14c05f81a30112 0x49c083811d027e)) (q (w 0x4bc008817d0c06 0x45200bc01700ca 0x14c05f850f0346 0x1041128155008a) (w 0x194008834b002e 0x214084401d8002 0x5c06680af003a 0x1941a580110002))) (q (q (w 0x54c04440118036 0xd1c14a81fa802f 0x7629285230a4e 0x90417382e508e5) (w 0x5cc186810304b2 0x56400e8541052a 0x1f2c00583cb00a2 0x1234030809f023a)) (q (w 0x25c076849900ba 0x44032812f0092 0x7606b80010a6a 0x7401481db0111) (w 0x3b424c805d01ae 0x1940978049012e 0x7600085350022 0x5cc186823f0095)))) (q (q (q (w 0x15140d1866e8053 0x126400b8029005f 0x74089846f01da 0x126404b853500ba) (w 0x44024812f01da 0x22200ec00100ca 0x942ae40298bae 0x11bc00b802f0052)) (q (w 0x4bc00e80af0226 0x25c024801b0696 0x5e00080650022 0x143428280250a29) (w 0x7405780170a12 0x4404b8049025e 0x1941a5801b0002 0x8a414985208003))) (q (q (w 0x166c00a811f034e 0x4607684990636 0x5601b805f042d 0x6161800f0001) (w 0x3e0be84470275 0x20ac2b14017808e 0x37c080401b8a8a 0xdc10b401d8366)) (q (w 0xfc02d40258232 0xac09b810a8053 0xb4012402f8002 0x53c0908078804b) (w 0x1643c580be806f 0x384002803f8002 0xde0008037000e 0x19c0358107002d)))))) (q (q (q (q (q (w 0xa401b401783b6 0x53c06380c8806f 0xc2020c10b024e 0x68c12d4017802e) (w 0x241d480fc8063 0x116000808b0cf6 0x187a025c08d0071 0x29c04181250c4a)) (q (w 0x146000802b0082 0x152029c059017d 0x41d180598c22 0xfc03d805b820e) (w 0x3cc05a403f8122 0x17600086110012 0x1e003808100a5 0xe94000803f00ba))) (q (q (w 0xfc01b80ac807f 0x11bc01840378002 0x14e308811300da 0x8a02ec19d0161) (w 0xc40944037806e 0x7406c405f8c22 0x484012401d8002 0x1960828538804b)) (q (w 0x4009801d0049 0x2fc01d8072803b 0x4f41158047020e 0x76c0ce81010196) (w 0x44c07c81110896 0x8c2012c0010c22 0xee05880990296 0xdc004801d004a)))) (q (q (q (w 0xdc0038001007e 0x33c02740078002 0x14401183a90c22 0x76003803f0002) (w 0x74047867b0011 0x184400b401d800e 0x85a00bc01d0002 0x2400980c50242)) (q (w 0x94000802d016e 0x192009c03f002e 0x123430882310036 0x2433d807501da) (w 0x1140128013005e 0x401f8007002e 0x4c02b88108027 0x1e01f8007002e))) (q (q (w 0x1c002805b024d 0xc0008041074a 0x912001c007000a 0x2fc02381130c22) (w 0x40038003010e 0x1d72002c0a10007 0x67408780a9067a 0x41c07c80b103b6)) (q (w 0x7a003c3a300b2 0x65a003c007005a 0x2c40ce801381ee 0xe8c05c800700a6) (w 0x1e00180050002 0x156a00bc0ad0001 0x1c00080b1035e 0x1bf4008886c800f))))) (q (q (q (q (w 0xa5c02a800f081a 0x18c0138107025a 0x53c07c81db0232 0x184405080290016) (w 0xc0248061012e 0x11bc02f8001000e 0x22005c0010226 0x184026802d003e)) (q (w 0x4a007c00b0006 0xc030804d10f2 0xc050808700ba 0x2e005800f0002) (w 0x540cd400f802e 0x21c05e80dd005a 0x3c01680c9000a 0x2c0008007009a))) (q (q (w 0x4005803b0006 0x81a005c3a5000f 0x9c3e68255042a 0x1340008119021e) (w 0x1840a780070092 0x2ec06a81210006 0x400383a90142 0x2e00580290006)) (q (w 0x33c00580390011 0x124030804d0752 0x2e00b80070006 0x2c002c04b0009) (w 0x2e00380030092 0x124000800500a5 0xe00580070006 0xc02486b501a5)))) (q (q (q (w 0x1e001800c800b 0x68c005c07f0065 0x41d180070a6a 0x10c06c400d8a1e) (w 0xc2007c0030002 0x3c008c09308ce 0x3600b850f001a 0xd2007c09501e1)) (q (w 0x28c0cb806110ca 0x400c808b0216 0x4e001800d00fa 0x1d92007c363001d) (w 0x434071820107da 0x65c030800910ca 0x64045810b0146 0x56001807d0002))) (q (q (w 0x28c07480dd0135 0x2403880870716 0x1f408b8007000a 0x39a00bc00300d2) (w 0x1240028135007a 0x1c2002c00300fa 0x46c0ed8005001e 0xb400b801301b2)) (q (w 0x160008003001a 0x119c308856d0b6d 0x65c065819d04b6 0x1f408b86b50146) (w 0x213a007c0030002 0x18440fa82330196 0x4c4083812b03b6 0x4001807d026a))))))))) (q (q (q (w 0xc09081228027 0x219405140178002 0x5c02680610d6a 0x3c00a801300e2) (w 0x160068003000a 0x2c29a400d874a 0x3e1d480048017 0x124015806f0011)) (q (w 0x91c07a80210266 0xc1a5800102ca 0x3c00680050022 0xc13580e50a1e) (w 0x1c0054009800a 0x3c004876b0002 0xc002826b01ca 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h79 h80 h95 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3914 u56 56) u72 72) u120 120)
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u14 := (R (R (R Z3957 u56 56) u78 78) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2538128 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1735 98),Z3220,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z550 79),(R u119 Z2003 119),Z3688,(R u79 Z550 79)⟩,⟨(R u82 Z1011 82),(R Z2297 u61 61),Z4033,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1794 u97 97),Z3331,(R u65 Z129 65)⟩,⟨(R u14 Z628 14),Z2096,Z3765,(R u14 Z628 14)⟩,⟨(R Z1072 u81 81),(R u14 Z2339 14),Z4103,(R Z1072 u81 81)⟩,⟨(R u32 Z1399 32),(R (R Z2802 u114 114) u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z1867,Z3536,(R u14 (R u8 Z261 8) 14)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2170,Z3816,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u119 Z1168 119),(R u112 (R u80 Z2479 80) 112),(R (R Z4129 u56 56) u120 120),(R u119 Z1168 119)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2958,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z406,(R u98 Z1936 98),Z3595,Z406⟩,⟨Z960,(R (R Z2222 u111 111) u123 123),Z3880,Z960⟩,⟨Z1267,(R u119 Z2632 119),Z4166,Z1267⟩,⟨(R u32 Z1504 32),(R Z3017 u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1746,(R (R Z3225 u125 125) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z556 79),(R u112 Z2039 112),Z3719,(R u79 Z556 79)⟩,⟨Z1027,Z2307,Z4040,Z1027⟩,⟨(R (R Z1364 u31 31) u59 59),(R u119 Z2738 119),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1799,Z3339,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u79 Z659 79),Z2106,Z3789,(R u79 Z659 79)⟩,⟨(R u18 Z1095 18),(R u112 Z2357 112),(R (R Z4110 u56 56) u120 120),(R u18 Z1095 18)⟩,⟨(R u32 (R u12 Z1406 12) 32),(R u127 (R u119 Z2849 119) 127),(R u32 (R u12 Z1406 12) 32),(R u32 (R u12 Z1406 12) 32)⟩⟩,⟨⟨(R u8 Z304 8),Z1887,Z3542,(R u8 Z304 8)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2191 u59 59),Z3835,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4154 u56 56) u120 120),Z1182⟩,⟨Z1478,(R (R Z2964 u123 123) u125 125),Z1478,Z1478⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1948 98),Z3615,(R u65 Z443 65)⟩,⟨(R Z967 u81 81),(R u12 Z2233 12),Z3884,(R Z967 u81 81)⟩,⟨Z1274,(R (R Z2670 u50 50) u56 56),Z1274,Z1274⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z3096 u59 59),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1777,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u1 Z102 1)⟩,⟨(R u12 Z568 12),Z2065,Z3733,(R u12 Z568 12)⟩,⟨(R Z1044 u17 17),(R (R Z2323 u111 111) u125 125),Z4047,(R Z1044 u17 17)⟩,⟨Z1370,(R Z2751 u125 125),Z1370,Z1370⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1836 98),Z3439,(R u65 Z225 65)⟩,⟨(R Z669 u78 78),(R Z2115 u97 97),Z3800,(R Z669 u78 78)⟩,⟨(R u82 Z1115 82),(R u112 Z2367 112),Z4114,(R u82 Z1115 82)⟩,⟨Z1424,Z2912,Z1424,Z1424⟩⟩,⟨⟨(R u79 Z341 79),(R Z1900 u97 97),Z3574,(R u79 Z341 79)⟩,⟨Z934,(R Z2196 u59 59),Z3841,Z934⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z2594,(R (R Z4158 u56 56) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2994,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1982 u55 55),Z3620,(R u65 Z450 65)⟩,⟨(R u18 Z981 18),Z2252,Z4022,(R u18 Z981 18)⟩,⟨(R Z1285 u81 81),Z2693,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z3118 u123 123) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1781,Z3318,(R u65 Z125 65)⟩,⟨(R u14 Z624 14),Z2083,Z3739,(R u14 Z624 14)⟩,⟨Z1063,(R (R Z2328 u111 111) u125 125),(R (R Z4061 u56 56) u120 120),Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),Z2787,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),Z1850,Z3495,(R u65 Z237 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2151 98),Z3806,(R u80 (R u79 Z751 79) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2396 63),Z4122,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z2938 u59 59) u61 61),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R Z349 u72 72),(R u34 Z1910 34),Z3579,(R Z349 u72 72)⟩,⟨Z948,Z2211,Z3866,Z948⟩,⟨Z1251,(R (R Z2620 u55 55) u59 59),(R (R Z4162 u56 56) u120 120),Z1251⟩,⟨(R (R Z1499 u95 95) u125 125),Z3003,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z516 12),(R u119 Z1987 119),Z3682,(R u12 Z516 12)⟩,⟨(R u82 Z1007 82),(R u112 Z2261 112),Z4029,(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),Z2700,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),Z3177,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1736 98),Z3222,(R u65 Z24 65)⟩,⟨(R u79 Z551 79),(R Z2006 u111 111),Z3697,(R u79 Z551 79)⟩,⟨(R u82 Z1012 82),(R Z2299 u61 61),Z4034,(R u82 Z1012 82)⟩,⟨Z1341,(R u119 Z2727 119),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z130 65),(R Z1795 u97 97),Z3333,(R u65 Z130 65)⟩,⟨(R u79 Z656 79),Z2097,Z3784,(R u79 Z656 79)⟩,⟨(R Z1075 u81 81),(R u14 Z2348 14),Z4104,(R Z1075 u81 81)⟩,⟨(R u32 (R u12 Z1400 12) 32),(R u127 (R u119 Z2843 119) 127),(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z1872,Z3538,(R u14 (R u8 Z262 8) 14)⟩,⟨(R u82 Z906 82),Z2171,Z3817,(R u82 Z906 82)⟩,⟨(R u119 Z1171 119),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4130,(R u119 Z1171 119)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2959 u123 123) u125 125),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1937 98),Z3596,(R u1 Z420 1)⟩,⟨Z961,Z2223,Z3881,Z961⟩,⟨Z1268,(R u119 Z2633 119),Z4167,Z1268⟩,⟨(R u14 Z1506 14),Z3071,(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩⟩,⟨⟨⟨Z88,Z1751,(R (R Z3226 u125 125) u128 128),Z88⟩,⟨(R u79 Z557 79),(R u112 Z2042 112),Z3721,(R u79 Z557 79)⟩,⟨Z1032,Z2309,Z4044,Z1032⟩,⟨(R (R Z1366 u31 31) u59 59),(R u119 Z2739 119),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z194,(R u98 Z1826 98),Z3341,Z194⟩,⟨(R u79 Z660 79),Z2109,Z3791,(R u79 Z660 79)⟩,⟨(R u82 Z1107 82),(R u112 Z2358 112),Z4111,(R u82 Z1107 82)⟩,⟨(R u32 Z1407 32),(R u127 (R u119 Z2850 119) 127),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u8 Z306 8),Z1892,Z3543,(R u8 Z306 8)⟩,⟨Z917,(R Z2193 u59 59),Z3837,Z917⟩,⟨(R u32 (R u8 Z1190 8) 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4155,(R u32 (R u8 Z1190 8) 32)⟩,⟨Z1479,Z2965,Z1479,Z1479⟩⟩,⟨⟨(R u65 Z446 65),Z1958,Z3616,(R u65 Z446 65)⟩,⟨Z970,(R u12 Z2239 12),Z3885,Z970⟩,⟨Z1277,(R (R Z2673 u50 50) u56 56),Z1277,Z1277⟩,⟨Z1533,Z3112,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1778,(R u63 (R u32 Z3268 32) 63),(R u65 Z115 65)⟩,⟨(R u12 Z574 12),Z2070,Z3735,(R u12 Z574 12)⟩,⟨Z1051,(R Z2324 u111 111),Z4048,Z1051⟩,⟨Z1381,Z2753,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1837 98),Z3452,(R u65 Z227 65)⟩,⟨(R u14 Z678 14),(R Z2116 u97 97),Z3801,(R u14 Z678 14)⟩,⟨(R u82 Z1120 82),(R u112 Z2369 112),Z4119,(R u82 Z1120 82)⟩,⟨Z1429,(R (R Z2933 u59 59) u61 61),Z1429,Z1429⟩⟩,⟨⟨(R u79 Z343 79),(R Z1901 u97 97),Z3575,(R u79 Z343 79)⟩,⟨Z935,Z2198,Z3858,Z935⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),Z2598,Z4159,(R (R (R Z1233 u72 72) u96 96) u120 120)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2995,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1983 u55 55),Z3632,(R u65 Z452 65)⟩,⟨(R u18 Z986 18),(R u112 Z2254 112),Z4023,(R u18 Z986 18)⟩,⟨(R Z1286 u81 81),(R (R Z2694 u114 114) u120 120),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z3119 u123 123) u128 128),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1782,Z3325,(R u65 Z126 65)⟩,⟨(R u14 Z625 14),(R Z2086 u33 33),Z3741,(R u14 Z625 14)⟩,⟨Z1064,Z2329,Z4062,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),Z2788,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),Z1852,Z3496,(R u65 Z238 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z2154 98),Z3808,(R u80 (R u79 Z752 79) 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2399 63),Z4123,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2946,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R u34 Z1917 34),Z3589,(R (R u8 Z377 8) u16 16)⟩,⟨Z949,(R (R Z2217 u111 111) u123 123),Z3873,Z949⟩,⟨(R Z1259 u17 17),(R u119 Z2621 119),(R (R Z4163 u56 56) u120 120),(R Z1259 u17 17)⟩,⟨Z1500,Z3004,Z1500,Z1500⟩⟩,⟨⟨(R u12 Z520 12),(R u119 Z1990 119),Z3683,(R u12 Z520 12)⟩,⟨(R u82 Z1008 82),(R u112 Z2266 112),(R (R Z4030 u56 56) u120 120),(R u82 Z1008 82)⟩,⟨(R u82 Z1323 82),Z2710,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),(R Z3199 u61 61),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1739 98),Z3223,(R u65 Z25 65)⟩,⟨Z554,Z2011,Z3716,Z554⟩,⟨Z1021,(R Z2300 u61 61),Z4038,Z1021⟩,⟨Z1355,(R u119 Z2729 119),Z1355,Z1355⟩⟩,⟨⟨Z139,(R Z1796 u97 97),Z3335,Z139⟩,⟨(R u79 Z657 79),Z2102,Z3786,(R u79 Z657 79)⟩,⟨Z1076,(R u14 Z2349 14),Z4108,Z1076⟩,⟨(R u32 Z1401 32),(R u127 (R u119 Z2846 119) 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1880,Z3539,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z907 82),Z2177,Z3830,(R u82 Z907 82)⟩,⟨(R u119 Z1174 119),Z2488,Z4132,(R u119 Z1174 119)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1942 98),Z3613,(R u1 Z423 1)⟩,⟨Z963,(R u12 Z2227 12),Z3882,Z963⟩,⟨Z1271,(R Z2644 u123 123),Z1271,Z1271⟩,⟨(R u14 Z1508 14),(R Z3093 u59 59),(R u14 Z1508 14),(R u14 Z1508 14)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1763,(R (R Z3227 u125 125) u128 128),(R u1 Z99 1)⟩,⟨Z558,(R (R Z2060 u72 72) u120 120),Z3722,Z558⟩,⟨Z1038,Z2311,Z4045,Z1038⟩,⟨(R (R Z1367 u31 31) u59 59),(R u119 Z2742 119),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1827 98),Z3395,(R u1 Z205 1)⟩,⟨Z663,(R Z2112 u97 97),Z3792,Z663⟩,⟨(R u82 Z1109 82),Z2361,Z4112,(R u82 Z1109 82)⟩,⟨(R u32 (R u12 Z1411 12) 32),(R u127 (R u119 Z2852 119) 127),(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩⟩,⟨⟨(R u8 Z310 8),Z1893,Z3553,(R u8 Z310 8)⟩,⟨Z922,(R Z2194 u59 59),Z3839,Z922⟩,⟨(R u32 (R u8 Z1196 8) 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4156,(R u32 (R u8 Z1196 8) 32)⟩,⟨Z1481,Z2966,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z447 65),Z1971,Z3617,(R u65 Z447 65)⟩,⟨(R u18 Z973 18),(R u12 Z2243 12),Z3886,(R u18 Z973 18)⟩,⟨Z1280,Z2681,Z1280,Z1280⟩,⟨Z1535,Z3113,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1779,(R u63 (R u32 Z3271 32) 63),(R u65 Z117 65)⟩,⟨(R (R u12 Z588 12) u16 16),Z2076,Z3737,(R (R u12 Z588 12) u16 16)⟩,⟨Z1057,(R (R Z2325 u111 111) u125 125),Z4049,Z1057⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2776 u50 50) u56 56),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1838 98),Z3458,(R u65 Z232 65)⟩,⟨(R (R u14 Z694 14) u16 16),(R u98 Z2145 98),Z3803,(R (R u14 Z694 14) u16 16)⟩,⟨Z1126,(R Z2380 u78 78),(R (R Z4120 u56 56) u120 120),Z1126⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z2934 u59 59) u61 61),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1903 u97 97),Z3577,(R u79 Z344 79)⟩,⟨Z936,Z2200,Z3860,Z936⟩,⟨Z1235,(R (R Z2615 u55 55) u59 59),Z4160,Z1235⟩,⟨(R (R Z1497 u95 95) u125 125),Z2997,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z512,(R Z1984 u55 55),Z3639,Z512⟩,⟨(R u82 Z998 82),(R u112 Z2255 112),Z4024,(R u82 Z998 82)⟩,⟨(R u18 Z1296 18),(R (R Z2696 u114 114) u120 120),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z3120 u123 123) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1790,Z3327,(R u65 Z127 65)⟩,⟨(R u14 Z626 14),Z2091,Z3756,(R u14 Z626 14)⟩,⟨Z1069,(R u14 Z2336 14),Z4063,Z1069⟩,⟨Z1394,Z2799,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z239 65),Z1854,Z3505,(R u65 Z239 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z2157 98),Z3809,(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 (R u80 Z2474 80) 112),Z4127,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1447,Z2947,Z1447,Z1447⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R u34 Z1922 34),Z3591,(R (R u8 Z378 8) u16 16)⟩,⟨Z951,(R (R Z2219 u111 111) u123 123),Z3874,Z951⟩,⟨Z1262,Z2623,(R (R Z4164 u56 56) u120 120),Z1262⟩,⟨(R u32 Z1501 32),(R Z3015 u114 114),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u12 Z521 12),Z1997,Z3684,(R u12 Z521 12)⟩,⟨(R u82 Z1009 82),(R Z2273 u76 76),Z4031,(R u82 Z1009 82)⟩,⟨(R u82 Z1325 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),(R Z3200 u61 61),(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3224 u125 125) u128 128),(R u65 Z28 65)⟩,⟨(R u79 Z555 79),(R u8 Z2018 8),Z3718,(R u79 Z555 79)⟩,⟨Z1023,(R Z2302 u61 61),Z4039,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R u119 Z2730 119),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z1798 u97 97),Z3337,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u79 Z658 79),Z2103,Z3787,(R u79 Z658 79)⟩,⟨(R u18 Z1083 18),(R u112 Z2356 112),Z4109,(R u18 Z1083 18)⟩,⟨(R u12 Z1404 12),(R u127 (R u119 Z2847 119) 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨Z300,Z1886,Z3540,Z300⟩,⟨(R u82 Z910 82),Z2183,Z3833,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),Z2499,Z4153,(R Z1176 u95 95)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1943 98),Z3614,(R u1 Z426 1)⟩,⟨(R Z966 u81 81),(R u12 Z2232 12),Z3883,(R Z966 u81 81)⟩,⟨Z1273,Z2647,Z1273,Z1273⟩,⟨(R u14 Z1510 14),(R Z3094 u59 59),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1764,(R u63 Z3235 63),(R u1 Z100 1)⟩,⟨(R Z562 u76 76),Z2064,Z3724,(R Z562 u76 76)⟩,⟨Z1039,Z2320,(R (R Z4046 u56 56) u120 120),Z1039⟩,⟨Z1369,Z2745,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1828 98),Z3399,(R u65 Z221 65)⟩,⟨Z664,(R Z2114 u97 97),Z3799,Z664⟩,⟨(R u82 Z1113 82),Z2363,Z4113,(R u82 Z1113 82)⟩,⟨(R u32 (R u12 Z1413 12) 32),(R (R u119 Z2855 119) u120 120),(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩⟩,⟨⟨(R u79 Z340 79),Z1898,Z3572,(R u79 Z340 79)⟩,⟨Z924,(R Z2195 u59 59),Z3840,Z924⟩,⟨(R u32 (R u8 Z1199 8) 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4157,(R u32 (R u8 Z1199 8) 32)⟩,⟨Z1490,Z2992,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z449 65),(R Z1979 u55 55),Z3619,(R u65 Z449 65)⟩,⟨(R u18 Z974 18),(R u112 Z2250 112),Z4017,(R u18 Z974 18)⟩,⟨(R Z1282 u81 81),Z2682,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R Z1547 u78 78) u96 96),Z3117,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1780,Z3317,(R u65 Z118 65)⟩,⟨Z618,Z2077,Z3738,Z618⟩,⟨Z1058,(R (R Z2326 u111 111) u125 125),Z4053,Z1058⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2779 u50 50) u56 56),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1839 98),Z3488,(R u65 Z233 65)⟩,⟨(R (R u14 Z697 14) u16 16),(R u98 Z2148 98),Z3805,(R (R u14 Z697 14) u16 16)⟩,⟨Z1129,(R u63 Z2394 63),Z4121,Z1129⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z2935 u59 59) u61 61),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z346 79),Z1905,Z3578,(R u79 Z346 79)⟩,⟨(R Z941 u17 17),Z2205,Z3861,(R Z941 u17 17)⟩,⟨Z1248,(R (R Z2619 u55 55) u59 59),Z4161,Z1248⟩,⟨(R Z1498 u125 125),Z2998,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u12 Z515 12),Z1985,Z3641,(R u12 Z515 12)⟩,⟨(R u82 Z1000 82),Z2257,Z4028,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),(R (R Z2699 u114 114) u120 120),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z3122 u123 123) u128 128),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1792,Z3328,(R u65 Z128 65)⟩,⟨(R u14 Z627 14),Z2093,Z3763,(R u14 Z627 14)⟩,⟨(R Z1070 u81 81),(R u14 Z2338 14),Z4064,(R Z1070 u81 81)⟩,⟨(R u32 Z1395 32),(R (R Z2800 u114 114) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z1866,Z3524,(R u14 (R u8 Z249 8) 14)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2160 98),Z3810,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 (R u80 Z2476 80) 112),Z4128,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1464,Z2948,Z1464,Z1464⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R u98 Z1932 98),Z3593,(R (R u8 Z379 8) u16 16)⟩,⟨Z952,(R (R Z2221 u111 111) u123 123),Z3875,Z952⟩,⟨Z1265,(R u119 Z2626 119),Z4165,Z1265⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z3016 u114 114),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨(R u12 Z522 12),(R u119 Z2000 119),Z3686,(R u12 Z522 12)⟩,⟨(R u82 Z1010 82),Z2276,Z4032,(R u82 Z1010 82)⟩,⟨(R u82 Z1329 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3201 u61 61),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
