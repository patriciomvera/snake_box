import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119858445107246) (lf 155655) (lf 155655)) (lf 129205167038635) (lf 113813011087502) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 1876088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602945179827) (lf 12617996332616565440534) (lf 3424567)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 6376087631) (lf 3162467)) (node (lf 88521156264080) (lf 1646665) (lf 1630361895557480490) (lf 128652524994576))) (node (node (node (lf 1269901) (lf 133053121708086) (lf 1269901) (lf 1269901)) (lf 12684992683) (lf 114912791199888) (lf 3244301)) (node (lf 1237015) (lf 12416622771) (lf 66526426882073) (lf 3506497)) (node (lf 103914386186389) (lf 11658617006051033448476) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 56628003282983) (lf 15638012041) (lf 7315529777) (lf 128653061865496))) (node (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 133605361361107) (lf 3522845)) (node (lf 118208171548823) (lf 1396146124410372118) (lf 50033349713947) (lf 3293515)) (node (lf 88521357615255) (lf 581699) (lf 1892455) (lf 3309941)) (node (lf 126456052433063) (lf 15772278987) (lf 134706483585203) (lf 133051376877596))) (node (node (node (lf 113810124972175) (lf 128657222615126) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 16443416787) (lf 3162411)) (node (lf 119307817394327) (lf 8120639541) (lf 6241820701) (lf 3211609)) (node (lf 2214846481) (lf 56630151028807) (lf 7047274569) (lf 3506559)) (node (lf 15637815465) (lf 15906513101) (lf 66528306077753) (lf 11677319203)))) (node (node (node (node (lf 2617319431) (lf 128654538260526) (lf 2617319431) (lf 2617319431)) (lf 15772016811) (lf 5436465225) (lf 3285391)) (node (node (lf 3422740499) (lf 133056611369066) (lf 3422740499) (lf 3422740499)) (lf 133053122248883) (lf 118211661586583) (lf 3211577)) (node (lf 12550643867) (lf 103916399583387) (lf 6375989279) (lf 3424615)) (node (lf 811043) (lf 5973352521) (lf 129758144512170) (lf 86871619387416))) (node (node (node (lf 1400975) (lf 117660227125306) (lf 1400975) (lf 1400975)) (lf 15906250925) (lf 50033618231379) (lf 3244303)) (node (lf 47830836387863) (lf 12685090997) (lf 5973286937) (lf 3195205)) (node (lf 8117414157133615939732) (lf 12685107373) (lf 128658297356515) (lf 3375473)) (node (lf 56628003266567) (lf 58829979639883) (lf 202317387923504) (lf 10469269532))) (node (node (node (lf 43432789811215) (lf 117661569302606) (lf 43432789811215) (lf 43432789811215)) (lf 3288719405) (lf 133055538430163) (lf 3473695)) (node (lf 117658348617879) (lf 101167352135830) (lf 12765570287405265141786) (lf 3440975)) (node (lf 720663361889681550) (lf 598083) (lf 1612345848116297798) (lf 3424633)) (node (lf 2751782921) (lf 5436448843) (lf 134156727763122) (lf 100066161770526))) (node (node (node (lf 13892968591) (lf 15369715802) (lf 13892968591) (lf 13892968591)) (lf 32439284441139) (lf 14564368533) (lf 3359023)) (node (lf 7969714099905612644488) (lf 94300641405253634983526424) (lf 121510733455517) (lf 3473755)) (node (lf 2214830097) (lf 56630151012359) (lf 8121032777) (lf 86871082516496)) (node (lf 1400875) (lf 1695823) (lf 1693419988130267192) (lf 14362001443)))) (node (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 663629) (lf 3350935)) (node (lf 5570453523) (lf 4094074931) (lf 118761685827734) (lf 3506491)) (node (lf 14698143899) (lf 103366643761306) (lf 5973352481) (lf 3309929)) (node (lf 1482921) (lf 14027399367) (lf 7315742797) (lf 102264782405656))) (node (node (node (lf 1663147) (lf 126456320278586) (lf 1663147) (lf 1663147)) (lf 25841409253391) (lf 50033618214931) (lf 3490065)) (node (lf 47832446984211) (lf 1499191) (lf 119311441666201) (lf 3342661)) (node (lf 1302559) (lf 4094107697) (lf 827491) (lf 3506545)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 64329148555315) (lf 10469531676))) (node (node (node (lf 43433863536647) (lf 126457662455886) (lf 43433863536647) (lf 43433863536647)) (lf 401455) (lf 6241820755) (lf 3195173)) (node (lf 31338296188951) (lf 1515577) (lf 990912328639266970) (lf 3162451)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 128108608643271) (lf 3187075)) (node (lf 7046897705) (lf 7315529805) (lf 66528306159669) (lf 117658348077086))) (node (node (node (lf 82209907429036952849072136) (lf 14630715482) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 32439284424723) (lf 1761367) (lf 3506479)) (node (lf 7969822190145161560200) (lf 101716906541208) (lf 14832803997) (lf 3342685)) (node (lf 270361) (lf 98531217821732469624815622) (lf 1925227) (lf 102264245534736)) (node (lf 58827831894059) (lf 12322848423588720623630) (lf 2007261) (lf 15704342563)))) (node (node (node (node (lf 92919001391241) (lf 12214640694) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 663569) (lf 3547567)) (node (lf 99516339658901) (lf 7852204085) (lf 5973401673) (lf 3350935)) (node (lf 1286173) (lf 4094124077) (lf 1585318751787155488) (lf 3441003)) (node (lf 1876149) (lf 14564335817) (lf 15906726061) (lf 119856968712216))) (node (node (node (lf 10537279629) (lf 13825065027) (lf 10537279629) (lf 10537279629)) (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 3211543)) (node (lf 47832446984199) (lf 30239992635415) (lf 1794139) (lf 3342663)) (node (lf 10551960966121102983190) (lf 175925887434800) (lf 1876195) (lf 3424627)) (node (lf 127005875364007) (lf 14698520779) (lf 1666395641519685682) (lf 10469810204))) (node (node (node (lf 10671497359) (lf 119861129461846) (lf 10671497359) (lf 10671497359)) (lf 3288670225) (lf 5973385237) (lf 3326245)) (node (lf 84628054252200188107210772) (lf 8120639543) (lf 1810525) (lf 3408215)) (node (lf 18144022437905) (lf 1876181) (lf 127558852591782) (lf 3383707)) (node (lf 11342766217) (lf 14832738507) (lf 16443662549) (lf 126454441230366))) (node (node (node (lf 7674566190327676371080) (lf 15705350250) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 3309875)) (node (lf 50031738724379) (lf 33539064422427) (lf 778327) (lf 3473761)) (node (lf 88521357598865) (lf 127008023109831) (lf 58830516477995) (lf 119856431841296)) (node (lf 102816082665643) (lf 114363102478534) (lf 1810621) (lf 102266258800686))))) (node (node (node (node (node (lf 548871) (lf 11677769774) (lf 548871) (lf 548871)) (lf 15772000427) (lf 1712209) (lf 3187075)) (node (node (lf 1812111379) (lf 128658296356966) (lf 1812111379) (lf 1812111379)) (lf 133603213615283) (lf 119311441748167) (lf 3473719)) (node (lf 10671595675) (lf 1414163272302936090) (lf 6376087583) (lf 3309923)) (node (lf 319523) (lf 5436416071) (lf 130307900334283) (lf 133050571571216))) (node (node (node (lf 1400973) (lf 12214796342) (lf 1400973) (lf 1400973)) (lf 15906218155) (lf 114912791167120) (lf 3326221)) (node (lf 17044108140563) (lf 12685058227) (lf 8120901717) (lf 3522881)) (node (lf 121506572181645) (lf 103916399665309) (lf 106994141352965631956762658) (lf 3309933)) (node (lf 56628540153895) (lf 1663051) (lf 7047094321) (lf 133051108442136))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 133605361377491) (lf 3359007)) (node (lf 118209782161559) (lf 101717107957927) (lf 12765570287955625001034) (lf 3342667)) (node (lf 88521357615247) (lf 614467) (lf 57731273482311) (lf 3342709)) (node (lf 1384489) (lf 15772377291) (lf 133605898215603) (lf 10469965852))) (node (node (node (lf 113811198713999) (lf 133055269191766) (lf 113811198713999) (lf 113811198713999)) (lf 97318457409704) (lf 14295916693) (lf 3195179)) (node (lf 119307280507017) (lf 3825541145) (lf 6241755165) (lf 3359067)) (node (lf 270367) (lf 56630687899719) (lf 7047274537) (lf 3539327)) (node (lf 12416524425) (lf 14027432077) (lf 66528305946681) (lf 12214255651)))) (node (node (node (node (lf 1543626759) (lf 133052584837166) (lf 1543626759) (lf 1543626759)) (lf 15772115115) (lf 663631) (lf 3293443)) (node (node (lf 5570224147) (lf 15704457322) (lf 5570224147) (lf 5570224147)) (lf 133053390684339) (lf 118761685926086) (lf 3359035)) (node (lf 14698127515) (lf 846779546229620890) (lf 6241853521) (lf 3457383)) (node (lf 368681) (lf 7047094345) (lf 129758144315562) (lf 10200834072))) (node (node (node (lf 1663119) (lf 119859250413626) (lf 1663119) (lf 1663119)) (lf 1433647) (lf 63227757764691) (lf 3293455)) (node (lf 47832447000599) (lf 12416622741) (lf 8120901657) (lf 3227973)) (node (lf 8117414157133615939724) (lf 12685107357) (lf 133056343867619) (lf 3441009)) (node (lf 56628540137479) (lf 12175256455500821782594) (lf 202317119488048) (lf 95667980976156))) (node (node (node (lf 43433863553039) (lf 119860592590926) (lf 43433863553039) (lf 43433863553039)) (lf 3288719401) (lf 133055538446547) (lf 3490079)) (node (lf 117659959230615) (lf 828762948696850582) (lf 121510733439179) (lf 3457359)) (node (lf 87971601793174) (lf 630851) (lf 1612345848116297766) (lf 3449251)) (node (lf 3825606697) (lf 6241755211) (lf 133605831098546) (lf 102265185058846))) (node (node (node (lf 113811198828687) (lf 126458467762266) (lf 113811198828687) (lf 113811198828687)) (lf 63225610018867) (lf 16443482325) (lf 3408175)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 14832853197) (lf 3490139)) (node (lf 2214830097) (lf 56630687883271) (lf 8121032745) (lf 9663963152)) (node (lf 32438747504683) (lf 44535523106831) (lf 1693419988130136120) (lf 14630469667)))) (node (node (node (node (lf 4764917767) (lf 113261912113206) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 5436448785) (lf 3449251)) (node (lf 1220629) (lf 7852171315) (lf 118211594469526) (lf 3522875)) (node (lf 120409073901723) (lf 102816283967642) (lf 1585318752055656528) (lf 3342697)) (node (lf 1876137) (lf 14564270279) (lf 7315742765) (lf 10201096216))) (node (node (node (lf 909820593553129612) (lf 128655343566906) (lf 909820593553129612) (lf 909820593553129612)) (lf 1360113478899417126) (lf 63227757748243) (lf 3522833)) (node (lf 30238650327047) (lf 31339772796967) (lf 119311374647496) (lf 3162439)) (node (lf 18144022454295) (lf 4094107681) (lf 860261) (lf 3539313)) (node (lf 100617059377319) (lf 129206509478091) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 43433863667727) (lf 128656685744206) (lf 43433863667727) (lf 43433863667727)) (lf 3288719377) (lf 7852433491) (lf 3227941)) (node (lf 48929945346057) (lf 3825655861) (lf 120960977617050) (lf 3293523)) (node (lf 1318945) (lf 1679561) (lf 127008828350631) (lf 3219847)) (node (lf 7046766601) (lf 5436448781) (lf 66528305913909) (lf 119857371365406))) (node (node (node (lf 114910844559497) (lf 15435874405) (lf 114910844559497) (lf 114910844559497)) (lf 63225878470707) (lf 48934106587159) (lf 3522863)) (node (lf 1269787) (lf 1531963) (lf 14832738461) (lf 3318163)) (node (lf 270353) (lf 118211393167559) (lf 59930565173323) (lf 9664225296)) (node (lf 10994520702001000833058) (lf 12322848423588720590862) (lf 2007229) (lf 16241279011)))) (node (node (node (node (lf 110511187435657) (lf 15369420854) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 114912858316945) (lf 3383707)) (node (lf 117108525703317) (lf 4094074901) (lf 8120901719) (lf 3375425)) (node (lf 51129237069837) (lf 4094124061) (lf 1585317652275527712) (lf 3457387)) (node (lf 125356406571176) (lf 15638077641) (lf 1067481769849749676) (lf 10201374744))) (node (node (node (lf 13758505101) (lf 14362001475) (lf 13758505101) (lf 13758505101)) (lf 97318524477583) (lf 102158438020455122562727954) (lf 3424537)) (node (lf 84023517438318590189256710) (lf 1396146674501828646) (lf 51133398278219) (lf 3162443)) (node (lf 10551960966121102983182) (lf 175925887434784) (lf 1908965) (lf 3539315)) (node (lf 100067236446375) (lf 15772262603) (lf 1666395090623021106) (lf 15369207836))) (node (node (node (lf 11745239183) (lf 14362124374) (lf 11745239183) (lf 11745239183)) (lf 401449) (lf 7852499029) (lf 3162407)) (node (lf 84628054252200188107210760) (lf 66524279136297) (lf 6241869909) (lf 3424599)) (node (lf 2214846489) (lf 125358554317000) (lf 127008761233574) (lf 3408255)) (node (lf 15637749927) (lf 15906480331) (lf 16443662517) (lf 128653464518686))) (node (node (node (lf 7674638247921714299016) (lf 16241279077) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92487031301390908245950482) (lf 103366625961301253300994070) (lf 3391797)) (node (lf 32437673615379) (lf 32439015923739) (lf 778319) (lf 3490145)) (node (lf 88521223381137) (lf 117661570236615) (lf 1630362445917470794) (lf 9664503824)) (node (lf 11745468587) (lf 936862535504150670) (lf 16443482301) (lf 11677491246))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15369355310) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 12550791339) (lf 5436465229) (lf 3195139)) (node (node (lf 5570207763) (lf 133056342933606) (lf 5570207763) (lf 5570207763)) (lf 133603213631667) (lf 119311441748119) (lf 3506487)) (node (lf 102815008792731) (lf 1414162721943142426) (lf 6376054863) (lf 3342691)) (node (lf 352291) (lf 5973286983) (lf 129207851638955) (lf 9664659472))) (node (node (node (lf 1663117) (lf 12482797626) (lf 1663117) (lf 1663117)) (lf 12685025453) (lf 114912656949392) (lf 3162383)) (node (lf 17044108140551) (lf 12148170901) (lf 5973385241) (lf 3547567)) (node (lf 6936696433977169445004) (lf 12685107381) (lf 106994141370980030466244642) (lf 3342701)) (node (lf 30239724199943) (lf 50033081294923) (lf 202317388120144) (lf 10201530392))) (node (node (node (lf 17043571204103) (lf 16241279043) (lf 17043571204103) (lf 17043571204103)) (lf 96218677297294) (lf 119861130461395) (lf 3408159)) (node (lf 118209782210711) (lf 100617327796375) (lf 12765570287955625000986) (lf 3359055)) (node (lf 88521357582479) (lf 680003) (lf 57731273482279) (lf 3252619)) (node (lf 3288670247) (lf 1053962173398221003) (lf 134156727894226) (lf 10603487262))) (node (node (node (lf 11745353871) (lf 14362280022) (lf 11745353871) (lf 11745353871)) (lf 97318323159184) (lf 14832836821) (lf 3244331)) (node (lf 119307280490633) (lf 8120639529) (lf 12839352759550854397980) (lf 3391835)) (node (lf 2214830105) (lf 56630687948871) (lf 66527500755017) (lf 83572547584016)) (node (lf 15637881001) (lf 15906611405) (lf 66527500640313) (lf 12482723875)))) (node (node (node (node (lf 2617368583) (lf 11677925422) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 5436465169) (lf 3318163)) (node (node (lf 3422773267) (lf 16241328242) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 118761685926038) (lf 3391803)) (node (lf 120409073885339) (lf 103366643826858) (lf 6241853473) (lf 3506535)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 129207784521898) (lf 95667712540696))) (node (node (node (lf 1400987) (lf 12483076154) (lf 1400987) (lf 1400987)) (lf 26941189349391) (lf 63228026200147) (lf 3326223)) (node (lf 30238650327059) (lf 16443220149) (lf 103972048106303450790821912) (lf 3260741)) (node (lf 8117414155484147122316) (lf 12685058205) (lf 133056612303075) (lf 3457393)) (node (lf 88858040197222780681601030) (lf 12175328513094859710530) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 25840603750407) (lf 13825253454) (lf 25840603750407) (lf 25840603750407)) (lf 3288719401) (lf 1744981) (lf 3522847)) (node (lf 117659959279767) (lf 101167352037526) (lf 121510733439131) (lf 3490127)) (node (lf 87971601793166) (lf 630857) (lf 1612345848116068390) (lf 3473785)) (node (lf 3288670217) (lf 7315497035) (lf 2007157) (lf 10603749406))) (node (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 32439150206995) (lf 14832803989) (lf 3440943)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 121510733389981) (lf 3244381)) (node (lf 270365) (lf 98530627489893313900199942) (lf 108807751456828358694338600) (lf 95667175669776)) (node (lf 58827026571307) (lf 43435743043599) (lf 1693419987324829752) (lf 1876003)))) (node (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 663625) (lf 3482023)) (node (lf 46732801122323) (lf 4094107701) (lf 1777753) (lf 3277117)) (node (lf 14698373275) (lf 1548349) (lf 1585318752055656480) (lf 3359083)) (node (lf 1482925) (lf 15638012103) (lf 13429720636300764741676) (lf 113259898847256))) (node (node (node (lf 1155085) (lf 133053390143546) (lf 1155085) (lf 1155085)) (lf 1360113478899417102) (lf 63228026183699) (lf 3277077)) (node (lf 47830836371463) (lf 31339772796951) (lf 119311374549144) (lf 3211591)) (node (lf 18144022421519) (lf 4094042145) (lf 893029) (lf 3359091)) (node (lf 127005338443943) (lf 13893214411) (lf 1666395641519816786) (lf 117658213859356))) (node (node (node (lf 9961593097067841052678) (lf 133054732320846) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 3288702993) (lf 6241853525) (lf 3260709)) (node (lf 48932092846103) (lf 3825655849) (lf 120960977551514) (lf 3342675)) (node (lf 2214846493) (lf 1745097) (lf 127558852821190) (lf 3416479)) (node (lf 11879653543) (lf 7315628109) (lf 13724904574675183108148) (lf 10604027934))) (node (node (node (lf 114910844690577) (lf 15436914790) (lf 114910844690577) (lf 114910844690577)) (lf 63225610002451) (lf 48934106488855) (lf 3162419)) (node (lf 32437673631771) (lf 33539064487979) (lf 995415378645057692) (lf 3375457)) (node (lf 88521357631641) (lf 127007486189767) (lf 59930565173291) (lf 113259361976336)) (node (lf 10994736874783114616866) (lf 12322848423038629232654) (lf 1941725) (lf 983075)))) (node (node (node (node (lf 109962438246537) (lf 126456051843126) (lf 109962438246537) (lf 109962438246537)) (lf 7315234829) (lf 114912858284177) (lf 3211529)) (node (lf 116560313385109) (lf 7852236853) (lf 5973401625) (lf 3440961)) (node (lf 85837127663781805736280084) (lf 4094074909) (lf 1859683) (lf 3539307)) (node (lf 1368103) (lf 15638143177) (lf 7315726417) (lf 15369175064))) (node (node (node (lf 13758603405) (lf 14630469699) (lf 13758603405) (lf 13758603405)) (lf 792729753094504590) (lf 120410953392339) (lf 3490073)) (node (lf 84023517546404981246148614) (lf 1396146674501828630) (lf 51133398278171) (lf 3195211)) (node (lf 10551960966121102950414) (lf 175925887369248) (lf 1941733) (lf 3178869)) (node (lf 126455515512999) (lf 129207314800843) (lf 134706483716307) (lf 126454307012636))) (node (node (node (lf 13892722831) (lf 15369683030) (lf 13892722831) (lf 13892722831)) (lf 401425) (lf 14564368595) (lf 3211559)) (node (lf 84122774184073) (lf 66524279136281) (lf 6241869901) (lf 3473751)) (node (lf 2214846489) (lf 1630279) (lf 1908841) (lf 3441023)) (node (lf 12416589993) (lf 13758980237) (lf 1103514964915290292) (lf 133051511095326))) (node (node (node (lf 7674638256168252850316) (lf 16242221170) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3359031)) (node (lf 50029859659795) (lf 11584825526706189451290) (lf 778271) (lf 3514795)) (node (lf 88521290514576) (lf 126457663258823) (lf 1630362445917470762) (lf 15369109520)) (node (lf 129204361732267) (lf 114363102478478) (lf 134156258083004) (lf 113261375242286))))) (node (node (node (node (node (lf 1006706695) (lf 126455514972206) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 5436465225) (lf 3227907)) (node (node (lf 1812127763) (lf 15436021862) (lf 1812127763) (lf 1812127763)) (lf 102266796671155) (lf 119311441649815) (lf 3522871)) (node (lf 120407194837147) (lf 103916399648923) (lf 6376054815) (lf 3359079)) (node (lf 417827) (lf 7047028807) (lf 129758144512202) (lf 85772107743256))) (node (node (node (lf 1269903) (lf 113262180548666) (lf 1269903) (lf 1269903)) (lf 11879686285) (lf 1728595) (lf 3211535)) (node (lf 30238650343447) (lf 16443154611) (lf 8120901705) (lf 3178821)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 133606435250403) (lf 3285391)) (node (lf 56628540203047) (lf 58829174317131) (lf 202317388120112) (lf 86871887822876))) (node (node (node (lf 25840603766799) (lf 983107) (lf 25840603766799) (lf 25840603766799)) (lf 1450033) (lf 133055269994707) (lf 3440927)) (node (lf 100066162573463) (lf 101167352135846) (lf 12765570287955624935450) (lf 3408207)) (node (lf 720663361889681550) (lf 811075) (lf 56631493189671) (lf 3375481)) (node (lf 3825541159) (lf 1679437) (lf 134156727894194) (lf 95668115193886))) (node (node (node (lf 13892837519) (lf 14630559834) (lf 13892837519) (lf 13892837519)) (lf 1466419) (lf 16443449557) (lf 3309867)) (node (lf 6789122479188201341064) (lf 8120639513) (lf 14832853205) (lf 3440987)) (node (lf 2214830105) (lf 47834057990151) (lf 66527500754985) (lf 85771570872336)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 1693419988130267224) (lf 13825064995)))) (node (node (node (node (lf 4764852231) (lf 102266795671606) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 5436465169) (lf 3326211)) (node (lf 5570256915) (lf 3825639475) (lf 972895731106496662) (lf 3473723)) (node (lf 12550660251) (lf 103366643826842) (lf 6241787937) (lf 3539303)) (node (lf 1417385) (lf 5973286921) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 1663131) (lf 15369453626) (lf 1663131) (lf 1663131)) (lf 26941189316623) (lf 63228026216531) (lf 3457297)) (node (lf 47830836371475) (lf 16443154581) (lf 119311441764505) (lf 3293509)) (node (lf 8117414157133615890572) (lf 12684992669) (lf 1876069) (lf 3482023)) (node (lf 88859811084653856798556166) (lf 12175328519691929477186) (lf 64329148555347) (lf 102265050841116))) (node (node (node (lf 43432789794823) (lf 15369617486) (lf 43432789794823) (lf 43432789794823)) (lf 3288719377) (lf 5973385299) (lf 3178789)) (node (lf 1253401) (lf 100617260679318) (lf 120960977617098) (lf 3539279)) (node (lf 87971601760398) (lf 696397) (lf 1612345298024710182) (lf 3539321)) (node (lf 7046832169) (lf 6241787981) (lf 66528306159701) (lf 113260301500446))) (node (node (node (lf 82209907429036952849072140) (lf 133055537627226) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225878454323) (lf 9003002018649834406036) (lf 3457327)) (node (lf 7969822190145161576584) (lf 101717040857256) (lf 14832853149) (lf 3293533)) (node (lf 2214797329) (lf 98531217785703672605851654) (lf 128108407095464) (lf 100065222246416)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 2007277) (lf 15435874339)))) (node (node (node (node (lf 9740205152083657170950) (lf 119858981978166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288702989) (lf 5436416017) (lf 3514795)) (node (lf 10182981059645284720658) (lf 3825639445) (lf 5973401685) (lf 3309885)) (node (lf 981886983952629915) (lf 4094124085) (lf 1585318752055590944) (lf 3391851)) (node (lf 1876141) (lf 13490512009) (lf 15906726093) (lf 117657945423896))) (node (node (node (lf 1207006484530167821) (lf 12483231802) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1360113478899384334) (lf 102157552558725185994768402) (lf 3162391)) (node (lf 47832447049751) (lf 31339772698647) (lf 119311240331416) (lf 3293511)) (node (lf 17044242358287) (lf 3825606689) (lf 958565) (lf 3391859)) (node (lf 127005875314855) (lf 129207314784459) (lf 1666395641519816754) (lf 119857237147676))) (node (node (node (lf 9961593105863934074886) (lf 13825409102) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 401453) (lf 7852466261) (lf 3309861)) (node (lf 48932092846101) (lf 3825655833) (lf 120410617757850) (lf 3359063)) (node (lf 2214846493) (lf 1745101) (lf 127558852821158) (lf 3359103)) (node (lf 12416524455) (lf 14027432139) (lf 13724918087123332661300) (lf 15369224222))) (node (node (node (lf 6493974569610265067656) (lf 15704342629) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878437907) (lf 47834326425623) (lf 3277107)) (node (lf 50029859676187) (lf 33539064487963) (lf 778331) (lf 3440993)) (node (lf 88521357631633) (lf 127008023060679) (lf 59930564976683) (lf 117657408552976)) (node (lf 10994736881380184383522) (lf 113813078204559) (lf 1941693) (lf 100067235512366)))) (node (node (node (node (lf 1171597) (lf 128655075131446) (lf 1171597) (lf 1171597)) (lf 11879686315) (lf 114912791199944) (lf 3227913)) (node (lf 116560313417877) (lf 93091568025198314593337364) (lf 66526426882121) (lf 3473729)) (node (lf 85837127663781805736280076) (lf 4094009373) (lf 63229100089443) (lf 3178861)) (node (lf 30239724216359) (lf 14564270217) (lf 7315726385) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 1876035) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 133605092925651) (lf 3490077)) (node (lf 100615985504407) (lf 1396146674501730326) (lf 51133398212635) (lf 3244363)) (node (lf 10551960965571011592206) (lf 175925618933792) (lf 2007269) (lf 3277173)) (node (lf 126456052383911) (lf 14698537163) (lf 134706483716275) (lf 128653330300956))) (node (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526737) (lf 14832804051) (lf 3309863)) (node (lf 119307280507029) (lf 3825639449) (lf 6241869853) (lf 3490135)) (node (lf 2214846481) (lf 47834058006599) (lf 8121032807) (lf 3473791)) (node (lf 11879653513) (lf 14832771277) (lf 66528306077785) (lf 10604183582))) (node (node (node (lf 7674638256168252850312) (lf 983141) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102816619602099) (lf 12617996333166656798742) (lf 3408183)) (node (lf 50031738740763) (lf 1414163272303001642) (lf 6376087639) (lf 3539297)) (node (lf 88521290481808) (lf 126458200129735) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 12550774955) (lf 114363102445710) (lf 3129438) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1652447c4430915 0x9443b648918a6a 0x8642ca489384ba 0xfba44ac5a50b56) (w 0x2266205889789f6 0x22562d285351129 0x226e1a083470a91 0x227616485c10919)) (q (w 0x227e0c181890a95 0xecc450c39906b5 0xff2451c40107fe 0x1e12452c4010722) (w 0x224c2d548a784ba 0x8d2455c72d1153 0x201c3bf88ad808e 0x19a438385490fb2))) (q (q (w 0x224c2d587290c36 0x22c63ac8706915f 0x1a6c459c7590c85 0x3fc19f8139116b) (w 0x1f6441884f702c6 0x22de2f2855f10d6 0x8cc384874b0cd9 0x208c40681a70a9e)) (q (w 0x22bc44988b7110e 0x82c1fe84030836 0x30c06080290412 0x162c0f4837906ba) (w 0x2842f884cf0a3a 0xecc2c385bd091a 0x14fc2ec837306b6 0x602457c4950bde)))) (q (q (q (w 0xff40a6812d0836 0xb401180c7013a 0x12ac3cf48b78052 0x1a6a45dc55f1173) (w 0x22d419e48bd8eb2 0x58c07f831b0272 0x1f7c41b87c309ee 0x106c44988bb10e2)) (q (w 0x82c01183fd025a 0x31404e8029005a 0x2841d9858b116e 0x230607f8138917f) (w 0x1f7c41b84f702c6 0x15243cf48c390e2 0x186c38388c30956 0x16ac30a87290c92))) (q (q (w 0x100c10588931156 0x22ae050802907fa 0xff245bc0c5116d 0x22ac20d88c58052) (w 0x22dc2c3851d117e 0xff2455c3b30b16 0x186435148bf8836 0x221a463c33f0d47)) (q (w 0x185c35048b99172 0x22aa464c64b067e 0x123426788af0412 0xecc2c585870b7a) (w 0xd741bc837306b6 0x17cc2f885ef0a7e 0x22ae24a85db0bb2 0x1a74457c74b0e91))))) (q (q (q (q (w 0x1d243a5872a9197 0x233e1e08586919b 0x22ac24588d18b7a 0xcfa455c5ef092a) (w 0xe6425b48d384ba 0x161c1fc85bd0916 0x155246ac5d90bde 0xf0446a48d78a4e)) (q (w 0x2366014858a91ab 0x12c4451835b0766 0x12c41ad48a38916 0x14fc46888a291b7) (w 0x19a2451c5d90bde 0x1d2c37b48d18eb2 0x146446fc74911bb 0x58c27e851891c3))) (q (q (w 0x157c12e85aa91c7 0x1cac47187d90ed2 0x157c2f348e58dee 0x228e45188d491cf) (w 0x4f446ac8b30de9 0x13dc0b888e991c6 0x23ae435879f0fb2 0x16ac03182510f8d)) (q (w 0x1bdc39588e511c6 0x157c47387490c26 0x186c3ab85fe91cb 0x23be3ac874691db) (w 0x238a478c7590de9 0x1f7c46188f391aa 0x1bd43ac875691eb 0x23e628c88f78bfe)))) (q (q (q (w 0x152447dc8b10e8d 0x1a2a47ec55f11ce 0x10643bf468b8eb2 0x240620c876891ff) (w 0x153c0d382091019 0x17fc3ae86130e12 0x23f4438882309ee 0x1abc37986569207)) (q (w 0x241e1a88905831a 0x17ac484c8ed0e8d 0x243627b82d91217 0x2072481c5cd1205) (w 0x240c443886b121a 0x162c1bc835d0b9a 0x133c2f785870a3a 0xdcc1ad83b30be2))) (q (q (w 0x185438549038a7e 0x6f2487c54f121b 0xb240eb819b03fa 0x23cc09c4911859e) (w 0x23ac023877e91e7 0x23d447e88070fb2 0x8241fe84030836 0x28406188b70052)) (q (w 0x1734481820b1222 0x162c1bc835d0be6 0x133c2f785870a3a 0xdcc1ad83b30be2) (w 0x161c2de85bf0a7e 0x228c1b9835b0766 0x17642f7853f1156 0x17bc46748a38bb6)))))) (q (q (q (q (q (w 0x22de48488e69157 0x1112467c8bd0cd1 0x23bc33e48eb8bb2 0x4e407f882891df) (w 0x184c2c586470416 0x1f4438481630782 0x67405080bf0a96 0xb443cb82c70592)) (q (w 0x157c47385e90956 0x240e014840091eb 0x23d628e890911e9 0x17a2488c3bd099d) (w 0x2052489c2d91212 0x216427b891311ea 0x16fc42f855f1222 0x219445585270b7a))) (q (q (w 0x17bc2f885cd1146 0x100c25588e28b7f 0x3141fc87a10fb6 0x2392451c4890186) (w 0x100c24a81bd00ca 0xd7420083f90922 0xb240ce81d70a9a 0x22ae2af8541059e)) (q (w 0x1f6c02181710279 0x30c06284010f42 0x1c1c45580a10912 0xb4416446438c86) (w 0x1d1c45185e91157 0x157c321861b0dea 0x6dc1cd856e8c87 0xde42ad855507f2)))) (q (q (q (w 0x173429f86431106 0x76c2b746439116 0x15541fc839b1147 0x207a47ac3790ab6) (w 0x17342e586431226 0x23d4441888b0abe 0x16fc27b853f10c2 0x30420188e48c87)) (q (w 0xfe424a8399096e 0x239624584930802 0x12343d080c3103d 0x17a424a84ab05b2) (w 0x1452489c55f11ce 0x128c26d87db02c6 0xff43c0835100c2 0x22542018419082a))) (q (q (w 0x1c0430186a70e3e 0x1bdc39585490a4a 0x1d2430d86130e0e 0xd6c1e389130e8e) (w 0x1704472835d06e6 0x16b42e684f70c86 0x21dc42187f10bb2 0x23d4441888b0abe)) (q (w 0x190e2df853f10c2 0x21b4395c443099d 0x16fc43085f10c86 0x22561eb88a08c87) (w 0x122c01588e587fe 0x244e1da835a91eb 0x14fc47a891586e6 0x190c2df88610bb2))))) (q (q (q (q (w 0x24663ac8728922f 0x157c2ff85ab0eae 0x155412e88831237 0x100c20e839b0f02) (w 0xed41ad802b07fe 0x110c43684f7122a 0x176429f8643122e 0x190e2df88611116)) (q (w 0x1e043ed817311d1 0xd6c25b841b0182 0x10c201839909ee 0x133c20083f910da) (w 0x124c24a80a111ea 0x14a42de83790916 0x14fc2df88610c86 0x20222dfc5d90be2))) (q (q (w 0x15640ce81b9046e 0x220c16c855d103e 0x1d2447385eb0bce 0x1bdc30d86130cd2) (w 0x5cc12e85190dea 0x106c20e835a8c87 0x100c32187810cd3 0x14fc20083f90086)) (q (w 0x8340c646438b9a 0x18340db86570336 0xd4440f86af059a 0xb4416c82e10ad2) (w 0x10a4050888303a2 0x11fc47385eb0bce 0x184c36b874908f2 0x146437a86f70c36)))) (q (q (q (w 0xf1c20d878102e6 0x14fc201839106b6 0x21dc42187f10b9a 0x18361ae84f90936) (w 0xd41ba83e706b5 0x18bc473806f1106 0x1be430986150e92 0x5cc12e85190dee)) (q (w 0x238a317c5cd0a7e 0x1843ed88e991ee 0x13e424d862f0f02 0x1743c0462f8086) (w 0x18341fe862f0832 0x17bc267886d0c86 0x126c2ed85d90be2 0x18362df84f91116))) (q (q (w 0x18be44183751225 0x14fc3a388f591ce 0x23f431749138b9a 0x1a9c30187010a4a) (w 0x14fc20a841106a2 0x210c3f885ad0b9a 0x23d2317c35d10ee 0x146437b86130e92)) (q (w 0x1b5c23c84290c5e 0x173429f89130c36 0x13e4445849b0bb2 0x18be1ae860d0b7e) (w 0x1f6c3a4c02f0299 0x21b4317815302c6 0x18be30683f7077e 0x10743c0817311f1))))))) (q (q (q (q (q (q (w 0xed41ff835b0806 0x1834317853f0056 0x13e4445849b0bb2 0x1bd428c460d8b7e) (w 0x1b5c0b184030c36 0x9c23c87db07fa 0x190c26a835d0222 0x18342138445077e)) (q (w 0x17c4445849b09f2 0x18362df84710bb2 0x18be20088a506fd 0x162c2c380290a4e) (w 0x1932321c4710782 0x1d1439048f58c32 0x6342ca865311fb 0x165447e86aa9227))) (q (q (w 0x1bf4318459586a2 0x91247ec7310c63 0x69c1194915840e 0x24764688728922f) (w 0x16fa48fc2850619 0x16fe30685ef0c86 0x17fa306c251067d 0x18643b146438ec2)) (q (w 0x1922326c64d0bfe 0x1002490c66f0e5e 0xd741ff492386ba 0xcec18d87b6924b) (w 0x24a633483f8924f 0x24ae27b84f910b1 0x1002496c0ff0275 0x9c26a48e591ca)))) (q (q (q (w 0x24c61df892f8802 0x6dc2ac81e5058d 0x22a62af88a89267 0x24d627b84fd0fa5) (w 0x1f2c49bc1f10469 0x126c47c49398f8e 0x16aa49dc829106e 0xcfc28c893d8bca)) (q (w 0x24fe34d86f50e52 0x250642c837910d5 0x193c33ac7510ce9 0x54213dc18d04f6) (w 0xb6415d4943818a 0xe441cc8490928b 0x252648c8706928f 0xa84143494b8b4a))) (q (q (w 0x253e345869a929b 0x155a4a8c45d1129 0x22d409e49538372 0xcac18748b5867a) (w 0x255e060814e92ab 0x1f1c3ff80c10295 0x2fc060881492b3 0x1ac424495b8296)) (q (w 0x25760a5814d0182 0x1fda4afc06b0299 0x12c4074496180ca 0x1bf437d49638182) (w 0x1b2a4b3c6a112cb 0x1bf436646cb8e5e 0x1a024b4c6710d9b 0x235428b46138c26))))) (q (q (q (q (w 0x25ae27f87d28d03 0x1bd4371c7590dc5 0x25be30b869092db 0x1baa4b8c7550d19) (w 0x42c415496f92de 0x1c9c32a49738212 0x25e04b818d0c6a 0x19641a886110d61)) (q (w 0x25d61bc83f88c6b 0x13524bbc75d0bfd 0x236a4bcc4eb0762 0x1ac42548db895e) (w 0x19c425497b9002 0x25fe30a866e92fb 0x21224c0c69f046e 0x260e27d84f900ce))) (q (q (w 0x21224c2c4f90ffd 0x1f424c3c7cf0a0e 0x261e4c385090a0a 0x1a6c4c4c7590cf9) (w 0x1a124c6c2bf1317 0x192c15f898f8c2e 0x264e3a586da9323 0x265e23f89958c8e)) (q (w 0x1d1c4ccc7590dad 0x267630986469337 0x267e2d586190e65 0x2686325898f0581) (w 0x19bc4d1c72f0ebd 0x269611b866f8bfe 0x1b224d3c6190ce5 0xb6443249a99326)))) (q (q (q (w 0x6e416749ab902a 0x26be275835a935b 0x26c640a849b1045 0x192a4d9c9990de9) (w 0x1d4c32849b58c2e 0x145a344c18d0d12 0x53230bc6170df6 0x26e608789b780ce)) (q (w 0x19da4ddc06b0481 0x182632a827d0c12 0xd4233bc85d0335 0x184432c49bd8d4e) (w 0xa5c4824611831a 0x1a4122465986a2 0xb0c0138244920b 0xb0e0fc8311061a))) (q (q (w 0x5324dfc3bf09a9 0x14fc2e349c180ca 0x10024e2c5391387 0xc324e3c4d70912) (w 0xc4a4e4c30f005a 0x234437a49cb8052 0x259c19e49cd846e 0x274627c8828939f)) (q (w 0x5424e9c207047d 0x275e08789d580ca 0x5424ecc2070b15 0x149c2c449db80d6) (w 0x277e3ac86c493bb 0x1d5437249e18dea 0xffa36cc6d913c7 0x1b2c32449e586e6)))))) (q (q (q (q (q (w 0xffc01583f893cf 0x1b263a586c893d3 0x21624b5c96b0fa1 0x25ae4b585070a06) (w 0x9124f5c3bf099d 0x27be01889ed8372 0x1a41ff83fd06fe 0xcf445e875693e3)) (q (w 0xc6c3de48bd8bfe 0xc6c41a49f39062 0x157c2a649f58f82 0x4f24fcc7d913ef) (w 0x25242d548c99192 0x27e63ec855f13f2 0xba643f868905d1 0x1a2627c84fd0fa1))) (q (q (w 0x1f6a4fdc4fd0fb1 0x13f43ee89fd8a3e 0x2806152809e93ff 0x1f7a501c4fd0fad) (w 0x14fc2e249f993f2 0x8141204a058a72 0x4f2504c069140f 0x1d82505c2371242)) (q (w 0x193409e47618dfa 0x283e30a872c941b 0x28463ff849b1019 0x284e1aa83570849) (w 0x17b238ac7590e29 0xcfa466c5a5119a 0x260419f4a15849e 0x1d2c39c4981849e)))) (q (q (q (w 0x8c01480768e73 0x1cd63ac8734942f 0x286606081750295 0x1de239dc6190e75) (w 0x25ec03081a71302 0x10c27d84f71096 0x1cdc3aa867e92f7 0x286e20183fe9303)) (q (w 0x287615082a9061d 0xcec50fc94f0601 0x288e3a886009443 0x28960c680050c9e) (w 0x173c2f54a2783da 0x1f2c03087709453 0x1d5439b4a2b904e 0x28b647782ba8e6f))) (q (q (w 0x27a517c1f10471 0xe7c00e446988d2 0x28ce34d833c9463 0xcf251ac2d91115) (w 0x1251bc235119e 0x17b2300c6030c02 0x19aa301c2bf11de 0x1e92346c68d0eaa)) (q (w 0xc0a477c2d705b2 0x7c44064a39929e 0xb643fb4a3b906e 0x28fe27d8854947b) (w 0x215a520c4fb1025 0x13ec4254a4389f6 0x18643494a4589ee 0x1a4e0d3854e8c33))))) (q (q (q (q (w 0x1a0a295c5390a55 0xbc2c64a478c2a 0x1002525c02d1493 0xac2c64a4d877a) (w 0x13e44244a4f8052 0x13ec49583bd14a3 0x295616c833e94a7 0x295e20c82530b55)) (q (w 0x1b1252cc55f0bd9 0x1a7a362c5ab1232 0x13f43e746158c2a 0x24d41de891989f6) (w 0x288618d8a2094b7 0x1cb252ec2070481 0x297e19f86158c2a 0x1f22530c4fd0f11))) (q (q (w 0x9cc2dd4a6389fa 0x26be27389ae94cb 0x44426b4a67899e 0x294627d8a5094d3) (w 0x29ae19d898b0579 0x26ba536c4fd0f8d 0x1f6a537c4cf06e6 0x1cbc38d4a7189fa)) (q (w 0x88411282408e37 0x29d60ea824094e7 0xc02523ca470e15 0x7c42bf4a7784e6) (w 0x1c5e3aa871694f3 0x8d253dc61905fd 0x26bc26a491d923a 0x29fe0338a4094fb)))) (q (q (q (w 0xc4a540c4fb104d 0x13dc4be4a838226 0x20aa4beca4507d2 0x13dc4354a8589ee) (w 0x2a2627b886c950f 0x290a545c4fb10a1 0x1d443684a8d85b2 0x1aea547c6a70da3)) (q (w 0xef426b46bb8ea2 0x2a4e08884d49523 0x124254ac9990e51 0x110c26b4a9786e6) (w 0x2a6e3a587089533 0xd6a54ec3790801 0x251c2468a9f88ca 0x1ac1fe4aa187be))) (q (q (w 0x1a1c39d85ba9547 0x99239dc2c10a3e 0x25442484aa5832a 0x2a9e13382ce92a3) (w 0x1ca2178c18f05e1 0x25242a64aa99312 0x8241224aab8b56 0x2abe38d857e955b)) (q (w 0x100248ec91d0b51 0x267c3394ab180d6 0x267e0eb81bc8ce7 0x2ad61678ab38592) (w 0xd440028a230d4d 0x9a41388a248d4f 0x288e02c814c84d3 0xb3a55bc51d0b8d)))))))) (q (q (q (q (q (q (q (w 0xa141894ab9850a 0x22140d3880a9577 0x19f415e82bf04e6 0x186e19f869b0c36) (w 0x2af63ff84ff1001 0x214a294c5390a51 0x13ec3fe4abf89f6 0x273e4e785149583)) (q (w 0x1002561c4190a31 0x1bf43984ac5805e 0x2b1e221848c8e63 0xcf2564c46b0b89) (w 0xfe250fc31b143e 0xe4c2464acb877a 0x262c19f4acd8926 0x11c3b74acf857a))) (q (q (w 0x18240c64ad18fee 0x4e446a85148c13 0x135c1ec84d295a7 0x141c054813895ab) (w 0x2b6614285ca95af 0x191256dc5530a55 0x23dc28a4add8eaa 0x2b864f1875a95bf)) (q (w 0x1a9a571c5ff0986 0xe442ac4ae5874a 0xbc2674ae78736 0x17042ee4ae989a6) (w 0x44c18745c1854e 0x160417d85ba8bbb 0x15742e685e695d7 0x1b92576c5550b8a)))) (q (q (q (w 0x10a435346e595ba 0x3dc26344298862 0x3d409c44318752 0x12ac47085ec95bb) (w 0xf7c26a48e18abe 0x9041fe802d15df 0x124a578c3bf00d2 0x29d41224af386f2)) (q (w 0xbc01383fc94eb 0x13144b6851495eb 0x183c34c86c292db 0x1fe257bc005075a) (w 0x165c2c34af9850a 0xffa57ec3b315f7 0x24242f64aff80c2 0x2c0e2af82e71603))) (q (q (w 0x184582c179029d 0x1bee39886fa960f 0x10640b98ac31152 0xbc31747318eda) (w 0x2c260308179029a 0x171a585c3b1117d 0x115c31a4b0d850a 0x41c0a64635831a)) (q (w 0x1640bc8146961f 0x14644f083ee9623 0x263e4c786de9627 0xc4258ac30f0ff1) (w 0x267415e4b17862a 0x1b6c46e85149633 0x237620585a48db7 0x4e258dc4df15bd))))) (q (q (q (q (w 0x40c3d54997932e 0x5740b38b1d8f8e 0x2c7e2af854882cf 0x82c55d470d8e1a) (w 0x2c8e2ec85c49643 0x101c28c4b258a4e 0x2ca62558514964f 0x2c8a595c1d50379)) (q (w 0x1d8436f45838b06 0x23023b0c47f0bfe 0x1d6c2ff464d8c9a 0x1f1c32687f88eb7) (w 0x2cbe19587aa965b 0x1bec2d24b3189be 0x1ac635883509667 0x3440a980eb0f19))) (q (q (w 0x140c0ae8b2c966b 0x1bf43864b2d8f8e 0x137457b84c90dd6 0x1a6436a843912da) (w 0x29405180050c1e 0x12bc3c68b2d02ba 0x1fec249848d06ba 0x11c422685710fc2)) (q (w 0x1f1c07f84f7100e 0x2cb43c64b378ff2 0x2cde59b80a10186 0x12bc3c682e711c1) (w 0xff424681530806 0x2cdc03380c5029e 0x2cde40383e909ee 0x268e2ff89a30e15)))) (q (q (q (w 0x1e3259cc55f0a92 0x12ac2468b3b8186 0x14741428b37092a 0x20342ec85c50b92) (w 0x23ec2f64b378b5a 0x2cf6403855f0a92 0x2cf233ec8f10cf9 0x2cfe16e849306ba)) (q (w 0x31c5a0c0670801 0x12bc3c68b3f090e 0x171428e87f7092a 0x28f459e4b3f8bb2) (w 0x4f25a1c48b06ba 0x100c28883fd0086 0x192c3ac87290b4a 0x1c342a486fd0e0e))) (q (q (w 0x13dc403858f0abe 0x12ac3c680c10f8e 0x12341ae80a11686 0x171428e8b3f0916) (w 0x200459b880d0bb2 0x1c364a585488c97 0x1743b6816111f1 0x10924a5c4030f8e)) (q (w 0xd5c508894b00c2 0x2af41bf83f90802 0x102c466464b8c96 0x163c3fb82dd0abe) (w 0x31459648cd8f1a 0x1e3440688cd050a 0x125423384af0b92 0x201c249848b0142)))))) (q (q (q (q (q (w 0x252e0a9814a919b 0x23c63ab88f10a25 0x1c324a4c9490a91 0x1b7a596c55f0816) (w 0x147459646df8dfa 0x163c1b285d90b8a 0x1d8605b8760965b 0x2cb64068b2d0ffd)) (q (w 0xc1459bc6190ec5 0x23345964b3f8bfe 0x200432587fd06fa 0x139c267464b900e) (w 0x1f1a2c1c5830c96 0x54c0a6464b8296 0x1a1e3528686919b 0x2cb62ff82bd0ec6))) (q (q (w 0x144a5a1c17115bd 0xb025a2c5a50df6 0x2c942c14b478d0e 0x2c961be848a8b07) (w 0x2d263b680610f8d 0x4ea5a5c37f07f1 0x10640b0851711aa 0x1743e3876d01fe)) (q (w 0x13dc1fe804300ce 0x102c2d448d58ff2 0x2d3e2cb835a969b 0x1f1a2c1c8050b06) (w 0x2a5423c4b5182c6 0x2a5620583650b4a 0x146416880a11669 0x1b7437c85ed08fa)))) (q (q (q (w 0x1694396872f0e9a 0x2a543fe8b4b0806 0x118c22e87ff1422 0x157c2cb835b087e) (w 0x109c2c78805101a 0x2cd627b88070b06 0x157c54a83c10ff9 0x109c2c7880d1422)) (q (w 0xd6c21f87ff09ee 0x201c2c1880507b6 0x2dc09c4a95966a 0x20042208b4e966b) (w 0x2a564028583152a 0x11f25a9c1dd0599 0x155a5aac6f71326 0x1aac1a84b57836e))) (q (q (w 0x6dc10582868d57 0x2d6e4028b4e96b3 0x16342aa83c106f5 0x2d760c782230ade) (w 0x66c2ab82810375 0x2d642ab4b5f8ade 0x144a5acc1910a4e 0x23543ac84030dea)) (q (w 0xd7423c820b0dae 0x2d7c5ac81db0ab6 0x149c2c684f7100a 0x2d861bd855491ab) (w 0x1ff42058b450aba 0x2d8c1e088d496c7 0x1ffc27b84270b1e 0x2d7423085c71422))))) (q (q (q (q (w 0x149c2c18b5b087e 0x146246ac805152a 0x100c09386f502a6 0xff401680230eb2) (w 0xd7423c80290dae 0x16345ac81db0ab6 0x149c5af83c10a4e 0x1cbc36e84788daf)) (q (w 0x16942ad872d06ba 0x2d842ae856f03b6 0x1eac36b87fd0816 0x171c5ae88d509be) (w 0x118422f87ff1422 0x20145ad843f08c6 0x149c2c184270b1e 0x156a36bc4f7152a))) (q (q (w 0x1352396c5551146 0xf6c2c683e5005a 0x2004293844106b6 0x201454a85830dae) (w 0x1b5e1db8a668b07 0x131a451c0ff0609 0x30c25b48d581fe 0xd4254ac48b0926)) (q (w 0x14742e246af8d5e 0x1c2447385490b9a 0x1d743ac874b0e8e 0x17fa3abc55f0eae) (w 0xd74481475d8ebe 0x161c28e89a30a92 0xd6c2c183b30b16 0x17fa3afc4f7100a)))) (q (q (q (w 0x1d5e27b88070eae 0x124c06088e90f8d 0x125425b875706ba 0x1d7c3fe8b250816) (w 0x201c406855f09ee 0x2d2c20d87308ebf 0x1d5a474c8070766 0x23a43fe875786ca)) (q (w 0x200440688071422 0x201436b8abd0ffe 0xd6c36b88010ebe 0x8642ca46d7900a) (w 0x23a646f85e68ebf 0x268e0b181731691 0x2562478c8f10bfd 0x54c0b1816d163a))) (q (q (w 0x2cbc3fc4abd88e2 0xd4258ec0ff01ee 0x1bf43754a8f951e 0x2cbe08a84d68dd7) (w 0x201a59bcb370bfd 0x22dc4034b399672 0x2d2e04d846e9693 0x1e325acc4f71001)) (q (w 0x344050876d160e 0x144c28a847f0832 0x1d6439786f50dba 0x2cf42a487070e16) (w 0x201a36ec8070abe 0x58c56f47078eae 0xb9c0b888e08e17 0xd741ff878d0806))))))) (q (q (q (q (q (q (w 0x1f1c36e80611612 0x201c39887ff0e16 0x26c581878c8dbb 0x136426f846f0f56) (w 0x284438387fd0dba 0x1b5c40385c50a3a 0x161a385c7ff101a 0x1d5e2c4872f8062)) (q (w 0x1c2e36b85d90e15 0x2c743accb370601 0x2c2459887c70ff2 0x1cc438387fd0dba) (w 0x99c2fe84b5062a 0x11942e285c90a3a 0x1ffc385849508ce 0x201c40686d70b06))) (q (q (w 0x1b7658f8806896b 0x1c1e51e82e71675 0x12d4245835d1671 0x17642e2851d101a) (w 0x232c19d470b8dae 0xc5417381710bda 0x119446d85fd0f1a 0x17642af870b092a)) (q (w 0xd5c2c18805096a 0x12d6403880d0dae 0x102c3d5816d1625 0xe8c3fe812106ca) (w 0x133c26989110bfa 0x201c2c184e708de 0x12d440087ff1422 0x48636b85d90dae)))) (q (q (q (w 0x1b7444c86c90e11 0x14741d187fd06ca 0x11942e284cf1222 0x201c3ff812108ce) (w 0x12d4400880d0dae 0x11be1e184ce8243 0x20040908b2508ca 0x2442090c6d7096a)) (q (w 0x200436b812109ce 0xef45344121896a 0x2b0453684f71002 0x2b8426241218242) (w 0xd941f744b58bfe 0x1b5e1b288988d93 0x122a36ec55d0bcd 0x149c397470986f2))) (q (q (w 0x160c090870b93ba 0x1cbe024813a8243 0xcfa398c35d07e5 0x14f42cd48e185ae) (w 0x15be29d856e8b37 0x17024bec97d1269 0x6140fa45c18a7e 0x175629b85d483eb)) (q (w 0xeba1b8c34106e1 0xd0c1d643af8686 0xeae1a183aa875b 0x15b20fbc18503ed) (w 0x14dc2eb456d8a66 0x9f60c3827c8baf 0x6b213cc18704f1 0xd1421d41ad8306))))) (q (q (q (q (w 0x10de1a284368877 0x7ca21cc3450871 0x60c0d841f3830a 0x6be0c181ae8363) (w 0xdb21b7c34106dd 0x624291436d8682 0x14860c485208a47 0x1a22292c1890a49)) (q (w 0x29fc53149839306 0x230628188c094d3 0x9ea53fc0651559 0x1fd4174427b830e) (w 0x2ab61a18af685d3 0x289a4bdc97b1269 0xd0c5724a27830a 0x2b9627d8b1295c3))) (q (q (w 0x23ca214c3450851 0x13dc4b648f389fa 0x182e305800492db 0x12307c60f0009) (w 0x181c00246058c0a 0x181e327818c800b 0x632327c6510319 0x19540c646518ca6)) (q (w 0x63632b818c8ca7 0xd4214fc67b053d 0x1ab41a846558d52 0x17fe3b185fe86a3) (w 0x18ea14fc755053d 0x1bf431e463b8e96 0x18fe37e863e8c7b 0x1902319c6a50c65)))) (q (q (q (w 0x1d4438046418d4a 0x19ee3a886b28caf 0x18da312c7510c49 0x1d4432d46378ea2) (w 0x19863a886608cb7 0x1af2331c7530cc5 0x1d4c30246a58ea6 0x193e3a9864e8c0b)) (q (w 0x187a32ac7530ca9 0x1d14002461f8e8a 0x19463a28650800b 0x194a354c7450d55) (w 0x1c9c1a846538e4e 0x18ae379862a86a3 0x1b02355c6f30d6d 0x1bcc36946ad8de6))) (q (q (w 0x1ade37986ee8d67 0x1aba305c6f30c15 0x1a6431146af8de6 0x18b634c862c8c47) (w 0x148a307c6990c1d 0xd1c2904523868e 0x14961a385248a43 0x1482291c5310a45)) (q (w 0x14c429245218a62 0x14b629c852c8a4b 0x166a2e0c4610b81 0x141c59a469987c2) (w 0x1b0628387608d7b 0xfe2369c9d11275 0xea436446ef86ba 0x1bce4f186c68d93)))))) (q (q (q (q (q (w 0x1a6a37ec31b0675 0x1a8c19e470191da 0x1d1630a85a88e4f 0xb323a5c60b0cf1) (w 0x117c5644751833a 0x171c23085ca8ea7 0x1d8609d87c68eab 0x199c300810103e5)) (q (w 0x84c1ea86af137a 0x130c264836706be 0x1bac1f7857b0b02 0x1d7432186cb0e36) (w 0xea43f087fb1006 0x24ee4f1875a8ec7 0xcf2564ca0f0b51 0x73c30847458e8a))) (q (q (w 0x2c26380833e95ef 0x232e19f88cb0bd9 0x2ada589c60f0da9 0x99c4554ab784ce) (w 0x2cc621384d29157 0x26d409c4b3581e6 0xd741f74b378c86 0x2cf6351833a9677)) (q (w 0x1f1a5adc7010675 0x2cec2454b5d8272 0x201a59dc4270976 0x1abc3884b5f8e5a) (w 0x2d8e0578ae096c3 0x2d7a5b2cb370f8d 0x2d7e402835d06ca 0x2ba25b3c02f09a5)))) (q (q (q (w 0xc6c5ad4b69887a 0x183c35c836e96d7 0x2dbe07984d496db 0x109c2464b718746) (w 0xcfc30a85aa96e7 0x22641b384288c2b 0x1f8440183a90ec6 0xd9e32186cd0816)) (q (w 0x273a3b1c8050335 0x2a3c21c4b7582da 0x2a3e1d484c28873 0xd94403852716bd) (w 0x486090842708f2 0xdc2571c3a915c5 0xfc444c8b5f801e 0x23c25bcc40b16ef))) (q (q (w 0x30424648f18816 0x13c4279835a96f7 0x2dfe28e85ba96fb 0x2de444c85430b49) (w 0x1c5c36687290af6 0xea43ad864311da 0x129c2c785831012 0x10fc5a54b798936)) (q (w 0x1ad45af4b818bb2 0x142c32a83f107de 0x5c419d4b5f894e 0x2e1655e878c9707) (w 0x23c428b8a110956 0x2e262058b87901a 0x2840a780270295 0x2af43ff842f08fa))))) (q (q (q (q (w 0x238c0b887c70f1a 0xa4419d4b8b8a32 0x6342e882e10b72 0x1abc49f825704b6) (w 0x2844253850d1676 0x137426d8b8b092a 0x1b34476840b1712 0x1a8c32189650dbe)) (q (w 0x20344bb87390bfe 0x2cee40187fb0fc2 0x1e340bd8893127d 0x146426f84ab0f56) (w 0x2cec5c4c1530a2e 0x102c476864312ca 0x7140c64b3b901a 0x2e36224848a9717))) (q (q (w 0x145a5c2c1711709 0x284420588f7157a 0x2af640684ab0f1a 0x23c25c7c0c10921) (w 0x235c4044abd957a 0x2d7c1bb83a91723 0x16942ae855f100e 0x190c3ae86cd141e)) (q (w 0x1ad4285849b16f2 0x1fec40184a70caa 0x2de62c784db09ba 0x12f40458b7b16c9) (w 0x3040a444bd884e 0x2e4e293858696cb 0x2d7c1d183a91012 0x13743fd8803100e)))) (q (q (q (w 0x10e25cac49b09b6 0x12f63fd8803097a 0x183c07e8b650f8d 0x10c25e84c901e6) (w 0xea444c83f106d2 0x16942d582191122 0x283c5c48b950abe 0x23b44f186cd12ca)) (q (w 0x1f843ad86430eba 0x142c286849b092a 0x1c84255878d0d62 0x1fec40184a70d52) (w 0x202c5bc84db09ba 0x2af44068b3b1422 0x17b414c85d48433 0x12f65c285188533))) (q (q (w 0x864205864312ca 0x176421f85c496cb 0xa6614c85e696f3 0x2e2623c84bb1131) (w 0x201c29183671721 0x200c35787031016 0xa642ae83650ff6 0xd741af83510e7e)) (q (w 0x264c45786cd1712 0x1fec40189770c86 0x2d943ff84db09ba 0x86459d8abd101a) (w 0xd4606184908433 0xd9e14085db0b8d 0xb4438381b70599 0xcbc196833b0ec6))))))))) (q (q (q (q (q (q (q (q (w 0x16f454a45db862a 0xf3c1e583ee957b 0xfcc005860e9677 0x2e26172818c96cb) (w 0x11e423f843316c9 0x1bb437886a906be 0x157414c4b9189ca 0x148c32b85550e7a)) (q (w 0x5225cac51d100e 0x4d609a87c7020e 0x22c21d8b650da9 0xd7c5cbc47908fe) (w 0x10c09a4b99880e 0x9e209ac0a102a6 0xac26a4279856a 0xcdc2d44b9b829a))) (q (q (w 0x200c0b68b9107aa 0x2e7620587e10ff6 0x1fec401816d1721 0x109c2374b918fc2) (w 0x1eac1f8813508fa 0x2e4426c84e30796 0x1b344bb89931002 0x102c32189650a32)) (q (w 0xb44077878c88df 0x11f42f680a101a2 0x109c2ae83a1073a 0xd740908aed0aaa) (w 0x11bc4058b970a4e 0x22bc4c987e10ff6 0x14640a986cd12ee 0x2844205864312ca)))) (q (q (q (w 0x34610c880d0ffe 0x15ec09a85af08f9 0xf541e587ab07e2 0x2e744858b9109c6) (w 0x1c5c4bb89931002 0x1d7450786cd0eb6 0x102c32189650a32 0x1aa437684e48243)) (q (w 0xf2c5ca857a88df 0x200c0b6846f07aa 0x2e645cb835d0ff6 0x201c06888090242) (w 0x22bc4c987e10ff6 0x1b343ad871712ee 0x102c32189650a32 0x86440687ff1422))) (q (q (w 0x11e42d78b9681a3 0x15041b288e71672 0x20343f087fb01a2 0x102c50887ff0432) (w 0x1b344bb88af1326 0x2a4c3e340d18c86 0x4d41f883a311c6 0x138422887ab08fa)) (q (w 0x1b344b2851901a2 0x102c4bb86431326 0x86440087ff1422 0x24421b40d189b2) (w 0x1352090c5b70b6a 0xebc1f741358216 0x34420584bc8b5f 0xeba25ec64312ca))))) (q (q (q (q (w 0x129c3548b5f0d7e 0x4d43d546ed8946 0x15c41e186ed09c6 0x200423887fb1006) (w 0x3045ae46ed89b2 0x15e459f4aed8142 0x2cdc5b282770b76 0x44408a87c70ff2)) (q (w 0x3cc576849106ba 0xe8c26784d5084e 0x1fec40186b116be 0x125423884d90fc2) (w 0x142c28684a3094e 0x17fc47a84ab0f1a 0x190c36689770e72 0x63413781f28a1b))) (q (q (w 0x1aac10785b90cc6 0x109c2ef856b0d6a 0x16942d48b770afe 0x14341ea83cb15d2) (w 0x1f8440186ed1012 0x1ce428584a708e2 0x1b343ad871712ee 0x12f43ae8a0f0c86)) (q (w 0x200426c80d1101a 0xf543af426f8432 0x14362af85a50b56 0x20343fd88030ae2) (w 0x198e1ae84908af3 0x1bb61ea83cb0af5 0x16942d585931715 0x4842e885df0a96)))) (q (q (q (w 0x1bb435789bd0da2 0x9bc2bc88090a3e 0x2a6c39c8717141e 0x200c4bb875b0eba) (w 0x34423887e10ff6 0x142c25184a70432 0x2ba2137c80d097a 0x9bc40544bd8886)) (q (w 0x200426c80d1097a 0x184438940d18432 0x9be1bb848a8433 0x1c4e19d89670a29) (w 0x2e1a3fcc377135d 0x102c068864312ca 0x2d760858a9881a3 0x4545afc3c309a9))) (q (q (w 0x156c1ca8556970f 0x17242fd830e9717 0x2d565aa85149723 0xa225bac31b16e9) (w 0x2e5618983110546 0x4aa5cbc6810271 0x4241884b998656 0x2e325cfc20b173b)) (q (w 0x2dca5d0c35506ee 0xe8c26a4ba38142 0x2e9e14282c6974b 0xd6a5d4c6110e85) (w 0x7d2274c4ed09d2 0x1db2332c6510cca 0x5343c6805902de 0x25660a987c712b2)))))) (q (q (q (q (q (w 0x16be2d786bb1379 0x190a5d5c2770b71 0x2eb620586178c2e 0x2e6a5b0cb610ad9) (w 0x155a5cdc10702ee 0xa841454baf8376 0x1cc25d8c2cf059a 0x1cc60a884910086)) (q (w 0x2ece21980af0901 0x228623283df1141 0x2ed603880d30279 0xc3257dc3b715f5) (w 0x1ce42da4bb78512 0x15742aa4bb992ee 0x2ef62138b7a9777 0x13125dfc01901dd))) (q (q (w 0xcbc3b1496f92de 0xbe42c04763865a 0x2f0e37d85169783 0x2dba5e2c3df06b5) (w 0xa141874b6f89b2 0x2f260898310978f 0x1bba5e5c4450b89 0x5dc0a646ef8746)) (q (w 0x1bbc2614bcd80c2 0x1bbe4cc86e308f2 0x25625e7c3790aa9 0x24420b3c15d02ce) (w 0x11c40b3495988ba 0x3cc099864a82cf 0x54c23e84c50142 0x190c56f86df0dd6)))) (q (q (q (w 0x10c03387608267 0x4ce21781328c97 0x2ab435c834d06dd 0x131400980870c1e) (w 0x1d8623e84790986 0xeb25e8c05d0801 0x183a5e9c9bd0d76 0x1ae42dd87f704ea)) (q (w 0x12441b684270186 0xd741c280150916 0x1f843fd85490a96 0xac1ff4bd58ffe) (w 0x2f661bc8bd792ea 0x1f1c5edc1030299 0x268c0b681630f56 0xab418749a382a6))) (q (q (w 0x2f76079864a855b 0x13525efc6fb0b51 0x4c1b74be189d2 0x1d82009c47d08f2) (w 0x23142c64761885e 0x11944ac4be38782 0x3445ec87fc92b3 0x2e3402e8a1297cb)) (q (w 0x17042fe4be786f2 0x28f418a82c90926 0xcfc4e782d10e0e 0x17421288930b2e) (w 0x144c37f86a3170a 0x2f9c24a88a10732 0x1ff41bc880d100a 0x2f965f2840301a2))))) (q (q (q (q (w 0x1ff45f283c11539 0x2f8c3fe4be581a2 0x145a5f4c52b01a2 0x2fa42018beb970a) (w 0x2f965f2864312ca 0x2f761de8bdd09a9 0x23d45ee85f511b1 0x2a745c285170dfe)) (q (w 0x1ff41de89750806 0x2f0a5eecbe501a2 0x201c2af85a5170a 0x161c5f184030b1e) (w 0x2f941de8bdd0a56 0x2e1606887fd101a 0x1bbc37a89a30a29 0x1bbe06887fd085e))) (q (q (w 0x2f0e1de8af509a9 0xef41fc8375135e 0x202c40286ef1002 0x1bbe3ff80d10ffa) (w 0x3cc23c864b1245 0xef448884d5084e 0x17d446c88a48c97 0x20144d1864b135e)) (q (w 0x20041de86ff11ea 0x1bd44cc86e30ec2 0x15c42a084030a26 0x3443fe87fb0fc2) (w 0x1bbe3ff880b0dde 0xef42c385f51785 0x100c2af8b448ec3 0xef42c3858f0ec2)))) (q (q (q (w 0x201c29581331002 0x2e143ff8a110dde 0x203440580d10ffa 0x1bbe1ce872c8267) (w 0x2f3c5ec839b0e59 0x2b7a3b0c80506f2 0x236606887fd1346 0x236246fc8df0a29)) (q (w 0x3443fe87611422 0xdb23b0c1330a5a 0x152c32a80150d6a 0x157c20a84110b9e) (w 0x1fec4018b391692 0x25dc54d880701a2 0x169c107857c9247 0x1abc0e3818d0b26))) (q (q (w 0x173c2e885ed0a96 0x2d242af84150822 0x147c3f087fb1006 0x2a6c47687470e52) (w 0x201c3ad871712ee 0x1bd449185129347 0x195435a492391da 0x3442af8bd4968b)) (q (w 0x25dc39c8a9b100e 0x248c255878d092a 0x268c289492388e2 0x23b437a89231422) (w 0x20243b088070a3e 0x4ce405880d0266 0x18423b0c35509e9 0x152a491c25704b6))))))) (q (q (q (q (q (q (w 0x4f22b3c5670346 0xe8c1fe4b49816e 0x2f561ec8a9e970b 0x59c4608af90b91) (w 0x2a543c687c70bb2 0xe6405080c3018a 0x59e1bc870915e6 0x27aa57cc55d0ab1)) (q (w 0x26bc25e4bdd884e 0x1743b644bd86e6 0x2fa61e083fc97cb 0x1bd45f54bed80ba) (w 0x2f642018beb91da 0x2fbe06887fd1422 0x15a45fc3b3117d 0x1fdc2a6813d0356))) (q (q (w 0x284061835d0f8e 0x2fc6246848b16f6 0x109c261805d1709 0x1db4358862d17e2) (w 0x100c28884190822 0x157c3fd880317d6 0x26d425384a3100e 0x25dc54d86430dd6)) (q (w 0x125450884ab0f1a 0x18b65f780d10ffa 0x12f640284bd111d 0x284425e862d1001) (w 0x1ff446c8495101a 0x2f3a099c13301a2 0x1bfa25ec7090b7a 0xd5c259462d918e)))) (q (q (q (w 0x1d2420044b386a6 0x231e05b88c08e93 0xa1a46cc37313d1 0x1abc3a04b858546) (w 0x2c7407f8b1497d7 0x1bec28c4b1581e6 0x13425f7c5a5163b 0x192a1fbc49307ee)) (q (w 0x1bfc37a88f51332 0x13645e184030a32 0x192e06887fd0266 0x11225f8c41d1125) (w 0xf042004bf388ba 0x14642018bd897eb 0x3443fe88ed0dea 0x268c4064bf78ffe))) (q (q (w 0x2fe45f6880897f3 0x146456184030eda 0x3443fe88ed0dea 0x2fd25fbc80b17ee) (w 0x12541bc8bd917ce 0x142c253850c97cf 0x201c4768729101a 0x1fec401857117ce)) (q (w 0x1ff4099880109b6 0x2e843964be781a2 0x2fe624a880506f2 0x201c28f8b391019) (w 0x152c2af880c97f7 0x26f433d836d002a 0x1fec4018bfb070a 0x34409984db09ba))))) (q (q (q (q (w 0x201c4bb8a9b0a3e 0x2f9c404852d17f2 0x3443fe87ff17ee 0x15525f3c8011016) (w 0x23a428c46ef8dde 0x26f433d801291d3 0x2fe602e83fe97ef 0x11e4201876d06ba)) (q (w 0x1bd436f85191586 0x3443fe88ed0c86 0x20044058be7085e 0x146420a8bf697f7) (w 0x23b432186f50dbe 0x2fde06887fb1006 0x2f9c2388a1117f5 0x2fee013840097cf))) (q (q (w 0x4cc26c83bd125d 0x24be06887fd06f2 0xd6c1d88bfb12f1 0x2f3c5ec839b16d2) (w 0x20141bc892f0a5a 0x1ff45f3813309b2 0x2844325492f81a2 0x192e49787ff17ce)) (q (w 0x2f9c09984d917b9 0x1b725eec0d10ffa 0xd745fb85550b9e 0x1b7c28c8479079e) (w 0x23b432186f50e8e 0x15040998bdd101a 0x192c296892f0ffe 0x192e4978a111016)))) (q (q (q (w 0x161c28c858f1665 0x1b765e183bd0806 0x1b7440489a311f1 0x3443fe880d0abe) (w 0x14ac5f3813309b2 0x1b76405864b100e 0x2bb2497c3e106b5 0x1ccc079894711ea)) (q (w 0x2bec2bc84d506b6 0x13644028bc3077a 0x24c22bcc0d10ffa 0x202428f8b3906ba) (w 0x12ac5b4878d0af2 0x13644068a11094e 0x2f9c06887fd1016 0x142c325852b100e))) (q (q (w 0x15e609986dd08aa 0x25d2325c2e10c21 0x1d8c2fe83e107b6 0x1cb454a85c31266) (w 0xde4402835306ae 0xd6c5f885a88dbb 0x59c2fe843f0b1e 0x1a8c47a8a0f0bb6)) (q (w 0x100c28c86ff0df2 0x136440286dd17b2 0x4cc40084df0f56 0x3443fe8579101a) (w 0x176e55e872c82cf 0x2f641cc839b0979 0x20140b385d90bb6 0x3443fe857906f2)))))) (q (q (q (q (q (w 0x17b42d1833e82cf 0x2594457869b0a32 0x12f6321897711da 0x59e4068167147a) (w 0x2cdc59682671629 0x1c1c06187c70fee 0x12443c680a10182 0xde40b384950956)) (q (w 0x203440080d10ffa 0x160c1e08b9282cf 0x149c2df8bcb06aa 0x16742bd45838ae2) (w 0x195c3a085230532 0x146420a89bd0d5e 0x12ec4b288af0e2e 0x2fdc32189770eb6))) (q (q (w 0x1ffc50885831012 0x1fec401854102ce 0x15e42d680d10ffa 0x4cc40084db09ba) (w 0x242414c4167901a 0x146420a86af0e82 0xa742f4458391ee 0x1844170833b0bb7)) (q (w 0x1a6c49f825704b6 0x1ac44bb88ed115e 0x136c26e850b094e 0x201c2af85830abe) (w 0x137426d880d02ce 0x1f843fd88031002 0x59e2bc85ad0266 0x4cc26c844313d5)))) (q (q (q (w 0x3443fe81670af2 0x1b7657a89788b07 0xffc47b8ac317c9 0x201436e835b06ea) (w 0x1b7606887fd02ce 0x136436e844113d5 0x1ff40b385790266 0x100c47c46dd81a2)) (q (w 0x1b762c18a110dba 0x2b0c37dc6fb0b55 0x1db444987078832 0x1e361df88a48ec7) (w 0x110402e8b0b06b6 0x157c3b189eb100a 0x15e409984d9101a 0x201c06887fd02ce))) (q (q (w 0x59e2c18a110dba 0x2e3a2bcc42f08f9 0x1b761bc858391b6 0x11e23b1c1730ed9) (w 0x40c5e6476d885e 0x137c3d581630f8e 0x3443fe81670266 0x34640081670ec6)) (q (w 0x5b43d58b9b16a1 0x4cc26c816701a2 0x122a068c1670ec6 0x9f2099c44306e6) (w 0x186418141678cea 0x1d8e05f814e8ceb 0x1f860ce851d0a95 0x13123fbc061029d))))) (q (q (q (q (w 0x15742d5480381f2 0x1eb458d8816900b 0x23e2404c1030222 0xefc40989098816) (w 0x268e40484d909aa 0x2b7a4f5c5f90621 0xcac3d649a39346 0x23dc5614a1189be)) (q (w 0x1dba47bc0590ede 0x137c56187ad02ee 0x5344768adf0dea 0x20244d1881711ee) (w 0xefc4e381509013 0x13e440b88150222 0x23de5348a4109ee 0xb9c41148099012))) (q (q (w 0xa5c04280969347 0x72c10b80d708b2 0xcf408f811d098a 0x1a8c32086e30676) (w 0x21618d86ff0dea 0x204a04bcbbd0989 0x100c57a80d78816 0x137c40480850a2e)) (q (w 0x4443d6880f102e 0x1f8c0798103021e 0x196214bc8f71032 0x72c10b83d308b2) (w 0x2f6a08ec11f023a 0x1eb43e4811f80b2 0x5cc0b681630ede 0x26c4404421782a6)))) (q (q (q (w 0x8d21e9c21708e2 0x3043c7445983d2 0x125425587310c83 0x208c49f880913be) (w 0x29a41e98815042e 0x204c2068253004e 0xf4e02c876f00ce 0x258232cc2070625)) (q (w 0x12ac32043d387a6 0xa5a320c8231362 0x149c2c64297842e 0x54432088088dc7) (w 0xf4c14b814d02a6 0x12ac1738712852f 0x190607d860e87a7 0x1c4e124824b0c0d))) (q (q (w 0x2dd2398c0fd0c15 0xb7c19d480989be 0x92c0c648f7862e 0xa8c18949618492) (w 0x66a534c311147b 0xb943084a959036 0x2bb60868310957b 0x17124b6c4df12d9)) (q (w 0xc42233c46708ba 0x81c1884b0b8656 0x119e2938466962b 0x111258dc0690801) (w 0x6fc1224b3388ba 0x16b456d4b3994ea 0x2d4603583fe95b7 0x1b6626486d908f1)))))))) (q (q (q (q (q (q (q (w 0xa625b4c9e107e1 0x18c1214b7597d6 0x9442af88ca971f 0x17b447d854c9197) (w 0x2e6e0da823e91f7 0x2f0e07b85030275 0x25e45eec37506b5 0x29f60138a7c97cb)) (q (w 0x2fea5f3c19d0489 0x2fae48c868906f2 0x1e9a5f8c3150679 0x25244544bf782d6) (w 0x10041ae87df0abe 0x10941ef84d5004e 0x24d448c8689128e 0x252620c806d0456))) (q (q (w 0xfe41fe837314f9 0x24643448a031292 0x2bbc2124949926a 0x1a244ba8beb128e) (w 0x2bd253ec9351232 0x2a8626784d71542 0x161c4a383e10849 0x14ac4a489ff17c6)) (q (w 0x29f44fd8aa10886 0x24643448a0300da 0x10f45334949926a 0x280c344893506b6) (w 0x107449a8919077e 0xff24fdc9190836 0x27ee4fd891900ba 0x27ea53ec9af09a5)))) (q (q (q (w 0x27ee48c8935077e 0x1004450802709a1 0x2f8a268c3bf07f2 0x280c1b9835b07c2) (w 0x296c48c85870d12 0x2b2c450848a9543 0x240a537ca6f1222 0x10f4295858d1542)) (q (w 0x280c52d8a6f0886 0x240e49a89190d12 0x296e18a82671391 0x1a8c39a833d0b76) (w 0x1f7a39ac7330e52 0x1cd620187351152 0x1f72454c5fb0621 0x74c31a47358e6a))) (q (q (w 0x295c2c885930526 0x16d42dd80710a36 0x18c44b287290afa 0x19c446887170e6e) (w 0x1f2c49c81f10cd6 0x1e9c0b582530e6a 0xd6c26c84ef0702 0x9c536897909aa)) (q (w 0x1004201804300d2 0x1f1448c8a0307f2 0x27ec3b487d50f9a 0x1f7421e842714e2) (w 0x1a2449a844313fe 0x1afa28dc5411206 0x163c2d446358ca2 0x27ec4a487688d7f))))) (q (q (q (q (w 0x1cd6344851b0912 0x914123819d13f1 0x29b457a840315e2 0x135401680270e6a) (w 0xd741b989af06b6 0x150448c8a030a36 0xefc49a8689087a 0x2aaa28dc9351232)) (q (w 0xb34249819d06ba 0xb645308a630186 0x1a8c46982d105ce 0x5cc12e85ab0e66) (w 0x1a243ef84190abe 0x146e28d89fb0ed2 0xde450184d10e11 0x1a2448c851b0fb2))) (q (q (w 0x1ca435f4735926a 0x8dc29688d10b16 0x29b40ce8bcf04a6 0xa40348ae70736) (w 0x100c021897906b6 0x280c4ba840117d6 0x1f641bc89fb0ed2 0x10f422189190a36)) (q (w 0xefc49a86890e6a 0x153a28dc919126a 0x19cc11b4689948e 0x146e27e851a8ce7) (w 0x124c246839314f9 0x1cd651c833c8d7f 0x240e0a98247143d 0x246628d81111489)))) (q (q (q (w 0x29f249ac2d714d5 0x99c49a4949887a 0x24d61888313062a 0xc424fcc2d7159d) (w 0x263419f49fb840a 0x135422f8bc493ff 0x287e1c88a0389ae 0x172c2e282a7050d)) (q (w 0x291e0168b389473 0xffa530c02d0489 0x263419d4a6392a2 0x2ce24c6c31b05ae) (w 0xbc0168ab106f2 0x4440a64a6b829a 0x2914537c51b14db 0xdf2538c51b00ca))) (q (q (w 0x2a86249848d0726 0x172a555c4430b95 0xa9e22185c5054e 0x172a567c2111449) (w 0xa9e22182a7050e 0x1e52577c2051729 0x54405080c113f2 0x90c1228247005a)) (q (w 0x13e427d88490a36 0x9cc0328a7102a6 0x2bba578ca3f0a36 0x146c57888270226) (w 0x2bc61588a4509f6 0x2a6401580310489 0x13ec4248a4515e2 0x26343d94af189f2)))))) (q (q (q (q (q (w 0x234a5e2c15302ee 0xb5c15f89890d36 0x2bc40ce8a7102a6 0x54406087950142) (w 0x13e4424891900ca 0x2f1427d87750a36 0x21240608795104e 0x1940a880a109f2)) (q (w 0x29c448c8af1033a 0x24d2469c4fb0a36 0x3043ca88d3040a 0x246403281510142) (w 0x13e427d88490a36 0x250a469ca7102a6 0x290448c8a7180ca 0x13ec424851b11a6))) (q (q (w 0x6e416648d389f2 0x2f1642e8a0295e3 0x1ac0a8848909ad 0xe445e283bf1562) (w 0x13e41df8ab11546 0x146c088851b11a6 0x1ac01781509547 0x240a5e2c51b11a6)) (q (w 0x43c41580f304ce 0x53c12081030f6e 0x234c0358151005a 0x240e27b8aa30a36) (w 0xcfc34d88b113ed 0x240c16482d110e2 0x2ce4120819d048e 0x25041bc802d048a)))) (q (q (q (w 0x54c5e28ab106ba 0x2164035814f02a2 0x234c27b8aa309f2 0xc459c49038a36) (w 0x2f161ff83fd06f2 0x99c13985cb10dd 0x3043cc80a113f2 0x14a4102882b102e)) (q (w 0xc455884890412 0x234c03580c51672 0x2a8c42c89030a36 0x91c0a984f909ee) (w 0x27fe16b89fe97d7 0x2ac40188245033a 0x1ac1238beb06f2 0x205c06087990142))) (q (q (w 0x13e442c8903018a 0x146c46984f71546 0x1a241604beb82a6 0x172c43782730a3e) (w 0x6fc2948191050e 0xd744a083790912 0x824018886d1562 0x90c120882b033a)) (q (w 0x2840358beb1412 0x216448180c5102e 0x234c27b8aa309f2 0x240c0628a6b0a36) (w 0x234c0358aa310b2 0x1a2628d84f909ee 0x53a3a4c0670e91 0x1d2428d48d392fa))))) (q (q (q (q (w 0x240e4958a4506f2 0x15542ad81db0375 0x29ae16c887092fb 0x40c415898d0f6d) (w 0x284060810f0f32 0x25ee4bd814f029a 0x3044bd81710f31 0x146c0d38a6b11a6)) (q (w 0x2a1c34488011256 0x31446949039206 0x205a469c92b0a36 0x234e27b88d31206) (w 0x240e18d81690679 0x209a4bdc51d0b01 0x263613382730626 0x146a535c39d0ab1))) (q (q (w 0x27e2551c9190296 0x5bc51f898d049e 0xac01487751532 0x30414b879500b2) (w 0x246455180a1018a 0x1a2428d88490ffa 0x5be27d84f911a6 0x5ba4c6c3790ab5)) (q (w 0x1ed20b7c51b00ce 0x7c451b831b09de 0x135c26983bd10c2 0x287c1fe4aa3849e) (w 0x29bc4694a1f8802 0xddc1ad416f82de 0x29be1bc897c91a7 0xb22558c4270b75)))) (q (q (q (w 0x6f40c881d70516 0x9441194beb9762 0x2004347897f17f7 0xc0a5fec4f70d12) (w 0x7c45fe8bff8636 0x13dc40080f310da 0x157c4384bfd8d12 0x162c28e858f0e1a)) (q (w 0x69c5fe870d8b1a 0x1004201835d1282 0xbc016847115ea 0x20ac08187b71002) (w 0x43c344811109ee 0x100c3864c018a36 0x99c1688a208e1b 0x2ff40ce82cf059a))) (q (q (w 0x10041ae89410e1a 0x3cc238815315ea 0x40c3db802f005a 0x300440b810f1056) (w 0x146c0b781410222 0x684512470d89ee 0x94c3b849418352 0x2ff62c7858a9443)) (q (w 0xdb2330c6610c0d 0x27fa5a2c341168a 0xf7c21249ff84a2 0x1c344a182969803) (w 0x1cdc2dc4c038a36 0x1c341df89c6980b 0x301e4d38232938f 0x5bc050815313fd))))))) (q (q (q (q (q (w 0x1e624ffcc03034e 0x27fc5ac4c0389ee 0x30434489c71806 0x9cc15d49c78a36) (w 0x146c4e3815093ff 0x2f3c43a49c78e1a 0x2a72604c5390a76 0xb5c30d4c0b877e)) (q (w 0x1224597883104a2 0x207405081530802 0x2a64060879f100e 0x1a244a18c0b077e) (w 0x146c0b789c702a2 0x54c49a461b8e1a 0x238612888e0900f 0x7c42c0871d0d46))) (q (q (w 0xe8c0a98807150a 0xffc1eb86dd1806 0xc40b780a11812 0x25f41e08a890a3a) (w 0xde428d870d1286 0x186c5438a9d0d12 0x13dc40b46dd938e 0x2a163448b58900f)) (q (w 0x2a1436e895115e5 0xde454e83ff100e 0x271c604861b150e 0x186e28d870d1286) (w 0xde454e8a6315e5 0x117424188e48dbb 0x201e46782328e1b 0x542467c4fb109d)))) (q (q (q (w 0x246630d851b1232 0x290c5468a2d14b1 0x12541bb888e92a3 0x173423585eb06b6) (w 0x2a3415e82670b92 0x290405088cf1486 0x291456a84d3018a 0x146c48c81410c36)) (q (w 0x1c6434388af02de 0x147429485810e3a 0xbcc1d180c5054e 0x2afc3448ac103e2) (w 0x5bc0a084d70786 0x186c522851b1232 0x1c7627d87948e33 0x271e4678a7d1489))) (q (q (w 0x2a2c4e3837712f9 0x1a0c38d85810a3e 0x14b41398a8d057a 0x2b040f88719147e) (w 0x31452080a10d12 0x135c1e18abf0746 0x146c48c816f0282 0x2a0238cc61b148a)) (q (w 0x135c0188719126a 0x5040508a4502a6 0x1c740628a4102de 0x186c28d89190182) (w 0x1c760d3873a8e33 0x14b438e897d1515 0xc44105871d957e 0x2b0413382890546))))) (q (q (q (q (w 0x5bc0a080a10d12 0x109c28d80c51482 0x110c51f89190912 0x1cee30d8a450e32) (w 0xc3c01885f909a9 0x5bc0a0873b0626 0x186c52289190a36 0x13541e1871c8e77)) (q (w 0x50405086891582 0x9cc244842702de 0x110c51f873b1502 0x3145208a450e32) (w 0x50630d851b1232 0x161c545851f157d 0x16ec28e85f512fa 0x2a3415e867f0e6e))) (q (q (w 0x122421380a10d12 0x28fc39d8a8104e6 0x24640628a410886 0x1c640a084cb0a36) (w 0x198a0a0c61b148a 0x25442a6861b892a 0xaec341890d0abe 0x2a2c0d38a43151a)) (q (w 0x2fac52082731582 0x2a842218a3f0d12 0x5040b7851b028a 0x13520a2ca81148a) (w 0x50c015802913d6 0x29140a0816f0a36 0xddc2484145828a 0xddc2c181808cc7)))) (q (w 0x233c4d784eb09de 0x50c26a8059028a 0xac522851b02de 0xc5451b41438282) (w 0x19c0a1414583d2 0xa0c51b0282 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652358),(9,6937391252185562137352696987500616),(66,480495319349086733075527955512539163631642),(75,7018248577946078808968689353449498),(104,11677712430),(107,113261912137782),(142,212523165492200682788326650029407069528578917757329434),(143,87971601817745),(144,916177787583101432530488442964),(153,8966104026902922125513),(154,120960977551517),(160,1761375),(162,6973639401789924311054),(179,14352080331592878678034),(183,1310815),(198,14905419600110310195234),(214,10846928735012546469894),(215,10847144907794660253702),(216,10847144912192706764806),(249,1342104577880981547),(250,1342130966160048171),(251,1342130966965354539),(267,12214255649),(268,13318999609771288756258),(308,2028404386284037923462673126932486),(311,1040450275608510665),(316,92484965279565451658190866),(317,282280554095039643588122443794),(318,11289920815357093109778),(331,12215115830),(332,113652751966364216383438932),(335,126034796609696959604080660),(339,8966135553749580988598),(342,1103484725191131290),(353,6936818046562217615533),(372,36269877760486248263516184),(376,101716906582168),(424,972895730301067417),(435,133605830877365),(438,12027664488512367419398),(439,12027736546106405347334),(440,12027736550504451858438),(469,1486237360290627659),(470,1486246156383649867),(471,1486246157188956235),(489,4464535454784245989401),(507,544759813907237043329574289551),(532,247615514129579597174357114886),(536,856686849419560108616812060701),(539,12470404365078758055954),(540,2312442308819152052944432278290450),(541,12470512453668838203410),(556,1360181098931675150),(563,1094503917571219669),(564,119309092487317),(567,247616118703174372530829410332),(601,14564376781),(602,423388948615282714),(606,544987237864374304),(616,8412701705241055846598),(628,1026942225773822109),(646,61146942240142593863819813062277922882),(653,1294431),(656,194620672491619),(657,194621209362531),(658,194621209395299),(660,15705358563),(661,16242229475),(662,16242262243),(691,13208413748962376736809),(694,13282196222757367775272),(695,15638003880),(700,103367400751576146292432918),(705,8412683683694915084441),(714,269902968788159846498022473772),(717,130307833036972),(727,3724368744495445259213762556098501381221564482),(735,134706483552362),(736,16443400371),(746,1675403390463148084),(747,1675405039931916340),(749,13872496536163193389109),(750,986391685037965471),(767,3539038),(768,1751936541212688390),(769,36573843362457421347078166),(770,1769950939722170374),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,1823994135250616326),(774,175925618925600),(775,1842008533760098310),(776,15089887040847405711394),(777,3449143),(778,468418345470132256),(779,51683221176352),(780,3547451),(781,118207567044679),(783,3252489),(785,3350797),(786,3186959),(789,3318031),(790,194067560792096),(791,1035945575932575886),(792,3514641),(793,3547409),(794,12212194965348715659298),(795,3186967),(797,3449113),(798,3514649),(799,3514653),(800,123615100291544634567647238),(801,3506270),(805,123617129618052972596756514),(806,3468397745861227175958),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,14499591248083033849922),(811,3187043),(812,1058448728716075162),(813,3186983),(816,11031603344631304355874),(817,1040450275608436886),(818,262473513392659557448776220706),(820,1026937277300465809),(823,2482270),(825,3837283081693209870350),(826,1950091627960025114),(827,963869287847886934),(829,3187015),(830,2892087),(832,1292584776276508704),(835,3547447),(836,1433695),(837,3383611),(838,2580783),(841,13208332681418425950255),(844,130307833077932),(849,3547457),(850,3219787),(851,247613398103517356855681761286),(852,14647165200672710262850),(853,3318087),(854,3318091),(855,14942313105852063088706),(856,15052993570294320398402),(857,3318099),(859,3318109),(861,3187019),(862,10551929453568162258970),(863,8412701704141543784598),(864,396364600662482975),(866,184175177629744),(868,826976288808761382545797021775),(869,3481935),(870,3514703),(872,3187027),(873,963872580207853600),(875,1504258906229694538),(876,232760233695066539720165605402),(877,1544786355409322016),(878,8523422700980246069390),(879,3514711),(881,1094503917571096746),(882,2842911),(885,3514715),(886,1630361895557636173),(887,1040456873416532166),(889,2842959),(893,194070782279728),(894,1441184320109936669),(896,2629726),(899,3837346154078292672529),(900,1040450275608510671),(901,133606502392039),(902,8412692696942356586638),(905,14315123789751940145186),(906,3383659),(907,3416427),(909,3481963),(915,238048294338592),(917,1094495670428688586),(918,1040456873416392902),(919,86441664446133808216096785),(920,122407096840658888262115334),(922,2213875027614258954266),(923,3416435),(924,3449203),(930,486432744248049696),(932,113812742340767),(933,1382641371768307718),(936,101167351906343),(937,133605831188693),(938,133605831123122),(939,15839617250),(940,423371354281492506),(941,3407966),(942,3473502),(943,269902968788159846498022473777),(944,995415378108162204),(945,824246703410585742),(950,103367400751576146292432966),(966,120410416423054),(1008,1612413472376422503),(1019,932333094467453073),(1020,8523422704279586791623),(1025,104575551798932480008347677),(1026,202325776531504),(1027,1445681871819456550),(1028,3468397761805957857309),(1095,1094495120471548102),(1096,1639370194860736556),(1097,11678122033),(1098,1026940026280878283),(1099,1504246261309063238),(1100,183623744045126),(1101,196819561537603),(1102,74055672541911589154381974),(1103,196819561537571),(1104,125359158403281),(1105,11584965138294637936671),(1106,113813011112078),(1107,9664659505),(1108,1103503417291391130),(1109,100615380738099),(1110,11142049619144025038865),(1111,3449209),(1112,3383655),(1113,3383583),(1114,28411970586423007132172302),(1115,544999333499224152),(1116,126454038577241),(1117,1035911485299957849),(1118,51681073430560),(1119,1058459725644046478),(1120,10551947470165694996502),(1121,10552519497145815859222),(1122,114363102478507),(1123,86441553801713007995387935),(1124,28411823012470417455759374),(1125,4464575984981600755744),(1126,87421510336545),(1128,3383599),(1129,8523422700980582056135),(1130,104575551798932479471476767),(1131,1094503917638443206),(1132,118211460325577),(1133,1026940026482163865),(1134,202317388120143),(1135,1697908742739918880),(1136,1441182120482701337),(1137,193519952723999),(1138,8412692695292820635790),(1139,1693419988130259032),(1140,36574286156393677350109216),(1141,1103515514000031955),(1142,3383390),(1143,10201014327),(1144,51683221241935),(1145,3246987262537337356310),(1146,3547423),(1147,1441184319908610073),(1148,51682952740896),(1149,36573843430029008950460454),(1150,3023121),(1151,126453501706321),(1152,86871082934302),(1153,1441184319573041169),(1154,113811198918822),(1155,2028448957264014187371642338213922),(1156,51682952732704),(1157,544999332895195192),(1158,3481959),(1159,1914086473058533414),(1160,1058466873409683663),(1161,269902968788123804504984715298),(1162,1058448728514674830),(1163,11142297321521979711530),(1165,544992186069549104),(1166,3984857034282886316046),(1167,1094478076094898346),(1168,2482463),(1169,1842027226665984034),(1170,114363101986887),(1171,96722109052197495193927712),(1172,8412670174545569169553),(1173,14631485535),(1174,86441664500191847218667534),(1175,1067478470241165512),(1176,120960977592518),(1177,1040440377856114857),(1179,11142315338119512449038),(1180,747772005199160331514836926478),(1181,2842718),(1182,13577348622738778431536),(1183,15200662103973997969440),(1184,2089335797133173826439968243073042),(1185,968374535870169230),(1186,1396182408629731366),(1187,118211527385238),(1188,8412701704141745488026),(1189,87421510402081),(1190,102266998014131),(1191,2629947),(1193,1044962122311065775),(1194,102816283861146),(1195,968361891486441614),(1196,1058466323519676623),(1197,5903674260600472125494),(1198,52896408282400626865520718),(1199,932341340871843994),(1200,14905419600110645796898),(1201,64987179116067311202762888),(1202,3514721),(1203,2892097),(1204,2744623),(1205,119861130018911),(1206,3357703783264471457818),(1207,11621872155385632800794),(1208,3416379),(1209,86322065391674),(1210,1040449725382910154),(1211,3440734),(1212,120410416455834),(1213,1630427866859126826),(1214,1040455772025569454),(1215,3481903),(1216,3039543),(1217,14362468447),(1218,117659421892654),(1219,117661569892447),(1220,3383607),(1221,2629943),(1222,1040455773166624934),(1223,2810167),(1224,1292563883072208918),(1225,3449175),(1226,2810143),(1227,232759326963731751916523438102),(1228,3383639),(1229,3088727),(1230,2547999),(1231,126456253759655),(1232,1292563332980850710),(1233,100059383775257),(1234,423364756406321166),(1235,3547439),(1236,2810191),(1237,117659958689849),(1238,1040432131183337622),(1239,125359158419656),(1240,117659958714422),(1241,2892119),(1242,3514655),(1243,113810192195738),(1244,113812004143263),(1245,932341891634380959),(1246,14315123807345938333762),(1247,120960977592474),(1248,96218006151322),(1249,133606032556210),(1250,16309330098),(1252,12617998514),(1253,102816283836559),(1254,1589797059895279630),(1255,3468402265405652336672),(1256,117660227199034),(1257,1058448728581857446),(1258,96217939001494),(1259,102816082550934),(1260,1062978718233223343),(1261,932341340804694166),(1262,1094504467595583658),(1263,3383631),(1264,2892111),(1265,3416411),(1266,968388282987126926),(1267,2744607),(1268,13960339654),(1270,1040432130981970062),(1271,1040443126635159694),(1272,7896143326083057901743),(1273,1035930179346415677),(1274,1089973374874959933),(1275,1612355193964904486),(1276,2029367054479845957654),(1277,103366643802266),(1278,8633787858466026315806),(1279,11437499272096421175334),(1280,116560246309013),(1281,8412701700842472407194),(1282,16309330130),(1283,102816149790862),(1284,113812004274351),(1285,232747236229651964539936358414),(1286,423355959239426062),(1287,3481969),(1288,6973711533054328791094),(1289,14295900304),(1290,1441182670238515217),(1291,792727553399988360),(1292,968361341596418201),(1293,113812742193233),(1294,102816753819802),(1295,8412701699742960402574),(1296,837748699420827695),(1297,87971601793169),(1298,247607957051759260403119570950),(1299,2170465435547780508135207559380998),(1300,13872496542212319518776),(1301,6862832853051513225232),(1303,11142315338119445266446),(1304,119308287082633),(1305,226503422246944),(1306,128649974456375),(1307,2213825487468602064910),(1308,1094498968359354550),(1309,837765196256469035),(1310,851283146058317978),(1315,1035927981598662798),(1316,129207784259739),(1317,15772434587),(1318,1058466322848465038),(1319,15772434575),(1320,14362984543),(1321,129206979223647),(1322,1441218404903419936),(1323,202317119217681),(1325,12549857331),(1326,1058448728581857422),(1327,202863653814304),(1328,96218408771726),(1330,13651108582383788974135),(1331,1026941125658230984),(1332,102816485294234),(1333,1040450824424702118),(1334,120407261962382),(1335,8523413693780991590574),(1336,968374536943952026),(1337,103915594293390),(1338,96218677321870),(1339,11585073225236054728730),(1340,13355929156954310008879),(1341,1950091627960090666),(1342,1026941125658214554),(1343,129204361674911),(1345,986391134678106271),(1351,104576031423286146071412815),(1352,1058466323049865370),(1353,120960977551519),(1354,819754099772031030),(1355,972895730905194646),(1356,1094495120404332698),(1357,3449191),(1358,1040449725315760270),(1359,1026942225639637192),(1360,1035946125889749142),(1361,298122914531447910983448430293942414745614),(1362,99517681959056),(1363,100616455241779),(1364,3023159),(1365,1094498968963571890),(1366,32039412254177977467813894),(1367,1914089222441615402),(1368,1666447868322136114),(1369,8486326530506415726742),(1370,1035928531555958934),(1371,134156726853683),(1372,1094477526070509718),(1373,1094477526070542490),(1374,123617129618052973133660194),(1377,1585318751786762257),(1378,113812742299790),(1379,1094495120471548054),(1380,233653469315120),(1381,1058466322915647686),(1382,118211594494102),(1383,2028404386888390116774549011972102),(1384,6715398548333900587023),(1385,28413151358187709638328342),(1386,120410617782426),(1387,10551929440923711389721),(1388,1094498968359362743),(1389,124807925784691),(1390,86441664356061815668711446),(1391,51683221241888),(1392,2028466290842674116885172300431366),(1393,3948026620722459328591),(1394,3246987288378746650656),(1395,127007620407462),(1396,14765744338),(1397,7505387856700126030729720984199195),(1398,986391685037899933),(1399,1089973926376104090),(1400,1040432681274695830),(1401,1040449725517127830),(1402,13960339611),(1403,123616539322239865447612450),(1404,127006881923177),(1405,129207784661197),(1406,129207784562893),(1407,936862535235395729),(1408,544992735825428536),(1409,544992186069614617),(1410,716156463458951310),(1411,932332544308986001),(1412,51680804995104),(1413,102815746990234),(1414,1099011914909311159),(1415,986376289995956366),(1416,716157013416132753),(1417,1526756559844163590),(1418,1058449279075868826),(1419,102815746965565),(1420,1292563883072307222),(1421,113813011087535),(1422,1661879945452453920),(1423,1612355193965133894),(1424,1094503914618151066),(1425,133605831123154),(1426,8486475169637500305608),(1427,12986931214640310984736),(1428,12987052815129656950809),(1429,126455716888743),(1430,423369154989801494),(1431,120410617757883),(1432,120960977158227),(1433,119861331804371),(1434,120960976576539),(1435,423355959239458838),(1436,1035927981598785678),(1437,12322848430735546228806),(1438,238048294404128),(1439,423370803921633306),(1440,113813011087519),(1441,51683221241881),(1442,247614002861602096447494873094),(1443,1950088878576943126),(1444,86441664482175249685929998),(1445,73752592536779443454320793),(1446,202317387915312),(1447,1067482319605629128),(1448,936862535235526815),(1449,824256049930616982),(1450,28413151358217949630693398),(1451,1044962122311065769),(1453,51681073496096),(1454,1094495120404332701),(1455,129207382007962),(1456,2434149150677748508063339809095720),(1457,136128068501605072126751667825461470355462),(1458,67963555842068352477073370509482319890),(1459,120960977617099),(1460,13023824698389683585038),(1461,423370804324204573),(1462,252563344724350999822212415494),(1463,120410079993883),(1464,120960976511003),(1465,118761685434451),(1466,62476170255734852596722090179832643650),(1467,6775131975356348764950071230414920),(1468,133605831139541),(1469,972895731106177177),(1470,125359158263965),(1471,1666456664415027250),(1472,73450361081876885873598617),(1473,175925887434777),(1474,103916332564659),(1475,129207382007995),(1476,122105972343534686665277474),(1477,127008761258150),(1478,8929206035155875692742),(1479,932341891634348177),(1480,8966113030801762697370),(1481,1094504467595583690),(1482,1089973926376063130),(1483,28413151322158912619364374),(1484,8117409653533988569228),(1485,1040428282691272873),(1486,103366643761309),(1487,129205234262173),(1488,8929264583050610270409),(1489,118761684885527),(1490,120960977158219),(1491,1094477526137757862),(1492,13761721467540317995042),(1493,13651113095329265180691),(1494,51683221168160),(1495,8560329705972183711912),(1496,1089973376687325334),(1497,103367400751573946060759059),(1498,389328223416177169592316521737857825644558),(1499,8929070911221921120426),(1500,522480785271013458),(1501,127008761233513),(1502,972895727683575891),(1503,65288783422205408773849233),(1504,109411734719749163661615131),(1505,10551947455322220896270),(1506,7933036814229268979854),(1507,1094478076094898330),(1508,986391685037899935),(1509,9003105606939157643476),(1510,932332544577454225),(1511,1044962122311327951),(1512,113813011087505),(1513,262473514573395310948597170242),(1514,1026942225639629000),(1515,1040449725382910150),(1516,127008023118031),(1517,87971601817742),(1518,8523422699330979070151),(1519,194071050715184),(1520,8412701696994047139994),(1521,129207784571087),(1522,69823878784447326914666650),(1523,96218677100583),(1524,129206576603278),(1525,8929260061856581927062),(1526,129206576603281),(1527,3984965145965462421536),(1528,175934544412704),(1529,133055538471123),(1530,129206509420686),(1531,711654505246343185),(1532,114363102445713),(1533,166029410254886),(1534,129206173646957),(1535,1414162721406165018),(1536,121510062260368),(1538,1878064824006098994),(1539,1950085030084952102),(1540,125908511481958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23620a1c4b70919 0x1a244c24683928e 0xa4448346898282 0x1184157809c8e33) (w 0xd455185fd025a 0x41c0ba84ef0b1e 0x18c43da857f00de 0x19c418a831b0e2e)) (q (w 0x7c411a8a370cd6 0x54c1d183bd10c2 0xabe27784d4806b 0x2ff42d44461820e) (w 0x7a40f88a0f10c2 0xc6c4818a370d3e 0x274401a84610f6a 0x29440b781530a36))) (q (q (w 0x94c27c81411256 0x294201ac4190d12 0x146c089885d143e 0x29441df81411256) (w 0x13e401a81411256 0x16a201ac1411306 0x162c1fe858f0806 0x7c4507886114a6)) (q (w 0xcf451b869f03d2 0x29440b781530636 0x1c7634482510282 0x99c46884590625) (w 0x94447089f90d36 0xc3c0a2831288b3 0x135422f8447050a 0x116440a83bf165e)))) (q (q (q (w 0x20a408981510142 0x1e5c3da82510e3a 0x1ddc030817902ee 0x5bc0a9851b006a) (w 0x1a240a0892b14a2 0xefc50f403589f2 0x111c22f84d4828b 0x11661df816f965e)) (q (w 0x50428d81111255 0x24ac0a28a508a37 0x217401a80430a36 0x111a01ac14109f2) (w 0x674553414188be 0x181432e81b08a37 0x1c761c9837e8d13 0x163239dc51f10dd))) (q (q (w 0x1da2467c58907b6 0x1dd246cc04b00a6 0x238646c87cf008e 0x2fba481c40f0b55) (w 0x14c50649198816 0x102c5b485189257 0x254605b847c926b 0x209c3e780f50f65)) (q (w 0x261620583f09307 0x199a4e3ca7b0bfd 0x9020f9c1f30c16 0x43c18849d1804e) (w 0x27e64e8831093d7 0xb0a516c3290335 0x117c22442c3844a 0x1f5c0cd44cd899a))))) (q (q (q (q (w 0x2906032814e947f 0x155a521cb8b06f5 0xaa41864a458a4e 0x7740eb823e94a3) (w 0x29661948bb694a7 0x1112531c1d705dd 0x16642c44a7b88be 0x29cc1884a8183fa)) (q (w 0xa845284a8583f2 0x7740eb823c94a3 0x2a262558836950f 0x2a2e3e184ab0f0d) (w 0x2a3643884ab0f31 0x148a551c4df0f5d 0xea41f74aa78e0a 0x3140148150957f))) (q (q (w 0xd5c22481429583 0x7fc188414386a6 0x534014831096b3 0x1b6c2bc4b69821e) (w 0x2ede28f881c8db7 0x11a6077846901cd 0xc325f7c51d0ab5 0x81c2c64bfd864a)) (q (w 0x81402d82409807 0x4d61e181349817 0x261c78009002d 0x108621083530845) (w 0x169a211c40b0a2d 0x303e1288c0d8abe 0x26a623c89a907dd 0x9e2576c32b15d9)))) (q (q (q (w 0xfc213cc28f0112 0x14041d486430d9a 0x304e01a8b429823 0x131a60ac3a90fa5) (w 0x4342694c178752 0x306e0f8857c9833 0x30761ce839311ad 0x307e1d985971725)) (q (w 0xbfc3d383150259 0x1d6c59f897101f2 0x82c01680230f96 0x25ac1e0858d03d2) (w 0x1d4c22084630fa6 0x2c8c293875504ce 0xde41ba8c1f06b6 0x11124b5c5270fae))) (q (q (w 0x25a411b4b238786 0x2c8c2f785c4983f 0xc42c4835506ee 0x2de41bd45ef8a4e) (w 0xc446785ef06b6 0x17be4b585270fae 0x1f5c5a7852716f1 0x25ac1bd85ef1726)) (q (w 0x2384123807a9647 0xfca470c2390466 0x1ec3b488d9081a 0x28fc1b38bae91b3) (w 0x19c436688d903aa 0x82401187c711c2 0x88c3e7835d149e 0x17bc2c681e91726)))))) (q (q (q (q (q (w 0x261c1cb83950722 0x2e2c0ce837712d6 0x28fa2f7c5271646 0x824101897d06ce) (w 0x235c293855b03b6 0x1d0c2ea42038bde 0x2366115897c8f8f 0x91c207807b0ed1)) (q (w 0x23b439485a70b4a 0x943e987cf0a02 0xe841e18a4f0782 0x76c2ae856f0736) (w 0x16342f788d70ab6 0x149c10185890b1e 0x5c416b8b088407 0x147c487875c8bdf))) (q (q (w 0x243e1cd856e91c3 0x25ae24d849d0f49 0x1e224c3c4ab0f2d 0x261c4324b238956) (w 0xe54592498792d6 0xa411f4b4f8916 0x308e14582c69843 0x2f12612c0c30fa1)) (q (w 0x30841214bc580d2 0x309e10187dc9843 0x30a60f081db0485 0x281a615c10f1285) (w 0xd7c5b04a0780ca 0x1da21afc5330682 0x204a5b0c16302e6 0x8a434c4c2d80a6)))) (q (q (q (w 0x260e480088d33 0x25420e4c50311a9 0x13fc2bc48d58a0e 0x10c628084308af3) (w 0x1b224a8c4af1701 0x142439746c98a02 0x140e281892c8e5f 0x2d22496c5071765)) (q (w 0x13f432145078a0e 0x246627d89189693 0x2f4a21cc3450871 0x6140f94b818686) (w 0xd7e1b2835e83e7 0x250236cc4ff0db1 0x14144d449418306 0x254627889509353))) (q (q (w 0x26123b6c4ff0ed9 0x13ec211498589f6 0x202627b88088847 0x23c249ac4fb1269) (w 0x140457148f189f6 0xf4e0b883d295c7 0x2125d9c50511d9 0xc6c45e408581f2)) (q (w 0x88e111859a97a7 0x166e002862900ad 0x241a617c4d909a5 0x147c2a54c318436) (w 0x30d61de8a1e9867 0x6b261bc591120d 0xdf42484c39802a 0x30f6018862e9877))))) (q (q (q (q (w 0xff41ae83a30db1 0x30fe01689d08db3 0x31062ab8b8b0add 0x15b2621c0bf0295) (w 0x157c44642198432 0x157c4454c45910a 0x22040cd4c479106 0x290e521855a9893)) (q (w 0x135a625c3c10c5d 0x1602626c52d0b86 0x81c4fc4c4f8752 0x237e46f85ec98a3) (w 0x1e22629c0c30591 0x10bc2da4c25984a 0x23f647e807098ab 0x66a62bc5390335))) (q (q (w 0x194c34a4c5984fe 0x316e01783108d2b 0x171262ec55f0bd1 0x2943074c5f8886) (w 0x43426a4c618d62 0x2cbe1e18b2e98c7 0x2a7a632c9230d61 0x319e24684930726)) (q (w 0xc34189802714e5 0x31ae2c785a698d3 0x1e22636ca4f1229 0x94c3b44c6f8186) (w 0x2926524831098e3 0xb1a639c1e11881 0x109c6174c758372 0xb340db8c58985f)))) (q (q (q (w 0x6dc5214c778592 0x31ee1b287ce98f3 0x1f74101c2030fb5 0x31fe13982bc98fb) (w 0x29465288a5318ad 0x2c32529c325061d 0x1b341fa42ad855a 0xc454c4c818c86)) (q (w 0x1e740cd4c83805a 0x321e427819a990b 0x322642881a71025 0x21aa645c0f50f6d) (w 0x3fc6454c8d8a3e 0x2dc05387969917 0x203c0f8881e991f 0x324e050848c9923))) (q (q (w 0x1e4464ac4ab15bd 0x32543d14c97806a 0x3fc3d34c95806a 0x3dc3d74c9981f2) (w 0x1e3c05488149937 0x248428140a9991e 0x21d40cd4921846a 0x8d44b483f0991f)) (q (w 0x327e1d1857e993b 0x221a603cc070bfd 0x1afa650c823034e 0xe7444746bf8886) (w 0xe644474395872a 0xefc5a7439d8722 0x2f543a9888f0aa2 0x2b5454c839506b6))))))) (q (q (q (q (q (q (w 0xafa1cac44309a6 0x2b3c1194551816e 0x17d4016858a8ea7 0x2b561e184cf09ae) (w 0x297e1288a5f181d 0x25142a585cd156d 0x22bc3098a9b0bd2 0x16241238c6a956f)) (q (w 0xcf25a7c20713f2 0x9c41604bd584a2 0x328e0298a0a98d7 0x329612780471191) (w 0xfc41b283a91105 0x77c1314ca787e6 0x2c220efc07d00f2 0xa142e4426385b2))) (q (q (w 0x32a61b283f29613 0x4aa178c19505e1 0x161c4304cab89b2 0xe8c28e858f0ae6) (w 0x2fc02c814e995b 0x2fc035814e995f 0x32ce1738b829963 0x1e5c4248cb10fa1)) (q (w 0x102c4d5815302c6 0x16ac19c833d1966 0x1d742ff8a0f0d46 0x40c4ad4cb190ca) (w 0x14924adc7d10f6a 0x1aa426d84c3085a 0x1c7c39088590cae 0x21242c38891077a)))) (q (q (q (w 0x102c2c78cad0436 0x16ac2d384150822 0x1d743218a0f0dd6 0x218428e885b1076) (w 0x17c5ed442d806a 0x1f443bb87b50d53 0x54c0b1817302da 0x169c2088c30995b)) (q (w 0xd44764cb58b56 0x1dda65cc69b196f 0x58c0b987d1195e 0xb9c65dc1530f2e) (w 0x32e419c833d1356 0x157c2168cbd90ca 0x163c3ab4cbf90ca 0x17fc6568b3c9983))) (q (q (w 0x143428b4b3d806a 0x128c25386b10822 0x105420886b09987 0x330c47388f90b9e) (w 0x25dc5078965115e 0x149401a875d0c86 0xb8419b89230e0a 0x1fa442d883b167a)) (q (w 0x32fc12887ff10ca 0x330c14e8610967b 0x259445785ed0bd2 0x1d743218977141e) (w 0x2cf419a8331006a 0x157c3f4885b1076 0x32fc12d825710ca 0x16242fb89f8967b))))) (q (q (q (q (w 0x129c3574cbf840e 0x7a464f4cc38946 0x327e031824107fa 0x128c473845b15bd) (w 0xcfc14a82e5196a 0x216c41d8cad1962 0x22bc2ff86a30fd2 0x157c2d5841512ee)) (q (w 0x32c63ae8a0f10ca 0x331619f85110bd9 0x1f4459f80fb1281 0x1e5c05f82671052) (w 0xb8416682c7174e 0x205466282d105ce 0x1ffc119819d034e 0x16ac2ba85931962))) (q (q (w 0x218c42d883b0b4e 0x283c432855f0a3e 0x17fc351875d12fe 0x2cf401a8977115e) (w 0x331e49187428aeb 0x17a4251829d0baa 0x330a664c33b0bda 0x283c2d288f90b22)) (q (w 0x327c4244cc38eba 0x330c20185a10816 0x32b466482e1031a 0x95c12d87ff0eee) (w 0x15d4123825104ba 0x25dc38d86a3115e 0x216c41d875d0bfe 0x157c59e851f0fd2)))) (q (q (q (w 0x1f422bac03510ca 0xc540a9816316d2 0x272259ec339067e 0x332e58682850be6) (w 0x4145114ccd9356 0x5b43e88ccf8f6a 0x334619d815302c6 0x327a65dc1711975)) (q (w 0x163264fc8490806 0x7dc1194cd38786 0x2c9e2538b2699ab 0x5b43e88ccf0eed) (w 0x333e0a9816302e6 0x308266bc5ad1845 0x327c28b4cd98372 0x6e46394c9f8846))) (q (q (w 0x6c2639ccd912a6 0x336e1198235001a 0x15d442f851d18e5 0x337e65c833e99bb) (w 0x33866568cdd1356 0x2a9a671c011035d 0xc5c0ce892313fe 0x1a6c123833b1842)) (q (w 0x25dc47682630c26 0x32b466e88151356 0xd42ba87e910b6 0x1e5a553c82910ca) (w 0x94465e495b92b6 0x10b265ecaa70ffe 0xc6418b86110ad6 0x216c2908705197a)))))) (q (q (q (q (q (w 0x20a443285750fd2 0x10b655387ff04a2 0x1ddc1fe802500f5 0x100c20584191092) (w 0x15740f081e70b56 0x10c0ce85571882 0x1ca44d389370466 0x10b40f888ed0bfe)) (q (w 0x20a455387ff04a2 0xd42ba885f0a3a 0x102c5f18848885b 0x32dc553c93f0806) (w 0x333c43280350a3a 0x1ffa5f1c861085a 0x2f8c1238251197e 0x2f8e216851d10c2))) (q (q (w 0x32d425185cf0bcd 0x7a457a8310996b 0x15742ab819d0466 0x218c2ff89a7196a) (w 0xb8417283151092 0x100c20a840b199a 0x1d1c49f8b3d067a 0x1ffc65b869b0e52)) (q (w 0x1fa442d883b19c2 0xd42ba885f0a3a 0x32f62168ccf10ca 0x251415e865b19c5) (w 0x17a414e85b10c0e 0x96c12882571992 0x128c38c89448b63 0x15fc47c819d0796)))) (q (q (q (w 0x167c2d18557193e 0x1c6c2d8855d0ad2 0x20ec2ff875d0d0e 0x333c01a87e910b6) (w 0x205412d825717c6 0x27e40f487470dea 0x32dc34d8cd1062a 0x217c63989ab10ca)) (q (w 0x9743bb851d0aea 0x9443ff842d048e 0x5c44ad442d997a 0x15d60a9816302da) (w 0x16c618c83171579 0x1c66128833d0c1a 0x256e2ab8c291881 0x31a255ec4a30d5d))) (q (q (w 0x133c42c4be3840a 0x217c01a8cb09853 0xd41314c6998e6 0x20544328cad1963) (w 0xe40924c6998d2 0x2c344758ad8997b 0x32fe5c5835a91d7 0xd41588575154d)) (q (w 0x18403f4aa790ca 0x2ebc42481d503b2 0x1574201840b0aae 0x303c2d385a910be) (w 0x1f4466088650ffe 0x54c0b981630eee 0x1ca455389ab0c1a 0x31a43ff8cb70d36))))) (q (q (q (q (w 0x196c66d406190c2 0x116c4734aa78c0e 0x128c32d8adf19b6 0x17fc3588607134e) (w 0xcf40f887190632 0x1c6630682e505c2 0x109c25d83a31851 0x2b7c2da857b09b2)) (q (w 0x17842ce871b0e6e 0x32d43ae875b0bca 0x1c644148ccd10c6 0x10b43f4885b1076) (w 0xb94170833d006a 0x104443285750c1a 0xd42ba893f082a 0x1d1c394869b10ca))) (q (q (w 0x30a60218bda8b6b 0x17fc4d38cc1926e 0x5b441487d10f6a 0xcfc59e815302c6) (w 0x32dc34d85b505b2 0x1ffc01a886500c2 0x16141fe406198d2 0x10643bb806313da)) (q (w 0x18c3bb45b58806 0x31a6201841907fe 0x16d620585b51091 0x27c2666c04307fd) (w 0x21242018c6906ea 0x18dc30349f18816 0x44045819f0176 0x16dc2dd829d0632)))) (q (q (q (w 0x9cc19c8c7f13fe 0x5c42ba87ff05b2 0x1fa442d8cad02c6 0x114456f40bb885a) (w 0x17842f286af1772 0xc641728cb5031a 0xcfc2088415052a 0x1cdc05d893f067a)) (q (w 0x20ec2ff875b0d0e 0x1a6c21687e910b6 0x244a05dc7470e52 0xb9465d833d0632) (w 0x104466289ab05c2 0x217c2af85ab0b4e 0x216c05d88630a4e 0x1ca434d80610fd2))) (q (q (w 0x219401a8cb70e8e 0x2fb43bb40bb90c2 0x100c20584191092 0x2ec4148ccf127e) (w 0x218465b803510ca 0x1f4466087b48177 0x32b40b1816d0ffe 0x27c43ff457582a6)) (q (w 0x104420a89ab0e32 0x15d449f833f04c6 0x20ec41485ff134e 0x1d1c34d87e910b6) (w 0x1842b88529196e 0x15d601a80bb10ca 0xc5431bc2851391 0x333c59e833d1356)))))))) (q (q (q (q (q (q (q (w 0x14b465b869b0aea 0x18603080bb0ae2 0x152a05dc05f0299 0x15d62af8b1f1872) (w 0xd840ce8b8f1091 0x157c2168b1f0a96 0x181c32d81ae8e33 0x27fc18b801113e3)) (q (w 0x2cb435186870676 0x165259ec2730bfe 0x824120459587aa 0x218461cca4f171f) (w 0x18412382510ffe 0x32d6251859498d3 0x102c46e842311f2 0x67412180631092))) (q (q (w 0x1ca4486854b0e32 0x20ec476875d0dea 0x95c123842d10b6 0x32b401a825d0eee) (w 0x157c03082510ffe 0x32d428b4cbb90ca 0x259438c85ed0b4a 0x1a8445888af141e)) (q (w 0x20ec34d869d0d3e 0x2612458c55f10b6 0x129c42486b10796 0x185c02180630946) (w 0x16d4491824311f2 0xcec40a83170372 0x1fa442d883b167a 0x1ddc12d8257048e)))) (q (q (q (w 0x9443ff8cad04ba 0x17fc351854100c2 0x149c431875d0d96 0x32d666c89aa8b6b) (w 0x9443ff82470b6a 0xdb22dac86500c2 0x32ec42f4cc18816 0x218401a8c690b6a)) (q (w 0x26ac4588cd08b6b 0x6d40d9840b10be 0xc9403186771092 0x8fc12083150652) (w 0x16d4414820713f2 0x91c4328035195a 0x1ddc12887ff04ae 0x16d6430806104ba))) (q (q (w 0x2e2c2ad806306f5 0x3304661437b8486 0x152c00a865f0d56 0x243458f87190aea) (w 0x20ec01a875d195a 0x96c123842d10b6 0xac42da825d0eee 0x1ffc639885f0abe)) (q (w 0x15d6432806104a2 0x332417a859f0af9 0x22bc59e833b128a 0x32b435186870e36) (w 0xd42ff875d12ee 0x216c42f837b033a 0x95c123842d0fd2 0x1ddc12887ff04b6))))) (q (q (q (q (w 0x2054432806104ba 0x22c62da85751356 0x63435884111985 0xc5c59ec5cf1246) (w 0xcec38c8cc90bd2 0x32b4351890d115e 0xd42ff875d12ee 0x216c41d88b10abe)) (q (w 0x96c12b82470fd2 0x9743bb82510ffe 0x26ac43285b500c2 0x137c30b48b18aea) (w 0x334452d894498d3 0x21942ff86a30d0e 0x20a42ba89ab102a 0x1ddc1bd819d1162))) (q (q (w 0x1ffc01a824704ba 0x2cf21bdc06104a2 0x1c6466485e90ba2 0x25dc351890d115e) (w 0x216c41d85ff0eba 0x96c12b82470fd2 0x26ac2da825d0eee 0xdec42f855f0aea)) (q (w 0x1ffc656803510ca 0x2af21bdc06104a2 0x63464f88f90dda 0xc5c2cf85a30ad2) (w 0x216c41d833b1992 0x95c123842d0fd2 0x219412e877704b6 0x15c41bd852d0b5a)))) (q (q (q (w 0x18412887ff195a 0x1d7438d85ff0d46 0x190c4b28977115e 0x91c65a85b5006a) (w 0x14a403082510ffe 0xdee2da857106f6 0x91c1bd8c0b1051 0x9743bb82510ffe)) (q (w 0x1c6c2be406180c2 0x10b6034824086f7 0x17fa2bac3bf07f9 0x58c5ad45b58cea) (w 0xecc2c5467589fa 0x1ffe07989da8e33 0x111240ac17512b9 0x8f22e5c5cb0eaa))) (q (q (w 0x2cc3004755833a 0x3ec02786009163 0x26ae21c84c492bb 0x200a52dc41118c9) (w 0x114c2eb4abd89be 0x2cf632d86068baf 0x17fa64fc0350eb5 0xd43ac4cad806a)) (q (w 0x32e665c833a996b 0x30064528c0107f9 0x32ee16d819f0575 0x181c660c0fb0c01) (w 0x22c605688b09987 0x271a662c4a70a25 0x1acc21b49c783e2 0x16dc2eb85ba886f)))))) (q (q (q (q (q (w 0x195c3a185210baf 0x16da664c6070c22 0x1c0c0c685210ba2 0x333e026860a8e07) (w 0x15b2668c1eb0465 0x86c2d485a70716 0x176465f4cdb842a 0x2a43e84cbf8a4e)) (q (w 0x184422b87c699bb 0x33862938a428f8f 0x1634527802d143d 0x195437084ac99cb) (w 0x87c114858a895b 0x339e0f882fe8dc3 0x24fa674c51f0b75 0xb944894ceb91da))) (q (q (w 0x33be26c8ade99db 0xd9a5abc1e516ad 0x165c65f4cf18a4e 0x17b422b85d4997f) (w 0xe8c1fd4cf38bd2 0xa8c15482c699eb 0x33de0298502858f 0x29e24b0cccf12c1)) (q (w 0x6cc6114a798752 0x2e9626c8ba499f3 0x7c449b868d0605 0x33ee01586e08d1b) (w 0x9f267ec2d90f59 0xc54393427d8e96 0x1c9e28c83110dfe 0x12023a5c2051739)))) (q (q (q (w 0x3425cec341068a 0x10c0ce822f0486 0x23413e4cff848e 0xd741fd427d830e) (w 0xb5412c833e9a03 0x2dc58c86bc84b3 0x1a5634a83209633 0x1a453a4d038522)) (q (w 0x341e02388b49a0b 0x3b2684c3650d25 0xb4c30340ed8032 0x341e1278d069a17) (w 0x1dd2686c0470ecd 0x2b4a687c4190816 0x106428b4ad381ee 0x344e0248a0c9a23))) (q (q (w 0x7e60fc825f0481 0x1e3a616cc2d0f91 0x1e224d1c8ef1346 0x345623880a90156) (w 0x90a68bc0530279 0x22f268cc2610366 0x165c38c4d1b84a2 0x1bac23984c48e33)) (q (w 0x2ab61e58aac9a3b 0x1a9a4d2c1a71349 0x10d422783c9009a 0x23d426284c71786) (w 0x17fc56f89e30712 0x3dc26f875b0c2e 0x348618f86109a3f 0x2b7c3218d1d166d))))) (q (q (q (q (w 0x2b4e26f8ad29a3b 0x1a9a691ca0510f9 0xb643b74d258822 0x9445a64d278f0a) (w 0x34a61e1858a969b 0x1bee20586fb0845 0x1832695c4d90259 0x34be2118d2d92ce)) (q (w 0x1ac2698c86708dd 0xcea699c4e309c2 0xc743084d35863a 0x347269bc33b0d62) (w 0x307c6544d3981fe 0x3e43d94c1f834e 0x136c4834d3b9096 0x308e0db8c229a7b))) (q (q (w 0x34fe29b85330bcd 0xb3230fc61f0c41 0xcfc0ce862185a2 0x8b41814d41846e) (w 0x350e3508691067a 0x1f7c3e482d916b5 0x351628584c496b7 0x351e42c80b7102d)) (q (w 0x2f0a6a4c0fd0d4d 0x262c2a84d4b936a 0x185c07e8d249317 0x347624b84991a3a) (w 0xcfa1b7c38506dd 0x131a4c5c1631316 0x1d6c30b89e30792 0x347c3da43c989ba)))) (q (q (q (w 0x20ec42d87e910b2 0x1c043064d2590c6 0xfe01f812a9a9b 0x353e0cd8c5914a5) (w 0x203a5acc32716b1 0xcbc01f4d5181fe 0x354e01783e6807f 0xb326aac09b024d)) (q (w 0x13744834d5783b2 0x28ee51d888a9ab3 0x1a525dfc2ed177d 0x18e405e4d5b853a) (w 0x18e63378238817b 0xbae175828118a5 0x98a337c28f05d1 0xe7c5be426384a2))) (q (q (w 0x1e26aec0eb01ce 0x354c0954d5f8072 0x358613987589aa7 0x358e13380a11659) (w 0x35960b681730ecd 0x17b2662c4071989 0x28fa2f6c2d90936 0x1f0a6b3c3270646)) (q (w 0xb6442b4cfd99fa 0xb646244d699026 0x40c5884a95952a 0x35ae04d80ea9623) (w 0x35b624c840711f1 0x34f26b7c16d0f65 0x23c42b5856909ba 0x35c60b68bd29a7b))))))) (q (q (q (q (q (q (w 0x219c3f5883d120d 0x102c69e85aa9ae7 0x35d626d86b09a7b 0x3ba6bbc1d90379) (w 0x4043054d579aae 0xd745dd88dc8203 0x347668e8ade9777 0xa626bcc42b0d4d)) (q (w 0x7c445142998aca 0x228e26f84308acb 0x1eba10fc21f0335 0x30ca6bdc8331146) (w 0x13042dd4d7d834e 0x20c462e88368983 0x20dc0f8888a9aff 0x137c3408bc29b03))) (q (q (w 0x55c0b087668d03 0x2f0c5fb87689787 0x209c02987ca9787 0x360e0ab8adc97ef) (w 0x24760f4858f1239 0x36160b181710f11 0x215a6c3c0471419 0x1a226c4c7950956)) (q (w 0x16ac11b856b0306 0x21a40cd468984a6 0x363625587649b17 0x2ed647a86331769) (w 0x1dc23bec77d0335 0x2a243c84d8f808e 0x145c2058d889513 0x116c5ba4d918a2a)))) (q (q (q (w 0x22dc20a83cf115e 0x23e456f89770abe 0x4e402989829b27 0xf640194d95827a) (w 0x2a246c18a8a9b2f 0x366e37784909b33 0x11c3bc80ff0ee1 0x12da6cec13d0272)) (q (w 0x14c49a44b786ae 0xde46048d9a926b 0x367e1e08bd09b37 0x243c5d083bf12e9) (w 0x30245e786ef0e5a 0x366a396c54106f2 0x644611490f8a82 0x366e29d85549847))) (q (q (w 0x16326d0c3790921 0x2b4c3d94da38416 0x1eca6d2c40b1096 0x21aa6d3c84b09be) (w 0x2c026d4c7bd15a6 0xde44724dab8abe 0x2a8e551882a9b5b 0x102c28c8bb30de9)) (q (w 0x36be36f85789767 0x295a344c0110d11 0x3ec3444a578abe 0x1064506813b046e) (w 0x26d40b0804704a6 0x1ca44d38a570c86 0x1c1a344c8ed0bfe 0x23043db470784a6))))) (q (q (q (q (w 0x7842ab4db195ba 0x10643b34db3836e 0x26de08189b69b6b 0x53a6dbc05914d9) (w 0x5426dcc059018a 0x14ec1ca4dbb80ce 0x34561588d14872b 0x32a25acc10916b1)) (q (w 0x140455f45058a0a 0x2af627b8abc957f 0x47a654c4fd1b05 0x1424651411f82ee) (w 0xab613f82ac9947 0x862593c4fb164d 0x14d42ca42198a66 0x32fe29f8cbe8b2b))) (q (q (w 0x341a698c83d1a61 0x57c6524d0782be 0x13f627e8b96994b 0x336a27fc4ff194d) (w 0x61c134418b8316 0x2b4e27b8ad284d3 0x3442284c5091255 0x13dc36d44f989f2)) (q (w 0x1a0627b86808db7 0x2ed2495c5011901 0x34fc5ba415982b2 0x13de27b8d1e96eb) (w 0x33125cbc5270b89 0x140460b44fb89f6 0x2b4e0ab8ad28a03 0x13da340c1570d01)))) (q (q (q (w 0x10341f844f782ae 0x1de426f8766976b 0x25b607c896c982f 0x1e0263dcc7b0fb1) (w 0x190a640c1f104a6 0xd944354ca79b5e 0x2e765ce883a998b 0x31024e9c1b313a5)) (q (w 0x126c4144cdb8372 0x34460348c4a9053 0x2d1246fc8df106d 0xdb268fc54b002a) (w 0x158448346b98d72 0x6844834d838ac6 0x12ac20c87649b5f 0x33e60c88cf89b7b))) (q (q (w 0x2f3c4c681db0e59 0x1cb607a830083b7 0x2dca137c26f06b5 0x40d84b73892a) (w 0x61c327827b0cba 0x21ac60688708003 0x1f7c45b87d89b7f 0x24e649c87da9b83)) (q (w 0x370e33b849b1891 0x21c26e2c829106d 0x6744fb4dc789be 0x16ec28d854e9b93) (w 0x1234248842706ba 0x372e0b08ac28a37 0x14626e6c05b171d 0x43c0a64d2d9a5a)))))) (q (q (q (q (q (w 0x36140a980651b9f 0x374e0b887909ba3 0x2ace1428ab31571 0x2c0e4358b030f31) (w 0x29060a980bf1481 0x1826eac05f1609 0x375e05080c308fe 0x1ef43bf811f0fb1)) (q (w 0x376e6ea8d0e9bb3 0x5cc0b1891b1bb1 0x3766128851102da 0x2c342e585fb09a9) (w 0xc3c18985290062 0xca46a74ddd9642 0x137c36d4ddf8622 0x3786195874a8db7))) (q (q (w 0x66c0d98a87174d 0xc4c1928329004e 0x378e1428205123e 0xfea6eec2851bb9) (w 0x135424489af083a 0x379602e83bf09ae 0x137420a804d1a91 0x23e45068b370b9e)) (q (w 0x2da26a4c8b715be 0x33bc0954de78656 0x33be195817b0072 0x353a076c2ed01d9) (w 0x1d926a7cddf03fe 0x157c465870705ce 0x23fc1738d2c9bbf 0x1e626f4cddf0f3e)))) (q (q (q (w 0x2ecc36d879508b2 0xb9c3c387970f46 0xefc42847979196 0x21ac205816f1767) (w 0x1ef417386db1a5a 0x1e5c3cf888510be 0x3146f4811f1bba 0x1646f446db8142)) (q (w 0x1b6e06886db02a2 0x1dfc3ec82e71949 0x4f23cbcddf0f3e 0x14c49f885f9166) (w 0x1e8a696c2510816 0x1e4c3c5879b1a92 0x25543c34d498f32 0x1e646a48ad3050a))) (q (q (w 0x1e2469687951bca 0x28446582e70f3a 0xe40498d2a92ab 0x36a406c85150656) (w 0x1a846f2863b12ca 0x34b430688510d3a 0x21d43cf87d905ce 0x284064879712aa)) (q (w 0x18ee2c785fc8127 0x136418a8955981e 0x2b7c45e87290b9a 0x34ae12888ed116e) (w 0xc5418881e9180d 0x377e166819d1a36 0x37ae12888cb05a2 0x37ac3cf82e71a99))))) (q (q (q (q (w 0x24e06886db0126 0x1e243c38ad30f31 0x232c6d487d88db7 0x1e8a36dc6db05ce) (w 0x1e243c3879909ee 0x1e2e3cd878b0f26 0x1ef443584f71109 0x1fbc42088730fb2)) (q (w 0x1e2c17388cb15a7 0x45436d80a11566 0x24c068810f0212 0x10445a285488127) (w 0x24fc54d804d0a3e 0x23b44bb8a0d0f42 0x1e2c3d1832b173e 0x1e24696879b04a2))) (q (q (w 0x36a618a8d1a8db7 0x126c36d8285061e 0x28425384a30956 0x217a36dc987018a) (w 0x36f43b2893f008e 0x1b6a42fc4ab04a2 0x34b46c4879d1bca 0x261c062878910be)) (q (w 0x28ca36dc0a10956 0x1e2c48f88b3062a 0x42408a802d0272 0x3143c486db01e6) (w 0x261c25582510142 0xa458581808db7 0x28ce0a8814b00b2 0x117c18882230bf9)))) (q (q (q (w 0x1e2c224832b173e 0x25e41ad41438286 0x277c49f422386e6 0x3624205805307e6) (w 0x1e240a1843d0446 0x12ac3ce82511466 0x261c248835d091a 0x4543c54143892a)) (q (w 0x17040a1810f0212 0x1b6c559848d156a 0x12ac4c388b91176 0x24e0688093092a) (w 0x5c46c28de70f0d 0x24e049815302da 0x19c0148d0f0e4d 0x2fc621815102f2))) (q (q (w 0x1de20a1c0d104a2 0x1b6e3c18777194e 0x1f743e88ca70fa5 0x23e43178da48e4f) (w 0x36a418880310052 0x50c0618ddd0e4e 0x33bc06880a10126 0x30c6ee80a10db6)) (q (w 0x36a418846db8126 0x1c1c36d816f0062 0x30c6ee80d10abe 0x361c36d47078126) (w 0x50c3ec80a101a2 0x214422c80930e0e 0x377438387d91a5a 0x50c06880a10186))))))))) (q (q (q (q (q (q (q (q (w 0x1d4460341438126 0x377a22cc31103d2 0x37ac43a8d4f05da 0x24c0a180d104a2) (w 0x1b6e59b87268287 0x1464383c40b0f9d 0x1a8445989650272 0x14a419e8c4b0d36)) (q (w 0xa1448f85cb062a 0x94405080c30db6 0x173426c89548db7 0x23b445b8adf0e52) (w 0xc1c164475181a2 0x2b4c465875105a2 0x9c01686db1566 0x3440878109022a))) (q (q (w 0x50e0a180f30126 0x353236dc0c300c1 0x36a4128845905a2 0x126c04980d10db6) (w 0x188430644598286 0x3b40be4751833a 0x1f42076c2ed1aae 0x188452f47779a4a)) (q (w 0x17f4076858f037a 0x112426685c108c6 0x1ddc55a848d060e 0x45436d8ab315a6) (w 0x1164068810f0212 0x24c0a184950936 0x376447887ce81db 0x4ac26c8b7d114a)))) (q (q (q (w 0xc4401880230052 0x310c3d387d70656 0x5b40a9809301a2 0x1e9a049c0ed02c6) (w 0x24c0a1c10f0212 0x24e076816d02c6 0x364a076c8070679 0x232c173879b0f26)) (q (w 0xc1e4f98d1a837b 0x261c6f4811f1a56 0x116604980d1018a 0xb9c2d68d490f11) (w 0x21aa0dec8cb037a 0x188641887d90c9a 0x2a24546864d0f11 0x6f631081bd0956))) (q (q (w 0x1e246f28d2d0f29 0x1e5c46582e70f3a 0x37946c446db8142 0x1e743c4885f1a5a) (w 0x21423bbc0a10956 0x21d43ec8de51a5a 0x6f43bb87970db6 0x24c06884590192)) (q (w 0x34ac31044598142 0x13645aa46db8936 0x1dde26b84d5084e 0x21423c5c49b1a55) (w 0x1ddc1df878b1212 0x30c030849b0db6 0x3440508459017e 0x224c67544598126))))) (q (q (q (q (w 0x54402c80671a1e 0x183c20a8d748db7 0x12ac05185190a2a 0xe401f81de8f17) (w 0x34ac068479782f6 0x24fc3758d448f37 0x3fc4768643084e 0x261c5468789091a)) (q (w 0x1e6c24a84ab1512 0x1e2a3cdc0d104a2 0x1a844b288e30822 0x21ac17380a50c1a) (w 0x21cc45c879f0fb2 0x6f43cd87ef1082 0x2c742d540a581a2 0xb8429a8c30837b))) (q (q (w 0x104444d889f05ca 0x24fc54d860d181e 0x25dc68d869b0e52 0x129c2af825111da) (w 0x1e5a3c5cd2b0946 0x1364201885100ba 0x2b7c47c89090efe 0x1a2642080d10d12)) (q (w 0x6c3cbcb7d007d 0xe43cdc07903be 0x100c47f805d02f6 0x1a243de480790ea) (w 0x1a2606882511012 0x220c3758d430d19 0x201c5f684c513e6 0x20c4201850b11fe)))) (q (q (q (w 0x201e1288cea8d1b 0x201c205868d10a1 0x126c030848d084e 0x21ac07f8689092a) (w 0x2943c588310fb2 0x1b6c06882b104a2 0x2faa052c09308b2 0x126c030848d0886)) (q (w 0x1a260688d2b092a 0x136427789f3139d 0xefc49a88508d1b 0x94434684d50746) (w 0x214420588068d1b 0x1234248843d0446 0x1a3424a849b00c2 0x29434488750fb2))) (q (q (w 0x24c06884590db6 0x2df46aa835a814b 0x1743cd841d0836 0x288c3b244598072) (w 0x246c3ec46899886 0x1f5c22c87cf0816 0x1a246c28b610f4e 0x5b40b9816302e2)) (q (w 0x344052815304a2 0x16942b9850c814b 0x157c26484c50a16 0x182344c4a70946) (w 0x1a3624a849b091a 0x89400d8b7d0bf9 0x163c03e807903be 0x1ca448d8c0d0806)))))) (q (q (q (q (q (w 0x2e2430646db91da 0xc5c26d84150d5e 0x23e41e4869b0632 0x21ac4768d1b15be) (w 0x21cc42087ef01e6 0x344052878b1062 0x42c183479b8126 0x24c052878b0f36)) (q (w 0x25bc435430781a2 0x99c2e08c5f060a 0x220c55a8beb03e2 0x21442138bed0a52) (w 0x102c47f850b091a 0x201c03080c30806 0xc1c24a849b1172 0x3cc068878b1062))) (q (q (w 0x1e1a183c093014a 0x375a3cdc103017e 0x102c36f87cf1a02 0x1f6448d86430806) (w 0x9c017879b1b0a 0x37042e686da8f37 0x2d8408b87d90fae 0x9443cd814f1b0a)) (q (w 0x58c0b6815301a2 0x84049830702e2 0x342049c0a5004e 0x42c3d346db9bb2) (w 0x9c3cd8093029e 0x5b40a980d104a2 0xc1c36d817102c6 0x5ec22c4093814a)))) (q (q (q (w 0x364c5a88850814b 0x2e7423f857906ba 0x1d1c36f84031a7e 0x23b432188f91212) (w 0x2c0c598847c860f 0x2b7c18386df09b2 0x2fc4c380610c86 0x1940a889430142)) (q (w 0x369c56f43078126 0x28343b444599212 0xb1411e804300b6 0x137c21146db8142) (w 0x1e6e42488590f6a 0x1054403c9231a65 0x34fc3f388390f66 0x1d1c48488f915be))) (q (q (w 0x201c211480991da 0x1ed43f4883b10b6 0x27dc64747e99092 0xb341ae819d0366) (w 0x126c25387e90922 0xb441708809092a 0x2a6c50486db0676 0x91c12e869b0dea)) (q (w 0x81445e88ed12ee 0x1fa61238c208db7 0xcac19283290db5 0x8141888313062a) (w 0x136c31289bc8db7 0x2b7c5618057082a 0x23b437a890911f2 0x27dc6b887bc900f))))) (q (q (q (q (w 0x914120819d048e 0xff41ff803106ba 0x2a6c22c8aa300d2 0x23e42018adf12ee) (w 0x22f410d8c0c88b3 0x116c35889230c22 0x36ac45b82e505c2 0x1ca42af889b113e)) (q (w 0x1d1c69f89771536 0x2c310480991da 0x1f644358503100e 0x105440488411062) (w 0x23e456f8d3f0822 0x190c4da88ed0e8e 0x30c6cc8788900f 0x2304546485f8142))) (q (q (w 0x28406187891512 0x24d66638cf29177 0x17a419d833f053a 0x2ec416685ad05a2) (w 0x27dc58f819d0a62 0xc024aac55f113e 0x24fc0448923062e 0x26f4358850b0c02)) (q (w 0x3fc00583c9098a 0x1f6443586210a06 0x1fbc42088731062 0x1244213835d12aa) (w 0x129c03088bb0d1a 0x125424d84ab0946 0x23b43a3869b100e 0x186432186eb136a)))) (q (q (q (w 0x18864bb8a9b0bfe 0x13644048bb309a9 0x23e456f8411082a 0x147c57548079212) (w 0x109c22187a10f46 0x135426983a30786 0x1e2454484ef166e 0x26d405080c310be)) (q (w 0x1d6c39b87170c86 0x12441ae895490bf 0x23b43a3869b10be 0x12ac24a89771536) (w 0x226242fc49b00c2 0x88c4288423174a 0x1a34248843d06ba 0x217c43a88b90186))) (q (q (w 0x201c24a849b00c2 0x190c37a86cd0c42 0x1a3636d822b11da 0x1a3236dc20919a5) (w 0x2552183c093060e 0x25dc34d87471536 0x21428b468d91da 0x21ac0bc84df11fe)) (q (w 0x21cc41888b90f7a 0x12441ae868d0fde 0x126c03080c5029e 0x40c0888459092a) (w 0x202222cc027021e 0x23e456f8411082a 0x28459b8c24900f 0x1e6e317879a9013))))))) (q (q (q (q (q (q (w 0x31b455c873b10d9 0x67428e85310d12 0x109c1ae89f7163e 0x20243cd848d0922) (w 0x201c24a849b0956 0x1ca43758a9b1136 0x23b432189770dea 0x2bd442846898abe)) (q (w 0x185c39dc4030816 0x1a243de886b09be 0xbc0798109022a 0xd743464689804e) (w 0x12ac03088090922 0x1a3640384950936 0x27cc699864b0ce9 0x42c12d82570f7a))) (q (q (w 0x23b43108617127e 0x1f6443988410fde 0x23e425380f30d1a 0x1164344868d0e76) (w 0xc1c07980930456 0x116621f85c8860f 0x18860b681630f4d 0x192e6e88a411bc2)) (q (w 0x54c5118cbd0c41 0x1a2614582a3054a 0x1a3624d81630e4d 0x134a393c1630f9d) (w 0x1a34213873b89de 0x1a2416480a108fa 0x18424d862116c2 0x144c376850c8f37)))) (q (q (q (w 0x2dd42e284110a3a 0x11f41b1842708a6 0x34fc2af80a11bae 0x201e2d685cd0936) (w 0x17145e58b331ad5 0xfc1df8c8690bf 0x217c1b384ef09aa 0x15342a583650a3a)) (q (w 0x201c166819d0366 0x18845b08d850f36 0x1ca437a81531382 0x190c36f88ed0e8e) (w 0x2a6c44d875b0e2e 0x36ac168855f12ee 0x18424d88b70b9a 0x153430d8daa8f37))) (q (q (w 0x2ec4164819d05a2 0x25dc54d855f0d12 0x1f5c3cb8a3e8d13 0xd7424884b102c6) (w 0x54c0ce81b30a9a 0x3614061862116c2 0x14443f485aa8f2f 0x1e5c16682d11b56)) (q (w 0x1e6c061868905d6 0x23b44bb87291536 0x2d846c2864b0abe 0x1f62325c1531382) (w 0x2704325868982c6 0x192e183809302a6 0x29043cbc1090c41 0x5c43c3479b9ba2))))) (q (q (q (q (w 0x290408188b982da 0x284403868c9177 0x1d1c39486f51b0a 0x1c5c32186df11da) (w 0x25dc54d889b0eb6 0x18424d88b70abe 0xa946ae812e8d1b 0xb2414581990546)) (q (w 0xa2e3108d8502a6 0xa2c16687e110bd 0x22dc16885cd0d1a 0x54c030849b1b56) (w 0x2a6c2af86211b0a 0x1d643e5428b92ee 0x314c13381630666 0x1532151cd8505a2))) (q (q (w 0x16ac1ae82470eaa 0x36ac24a85110922 0x2a6c14580c30546 0x157c47689770e52) (w 0x188408586891b0a 0x9c016879b1176 0x39a145c0f30042 0x192a151c0eb1462)) (q (w 0x24e18380930516 0x18a46b6841700ad 0x2bc30780050d62 0x6c03c428b8016) (w 0x175c2c98ba8859b 0x2234445851f0afa 0x99c14281e90416 0x18341878311052a)))) (q (q (q (w 0x1a6c38b8737062a 0x1fd4476875b1a36 0x22046a781c310fe 0x3562288c80d110e) (w 0x185c22a85630ac2 0x1bd420c8ac30b56 0x1d4a325c8ed0e52 0x1e9405182e31282)) (q (w 0x14c0268857014a 0x1fd43ef88c30a06 0x944440887f108e 0x20dc18b8319101a) (w 0x5dc51140a590e2 0x21c43258785014a 0x26d443f88470fea 0xc642ff89a70c86))) (q (q (w 0x35c43e18d1b062e 0x1a6c3068251106e 0x301a052c80d11da 0x28ec44c85810a8e) (w 0xefc1e188571116 0x29427784d50746 0x35c436687170f86 0x203412886430eb6)) (q (w 0x24c2888887106e 0x8f40d98d4e814b 0x91c12e878500b6 0x22041888315117a) (w 0x144605282050126 0x1054227828f18c9 0xcec56f83c90eb2 0x35c407c8c69157a)))))) (q (q (q (q (q (w 0x23b434d831b09be 0x2b0a07cc6430dd6 0x2f340ba8785130e 0xa2c47c45479382) (w 0xf2426484db08e6 0x230c07f85031a72 0x18bc1d185470fbe 0x23b437a822b10ca)) (q (w 0x1f0c32186eb136a 0x21fc41b887101f2 0xa2e03487f5108e 0x16ac06a856305d1) (w 0x1ca437a84191586 0xe8c04584c888e7 0xe43148033000a 0x7a4239878500ae))) (q (q (w 0x2c1648267167e 0x230c07f85030142 0x1a414589430fbe 0x29411582b107d2) (w 0x1f0c32186eb136a 0x211c43f887101f2 0x22f418b83190fea 0x23b434d833f05a2)) (q (w 0x24c2888837110e 0x137426d8d82800b 0x215c20584230b56 0x22f418c8317000a) (w 0x1bd443f88470fea 0x20dc44388ed0e52 0x1604988710a22 0x7ec328828d1891)))) (q (q (q (w 0x15c68c82410c52 0x8ac43f87f507d2 0x1b5a0fdc78500b6 0x190c3668d6d16c6) (w 0x23b437a842309b6 0x251c1cb807a8517 0xa2c030849106fa 0x7ec42b8909092a)) (q (w 0x230c28180a10016 0x16c08f80390fbe 0x97412b825b0f0a 0x3e43e18005048e) (w 0x21fc42387f510e2 0x20dc32189b5014a 0x1604988870a22 0x29444080690289))) (q (q (w 0x2b7203dc0050126 0x250c24887df0142 0x1b5c1f7806106ba 0x1f0c26a83a30056) (w 0x7ee26c840b106e 0x16ac1ea856108dd 0xc4120428b8b52 0x9743c2805b09aa)) (q (w 0x7ec08c828b048e 0x108c24a84d908aa 0x1ec42b840b1212 0x26d436680050972) (w 0x23b432186f50e52 0x294443887f108e 0x10e2002c0930a22 0xc5c6c1407b8116))))) (q (q (q (q (w 0x283c19e85ab0632 0x1bfc37c86a3014b 0xc6430841fb8a32 0x1a6c05286488517) (w 0x23dc63240a59166 0xe441be43ef8952 0x30c0bd849100fa 0x1e1401c83ef0f4a)) (q (w 0x1a6c052824704ba 0x21fc42387f51166 0x125442b840b110e 0x11ce27787c287df) (w 0x1bac56f8b730989 0x2d468e45118c86 0x211c3fa8865166e 0x284288454790fe))) (q (q (w 0x137c2a38629966e 0x4543ef87c310e2 0x3cc049810f0212 0x126447c4547800a) (w 0x136c353464b882a 0x230c69c80b5015e 0xf243e181030fbe 0x211c3fa887101f2)) (q (w 0x190c4da80f310fe 0x19ba325c8370c96 0x1d6433a825704b6 0x1f0c56b831b1ae2) (w 0x192c088810b0fbe 0x3cc4328643136a 0x3143ef464b906e 0x192c07986290a22)))) (q (q (q (w 0x21c415880050a8e 0xe0c5a245118126 0x12542a7890911f2 0x147c5d8851b033a) (w 0x2234238887f1116 0x25dc54d875b0e6e 0x26d4281800b0142 0x163441b864d0c86)) (q (w 0xb401788870a56 0x136c15885470c96 0x1f0c08187df09ba 0x14438851109be) (w 0xc5c6d7451b8126 0x350c20a82330632 0x19244da80a512fe 0x1d44119466f84a2))) (q (q (w 0x1a3c345897f0d36 0x94455a82670aca 0x248433788c30142 0x1fd44068a3b04a2) (w 0x3cc443887f108e 0x1f7c26e84db106e 0x222c26f87c30206 0x142a388710a22)) (q (w 0x1584256466f8126 0xb441788615019e 0x230c24a80a1113a 0xcbc2fe80a503f6) (w 0x312412386990806 0x1fd4682824115ea 0xb4013887f108e 0xbc60818471106e)))))))) (q (q (q (q (q (q (q (w 0xd7426486f3157d 0x2842468491084e 0x2940fd88c3092a 0x20dc43f88470fea) (w 0x185643883a90816 0x20dc46183ef11e5 0xfbe42b840b0fbe 0x1854346c24713a1)) (q (w 0xd9c33782f110ae 0x3cc44385291116 0xac42a3864b005a 0x40c26e84db09b2) (w 0x146c00284df0f86 0xbc604988710a22 0x10fc46184951925 0x100c1ad80a503f6))) (q (q (w 0x162c57a88a50b2e 0x220443f88470fea 0x20dc0168027005e 0x102c0528cf68c2b) (w 0x1fd4128861510ae 0x21c441b887f108e 0x28c63040a58fbe 0x102c3d281fb0952)) (q (w 0x315c42b83ef05d6 0x91c37081b30c2a 0x20342c68241048a 0x1f7c28d82f1014a) (w 0x137c26e87c30206 0x1fd4438851109b6 0x3cc443887f108e 0x20dc0168027005e)))) (q (q (q (w 0x24c00285470c96 0x28445540a58562 0x1f7c59b86750eb2 0x42c41b87c30636) (w 0x24c2a380a50222 0x1f7a002c00501e6 0x58c3e18785023e 0x24c002816d02e6)) (q (w 0x24e0ba8c42800b 0x30ea052c7011429 0x7ee224835508ba 0xbae0c381890b75) (w 0x33a2178c0311189 0x7ec55043ef885e 0x2f24018816e83f7 0xbc013862e8a23))) (q (q (w 0x5cc0b887648a37 0x18560b187d68a8f 0x14462888ac11791 0xc02325c4331af1) (w 0x1a84348833b1156 0x1a3e0888dba8cdf 0x5ba22cc5d908b1 0x4444df416f822a)) (q (w 0x1a666cd86ee8d23 0x272a353c06717d1 0x1b866158285021e 0x5ba377cb571845) (w 0x345466e416f877e 0x1c062c989068de7 0x5423a8c0c11ba9 0x4445af47558196))))) (q (q (q (q (w 0x1e6e469888e8eb3 0x5323ebc2051671 0xaac04f47e1949e 0x1f6a04fc0e901de) (w 0x201e3e987cf15c6 0x203601a80ff0989 0x18a242fc0c51875 0x5cc3ba462981fe)) (q (w 0x22760b987789137 0x9ea455c1730f01 0x58c3e948bb8112 0x234e0b187da918b) (w 0x1f4c47fc1550f6d 0x56e0ad8786920f 0x1dc2490c1710f41 0x374c0b980c11622))) (q (q (w 0x25be2138ae292ab 0x151c06081030295 0x69c31c497982a6 0x28141374639806a) (w 0x201a4dfc42704df 0x5540ad49cb901a 0x273e54787da82b7 0x1efa4f9c40b1095)) (q (w 0x282601a8ae31006 0x285624680c51471 0xd43ad89e31411 0x1e541738b6a9413) (w 0x28c601a88570f66 0x1f6c24680a11b61 0x32645048501084e 0x190c4da875b13c6)))) (q (q (q (w 0x57c3ba4a33806a 0x2ca43d04a418f9e 0x190c57189651116 0x14ec5d747a1806a) (w 0x1e52527c5390326 0x2a3e6c48a5f9686 0x2d0a3d0c4d90f41 0x2ace01a8799151a)) (q (w 0x2acc3d08ae31241 0x1643c047a189b2 0x145c079840d0292 0x2b8c4f18965098a) (w 0xd426c875b0c86 0x2b0602c8148956b 0x2b8c26280f31156 0x3e2569c03509b2))) (q (q (w 0x1f9c42587b302da 0x2b5e01a884d1072 0xd432189651b21 0xd45d68ad695d7) (w 0x122c1ae88989607 0x190c50486cd084e 0x2482585c0350752 0x2824585842716f6)) (q (w 0x2c2e0b687b69413 0x282656b8b031412 0x2b5e4258abd0f65 0x2a3a504c4d91411) (w 0x213c5be83770b06 0x2a3e01a84f309b2 0x108c1bb85831241 0x2b8c4b2887916fa)))))) (q (q (q (q (q (w 0xd427984d90c86 0x13cc278826f084e 0x160c5594921951e 0x24844348b7d06ee) (w 0x248650484f309b2 0x1e2c6c8881501a1 0x2b023c5c03510ae 0x5c43ca88158182)) (q (w 0x3cc3c581531136 0x190c4f18965098a 0x136423888510eb6 0x278c569478b806a) (w 0x30401a875b156a 0x28243c587a102ea 0x24842948a15084e 0x16403c478b85e6))) (q (q (w 0x185c4b1889d0246 0x5d40608947072e 0x2acc5be85830816 0x13cc3c588691096) (w 0x48e01a84d91412 0x3e22c1c6211465 0x20e43f387b30e4e 0x160e2c18035109a)) (q (w 0x18842c18bad1095 0x160e01a812309b2 0x109c24680c31471 0x30c2948a388f17) (w 0x272c213848d04de 0x190c4f189651b22 0x1e8601a82f30eb6 0x203601a880d139d)))) (q (q (q (w 0x13c427984d90f41 0x109c49d880c8f43 0x13c427984d904de 0x1e2c6c2426f806a) (w 0xbcc3ad89e31396 0x1c9c1378529006a 0x160c09184d90f42 0x212c4628bac84df)) (q (w 0xd426c812304de 0xd44c881388247 0x160e2fa870a84df 0xd469d80971461) (w 0xcec1738808812f 0x1e9c3ef831b16b6 0x109c24680a10c9a 0x17fc4f186a3098a))) (q (q (w 0xd464c84710eb6 0xf945bc84f48bff 0x25a1f2c70b0a4e 0x190c4f189650846) (w 0x25e01a84d90eb6 0x108a3b0c3530ec1 0xb6419d86a112ca 0x21c43db88170636)) (q (w 0x136442f80971096 0x25e09183e50ec2 0x102c27e80a11875 0x17fc42587d31916) (w 0x13641f28761012e 0x47c68740978246 0x17fe01a84d90c2e 0x25a3c5c0350009))))) (q (q (q (q (w 0xd431440978bfe 0x17fe01a86170e0e 0x212c01a84d91759 0x25e04b84d90bfe) (w 0x128c46e875f0b55 0x13ec20588f10abe 0x1f0c3dc87b10f7a 0x1ca4375880315ae)) (q (w 0xd447686430dea 0x117c27a83c71616 0xf943b08b25084e 0x48c04b857109b2) (w 0x18a612883388bff 0x17fc3afc11f12f1 0x373406845ff812e 0x1ca42d5824704a2))) (q (q (w 0x1f7c38388ed0abe 0x17fc5b0868902c6 0xd409180970b06 0x48e58f87d8812f) (w 0x21e22ffcc130f29 0x1e864278a0512de 0xd456f88f11add 0x25c24a84d91007)) (q (w 0x12544788a5e9013 0x23c4427480d806a 0x136424a880d11b6 0x25e40484f3012e) (w 0x1e9a404c9a3067d 0x56e0ad878902ca 0x5963bf81a70edd 0x17fa406cc97106d)))) (q (q (q (w 0x12545de45ff9b12 0x20cc4068adf15c6 0x10e2406c035104e 0x25543e544398946) (w 0x41450c485f82c6 0x22766e98c96820b 0xcec123831513f1 0x24ee16c8ab69243)) (q (w 0x119622f84651649 0x5b4218880d0f95 0x209c41986430dd6 0x101421c4431806a) (w 0x1f2c0b185170a2a 0x1ebc27988db16f6 0x13ec280808f0862 0x227421386f50dd6))) (q (q (w 0x20dc57188ed0c86 0x20b441784d908e2 0x16b401a88271066 0x34da218c0971056) (w 0x96c25184a70d46 0x1bec46f86ff04ae 0x13641e3855f0846 0x209441688270fca)) (q (w 0x20c43d7816d106e 0x10e601a809707ca 0xf9421c846509e9 0x203c16c84310ec2) (w 0x35fa21cc097106e 0x1a8c457833b1ab6 0x1bfc37b825704b6 0x217c2af84230df6))))))) (w 0x1f9426c85831062 0xb64218882d104e 0x46404b8837101e 0x978872))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(2,15436537950),(4,1188999232510689289),(9,6937391252185562137352696987500616),(26,95),(31,8117346603139205382289),(48,1753174),(61,282280555275775397087943393303),(66,58654213787730314096133783631901753373),(73,824246153520562329),(75,73450397984372232077918390),(79,65289816399338940839149704),(82,423369154452783121),(84,963870386016215063),(93,788217906391629969),(94,118477903405421912725274630),(104,11677712430),(107,113261912137782),(118,2213825487468602114080),(124,247616420971441690193850269725),(128,122407096840672632358789126),(130,968376734893449369),(142,212523165492200682788326650029407069528578917757329434),(143,10671595665),(144,916177787583101432530488442964),(145,108207347069418485685207070),(153,8966104026902922125513),(154,129207382007965),(160,133055739773139),(161,102814739316764),(162,1026941125456511118),(172,8782516118010110126727959729545230),(173,86871888822305),(178,8486322008206566809616),(179,14352080331592878678034),(183,1089991520709894331),(197,13578425000093626638381),(198,14905419600110310195234),(214,10846928735012546469894),(215,10847144907794660253702),(216,10847144912192706764806),(222,3837346154080440287264),(228,12765561280205473407007),(237,1089998118585032911),(239,62870562861605474578579596),(249,19949416053143706691321862),(250,1342130966160048171),(251,1342130966965354539),(252,842269349196734606),(253,8929260079450915717270),(257,1094501713648107550),(267,12214255649),(268,297137347494716228791800496162),(271,1026919682966642856),(273,68916852360328629752225946),(300,1441182120080048145),(305,544987235649708064),(308,247607957310063223078939590662),(311,16926990787607296603275286),(316,1378133375638200343),(317,282280554095039643588122443794),(318,34456821090472030252523526),(325,123616354679162591376637986),(331,12215115830),(332,931043344108455660063375917129),(335,126034796609696959604080660),(337,55616786528941771532173456),(339,8966135553749580988598),(342,8966135536155247419546),(343,120410080518298),(353,6899915550115629490349),(355,103916131229862),(358,62871558931738411075223692),(372,36269877760486248263516184),(373,203417369329699),(376,13960339627),(387,1035928527730098208),(424,972895730301067417),(431,297137346941367964621597106216),(435,133605830877365),(438,12027664488512367419398),(439,12027736552154121953286),(440,12027736550504451858438),(445,1914089222441812010),(458,1094502817254269082),(462,1094495120404390089),(469,1486237360290627659),(470,1486246156383649867),(471,1486246157188956235),(484,423388397919535130),(489,544987238132842521),(498,73450914551756390441607324),(503,111829881547431942942285874),(507,544759813907237043329574289551),(528,14027440272),(529,193520221151264),(532,247615514129579597174357114886),(534,113811266068650),(536,73450877613230597279957178),(539,14942268070955837972498),(541,12470512453668838203410),(556,133605092925618),(560,120410080534685),(562,8486497687635838484680),(563,1094503917571219669),(564,55617229250801190030196872),(567,247616118703174372530829410332),(569,121510732693532),(598,2434136767347830231678982132613144),(601,14564376781),(602,423388948615282714),(603,119310770569368),(606,544987237864374304),(608,111829881506892948152139803),(614,133055739748507),(616,8412701705241055846598),(628,1026942225773822109),(635,284756435538732513787516280861),(636,1585317652208025617),(638,3394561215127013769238),(639,827014676888993628745944915982),(640,12765628834750780792858),(641,10551947470165694996494),(642,12322888959833724805134),(643,10551929453568162258958),(644,355810211233259542),(646,61146942240142593863819813062277922882),(648,73148092607368896418406554),(653,126458200187035),(656,194620672491619),(657,194621209362531),(658,194621209395299),(660,15705358563),(661,16242229475),(662,16242262243),(675,10201727009),(680,11437373169657520111647),(690,94904624852840169098043423),(691,13208413748962376736809),(694,13282196222757367775272),(695,15638003880),(698,120410483581070),(700,12618090910408166268950),(705,133606435250397),(714,32947139713123221101887532),(717,193138595101796551330933891078),(727,3724368744495445259213762556098501381221564482),(728,123617129618055172626784290),(730,423371354281426970),(735,134706483552362),(736,16443400371),(741,1094498968896454834),(746,1675403390463148084),(747,112443752355270242096021554),(749,13872496536163193389109),(750,986391685037965471),(758,1693419987324821559),(759,51680737886233),(767,113259898961998),(768,1751936541212688390),(769,36573843362457421347078166),(770,1769950939722170374),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,1823994135250616326),(774,175925618925600),(775,1842008533760098310),(776,15089887040847405711394),(777,3449143),(778,15369224225),(779,51683221176352),(780,3547451),(781,118207567044679),(783,2203913),(784,10604478497),(785,3350797),(786,3186959),(788,175925887434799),(789,3318031),(790,194067560792096),(791,1035945575932575886),(792,3514641),(793,3547409),(794,12212194965348715659298),(795,133603280773303),(796,463901001343385614),(797,134155184078957),(798,3514649),(799,3514653),(800,123615100291544634567647238),(801,3506270),(805,2332724718724998253256492586385414),(806,3468397745861227175958),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,14499591248083033849922),(811,3187043),(812,1058448728716075162),(813,3186983),(816,11031603344631304355874),(817,1040450275608436886),(818,262473513392659557448776220706),(820,1026937277300465809),(823,129361814882669232803545114),(825,3837283081693209870350),(826,4026990623),(827,963869287847886934),(829,3187015),(830,2892087),(832,409871548636438542),(833,118211393167510),(835,3547447),(836,126454441230369),(837,3383611),(838,96218677207089),(839,120410416078998),(840,120960977592479),(841,13208332681418425950255),(842,247606446115881701997610811420),(844,127008761389254),(849,3547457),(850,3219787),(851,129206576603295),(852,788217906391654545),(853,3318087),(854,3318091),(855,14942313105852063088706),(856,15052993570294320398402),(857,3318099),(859,3318109),(860,15052930516600733884422),(861,3187019),(862,10551929453568162258970),(863,8966144560948835467414),(864,396364600662482975),(866,184175177629744),(868,100949254004974105169363023),(869,3481935),(870,3514703),(872,3187027),(873,963872580207853600),(875,1504258906229694538),(876,4219253764885110406635521900691482),(877,129207784661167),(878,8523422700980246069390),(879,3514711),(880,1094492919501873311),(881,1094503917571096746),(882,2842911),(885,3514715),(886,1630361895557636173),(887,8929264587446643253417),(889,7896026205551489114135),(894,1441184320109936669),(896,18112901908010467600567090409097199650),(897,549957784193497929607120731413282958934050),(899,113260301525022),(900,1040450275608510671),(901,133606502392039),(902,8412692696942356586638),(905,14315123789751940145186),(906,3383659),(907,3416427),(908,129206509478058),(909,3481963),(910,126458401571015),(915,113260301500449),(917,1094495670428688586),(918,11584825526706189361181),(919,10551893412126692425745),(920,122407096840658888262115334),(922,2213875027614258954266),(923,3416435),(924,3449203),(925,120410617389210),(930,486432744248049696),(932,113812742340767),(933,103366643802269),(936,968370137823649937),(937,3367548648892260790728930442054176270729756678),(938,7896026206101379940494),(939,15839617250),(940,129207382007967),(941,3407966),(942,3473502),(943,118208171581473),(944,121510666248348),(945,824246703410585742),(950,12618090910408166268998),(955,542278793642907660631004151830),(958,810742502202146832),(965,1884343),(966,120410416423054),(971,102814941667361),(973,601708682971479263127449272524),(976,8966171588043553341531),(995,289712427268387664956875931682),(1003,1035930730847658126),(1008,1058470167984726170),(1012,11745411121),(1019,932333094467453073),(1020,8523422704279586791623),(1023,932341340804661275),(1025,113260167397464),(1026,202325776531504),(1027,70730204155700334916419614),(1028,1441251946517626912),(1034,7932820615056996901009),(1044,963872582959571002),(1095,1094495120471548102),(1096,1639370194860736556),(1097,11678122033),(1098,1026940026280878283),(1099,1504246261309063238),(1100,183623744045126),(1101,113259361976353),(1103,196819561537571),(1104,125359158403281),(1105,12765628834200219279389),(1106,113813011112078),(1107,9664659505),(1108,1103503417291391130),(1109,128652524994593),(1110,11142049619144025038865),(1111,3449209),(1112,14351864157160289329175),(1113,3383583),(1114,28411970586423007132172302),(1115,544999333499224152),(1116,10470228001),(1117,282280554095039643588122443799),(1118,51681073430560),(1119,1058459725644046478),(1120,10551947470165694996502),(1121,10552519497145815859222),(1122,119857371365409),(1123,86441553801713007995387935),(1124,28411823012470417455759374),(1125,4464575984981600755744),(1126,87421510336545),(1127,129207784546474),(1128,3383599),(1129,128653464518689),(1130,12617969311018801094687),(1131,1094503917638443206),(1132,1040455772025569327),(1133,1026940026482163865),(1134,202317388120143),(1136,4243233078744483151910),(1137,193519952723999),(1138,8412692695292820635790),(1139,1693419988130259032),(1140,36574286156393677350109216),(1141,8966135553199758074039),(1143,10201014327),(1144,6174736463),(1145,3246987262537337356310),(1146,3547423),(1147,1441184319908610073),(1148,51682952740896),(1149,36573843430029008950460454),(1150,111526358554691710335696904),(1151,981870486713802783),(1152,86871082934302),(1153,1657381842778980369),(1154,113811198918822),(1155,981871590655082529),(1156,51682952732704),(1157,544999332895195192),(1158,3481959),(1159,1040455773166624918),(1160,1058466873409683663),(1161,269902968788123804504984715298),(1162,1058448728514674830),(1163,11142297321521979711530),(1164,486445940266885152),(1165,544992186069549104),(1166,8744526850458294542350),(1167,1094478076094898346),(1168,96720965439677298385494048),(1169,1842027226665984034),(1170,114363101986887),(1171,96722109052197495193927712),(1172,8412670174545569169553),(1173,409871001766641678),(1174,12618090908207934595091),(1175,1067478470241165512),(1176,120960977592518),(1177,1040440377856114857),(1178,7626485626920758373605707690156066),(1179,11142315338119512449038),(1180,747786512751789650465547075598),(1181,127248408177052279909048358),(1182,13577348622738778431536),(1183,15200662103973997969440),(1184,255045873673483133110347685906),(1185,968374535870169230),(1186,1396182408629731366),(1188,8412701704141745488026),(1189,87421510402081),(1190,102266998014131),(1191,2629947),(1192,1094492921246490777),(1193,1044962122311065775),(1195,968361891486441614),(1196,1058466323519676623),(1197,1040455770481934478),(1198,963141229284199191599173033999),(1199,932341340871843994),(1200,2028404384168196360188290884845583),(1202,3514721),(1203,2892097),(1204,2744623),(1205,10201276503),(1206,3357703783266283421725),(1208,3416379),(1209,86322065391674),(1210,1040449725382910154),(1211,3440734),(1213,1630427866859126826),(1214,1040455772025569454),(1215,3481903),(1216,3039543),(1217,7600896314770914394139),(1218,183623744045070),(1219,14362542169),(1220,3383607),(1221,3209985700644386029599),(1222,1040455773166624934),(1223,2810167),(1225,3449175),(1226,2810143),(1227,232759326963731751916523438102),(1228,3383639),(1229,3088727),(1230,2547999),(1231,126456253759655),(1232,1292563332980850710),(1233,12215058489),(1234,3800452647788931833870),(1235,3547439),(1236,26599578134329822517215302),(1237,3858184104722370473047683692431122950143557650),(1238,1040432131183337622),(1239,125359158419656),(1240,117659958714422),(1241,2892119),(1242,3514655),(1243,113810192195741),(1244,113812004143263),(1245,932341891634380959),(1246,14315123807345938333762),(1247,73450766910246507417010259),(1248,96218006151322),(1249,133606032556210),(1250,16309330098),(1251,3948026603128125538351),(1252,12617998514),(1254,1589797059895279630),(1256,96768768688283),(1257,8670811988390934077609),(1258,96217939001494),(1259,102816082550934),(1260,1062978718233223343),(1261,932341340804694166),(1262,1094504467595583658),(1263,3383631),(1264,2892111),(1265,3416411),(1266,968388282987126926),(1267,2744607),(1268,13960339654),(1269,103366643761311),(1270,1040432130981970062),(1271,1040443126635159694),(1272,2069053383298060412922936460328966),(1273,119860592590929),(1274,1089973374874959933),(1275,1612355193964904486),(1276,846779546095444138),(1277,103366643802266),(1278,8633787858466026315806),(1279,11437499272096421175334),(1280,116560246309013),(1281,8412701700842472407194),(1283,102816149790879),(1285,232747236229651964539936358414),(1286,423355959239426062),(1287,3481969),(1288,6973711533054328791094),(1289,14295900304),(1291,792727553399988360),(1292,968361341596418201),(1293,113812742193233),(1294,102816753819802),(1295,8412701699742960402574),(1296,837748699420827695),(1297,87971601793169),(1298,247607957051759260403119570950),(1299,2170465435547780508135207559380998),(1300,13872496542212319518776),(1301,6862832853051513225232),(1302,1026924631440130216),(1303,11142315338119445266446),(1306,128649974456375),(1307,2213825487468602064910),(1308,1094498968359354550),(1309,1053944579064004651),(1310,851283146058317978),(1311,810742502202261534),(1312,927828394321231905),(1313,1040455773099507878),(1314,1094503917638443174),(1315,1035927981598662798),(1316,1058470169864003754),(1317,15772434587),(1318,1058466322848465038),(1319,127008962429102),(1320,8375664084311025746090),(1321,102816485359770),(1322,1441218404903419936),(1323,1657391190238421009),(1324,8929066404873380405418),(1325,247613398287984797593985490978),(1326,1058448728581857422),(1328,96218408771726),(1329,101717040857255),(1330,13651108582383788974135),(1331,1026941125658230984),(1332,102816485294234),(1333,1040450824424702118),(1334,120407261962382),(1335,8523413693780991590574),(1336,968374536943952026),(1337,103915594293390),(1338,96218677321870),(1339,11585073225236054728730),(1340,109411771653779054783848495),(1341,121510666354899),(1342,1026941125658214554),(1343,129204361674911),(1344,129207784300717),(1345,986391134678106271),(1346,842269349196808334),(1347,833262149740863630),(1348,102264782659642),(1349,85772108242972),(1350,119856968712281),(1352,1058466323049865370),(1353,120960977551519),(1354,819754099772031033),(1355,972895730905194646),(1356,1094495120404332698),(1357,3449191),(1358,1040449725315760270),(1359,1026942225639637192),(1360,1035946125889749142),(1361,981886983817895994),(1362,99517681959056),(1363,411078048925814595148352666896638757109794),(1364,3023159),(1365,1094498968963571890),(1366,32039965665507388009103366),(1367,1914089222441615402),(1368,1666447868322136114),(1372,1094477526070509718),(1373,1094477526070542490),(1374,1558295504352665629),(1375,12322906976431257542726),(1377,1585318751786762257),(1378,113812742299790),(1379,1094495120471548054),(1380,233653469315120),(1381,1058466322915647686),(1382,118211594494102),(1383,2028404386888390116774549011972102),(1384,6715398548333900587023),(1386,15772377298),(1388,1094498968359362743),(1389,124807925784691),(1390,86441664356061815668711446),(1391,51683221241888),(1392,2028466290842674116885172300431366),(1393,481935743771099215),(1394,3246987288378746650656),(1395,127007620407462),(1396,14765744338),(1397,113259898961952),(1398,120409073991837),(1399,1089973926376104090),(1400,1040432681274695830),(1401,1040449725517127830),(1402,13960339611),(1403,123616539322239865447612450),(1404,127006881923177),(1405,129207784661197),(1406,129207784562893),(1407,936862535235395729),(1408,544992735825428536),(1410,716156463458951310),(1411,932332544308986001),(1412,1099011913835569335),(1413,119857237147681),(1414,1099011914909311159),(1415,986376289995956366),(1417,1526756559844163590),(1418,1058449279075868826),(1419,102815746965565),(1420,26296202859679909463449626),(1421,113813011087535),(1423,1612355193965133894),(1424,1094503914618151066),(1425,711652312129151006),(1427,1585333594590093344),(1429,126455716888743),(1430,423369154989801494),(1431,129207314825403),(1434,120960976576539),(1435,423355959239458838),(1436,1035927981598785678),(1437,12322848430735546228806),(1438,10884029392041627942946),(1439,423370803921633306),(1440,113813011087519),(1443,1950088878576943126),(1444,3506207),(1445,73752592536779443454320793),(1446,202317387915311),(1447,111229846392177409991762024),(1449,824256049930616982),(1452,12550774941),(1453,6715326463252474626078),(1454,1094495120404332701),(1456,10604380193),(1458,67963555842068352477073370509482319890),(1459,120960977617099),(1460,103366643679391),(1462,252563344724350999822212415494),(1463,120410079993883),(1464,120960976511003),(1466,7626485626920758319577906935300162),(1467,6775131975356348764950071230414920),(1468,133605831139541),(1470,125359158263965),(1471,1666456664415027250),(1472,32040223946947669793529928),(1473,175925887434777),(1474,103916332564659),(1475,129207382007995),(1477,127008761258150),(1478,8929206035155875692742),(1479,129204428857486),(1480,8966113030801762697370),(1481,1094504467595583690),(1482,1089973926376063130),(1483,1099011915513651410),(1484,8117409653533988569228),(1485,1040428282691272873),(1487,129205234262173),(1488,8929264583050610270409),(1489,118761684885527),(1491,1094477526137757862),(1493,13651113095329265180691),(1494,51683221168160),(1495,8560329705972183711912),(1496,1089973376687325334),(1498,12322848423038628798478),(1499,8486321992267675230262),(1500,522480785271013458),(1501,13577844094016214917191),(1503,65288746528717261354746001),(1504,109411734719749163661615131),(1505,86871888756769),(1506,968388282986971311),(1507,1094478076094898330),(1511,1044962122311327951),(1512,113813011087505),(1513,423370803787333661),(1514,175925887361056),(1515,1040449725382910150),(1516,127008023118031),(1517,87971601817742),(1518,8523422699330979070151),(1519,194071050715184),(1520,8412701696994047139994),(1521,102816284008621),(1522,69823878784447326914666650),(1523,96218677100583),(1524,129206576603278),(1525,8929260061856581927062),(1526,129206576603281),(1527,127006881923171),(1528,175934544412704),(1529,133055538471123),(1530,129206509420686),(1531,7600896314764337471503),(1532,114363102445713),(1533,166029410254886),(1534,102816485359786),(1535,1414162721406165018),(1536,995409330659524750),(1537,1058470170803527855),(1538,1878064824006098994),(1539,423364756406353958),(1540,125908511481958),(1541,102816149790865),(1542,1657391190574424112),(1543,1657391190574424111),(1544,481935193277063182),(1546,8043492043707663343646),(1547,981870490338172944),(1548,990912328639144093),(1549,13355929156955920621615),(1550,1094503917571219657),(1551,2089320948200596116642836349575182),(1552,11812593830),(1555,1058472916629209118),(1556,87971601817615),(1558,7600878300365559554063),(1559,120406858768467),(1561,13208386729564038815782),(1562,8670996655768945770638),(1563,18112901908010467452966108524538298402),(1564,129207784308911),(1566,1035945575932321934),(1567,11812593819),(1568,127008760987814),(1569,824246703410593945),(1570,133056342933609),(1571,128658296356969),(1572,98967590600824),(1573,1058472370632253582),(1574,8634098664021563957402),(1575,13355924648408021327914),(1576,1058449279075877039),(1577,968375087236792473),(1578,13651113095330339184727),(1579,124806650757288),(1580,8412557571359201657000),(1581,111613048217770),(1582,1693419988130259000),(1583,1099011914909573335),(1585,990912328102273181),(1587,8412710711340798935190),(1589,11437247068317056942099),(1590,1058470169796796582),(1591,7932924197298468274200),(1592,711647909250457630),(1593,127008761110703),(1594,1040432681274720431),(1595,69823878640316744065187990),(1596,8523413693231168676009),(1597,8486430102296889712670),(1598,1040418382992457758),(1599,11437499272096421175318),(1600,8633724777281293246507),(1601,133605361377451),(1602,810742502202212376),(1603,927840490828922958),(1604,8486430115490425069607),(1605,981870484633411611),(1606,8486484121854260568154),(1607,1035926881885814886),(1608,8633913996085943459883),(1610,8928908745346887942176),(1612,711654509138894875),(1613,6862891406993494630427),(1614,232756908816962640674497576974),(1615,416),(1616,1035927977906790439),(1617,23878056036510077672480790),(1618,3468240113277132259345),(1620,1288061931101593622),(1621,6936696433977169379421),(1622,432),(1623,824246703410585745),(1624,66524144861216),(1625,175929981108249),(1626,32989308665882),(1627,413),(1628,4026990624),(1629,11437526291494759424041),(1631,9039999101135031689382),(1632,117570471193471488694116358),(1633,16616688732437931716369072554770653190),(1634,8486484108109022879815),(1636,503637843795665278203456558679590902759458),(1637,133605830910135),(1638,114363102445583),(1639,122406174417886809864421391),(1640,11142099159290017587238),(1642,747805852612901954708832616486),(1643,6863017558368784269427),(1644,127005875372207),(1645,1040455771018879144),(1647,3758489632),(1648,8966176092743230144678),(1649,10847144907794660253719),(1650,8670996659618042208458),(1651,11585037196439035723823),(1654,2454441465010640245104871706296354),(1656,1094503917570941109),(1657,113652751966364216383176756),(1658,936862535235256395),(1660,8929061902373466005673),(1661,129204495949967),(1662,100066027577372),(1663,51680335159311),(1665,247606446115877198397983440924),(1666,113811198918825),(1667,3468258127675641741329),(1668,108202661326189092844003375),(1669,117269494108169190139822114),(1670,5756032695184325312527),(1671,13825605713),(1672,1058472370632253615),(1673,3468343687822224572433),(1675,86441664446142054620454934),(1677,51681073422368),(1679,487301631484064890391735115939970007236679),(1680,123616354679158742280585245),(1681,15369650290),(1683,100065222270992),(1684,129758144454826),(1687,414374600185864224),(1688,65889888668765151050661916),(1689,15052993575241854238749),(1690,1441182670641168413),(1692,28413151371728746969301023),(1693,8043708243427744768027),(1694,500915750709523957122264988177760199737378),(1695,206716307021912),(1696,792372905794208177751364730894),(1699,8043744286519219970071),(1701,15827716260403152658446),(1703,1026923531659968666),(1704,6863008500583537827867),(1705,584374197137547170308611612812),(1709,289708194589033360018655952924),(1711,7674566196924947480712),(1712,4243174508307478405146),(1713,806227352735907895),(1714,10470162465),(1715,6973711525362110013470),(1716,113261912113209),(1719,113260167282721),(1720,51681006321693),(1721,539769061058762446553242501160),(1723,126455515504777),(1725,856725236208822013031818412063),(1726,108203104088588605979025455),(1727,13872987473606244515896),(1728,1053944575439527979),(1730,10604445729),(1732,113259898937422),(1733,981883686357368922),(1734,684626316318416912),(1735,6862837345655286128655),(1737,299615947693400734286924496928),(1738,47524079486250547640262190856686264342),(1739,8154384211972057055372),(1742,5801308944721869864786460504481814),(1743,129206509420689),(1744,1040450275608486038),(1745,129207784521915),(1749,544992186069614648),(1750,69823878775441777262977166),(1752,708167594684214036332414230550),(1753,1040455771018895529),(1754,85771571306524),(1755,120407261962385),(1756,968374535937319057),(1757,113810125045910),(1759,13577839586018541125680),(1761,963869287847886937),(1762,117660227149882),(1763,119854821253149),(1764,1612380483940573254),(1765,1585318751786754065),(1766,129204428857489),(1767,102815075917966),(1770,788217356233130129),(1773,7600846775724568395857),(1776,12550791325),(1777,1094500066327453871),(1779,102815075917981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26aa21cc7a110d1 0xe2425189e3015a 0x2b7c3ad8b370792 0x1ff227dc0350c2e) (w 0x98c30b80c11bb6 0xd442b85ff1ade 0x1bde16c8d2e8bff 0x1a8c19f8247140d)) (q (w 0x34421186ff0df7 0xd416c84d90dee 0x2e446b1814a8def 0x1d6c4f1850101e6) (w 0xd426c8ae3084e 0x14040b687be8a03 0x140616c86f702a6 0x1bde205816d0c2d))) (q (q (w 0x20023adc0350f86 0x145c69786ff0df6 0x14043db840b02da 0xd426c875b05b2) (w 0x140604b84d90bfe 0x1ecc3e780f709f5 0x13ee426884b10ae 0x18842ffc0351759)) (q (w 0x11c4280862109f6 0x1eb227dc5ad09b2 0x136427d88130dee 0x30458244fb806a) (w 0x1bde490833e8a03 0x13d41ec820b0b15 0x17d41f2876108ca 0x26fa1f2c09709f6)))) (q (q (q (w 0x58c6c288070962 0x58c3ef446589b2 0x98e01a826289eb 0x3441318bad10ad) (w 0xd419584d90e96 0x13ec5d6881289f7 0xd41f2809709b2 0x10e42328b7c89f7)) (q (w 0x13c427984d90e16 0xcac0a98b690bea 0x10e61f284fb012e 0x17142138163100d) (w 0x10e45cf84d90a52 0x17c427d815316d2 0x25e1f280970656 0x1f6a1f2c0350969))) (q (q (w 0x17e44e44439982a 0x10c604b8431050a 0x10c404b85830009 0xd409c4005806a) (w 0x4e601a813c812f 0x146209ec03508f1 0xd428a4431806a 0x4ee01a813a88cb)) (q (w 0x131a09fc035027d 0xd42624479806a 0x130e01a84c2896b 0x144a262c0350a2d) (w 0xd423f44c7806a 0x120601a848088ff 0x132223ec03508f9 0xd423d44c9806a))))) (q (q (q (q (w 0x13ce01a893e88f7 0xfca1f8c03507e1 0xd41fa43f3806a 0x13ee01a88b487eb) (w 0x282a289c0351419 0xd44644515806a 0x146601a8ade8a2f 0x2b722c1c0351585)) (q (w 0xd459645c5806a 0x17e601a890a8be3 0x190a37dc03512ed 0xd43ae4643806a) (w 0x1d6e01a8b768e17 0x2cfa3aec03516c9 0xd459b4761806a 0x1ff601a8b3a8f43))) (q (q (w 0x2122d7c0350b5d 0xd41e94085806a 0x34601a80d087a7 0x23e2009c0350025) (w 0xd44704801806a 0x203601a8bb8900f 0x17ba42fc03511d1 0xd45e945ef806a)) (q (w 0x185e01a8616913b 0x327245ac035116d 0xd44e348b7806a 0x22f601a88bc9193) (w 0x2d6a46fc035180d 0xd469c48e1806a 0x23b601a89a491d3 0x33fa47cc035183d)))) (q (q (q (w 0xd41e4490b806a 0x16d601a85b48793 0x3292490c0351a0d 0xd4689493f806a) (w 0x255601a8d70928f 0x346a0acc03502b1 0xd46b04963806a 0x25de01a8d9292df)) (q (w 0x2ed24bcc0351b55 0xd46d84991806a 0x26ae01a8d9c934b 0x36524dfc0351601) (w 0xd40de49c7806a 0x29601a80a4837b 0x2422183c035060d 0xd425e4909806a))) (q (q (w 0x246e01a891a897b 0x19324cbc035132d 0xd468b464d806a 0x1dde01a87769397) (w 0x3e24e7c0351b95 0x352c3214035806a 0x281612080d081f3 0x1f22503c6df08fd)) (q (w 0x342379c0a90de6 0x26542404a098486 0xea427f8860932b 0x25c4608c9a89ff) (w 0x283602481389417 0x86250ac2071491 0x28c62d585a90436 0x1ac2519c039024d)))))) (q (q (q (q (q (w 0xfca252c4a50952 0x7c445b44a986ba 0x259c2184a498752 0x91c66c80d092cf) (w 0x14b252fc33d17aa 0x97c11f8a4303fa 0x13141ea85a883fb 0x2a3e20886f50e52)) (q (w 0x2ace20284dd0989 0x4ea55ac4d90bf9 0x1bd42184ab781ea 0x71c1194ac19166) (w 0x440e38ace9587 0x4ec11b8235010e 0xa5447a89a70272 0x27864f084c4959f))) (q (q (w 0x862569c1f11121 0x2b0c553421983a2 0xcfc567833c95af 0x20c04b4acf8d46) (w 0x3502041c0a301b2 0xce2051c6a3134e 0x182c0c682d3062e 0x8d40cf81a503d6)) (q (w 0x2b7635189a7046e 0x1e0a56fc3c308c1 0x5cc3ee87c1023e 0x131a571c16302da) (w 0x2c0624d864312ca 0x2c0e09388a101e1 0x4fc582c8f51959 0x2c761f0858a9623)))) (q (q (q (w 0x202592c2d91041 0x2ca6020812701ca 0xf9a596c40b12cd 0x91c45e4b318b2e) (w 0x2cde0f887609667 0x223231dc3150c75 0xe4c5654b3b8936 0x94c4564b3f8732)) (q (w 0x8fc67d8244915b 0x2d0e10282c518b2 0x1e2a5a2caf10f15 0x2a140cd4b518372) (w 0x10925aac20514ea 0x10bc1f24b5780ea 0x2d6e36f876c87cb 0x222a5afc42f0991))) (q (q (w 0x1b942644b638a3e 0x1b3c47a813a8dcb 0x86c109830296cb 0x2d965b283f096d7) (w 0x2dce07f86e50a05 0x12025bbc10f1a9d 0x282c4154b7b885e 0x1ce437d49a5934a)) (q (w 0x2e2626c84c49417 0x1c2a5c8c2e70f29 0xd8c2a44b9d941e 0x2e9612e85a886c7) (w 0x1c2c66f8a0f1279 0x67428e8556927b 0x2eb636f84809753 0x327a27fc4ff07e1))))) (q (q (q (q (w 0xd742ac4bb3980a 0x2abe557870a976b 0x15625dcc71b0e15 0xec45ee44a98952) (w 0x2ef633483fd07fe 0x18225e4c4190989 0xaec15f82910112 0x95c35186870676)) (q (w 0x2f2e66f8cad04b6 0x10c25e6c2070ded 0x284c1fd4bd38816 0x3016366864297bb) (w 0x1322557c3a9155d 0x207c2178c078752 0x1c2a609c8171026 0x32045104c1592fe))) (q (q (w 0xc4c60a82370472 0x31340688ae7033a 0x9c4be86e31406 0xfe4527802900ba) (w 0x2892510c4010086 0x4ec181800b03de 0x25c432189b50f42 0x12643584a4f993e)) (q (w 0x30143644c1f892e 0x308e24e84308d93 0x190a0b4c1691139 0x30961b28a07940e) (w 0x1c10a829b1449 0xcfc04180d9039a 0x4f2003c13901b6 0x105c4de40838852)))) (q (q (q (w 0x55437e40d98826 0x1e003833a81b7 0x81454380270625 0x91402d8264839b) (w 0x2ee42c0429b9842 0x11fc6a387d28827 0xb6441b44178eda 0x20ac4838926944b)) (q (w 0x249e0aa87c2920f 0x1d82543cb471959 0xe642124b4784e6 0x2ee618b8922884b) (w 0x11fc240844f0875 0x22240f888de9857 0x330c09d4c31906a 0x2cc16982d50632))) (q (q (w 0x144c66f88bd11ea 0xc5c3034c3b995a 0xc0609b88b10602 0x1e842f88cc11a15) (w 0x32b430c82690602 0xf04104858c8603 0xb540278300989b 0xcf419f8c3b0632)) (q (w 0x339261dccb70d36 0x29c3264c61877a 0x31a64d9843098cb 0x4d2631c4ef18c5) (w 0x2a245e9413589de 0x9040ea89149903 0x31142d54c93840e 0x3ac1cf8a9e992f))))))) (q (q (q (q (q (q (w 0x82c4f540e781ce 0x27ae02983f4873f 0x2dba54fc0470a29 0x9445044b6f8746) (w 0x14f42fe4c9b848e 0x26542834c9d8a7e 0xfbc4244ca5816e 0x212c42a885310a2)) (q (w 0x1464617847c994f 0x2dea617c6fb1326 0xf5c58e4b7b86ca 0x272c4f389ea963b) (w 0x2d840848a3293cf 0x2d8265ec1530c42 0x14b2663c15300ee 0x26364c68a9d0782))) (q (q (w 0x140a669c2070b11 0x1a8c3064503960a 0x33961c5821899bb 0x33a60eb8a1d0335) (w 0x2576289895d0f41 0x3444675c20913d9 0x1e2a677c06b018a 0x146a67bc03113da)) (q (w 0x2bd267dc02d13da 0xffa67fcc3f00ea 0x1bea680c40107ae 0x3cc0934d079326) (w 0xbc457a83129a23 0x18dc1548a2c9a27 0x321a516c1d7109e 0x6dc31b8329064a)))) (q (q (q (w 0xcf434680d09a2b 0x25c459869b17aa 0x43c3d987cf02aa 0xa1418980f30212) (w 0x53452041558142 0x1a360a98029142e 0x35dc595825101da 0x7a4184820501a2)) (q (w 0xb240ce831502aa 0x272468a8285145a 0x1cc44254a2d850a 0x1f3c06480971906) (w 0x290605087e71072 0x31442484a108fd 0x6c41ae865f1482 0x150449988b31332))) (q (q (w 0x14a434d8a37001a 0x332c5ea825101da 0x734105868d01a2 0x7740f1879510ae) (w 0x88464381c305da 0xaa40aa81e90612 0x2e9c05089c9062a 0xa141588a2d1572)) (q (w 0x109c634847a81db 0x1844b585f31612 0x2846658529153a 0x155c1bf41558c6e) (w 0xbb40618c570ade 0x55446680c88363 0x6c46658529153a 0xc420088a506ba))))) (q (q (q (q (w 0xc24110820b0052 0x2e9c1428d130806 0x5520e6c637058e 0x163c2c583290362) (w 0x229416382510b52 0x3374399835d005e 0x9c12280d10c6e 0x2e9c16882850626)) (q (w 0xbc01384010c42 0x7341898109021e 0x5561428d130806 0x91c61f8bd501a1) (w 0x73634d81b1867a 0x1a844b284df0989 0xbb661f80d083c7 0x50c3e981e30361))) (q (q (w 0x18840e688b3012e 0x3cc2018637062a 0x344c08a810f0212 0x2b620a1c0a1050a) (w 0x100431785290912 0xab429f819a8363 0x6c40db85530b8e 0x88401480310802)) (q (w 0x5540a18abb1642 0x270a0a1c637050a 0x2aec1108ce918ae 0x55615481d7050a) (w 0x6c614285f30b8d 0x154c62b8be3133d 0xbc01384010362 0xb240eb82a902aa)))) (q (q (q (w 0xa1431b8143059e 0x5545e340ed81da 0x50e14282c9059e 0x239a0aac19514b1) (w 0x126c23241b18936 0x78e24d8430839b 0x1882110c3551291 0xd6411042ad89de)) (q (w 0xd5609889c68443 0x33ea1acc1850cc9 0x43c288437f804e 0x11ee0878b5488cb) (w 0x105a250c17b1651 0xd14325441788e2 0x17ce1098ad28a23 0x11ea01ac16d0069))) (q (q (w 0xac0a4447b80ca 0xc9462b414988c2 0xb643e4464b8652 0x229449783fc8ccb) (w 0xfcc66288588d1b 0x3cc65544ff89fe 0xf1242cc4c90986 0x32dc37a43c587ae)) (q (w 0x45c010812e87af 0x1e4417388368043 0x212c07f8826822f 0x3fc60348cd8f9e) (w 0xf4e26f83d291cf 0x185a497c1d516a5 0x9f24a4c161081a 0x267e16082bf051e)))))) (q (q (q (q (q (w 0x270e0a9812b0c41 0x1f7a4e3c25d1279 0x28944074a2d8cca 0x1f6462e87de944b) (w 0x29064da813a946f 0x1f2c10181f1189d 0x1da2101c7cf0fa6 0x2b0409d4a5984ba)) (q (w 0x11a60be84689583 0x4f2010c0210251 0x19f42624ad386ca 0x13540a084d68cfb) (w 0x6e410489048283 0x2c264c3847c95b3 0x2ca640e80b70fb1 0x1caa595c3c316b9))) (q (q (w 0xd0c2d74b538786 0xa6a2d7c8970796 0x83c1ac429b8412 0xb9c3ef4b5585fe) (w 0x314c0628b5d8f12 0x31ba5e3c2d10592 0xe2408e4c53818a 0x97c1308a3e823b)) (q (w 0x315e195815a8713 0x31a60c883891815 0x1d2a637c0a10be1 0x31a663486211ace) (w 0x14162af86c50a09 0x1b1640f8a551115 0x1fd44238c371115 0x14cc2af85630ac2)))) (q (q (q (w 0xfc252ac5ab0b52 0xaac0744c378752 0x9c18842ab81de 0x3dc64c87ae9957) (w 0x1eca645cc8b1056 0x7c44294c998636 0x332e0f885b4998b 0x48a66ecd51102d)) (q (w 0x16a2091c7df18f6 0x347c2a44c7b84a2 0x33ee484885699d3 0x1e12689c1730f09) (w 0x1ac268ac7c302ee 0x2c7c2c88d17870a 0x317428f85a508ae 0x196c0d789790abe))) (q (q (w 0xc5c00889230c0e 0x32b434389ff18fe 0x1ca437d8a9b115e 0x115e12d8257196e) (w 0xb543898cd10c0d 0x2c46354cd185a6 0xe3c47e85aa98d7 0x12bc246438f871a)) (q (w 0x23bc5c148fd887e 0x5b43c34b838f4a 0x20cc28f88309a33 0x2ede5db881e9a37) (w 0x2ce268ec49b1001 0x7c448b4d1f80d6 0x256459f835a9a4b 0x2cfe57a8dba92b3))))) (q (q (q (q (w 0x1632695c5ad1729 0x2c6a2c3c587123a 0x34b61bc891d8782 0x119e2338c1d06b5) (w 0x16ea60ec0ff0991 0x34de1338d2f9416 0xeaa5cecb9d0b55 0x14d41e6821b0c6a)) (q (w 0x93c0238ace8c6b 0x350622e80e89a73 0x216a6a1cb1712c5 0x14c4433887b18aa) (w 0x126c09e485b8a6e 0x224e4498cde98ab 0x13d4128891b0d11 0x352610d8c7a9a8b))) (q (q (w 0x5a269ccd391959 0x118c6a0416984ba 0x6f612881bc9a83 0x1f5a4ccc9990279) (w 0xbc401947d780d2 0x17457a83b50076 0x5c46218d188077 0x255a6a5c1530c42)) (q (w 0x5c46b28d1900b2 0x35360a9862112af 0x354612382511409 0x9a26aac25119bd) (w 0x6744a282bf0166 0x270461087af0f4e 0x3443b38c3f1816 0x94412e825b04ae)))) (q (q (q (w 0x1a1c0a98339048e 0x33f46568cb90d46 0x1f0c3d887b90f5a 0x2a960c88aa49aaf) (w 0x8140878a6908f5 0x91c6a588bc9ab3 0x6e44f68c21004e 0x22f26aecd570f16)) (q (w 0x1e2c6a581b91936 0x3574014802d1aae 0x1b8c2fb8c5a9a97 0x32bc3c34d5d93ba) (w 0x54c31081711aca 0x3446ab89630f0f 0x1ca469e4caf9a96 0x126c18c8317196e))) (q (q (w 0x2da43da87b70f5e 0x18846b28d4d1b6e 0x1ea43dc826302a6 0x32bc18a87c30f62) (w 0x20026a5c7ad04a2 0x35861288d57927a 0x102c3e18d4b0f0e 0x35643108cde9a97)) (q (w 0x126c69e4d598f76 0x1ca46db87b50f6e 0x54c3108d651a9a 0xc6418b8cb1196e) (w 0x1ea43dc8d590f5e 0x33f43d687c30f62 0x34f66578d4b0f56 0x18439584dd0f6d)))))))) (q (q (q (q (q (q (q (w 0x126c25384d90d62 0x185c49187c10946 0xc418b84571002 0x37346a887af0f7e) (w 0xcd43b3805b1816 0x102c69e824704ba 0x1ea43dc87ad19fa 0x1eac65787c30f62)) (q (w 0x91c6ab44579a96 0x102c3c581b91842 0x352c3d587c30f0e 0x36d46b0445788ae) (w 0x1a402e80d11aca 0x1e1e22b87b30f86 0x337c4868dc91935 0x18bc67e8d4d0e16))) (q (q (w 0xd743e187bd0f16 0x18be22b87b30802 0x359423f80a1160d 0x200445c89930c42) (w 0x2a743da849b0df6 0x1004201835d0c5e 0x115c3d987c307fa 0x35442d5462f8f0e)) (q (w 0x69c3c587ac8f0f 0x27dc0ce824501a2 0x1e1c20183ff06ba 0x32dc3858729121a) (w 0x1e1e3e187bd0abe 0x28405a8dbb0f4d 0x105424d847f0106 0x1f0c3d487b90822)))) (q (q (q (w 0x1bec4c987b7005e 0x2f643da83ff06ba 0xac3c383bf0806 0x115c3d9862f0062) (w 0x54c0a6862088af 0x32dc22b8d5109e6 0xac018802f0f86 0x10c65244578c5e)) (q (w 0x794620462f86ba 0x79c2b741e58aae 0x2cb430641e78742 0x15be0518cac8743) (w 0x134c51c88a918bd 0x81451e47878886 0xd6a3d5c9fb08f6 0x19c6d647b59a02))) (q (q (w 0x30243da48a98a72 0x1c2421f87b586f2 0x28f60dc8a429173 0x8ee021823b0951) (w 0x6140c48c4f0fe1 0x7a402f82408953 0x54c45e4b2d8fbe 0x1e1459682470176)) (q (w 0x1f7c41b82f901e6 0x5cc45e4b2d9476 0x20dc17c8b2d04ba 0x247e195891e965b) (w 0x32960c281890af9 0x373a47bc8f71985 0x27345e44caf80b2 0x181430e49cd84a6))))) (q (q (q (q (w 0x3554173888c8c3b 0x2232661c1711016 0x330c3d14d018956 0x136c20386b09987) (w 0x2acc25285191002 0x337a252c64312ca 0x2002125c24b05c6 0x35844464d019a02)) (q (w 0x215402185750806 0x21146568acf00a6 0x21ec3f98ae304a2 0xadc45d45759016) (w 0x22246188565038e 0x20d4326880b10f6 0x105463d4c3195c6 0x180439189bd1122))) (q (q (w 0x132426d808b199e 0x15c41fe83a30392 0xc6432680ff1862 0x283c32186eb106a) (w 0x2a3c64f89710e16 0x35544b18295196e 0x14c42a804d0086 0x9444228cad159e)) (q (w 0x202c43d87f315c6 0x6340e38cd48393 0x22c26447238cce 0x1cc430588918f42) (w 0x15c41fe83a30e46 0x1c2c4bf86430dd6 0x218c36e878a8e47 0x28405680af1042)))) (q (q (q (w 0x2b8c43e80fd0f42 0x15dc23c4c3190de 0x137c07b82330b4e 0x63419081c703a2) (w 0x190c37587231112 0xa54385897f141e 0x1340218d5512c6 0x32b4567805310aa)) (q (w 0x1fcc5718251108a 0xbcc34b880b10f6 0xe40ef41c78392 0x83418f87c102f6) (w 0x2b8c40589631986 0x30c4667886f038e 0x10c02988550aea 0x9444228cad159e))) (q (q (w 0x1fcc405887b15c6 0x11341c689bc838f 0x100c3348b9d1002 0x15d46188601038e) (w 0x10c029804d10aa 0x32dc6568a8f159e 0x21ec42287f304a2 0x71e571880b10fa)) (q (w 0x190c37580fd1121 0x13644f083f08393 0x77e26b84d30746 0xe8c37a8b89099d) (w 0x3cc09d8b651166 0x1fcc69c41df83be 0x2b8c405887b108a 0x1c020e3c1c70f06)))))) (q (q (q (q (q (w 0x2e7463d838d03a2 0x1f72119c70b141e 0x202a190c1c7023e 0x22322bacae312c6) (w 0x86c2ca8577894e 0x1a5e22a8575108a 0x2f242c184550465 0x2941278419151e)) (q (w 0x29414a8cb70dea 0x32bc4fa40a59112 0x1f7466181790642 0x2920e3c575038e) (w 0x202c43d88450fe6 0x71c3c1857515c6 0x1ca434b8c7a814b 0x106465b86171002))) (q (q (w 0x71c3c180a50ae2 0x2232052c80b15c6 0x71e20c8801138e 0xc5408f839f13e9) (w 0x8cc0e387828467 0x12ac25e423395c6 0xe7e69688628643 0x20022bac0a50936)) (q (w 0xd74360469795c6 0x10643c1806307fe 0x22342ba86970806 0x126c4844575814a) (w 0x2b8c2ba88550d2f 0x2b8c34b4575911a 0x1c0456c88548e03 0x8cc3ee85751042)))) (q (q (q (w 0x2941cf80a5111a 0x24f41238dcc8467 0x102c0e389090f06 0x2234571823310aa) (w 0x24d46584233814a 0x21ec3f9855f05b2 0x24d21cfccb70e8e 0x15d643d87f30662)) (q (w 0xb94380c3d11225 0x15d419f85a70b56 0x21ec3f98319062e 0x1c8c5a788348e47) (w 0xc542b880a50abe 0x1a6c3948747111a 0x14ac4428ae3196e 0x40c4e047238466))) (q (q (w 0x2246052880b82ea 0x1eaa49ac90910a9 0x278608780a510fa 0x274c021824709f5) (w 0x2e5418a8b431926 0x28443e8b150cb2 0x1e8227dc0a5040a 0x2b8c27d887d81e6)) (q (w 0x13ee4f087dd0142 0x20124e9cae310f9 0x1f5c5e28bcf0806 0x1ca4123852d019a) (w 0x294102842d196e 0xc2a27dc4fb13c2 0x1a6c27d82c517e2 0x1a41238245196e))))) (q (q (q (q (w 0x2941028ae3085a 0x2844f087dd13a6 0x102c49e888c89f7 0x24d43c18c0b048e) (w 0x2b8c27d8855128e 0x2944f087dd0142 0x181c0e78cf289f7 0x32e44578215062e)) (q (w 0x21ec3f986fb1962 0x12ac4bb473d8e7a 0x2214446887b108a 0x9ec1728cde900b) (w 0x2234622839f0aea 0x22443ee80970112 0x22bc4da88050f46 0x190c18c831713ea))) (q (q (w 0x21ec2da86fb0ec2 0x225a1cfc88505e6 0xa844d644bb8976 0x20165718d008543) (w 0x30dc02781c90c1d 0x345c38586cb0752 0x24d638586cb157e 0x12b24a3c0310801)) (q (w 0x22142a689f7071a 0x2a6c431880506f2 0x137449a88550df6 0x2b8c400861708aa) (w 0xd743f9884510f6 0x90c0ce89471676 0x1f74444893510aa 0x137426f87c1023e)))) (q (q (q (w 0x2b8c400861708aa 0x2943f9884510f6 0x24d442a80630482 0x21ec42287f31112) (w 0x1f7426e8455014a 0x185c26f87c1023e 0xe7a2a6cae31002 0x20d407f85b50466)) (q (w 0x18c1208a5d03d2 0x16d21cfc0a515c6 0x81c41a80ff0e46 0x26122dac0a503d2) (w 0x904021813b097e 0x15341cf88550b6a 0x1b2c052811f0fba 0x1f0432189b50e16))) (q (q (w 0xe7e571861709be 0xe7c3c18ae3038d 0x8f60f4823c838f 0x1ff4376854311b9) (w 0x674610439f8b22 0x150e05285730a96 0x30441a895d0fb9 0xd7424880a109f6)) (q (w 0x23744de85431132 0x1fcc4428c45073e 0x1bec54d887b108a 0x1c6c3658cb70e52) (w 0x185c22a84950e16 0x1e8c24d8863094e 0x2b8c400888d0956 0x242c39e8bca873f))))))) (q (q (q (q (q (q (w 0x1fcc3ad89850cf6 0x126c38586cb10f6 0x2b8c2798801094e 0x13522a1c2d9196e) (w 0x20842a183a3187e 0x2941cf854118e6 0x2224296861709b2 0x2b8c44681c710de)) (q (w 0x6341708d34873f 0x96c2c886af08de 0x325c62285a504ae 0x218c1cf885503b6) (w 0x1fcc446849b094e 0x1ca434d887b108a 0x200430b8455196e 0x222429681c715c6))) (q (q (w 0x32e452f8b24838f 0x223428688850466 0x1a6c571887b108a 0x15dc2b88cb70e52) (w 0x200430b8455038e 0x30c5a241c795c6 0x32c466f882105a2 0x218c0e38247014a)) (q (w 0x200425587a30936 0x2920e3c88d15c6 0x2b8c45e83150e96 0x1d0c14c88848467) (w 0x6343088af10d5e 0x1fcc65882e51042 0x22bc052887b108a 0xb4445e82950df6)))) (q (q (q (w 0xc7c4468ae319be 0x13ec11987c109c2 0x2b8c28c83cf117a 0x114423e4233838e) (w 0x30c326886309ca 0x1f743c58af10142 0x1e8c0c688910d6e 0x32c417382e51042)) (q (w 0x27d418d8319111a 0x14641e78233106a 0x264c052887b0fe6 0x22f414a81c70df6) (w 0x8ce5718cdf05a2 0x325424d80c310c5 0x22340e3850b15c6 0xb440528b450466))) (q (q (w 0x2232119cae319be 0x2b8c11988211962 0x29466c878a8467 0x15d2052c233048e) (w 0xcec2d185db0b46 0x2b8c052882105b2 0x32dc34d86fb115e 0x2964468233038e)) (q (w 0x17c20e3c22514a1 0x8ce3d08cb905ee 0xc3214cc5e11971 0x6e411f8c75038e) (w 0x240c2ae823a838f 0x6560ca829a8477 0x24da1cfc0ff027d 0x167c46f44fb84a2))))) (q (q (q (q (w 0x150e385890d1866 0x26f22a6cc05157d 0x131a2b9c4db09ba 0x47c68c44bb8976) (w 0x2bfa263c5471b0a 0x15d6334835b06e6 0x2eca2bbcaab0149 0x16d61398b47166a)) (q (w 0x176e3b780491025 0x1ade3c2804910ad 0x1c8e3ef81610f09 0x1e8428980f51b1d) (w 0x332239ec5131a1a 0x14c1cf474b8e72 0x1e0e08889c0873f 0x1e8e1bc802f1635))) (q (q (w 0x10bc048831f0c11 0x120419e82d505a6 0x184c4c9869b0582 0x1af413786471166) (w 0x208c0ce835d016e 0x21c43e182450802 0xbc1bf8865124e 0x1f7c08a810900d2)) (q (w 0x1fd443f810f0f46 0x274412382f301e6 0x201c601888a8123 0x6741ae80a50a56) (w 0x1f5c1228b1b01da 0x221c1f48069005e 0x89421640918122 0x341453483111892)))) (q (q (q (w 0xb0c62440918122 0x8ea112c92f15e2 0x4e43248a0f0d96 0x9fc20782250142) (w 0x1e140af82470086 0x89603287df00b6 0x22f211dc3291891 0x16c123878502be)) (q (w 0xc4418a8245047e 0x2204534847b0fbe 0x32e412a8d0a84ff 0x21fc42388b1117a) (w 0x70e0af81c30fea 0x57c0e189a11419 0xc54189826710ae 0x29a423d87df0622))) (q (q (w 0x1e140ce88231102 0x2aec0df81d51816 0x21c20e1c09104fe 0x3e20eac88b1822) (w 0x7cc3ef8927009e 0x2194109843514e2 0xfbc62785bb0af6 0x31b4445851f0752)) (q (w 0xcac6a787c30366 0x1bec38587390e36 0xbcc440884710e2 0xc4429588570456) (w 0x244052826715de 0x308207cc1c3110e 0x1f0c0d9816d1666 0xc544408aed1a9e)))))) (q (q (q (q (q (w 0x70c57780f90622 0x8ec18840f98626 0x2a1462441b394d2 0x70e1038a691926) (w 0x2bba0d9c2070365 0x6d40f08a45044a 0xc4c0e181b31736 0x81c048885701f2)) (q (w 0x70e52086428367 0x1cba0d9c0270365 0x1b2c4da899116e2 0x1c2c321894909b2) (w 0x1e1442b87df0086 0x786032805b0e46 0x215c021840b03a9 0x6ce03481b303c2))) (q (q (w 0x28b40eaca5919bd 0x16ac19b89be83c3 0x32dc39485690812 0x8ee02981c2844b) (w 0x31d466c82810711 0x9cc1698b5484ab 0x8c4543427f8396 0x292161cb4704e6)) (q (w 0x2c8c3ef433793ba 0x102622180a48713 0x292140c2810149 0x171c05242838506) (w 0x10b62e480a4881f 0x14b221ac5270149 0x170c05244438b5a 0x14b62de80a48a4f)))) (q (q (q (w 0x1122144c5ad0511 0x176405244498b5a 0x16fe2df80a48b7b 0x29221fc43f0149) (w 0x16b422344418882 0x112e2d6844a888f 0x292142c2850149 0x16b429545c39532)) (q (w 0x171e59080a48a57 0x2e322e4cab90149 0x2de405245d98b5a 0x1c8e46b80a48c13) (w 0x292397c9510149 0x16b45d047a39726 0x1f7644780a48f83 0x292099c1330149))) (q (q (w 0x16b45f542a7854e 0x20162d68bb08fe7 0x1332410c5ad15dd 0x317c05244cd8b5a) (w 0x211658680a4906b 0x29242acba70149 0x320c05248639472 0xe561ca80a490df)) (q (w 0x2921cec39d0149 0x33c405246bf8d7e 0xd9e1b380a490f7 0x2922e5c5cb0149) (w 0x32fc05246e38dc6 0x76e2d681da910b 0x33e2444cb970149 0x1164052488d8b5a))))) (q (q (q (q (w 0x7ee2d681fa88b3 0x1192447cde30149 0x16b437744658b5a 0x1b8637080a48ddf) (w 0x2920b7c5ad02dd 0x1cac0524005800a 0x18de31b80a48e57 0x2923cdc79b0149)) (q (w 0x16b40fe48919276 0x235e52280a483fb 0x292481ca210149 0x16b465340ed81da) (w 0x50e0a180a49217 0x2632493c5ad17e5 0x2714052492f8b5a 0x5562d68154926b))) (q (q (w 0x2920a0c5ad0281 0x2d4c05242038406 0x254659580a49277 0x2924aecd5d0149) (w 0x119c052491f923e 0x16b62d6885a88cf 0x29242dc8b90149 0x23f405248b9958e)) (q (w 0x23ae47580a491fb 0x2923c3c7870149 0x954052498d99c2 0x15b41098916814b) (w 0xe343578711031a 0x25fc63d85ab07aa 0x21fc42387f5141e 0x83c19e425584a2)))) (q (q (q (w 0xad4303831905fa 0x186435182d505a6 0x21b40f88bfa85fb 0x147c627456d9056) (w 0x102469187aa9343 0x27160878a711042 0x22046c583d31909 0xca422b8a750f56)) (q (w 0x29a44e283151bc2 0x43c03282050622 0x66a1e9c9d70182 0x2ce23d5c26104be) (w 0x27524e2c0650412 0xc44dd49d38206 0x337a4ddc06b153a 0x147c1bd49d79346))) (q (q (w 0x2144429837b8e16 0x2abc646857c93bb 0x21c24f0c70b0e36 0x21426249f58936) (w 0x1fd43e184df12da 0x1db2042c83710fe 0x137c24d81cd1366 0x20cc403883092db)) (q (w 0x288648085a89367 0x34251cc55f1865 0x15b60ce81b90ada 0x29062d48ce50b4d) (w 0x203a50dc0431435 0x291641988311afa 0x136c528c41514b5 0x296e26c851894b3))))))))) (q (q (q (q (q (q (q (q (w 0x296252ec171098d 0x32e44008519062e 0x1cfc2eb4a5999be 0x2aae48488269533) (w 0x2cda557c2730be1 0x2f340684ab984e6 0x2b1e4d184bc9577 0x204c3b7837917f1)) (q (w 0x2b8e20189090832 0x22f225bc353096d 0xb845288611063e 0x34cc41184bd05ca) (w 0x1f8c40c8431082a 0x1eb427084951022 0x36dc3b7443187ae 0x54c0ab816b0f92))) (q (q (w 0x1eb426f88170862 0x1eb40b6851882d7 0x15e20b5c49502d6 0xa9418744319a0e) (w 0x5ac0868129013a 0x5ac60c832b08ba 0x12543c7815d14b6 0x2f841ee8b98854b)) (q (w 0x206c46d84b109da 0xa96152816b021a 0x136460c845d088d 0x11760b584950a32) (w 0x15ca152c2a502c6 0x200428c83830c02 0x13b621880af016a 0x190c36f841702c6)))) (q (q (q (w 0x20443f1881900c2 0x15e640b87c9092a 0x174072c0e500f1 0x204c3b78041025e) (w 0x13645088bd3139e 0x58c40085190806 0x15e446d864312ca 0x1f240b584951036)) (q (w 0x2b1c4114579902e 0x15e43c7815d092a 0x1820aec7c9054a 0x2034009851d03b6) (w 0x184435a86b108a2 0x204c19e83190c9e 0x22d45e985a3103a 0x203c40887e31032))) (q (q (w 0x1b7c65b86f50d36 0x125428c83cf0c86 0x178417282e10716 0xa2c19e42a59046) (w 0x173c20a8a510d62 0xb8417282a50bce 0x20443f18819097a 0x1d1c34d8823101e)) (q (w 0x125428c83cf196e 0xc6457b8cde88a3 0x174414c85e10d62 0x114447142998b9e) (w 0x125465b86f502c6 0x39a228c15d0f92 0xbba073c35708da 0x10c28942a98552))))) (q (q (q (q (w 0x15e659682fe88db 0x1f0a45ac5cd0bd1 0x5b43d748e382da 0x20dc6928886939f) (w 0x2b1e02388ec94b7 0x15462a889ff0f95 0xaea577c6f50989 0x1f2257bc2bd19c6)) (q (w 0x2bfe40788170a06 0x2c36310832d1385 0x6740d38b8b0fb1 0x2c8624d8978962b) (w 0x2e3a1c9c39314d5 0x6ee0c881bb00ca 0x2e72535c16d0f79 0x4541534af995f2))) (q (q (w 0x2c8c43787869647 0x10245b3872a8f0f 0x2c9640d89af1647 0x319c2588297018d) (w 0x10245918b2506a6 0x13f43e443539036 0x3cc57a81110806 0x85c38485291522)) (q (w 0x2c8c26c87870812 0x13f61a988b90142 0x171445986f50845 0x254440787c90f5a) (w 0x136410b8b2f0222 0x204c45c80a11646 0x13f6204835309fa 0x13f627e83c30b85)))) (q (q (q (w 0x206c27e87f90a51 0xd4c3ee8b230f0e 0x1bd44d8899886a7 0xd3c1e5843b0846) (w 0x1d7436186d5075e 0x85c40887e31132 0x15c41a980610972 0x26c45e9434f8816)) (q (w 0x85c1a789df0dea 0xd4c03080af06a6 0x132c5c285fc869f 0x17343d18889081e) (w 0x102c48c885f0b1e 0x10d423a82171046 0xd9440e87230aba 0xd3c1ae835300c2))) (q (q (w 0x10ac22d880c869f 0x11bc1c58362875f 0x206440e8bb7075e 0xf3c0b581191022) (w 0x125410b88010a32 0x4a1b1c6fb1536 0xa942f344cb885e 0x205c237845d08b6)) (q (w 0x22bc08c88111032 0x12f420a83cf0df6 0x208c28c816b1002 0x132a152c495042e) (w 0xa942b9845d8cf6 0x1464408881900c2 0x200420a86fb1326 0x20045718495042e)))))) (q (q (q (q (q (w 0xa9610b8541092a 0x356a20bc4ed082d 0x73c10a838b0532 0x202465989bf0bf2) (w 0x18446d878f1346 0x208c14b87c9082e 0x200426e89930d36 0x205c28c86fb196e)) (q (w 0x20443f18819092a 0x5ac08c881b042e 0x26fc1c5846e8533 0x204440c89a31452) (w 0x1bec457816b0232 0x125428c8801079e 0xd8a1c5c823042e 0x206c1f482a512b2))) (q (q (w 0x204a152c2990972 0x18415283639212 0x85c24a881b11b6 0xa6614c84b90716) (w 0x86c0e882950d29 0x2d343068bd5037a 0x283c37f86a30816 0x1142152cbd30df2)) (q (w 0x12dc0b5817b052e 0x12dc14c438b8532 0x125420c8800882f 0x105c0bd876f042e) (w 0x24220aec15d02d6 0xfda20bc495042e 0xfe41fe810b0906 0x114440980e10762)))) (q (q (q (w 0x12dc259816b082e 0x100c28c84d90532 0x38624a82171002 0x100c1c583fd0bb5) (w 0x1f2428180431002 0x38440b815d101e 0x18021d8c217092a 0x1dbc1d180d90392)) (q (w 0x136c005838b0762 0x38440b85030c9a 0x57440785191002 0x1f8c40c84950f92) (w 0x286206cc2171022 0x36425984b70206 0xaea06cc16b0532 0x2d1c19981e917ce))) (q (q (w 0x25c437d861314ee 0xd8a070c273193e 0x43c410415d842e 0xa6605080a282d7) (w 0xd8e57882d1067d 0x6e46398a7f0885 0x256c0358a428717 0x3441c5816a8763)) (q (w 0xe2e16c833a82d7 0xce665686a30671 0x1e2a1fbc251122d 0x105e29c853b12a6) (w 0x11460cc82871269 0x185440d80930f39 0x1eec13980f302e2 0x25544648ccb117a))))) (q (q (q (q (w 0x67446f44b781a2 0x94429d85390aae 0x634080886889fb 0x6840d485fd09de) (w 0xc5418b83190f76 0x23244aa8b3711be 0x21e40f884fd191e 0x14bc29f85390eae)) (q (w 0x20bc41f87ed0a7a 0x344128893504ce 0x13f60cb81990326 0x114627e841708a1) (w 0x2d4459082d119ad 0x6644a98c8f1102 0x14ec0cb81930a72 0x126c25e44fd88a2))) (q (q (w 0x294430b45db85b2 0x17f426c8cb10bcf 0x32e42518315062e 0x14f4297853f097a) (w 0x2a54440883f0fda 0x65c15881930332 0x29743a8877c8a5f 0x6640c981730c2a)) (q (w 0x105c40d46d5832e 0x20bc42e86d50a5e 0x14be2ed8880882f 0x18543dd86a90ef9) (w 0x14bc0a9816d02e6 0x6640c984fd1036 0xf9220bc417032e 0x323c43483ef05ee)))) (q (q (q (w 0x17f42ab84d909de 0x1eec18a8739033a 0x255425b86fb11be 0x14f429d853f0a72) (w 0x65c0cc819304a2 0x206a1f7c0d103e2 0x150446f81a70f16 0x13f606881f104a2)) (q (w 0x102c5fd8969157d 0x1554427819d06ba 0x13f443a8c090aae 0x7c429d853910d2) (w 0xfbe1f7885d01a2 0x1eec18a84ef0bf9 0x21e41f78955096e 0x105c068875704a2))) (q (q (w 0x20bc29e853f0a72 0x4143dd43ef88a2 0x5c40b686150f3a 0x326c658410587de) (w 0x18c18381bf1036 0x2f24427877d179e 0x2594440853b0846 0x64c1e98a3f1692)) (q (w 0xfbc29c81970332 0x254c1834417820a 0xc5465c8a9508a3 0x14ec20b84d9193a) (w 0x65c0cc8193020a 0x2a5220bc8810a72 0x213c5e78881060e 0x355429d85390846))))))) (q (q (q (q (q (q (w 0x4140cb81990326 0x105c0688cb70dea 0x3444b18315156a 0x14f429f8105082e) (w 0x206c22880d0820b 0x22040b685db12c6 0x17f418a832b0f76 0x14f429d853f0a72)) (q (w 0x65c082867707de 0x2e921f7c1930332 0x13641f744178832 0x64c0cc8dc287df) (w 0xfbc28c8105032e 0x1eec08f877c820b 0x4140b681730c2a 0x4160cb81990326))) (q (q (w 0x2d820c9c253158d 0x5bc225419780ba 0x11f20ccc3e901da 0x1f443ef849b1a0e) (w 0xc821f7c4270142 0x361462987df16ba 0x2fe21f7c3ef0186 0x361423644518cd2)) (q (w 0x12de1f780c30142 0x100227ec0470a25 0x3fc37244b7896e 0x1de43b889ab0a5f) (w 0x8b416f833e8a73 0x104c026869b144e 0x144c65b824b0392 0x14e43c080ed0a3e)))) (q (q (q (w 0x1dfc1df83c10ef2 0xfa43bd87730eca 0x8b621384fd0746 0x15044978ae710b5) (w 0x14ee1278a9e85bf 0xb1429d83130a71 0xc401782df033a 0xe8c213822d077e)) (q (w 0x30c25b83ff16c2 0x8b605083ef090a 0x1dc4297c52f1181 0x1de445e83150616) (w 0x14f64f18c9e8a77 0x1324645817f10b1 0x23da0bfc53d084e 0x4e404b82e3008a))) (q (q (w 0x32b435188f5067e 0x219c3cc882b0632 0xc2c0bf883d0fd6 0x22f2022cb61062a) (w 0x14ec012804516c2 0x9041238245058a 0x3441df8031005e 0xe8c0618b61045a)) (q (w 0x28421383ef096e 0x1e2a022c4b70056 0x19a421f844303b6 0xf04022805d07fe) (w 0x2c22022c105096e 0x28403086fb1326 0xb446aa417f884e 0xfec20e8a02845b))))) (q (q (q (q (w 0x1884085819716c2 0x49a120c105077e 0x65c5b08039158a 0x49a171c62102a6) (w 0xb8a185c025005e 0x90453d844508c6 0xb8e0158cf68483 0x20ac3db81f117fd)) (q (w 0x25c44f184c910da 0xfee4d28c8b0c8a 0x5ec18a89210a71 0x3441fd830b025a) (w 0xf04012802f05c6 0x90421380a10746 0x118c53d83ef0192 0xb8e0228199088a))) (q (q (w 0xfee0688b051355 0x1e8225bcbd11636 0xb8c25b45399916 0x11412080a10332) (w 0x41449442e387de 0x2c6c39e80d0896f 0xaba29dc3bf096e 0x110429d853d8216)) (q (w 0x6641f782410142 0x90617183bf008a 0x904223845f1261 0x190a022c04505c6) (w 0x5ec5194241975a 0x109c120806085c7 0xfbe24480a106ba 0x14ee0668045808a)))) (q (q (q (w 0x65c09c8ac90c91 0x157c339453f8086 0x1f243ec87df034e 0x163c12880430a7e) (w 0xfe42c580d10806 0x14fe1e080690052 0x1856696843512f9 0x122430a80a10a7d)) (q (w 0x12245fa80450a76 0x284c4f4453f8a76 0x122429f85d90c2b 0x12246cf853b090a) (w 0x31c4510453f8a76 0x1be447a8a0f0272 0x13bc5e184c50dfe 0x13542c584d90b1e))) (q (q (w 0x2474013802901a2 0x100c5268043077a 0x10f456586691596 0x14ec24480a10a7e) (w 0x295c3ef453f820a 0x1e12322c7690fb2 0x2a6c0c987811472 0x13f20c9c1a70df6)) (q (w 0x144a0b0c77f02c2 0x5840c9821715a2 0x29bc65b87290c8a 0x28425b8b1b01a2) (w 0x110c21e8489008a 0xefc29f853b0812 0x1f7c3328a3682c3 0x9120c9ccb70e8e)))))) (q (q (q (q (q (w 0x69c06884fd928e 0x191613382c1033a 0x103a0c9c0450325 0x17343e480a10c8a) (w 0x1a1c29484890326 0x14fc02287d9195a 0x31c447641938a76 0x10c034805d01a2)) (q (w 0x69c51c87de8c8b 0x1f2c3eb80d10c93 0x64c4fe85bb04e6 0x2a6c3ed84270c8a) (w 0x1f243ec86fb0e72 0x59a0c9c53f008a 0x2342b9828f05f6 0x132426182bf0582))) (q (q (w 0x32b420986eb0d0e 0xe6c5e7851d0c86 0x1ed40ce83a30702 0x1f5421382df153a) (w 0x10fc2a087d30f9a 0x67460a8236811b 0x3446388af901a2 0x19a4046804300d2)) (q (w 0x1f240b080a1087e 0x100c29f87db008a 0x64c244848517ae 0x76a046c1050a76) (w 0x14ec0c9808d0886 0x14bc407408d8a7e 0x251c59c4167902e 0x208453781c08327)))) (q (q (q (w 0x70431085388383 0x174200802f05c6 0x28406389e91426 0x14fc221808d008a) (w 0x12242ec845f08c6 0x7060b0853b090a 0xe060a9830b0c41 0x269227ec06909f9)) (q (w 0x2f7229cc9ab05c6 0x49c171830b003e 0x12d41618aa2803f 0x7c64588ff027e) (w 0x7e29c8153042e 0x7c09fc0271589 0x34432189b50dd6 0x109c05080c709fa))) (q (q (w 0x176422f8463011a 0x7040b084850912 0x34aa00fc0450a76 0x10043d080f30062) (w 0x7c65e85130086 0x2842ec846308be 0x5842448485008a 0x267a00fc08d0a76)) (q (w 0x11c026877302ca 0xbcc3eb80d115a2 0x32b43d085130d0e 0x7060828450808f) (w 0x2f3c185c5270625 0x100442d80310736 0x29ba228cbd70a82 0x114403480290616))))) (q (q (q (q (w 0x2840e08047027e 0x7c21f808d090a 0x11e022853b0912 0x4fe0508ccd0a25) (w 0x10c4d5819301a1 0x64e3218513136a 0x289451a82fb0825 0x32b434382c1057e)) (q (w 0x59c5e7851d0f42 0xb7c1d1839b033a 0x109c0348b1b0f6a 0x10fc33481930a82) (w 0x4fc33483fb020a 0x58424280a1008e 0x7c21f808d0a7e 0x414022853b0912))) (q (q (w 0x10fc3348b60808f 0x414023853b003e 0x94166835a811b 0x4fe02e84b7076a) (w 0x7c21f808d16c2 0x54c063853b0912 0x7e0828045008e 0x1160828669027d)) (q (w 0x182023ca2d1aa9 0x1112046c01f018a 0x21c209fc105028a 0x2342138d1d010a) (w 0x297406281990806 0x110400f80bf023e 0x112a042c1050cd2 0x117c06280850d22)))) (q (q (q (w 0x216082801f0cd2 0x284c2228111027d 0x19c00f80c5010a 0xd741204085803e) (w 0x109c05083ff027f 0x7c0428067011a 0x2364d18d54810b 0x2140468b3901a1)) (q (w 0x27020a2c01f00ce 0x29bc1cd89bb16ae 0x19f415f4161979e 0x29cc09688ef09b2) (w 0x9940c08297013a 0x26ec53a89c1154a 0x59e21f840300ce 0x15d40b3808d01a1))) (q (q (w 0x6740b08443087e 0x2840a28bd905be 0x7c0338485010a 0xed40128031020a) (w 0x960bf83c1005e 0x205c3d684df1791 0xd7430a41458ede 0x103a0b0c4270482)) (q (w 0x5e40b0416784ce 0x111403080a1029a 0x94060802f00ce 0x182012c3bf003e) (w 0x2841ae84890902 0xfbc5a04161884e 0x582012c01f004a 0x12243a441618dbe)))))))) (q (q (q (q (q (q (q (w 0x940a980850196 0x54c3a4417f803e 0x18421380a1027e 0x9400f817f0182) (w 0x121c25788e4803f 0x11240024025820a 0xf46cb812a827f 0x5fe082835a807b)) (q (w 0x236a0c9c1051129 0x4144d74199820a 0x66e082819a8383 0x13a2166c1051141) (w 0x4145be42df820a 0xd6e08284d08617 0x287a1cdc1050db9 0x41453343b5820a))) (q (q (w 0xfee0828a7c87df 0x2f92225c1050e19 0x41462c4451820a 0x121e0828c76890b) (w 0x2f8225ac1050d7d 0x4146a744b7820a 0x88e082822289a3 0x2c0a274c1050f35)) (q (w 0x41423d44fd820a 0x14e60828b7688f7 0x19a210fc105043d 0x414630453b820a) (w 0x15d6082868c8a7f 0x30d230ac1051779 0x4142334645820a 0x19a6082888e88cf)))) (q (q (q (w 0x39a339c1050f55 0x26409240e7820a 0x23c589843a820b 0xd946128241089e) (w 0x23e28987a1009e 0x1bc09d811b006d 0x190c01bc631136a 0x164c2c886b10c46)) (q (w 0xe3c22a85a90a6a 0x1874004411b84a6 0x1c40c18011010e 0x56411b81390276) (w 0x1ccc4d388f50c66 0x94c2c184c50236 0x187c00b411b87ae 0x8740e980d3006e))) (q (q (w 0x160c26285a90b56 0x1ca403780710272 0x234431889b512ca 0xda00bc2530ce2) (w 0x131406980090c3e 0x26d44b281390b06 0x7b4321863100e2 0xd2400b8237115a)) (q (w 0x94c08d834b0006 0xadc66f40038086 0x209458b8bd48013 0x3cc2c081e903e2) (w 0x1c5c4da869b0276 0xd0c335867111a2 0x3cc0e14017868e 0x7a449b88251a86))))) (q (q (q (q (w 0x104a00bc017046a 0xd1c1a180d103e2 0x7c6d04037904a 0xd1c532406f8e12) (w 0x30144f54071868a 0xd141a18c1c81a7 0xd0c1a080d28237 0x1f320acc83901a7)) (q (w 0xd0c08d84c90ffe 0x157445a41c3868a 0x8760b187cc83a7 0x1a4a1a4cb1f108d) (w 0x8721a5c3470682 0x54c19c831516d2 0x944423826305b2 0x1b2c44c421d8ff6))) (q (q (w 0xd0c1a0870b071f 0x2094505807087af 0x315221dc21d00e3 0x20ec227c3450682) (w 0x187e21a853e8c3b 0x1c2a311c43514dd 0x21041a58631921a 0x211c227883b0c46)) (q (w 0xdc21d8d071086 0x20e410e87fb0562 0x2a6c1a4421d87ae 0x21041a383410df6) (w 0xd2e1df83b48693 0x20e4037837906b5 0xd241a183411132 0x1b7c423861d0812)))) (q (q (q (w 0x20f21adc6430d9a 0x196407984c9022a 0x66a1ebc3450686 0x7a4682815517fa) (w 0xd0c1eb88430826 0x190c37582b1068e 0xd141a38d37043a 0x226441c407180e2)) (q (w 0xd0c1a0807107af 0x872038c6430d9a 0xd240388435189a 0x1b341a1834107ae) (w 0xb6463743d78c86 0x378441282fb0386 0x226426f88390f62 0x20f426484c3108e))) (q (q (w 0xf5c421841306b6 0x190c36686eb00e2 0xd141a383430682 0x126c4234071843a) (w 0xd0410ec40b1352 0xbee41d83450686 0x264c1ebc44f108d 0x113e41d843b8df6)) (q (w 0x102c52e849d15c9 0x130e3c983430682 0x315c33489e70ff5 0x30c06286370f9a) (w 0x1c440883430682 0x204217dc2fb0142 0xbee17d807101da 0xb240eb864b0c6d)))))) (q (q (q (q (q (w 0x18da30ec5c9050a 0x18741b3819b0652 0x172414282c903ae 0x75e038881105f6) (w 0x1f345b9815f0ee5 0x1ec418d866e85f7 0x274c07981530dd6 0x314538814f0386)) (q (w 0xd6c41e81d7104a 0x1c4408844f1072 0xd9e4a389ec8387 0x243458f884106f2) (w 0x70c3e6811b0dd2 0x20441a3834100d2 0x20941ad883d00e2 0x211c227883903ae))) (q (q (w 0xde0eb80368387 0xff442084031235 0xdc42183c1153a 0x944423844f1072) (w 0xbea01bc1c30ff6 0xdc021806700ba 0xd6c41e83450686 0xde41c81d7104a)) (q (w 0xd0408d838f0dd1 0x20941ad883d0686 0x51a0e1c03703ae 0x20ec2618175017e) (w 0x2af407987b11286 0x226436389e30992 0x20941a283430682 0xdc1ad883d03ae)))) (q (q (q (w 0x1c440881c30f9a 0x10c60283f4828f 0xd0c1a08037028e 0x10342558ae4806f) (w 0x1e4c1a18341108e 0x5dc3b981531432 0x204406281030296 0x93c2b7414780e2)) (q (w 0x51c41c806b0ff6 0x1dcc0a989430086 0x314081814b02ee 0x4f2035c0711022) (w 0x190c3c986df093a 0xd141a089b702ea 0x20e20a3c06b1076 0x1ac41d8147043a))) (q (q (w 0x1ae1a283430682 0xdc1a283471a5d 0x153a0e1c267028f 0x75e1a383410c62) (w 0x21044d68d550ff5 0xb3c168819d03ae 0x20ec06281c30592 0x1ac3d8816d0876)) (q (w 0x20ea035c0711022 0xc6c39641d787ae 0x264c1cd81d6843b 0x2dcc05086e70086) (w 0xd141a1852f0236 0xd2403587cd02c6 0x2b6c11682ca8237 0x58c01b8043149a))))) (q (q (q (q (w 0x1c4408806b0f9a 0x4ec17b8a5e83af 0x26d413386a303ae 0x58c5a48147195a) (w 0x1c4408806b0f9a 0x75e08d883d0692 0x284042887d1521 0x1ac3e6816303ae)) (q (w 0x46c41e80711022 0x209408d883d0a7e 0x21603587cd02b2 0x34e03580d30f99) (w 0x46e03782cd12e9 0xef401b84d50282 0xd240698839022a 0x249c57940d3810a))) (q (q (w 0x75e1a4803700de 0xd0c1a080531255 0x34c41e806b0f9a 0x1ec41958b9e845b) (w 0x58c1a0884712da 0x20ec41e806b0f9a 0x34c116883903ae 0x1092069c037010a)) (q (w 0x1c6420089e900ba 0xd2403783790782 0xd044f341d78416 0x1ac3e681630686) (w 0x75c120883a845b 0x20e404283450682 0x21606980a1045a 0x34e1a283410481)))) (q (q (q (w 0x27a42ae84030379 0x1bc1bc8bcf092a 0x58c05080d31076 0x110c1a4806b0f9a) (w 0x5a01bc037010a 0x1ac3e6816304a2 0xd24421839b0086 0x5640428037089e)) (q (w 0x11b200bc06b0f9a 0x7a44d689ed0142 0xd0c0a3841304ce 0x1ac3e68163068e) (w 0x1fec1a480711022 0x10c28b4037802e 0x82461089ed048e 0x26b463a80a105a2))) (q (q (w 0x1ac3e681630386 0x1fec03888110372 0xdc4218349002e 0xdd41d9817e802f) (w 0x9740af8cde806f 0xd74213848e80d7 0xd8a038c5490b76 0x10c05086a31936)) (q (w 0x2f4c56088f30dfe 0x2012042c40b0372 0x101426240d38186 0x56621e817e828f) (w 0x57e48a8c93037d 0x324c5428a690335 0x18240bf41bf840e 0x75e0bb8db88387))))))) (q (q (q (w 0x8b60b9862d1791 0xb2e00b83350bcd 0x95c12d869509be 0xde4360806085f7) (w 0x74c207434186ba 0x5fc233866283a7 0x233c01887a28687 0x10d430483430b2e)) (q (w 0x200426f89f28687 0x35a46aa43458a32 0x2074205891a868f 0x9521a4c2511046) (w 0x33ec205842308aa 0xa541a4826305aa 0x190c4b2870b1aaa 0x180212ac34712c6))) (q (q (w 0xe6a1a4c01700a2 0x100c67a435b8142 0x3c5b6436388f2 0x1e84120849901fa) (w 0x5c21784310a26 0xca61948310871f 0x15ca1ebcd1d10ad 0x200428c84071162)) (q (w 0xe142a643f5802e 0x101e00b850b0ae6 0x1af402180f3037d 0x267404b41bf8a0e) (w 0x40d857a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,43223046014768577700421649),(2,995415378846400626),(3,3568508561317665567577733999289327619426951190),(4,247724370401951767),(9,846849518089030855946956030024),(11,67),(15,14161666199),(16,544759510679549847462653173908),(18,8006855315719552426126),(26,3689758678595844456477),(27,8671010162719537586375),(29,114363102503057),(30,61964384996721368115658894),(31,8117346603139205382289),(34,7822351841238105399441),(35,819741996754403358),(48,1753174),(53,3758350353),(55,127008090284239),(56,61484056442545548688442607980019204146),(61,282280555275775397087943393303),(65,56826525286097205461726660409856114694),(66,571983612962849842286546903066),(70,100065759060000),(71,18943588250979731433760804757630607382),(72,932347938948333688),(73,824246153520562329),(75,1288047087694594070),(79,65289816399338940839149704),(81,130872972157180921396854798),(82,571983915489844507729067917342),(84,963870386016215063),(93,788217906391629969),(94,118477903405421912725274630),(104,1425454),(105,7932937721842253373555),(107,113261912137782),(108,119309226369078),(109,1441184320109928477),(112,52895744001403356337938458),(114,537328847096122236276697055372),(115,8154420248466060157078),(118,102816619053134),(124,8486344543255389225080),(128,122407096840672632358789126),(130,56826191963904516446953612),(139,102264782405689),(141,1040453024387555530),(142,25942769225122153660669548427196984680334556897306),(143,10671595665),(144,916177787583101432530488442964),(145,108207347285611608764243998),(153,8080646800015688802418),(154,15772377245),(156,1288047087694561294),(157,1288047087694594062),(158,1540279456911474758),(159,8154442783510117376206),(160,986405979695562867),(161,842273745968218226),(162,106393515726244408491163680),(163,1585317651671523360),(164,8080394567646874648726),(170,842273197487636595),(172,986406530055766216),(173,86871888822305),(174,113261912195126),(175,8671005645374336917646),(176,235859405758615),(178,8486322008206566809616),(179,134155586125875),(180,3959660561),(181,1040434328931033134),(183,986405980031377523),(191,14228750536),(197,13578425000093626638381),(198,14905419600110310195234),(201,119311240405195),(202,1058445429979807910),(203,113810057846817),(204,119311441690777),(205,12081004712),(214,10846928735012546469894),(215,10847144907794660253702),(216,1693419988130259031),(217,102816082419832),(221,8670789469293285531807),(222,468422745127247904),(223,708172733763010338040922243103),(224,14832853192),(225,1017931726977564786),(227,69823841746828046554751146),(228,409868250168680467),(230,1585333595462623264),(233,113647624244424871515144248),(234,711647909720096798),(235,968374535870193809),(237,1040455773166624883),(239,66196436616743308373516302),(240,819742003263963166),(241,1585333595127021600),(242,127008761127078),(243,1908873),(249,19949416053143706691321862),(250,1342130966160048171),(251,1342130966965354539),(252,842269349196734606),(253,8486484176836486152307),(254,571992983282041853086264336499),(257,60152252585690010455801581391065767966),(267,12214255649),(268,297137347494716231541116469282),(270,1414162721943052317),(271,98967926169768),(272,120410953392282),(273,8080642294766793973914),(274,544983938725650465),(278,50581293367313),(281,2176968032515577339926),(285,355810211233259546),(286,792729752825872427),(288,47834259308566),(293,25841274978329),(298,1035941176207073312),(300,1441182120080048145),(305,66524144853024),(308,247607957310063223078939590662),(311,16926990787607296603275286),(316,1378133375638200343),(317,282280554095039643588122443794),(318,34456821090472030252523526),(319,52174531574135881641439197620817240110),(320,100617462112370),(321,102816485367922),(322,102816619585650),(324,100067639189619),(325,123616354679162591376637986),(331,12215115830),(332,130872971697813208642543630),(333,1058442131243597990),(335,126034796609696959604080660),(336,8523229028602338467990),(337,55616786528941771532173456),(338,247614607139954375086970241052),(339,8338914727845095194738),(340,103916265455784),(341,7969808679346279465096),(342,121510733004833),(343,120410080518298),(353,34758794277445106273533967),(355,103916131229862),(357,30226540069611199218982946),(358,14832836817),(367,121510733349021),(369,8117274542246364086417),(372,36269877760486248263516184),(373,203417369329699),(374,11812429870),(376,13960339627),(381,247615514018800043643350949922),(382,71952335094390630085134960507564015639),(384,136123914096138964260731154650880610000902),(387,126456119107616),(389,14832697501),(400,66524211839001),(404,102815948423322),(411,1062978720179241074),(412,4026990640),(416,8523328116583991533599),(417,1058472920454709362),(418,981897974370271261),(419,927841584031326240),(420,14351922699557398528015),(421,120410416038030),(423,4766908530817115286564888622915607),(424,972895730301067417),(425,986406528108871734),(426,708163969013839053447290413078),(428,32040223802814887383883816),(429,1040449725315268631),(431,297137346941367964621597106216),(433,856717076402198422209696505882),(435,8523328116040612044942),(438,12027664488512367419398),(439,12027736552154121953286),(440,12027736550504451858438),(445,517973337956999210),(447,963884131993116827),(448,990903529056141345),(452,86871619870750),(453,1441218405239021600),(455,2332729671694228797331117286088726),(457,127008157278374),(458,1049459124130234482),(461,1040449725315334286),(462,986406529921523826),(463,86441553765684210439544854),(464,396360201676382240),(469,1486237360290627659),(470,1486246156383649867),(471,517967839459205205),(472,8523413693229088161951),(474,986402131404865678),(482,1053962173599563979),(484,50032946708506),(489,118210050777247),(491,927789357363478560),(498,517964540790104090),(503,120410617757896),(504,1504246261309063182),(505,1504246261309030414),(506,2028466292051599846406918072688663),(507,1360143716006092842),(509,120410617741466),(515,117269752556261899925921871),(516,120410953375858),(518,16926990841650492131721238),(519,134155586650226),(521,58830449360938),(523,24696946705),(528,14027440272),(529,193520221151264),(532,247615514129579597174357114886),(534,134154512908402),(536,517963990832963606),(538,129208120270962),(539,14942268070955837972498),(540,8634058098081557733406),(543,118211795902578),(544,120410819158130),(545,15705333875),(547,117661972979827),(548,119860996235379),(549,977399330801049742),(552,8523382166934332694682),(555,1277980),(556,118211795632242),(558,7890704121567751854611087714009160),(560,120410080534685),(562,8080520683831348682867),(563,1058472920589369458),(564,455616341948776372432534634632),(567,247616118703174372530829410332),(569,121510732693532),(573,102816418226335),(574,1540279456911474710),(575,1540279456911376406),(576,1540278906820018198),(578,842273747646120104),(579,8523238036351483216022),(592,4462667441652123926058495919726737),(594,123314123359377918959812633),(596,1630431714076123171),(598,2434136767347830231678982132613144),(601,14564376781),(602,986406526230118514),(603,986399382491603098),(605,871610736320549318882520326214),(606,66526359519264),(608,111829881506892948152139803),(610,193520221159456),(611,10200817688),(612,1558295504352788506),(613,6937391256114866212516770131591240),(614,121510196109427),(616,102816619495578),(628,69823546729544850863652978),(630,19109680905700217568058613775313666079),(633,1855549572299227168),(634,10604183585),(635,284756435538732513787516280861),(636,1585317652208025617),(637,1360145915297783822),(638,4239479217460481894408915371786376),(639,827014676889565655717609332750),(640,968361341327909006),(641,409860003831472142),(642,36573806464478870050832398),(643,10551929453568162258958),(644,355810211233259542),(646,61146942240142593863819813062277922882),(648,284756435391235138336973930502),(649,17594266599438),(650,14508844000472858901004302),(651,2066251526631850164238),(652,6174736416),(653,126458200187035),(656,194620672491619),(657,194621209362531),(658,194621209395299),(659,124808731189362),(660,15705358563),(661,15436898419),(662,134705409843314),(668,102816619495583),(669,116562259992721),(670,14698496157),(671,129207784661199),(673,34760639186070445586989094),(675,10201727009),(678,481935193277063238),(680,767579045237236939775961128998),(690,94904624852840169098043423),(691,13208413748962376736809),(694,747786514412194790885234630746),(697,14315123812294747291714),(698,1067469673812541582),(699,1017933926738837618),(700,6369256027704488171994453201109019),(705,193519952330769),(707,71032730740451889146880014),(714,32947139713123221101887532),(717,193138595101796551330933891078),(726,1666451723256750181),(727,55497419007054343473973257905663180870),(728,123617129618055172626784290),(730,66499000275189672045895722),(734,16443416690),(735,134704066871402),(736,16443400371),(737,986406529451376754),(738,10551803340134145040406),(739,1058448729051447410),(741,1017933376915914866),(746,1675403390463148084),(747,112443752355270242096021554),(748,8043753311868605218931),(749,66526292402208),(750,986391685037965471),(758,1693419987324821559),(759,3691380761),(760,30790016974870),(761,13429720619805338624043),(764,66528238829624),(767,6174662688),(768,1751936541212688390),(769,36573843362457421347078166),(770,1769950939722170374),(771,14315123789751604543522),(772,124259244089458),(773,1823994135250616326),(774,175925618925600),(775,1842008533760098310),(776,15089887040847405711394),(777,3449143),(778,8523382166934332252302),(779,6174670880),(780,3547451),(781,118207567044679),(783,1058472920723611762),(784,10604478497),(786,3186959),(788,175925887434799),(789,3318031),(791,60149335686491133622616095),(794,269898132273184108093777444898),(795,103366643867762),(796,463901001343385614),(797,134155183431741),(798,3514649),(799,3514653),(800,123615100291544634567647238),(801,428),(802,1058466322848104590),(804,886412824941440133422039556126),(805,124807254859944),(806,409860003831472150),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,14499591248083033849922),(811,3187043),(813,3186983),(816,11031603344631304355874),(818,819742001720664094),(825,98967926202513),(826,4026990623),(829,3187015),(832,409871548636438542),(833,118211393167510),(835,3547447),(836,126454441230369),(837,3383611),(839,120410416078998),(841,13208332681418425950255),(842,247606446115881701997610811420),(843,66526292598816),(844,127008761389254),(849,3547457),(850,3219787),(851,129206576603295),(853,3318087),(854,3318091),(855,14942313105852063088706),(856,15052993570294320398402),(857,3318099),(859,927820696128839695),(860,15052930516600733884422),(861,3187019),(862,10551929453568162258970),(864,396364600662482975),(866,11806970149549589790752),(868,3948067152569081397327),(869,3481935),(870,3514703),(872,3187027),(873,963872580207853600),(875,1504258906229694538),(876,4219253764885110406635521900691482),(877,129207784661167),(879,3514711),(880,968376736504078450),(881,1058472919582457970),(885,3514715),(886,1630361895557636173),(887,8523413677836462268531),(889,963870386419859479),(891,11806758476523107713056),(893,420),(894,1441184320109936669),(896,269902968788146322503121567778),(897,549957784193497929607120731413282958934050),(899,113260301525022),(901,424),(905,14315123789751940145186),(906,3383659),(907,3416427),(908,129206509478058),(909,3481963),(910,126458401571015),(913,1058473471284658290),(915,113260301500449),(917,990912328974811250),(919,968391028410359922),(920,122407096840658888262115334),(922,2213875027614258954266),(923,3416435),(924,3449203),(925,120410617389210),(930,486432744248049696),(933,573055446647536724749984978595671617896482),(936,968370137823649937),(937,3367548648892260790728930442054176270729756678),(938,7896026206101379940494),(939,15839617250),(940,129207382007967),(941,827042477460455760500823244872),(942,8296332496021207130562548075782162),(943,118208171581473),(944,32438948806682),(945,824246703410585742),(950,12618090910408166268998),(955,66196141802109452939427862),(961,120408268603551),(965,1884343),(966,120410416423054),(971,102814941667361),(976,17594266632214),(977,1062978720179503218),(992,8523377665534265466995),(995,289712427268387664956875931682),(1003,1035941726299537583),(1006,986407080079966322),(1008,1058470167984726170),(1012,11745411121),(1017,8486340044054076768371),(1019,932333094467453073),(1022,1504253408134668358),(1024,5906235424),(1025,113260167397464),(1026,837770147146154099),(1027,517972787932479526),(1028,1441251946517626912),(1029,96217939026073),(1030,63779392733266),(1034,7932820615056996901009),(1040,842273197621723251),(1044,963872582959571002),(1050,1099002568590942322),(1058,1099002566443196530),(1066,842274297670320242),(1068,856711332602670283501880361034),(1073,1017928976990388338),(1079,120410953048178),(1085,1058472918307479666),(1090,9039972078437486870642),(1092,1099007517198532722),(1094,6863017558368448749683),(1096,127243907139973097386860582),(1097,95667175751712),(1099,1504246261309063238),(1100,183623744045126),(1101,113259361976353),(1102,32438814507037),(1103,196819561537571),(1105,12765628834200219279389),(1106,113813011112078),(1107,9664659505),(1108,69823841881953629843873951),(1109,128652524994593),(1110,1360112928807968785),(1111,3449209),(1112,14351864157160289329175),(1113,3383583),(1115,24181431311148993462222862),(1116,986407080079573106),(1117,282280554095039643588122443799),(1118,4026925088),(1119,1058459725644046478),(1121,10552519497145815859222),(1122,119857371365409),(1123,86441553801713007995387935),(1124,481918149437308975),(1125,4464575984981600755744),(1126,8043708259925788049435),(1128,3383599),(1129,128653464518689),(1130,12617969311018801094687),(1131,1058473471284396146),(1132,1040455772025569327),(1134,202317388120143),(1135,26391433527334),(1136,819741997626818590),(1137,10469965857),(1139,104576031409769848825667615),(1140,3394610784961363705887),(1141,8338910223695779127410),(1142,463901001410535438),(1143,10201014327),(1144,6174736463),(1145,3246987262537337356310),(1146,3547423),(1148,255041945181199821217651351566),(1149,36573843430029008950460454),(1150,968391028141899890),(1152,86871082934302),(1153,571994494476331470455060152434),(1154,113811198918822),(1155,96722109187342873920225336),(1156,5906227232),(1157,7505070978810781986970028349177906),(1158,3481959),(1159,1040455773166624918),(1160,1058466873409683663),(1161,269902968788123804504984715298),(1162,1058448728514674830),(1163,11142297321521979711530),(1165,66527366348848),(1166,129206509420719),(1167,842273747042017394),(1169,1842027226665984034),(1170,114363101986887),(1174,12618090908207934595091),(1177,1040440377856114857),(1179,11142315338119512449038),(1180,747786512751789650465547075598),(1181,1058466873409724530),(1182,544984488548368416),(1183,252227419736555537),(1184,255045873673483133110347685906),(1185,968374535870169230),(1186,1396182408629731366),(1188,50582836731921),(1189,87421510402081),(1190,102266998014131),(1191,2629947),(1194,3959816221),(1195,968361891486466081),(1198,1058472918575825010),(1199,932341340871843994),(1200,2028404384168196360188290884845583),(1201,4026916896),(1202,3514721),(1203,176477522493472),(1205,10201276503),(1207,517946946456313882),(1209,86322065391674),(1210,1040449725382910154),(1211,36574212364917081419300896),(1212,66527366414392),(1213,1630427866859126826),(1215,3481903),(1216,3039543),(1217,7600896314770914394139),(1218,183623744045070),(1219,14362542169),(1220,3383607),(1221,3209985700644386029599),(1222,8671010163818981802098),(1223,2810167),(1224,1504245711217238030),(1225,3449175),(1226,1292580927314640918),(1227,26599578080260235488083990),(1229,3088727),(1232,109412029908202684592807978),(1233,12215058489),(1235,3547439),(1238,1040432131183337622),(1240,117659958714422),(1241,70730646787462470421659686),(1242,3514655),(1243,113810192195741),(1244,113812004143263),(1246,14315123807345938333762),(1247,66527433523256),(1249,8117414156033902870561),(1250,1058472368484507807),(1251,544984488548237329),(1252,12617998514),(1253,10551893420373096783894),(1254,3394412599637912461326),(1255,102265050841121),(1256,96768768688283),(1258,96217939001494),(1259,100065759068192),(1260,1062978718233223343),(1261,932341340804694166),(1262,70730646877534465519370282),(1264,69521277926230652866912298),(1265,3416411),(1266,968388282987126926),(1268,13960339654),(1269,12322780866295170981919),(1270,1040432130981970062),(1271,1040443126635159694),(1272,2069053383298060412922936460328966),(1273,119860592590929),(1274,119852807954519),(1275,1612355193964904486),(1276,846779546095444138),(1277,103366643802266),(1278,8633787858466026315806),(1279,11437499272096421175334),(1280,116560246309013),(1282,96768432914478),(1283,48384350666774),(1284,96768164479022),(1286,10551893412126692392977),(1287,3481969),(1288,6973711533054328791094),(1289,14295900304),(1290,1058470169864003759),(1291,792727553399988360),(1293,113812741693455),(1294,102816753819802),(1297,87971601793169),(1298,102266795671609),(1299,2170465435547780508135207559380998),(1301,6862832853051513225232),(1302,100066161795102),(1303,11142315338119445266446),(1304,61146921947822517541241761887934545954),(1306,128649974456375),(1308,13208413755560050876454),(1309,1053944579064004651),(1310,8523413693231168676015),(1312,7464223872398003729398358012690466),(1313,1040455773099507878),(1314,7261682063565781206096727329161263),(1315,1035927981598662798),(1316,264946674421302480245042307086),(1317,15772434587),(1319,1193225992035504769351963476334033625973735442),(1320,30226244908197969763115042),(1321,102816485359770),(1322,911194594874894963669297659948),(1324,247615514166396514781188341792),(1325,747785303825726813419417763887),(1326,1245217),(1327,1441278886632980512),(1328,96218408771726),(1329,101717040857255),(1332,102816485294234),(1333,126454307012641),(1334,120407261962382),(1335,8523413693780991590574),(1337,103915594293390),(1338,96218677321870),(1339,11585073225236054728730),(1340,109411771653779054783848495),(1341,121510666354899),(1343,129204361674911),(1344,129207784300717),(1345,986391134678106271),(1346,842269349196808334),(1347,30239925518358),(1348,102264782659642),(1349,85772108242972),(1350,119856968712281),(1351,226504563097632),(1353,120960977551519),(1355,972895730905194646),(1356,120906233092572646318964786),(1357,3449191),(1358,1040449725315760270),(1359,14508844000472858901004305),(1360,1035946125889749142),(1362,12148154512),(1363,411078048925814595148352666896638757109794),(1364,3023159),(1365,927843783725760544),(1366,32039965665507388009103366),(1367,517946396499173398),(1368,1666447868322136114),(1369,1585317101915709472),(1370,134156257820765),(1371,10551803340134145040398),(1372,4243233054552609906714),(1373,11806974655894640771104),(1375,12322906976431257542726),(1377,11142090152090762821673),(1381,1058466322915647686),(1382,118211594494102),(1383,8782530966338077492384473463119886),(1385,12618036865563303231567),(1386,15772377298),(1387,411078048925822023393198867443441444667426),(1388,1058472919918108847),(1389,124807925784691),(1390,71946493676244855658828510660783128590),(1391,129207314407581),(1392,2028466290842674116885172300431366),(1396,14765744338),(1397,113259898961952),(1398,120409073991837),(1399,226505569992736),(1400,1040432681274695830),(1401,1040449725517127830),(1402,13960339611),(1403,767611684168065468537604784168),(1405,129207784661197),(1406,129207784562893),(1407,65893320177534707198853134),(1408,66526628208720),(1410,287),(1411,932332544308986001),(1413,119857237147681),(1414,8117382630836511277089),(1415,986376289995956366),(1416,17044175241230),(1418,68311725110943160459386910),(1420,26296202859679909463449626),(1421,113813011087535),(1422,129206643695786),(1423,1612355193965133894),(1424,66527366406200),(1425,120960977657970),(1427,1585333594590093344),(1428,8486322015906839584791),(1432,8670960620924479029388),(1435,481917599077490714),(1438,10884029392041627942946),(1439,114363102126230),(1442,101167352111254),(1443,517946396431958042),(1444,3506207),(1445,73752592536779443454320793),(1446,202317387915311),(1448,12282355879),(1452,12550774941),(1453,15827824379233628250182),(1454,86871619608606),(1455,12765664862997775466522),(1456,10604380193),(1457,1053908291220725859),(1460,103366643679391),(1461,1414190210337841178),(1463,120402764980251),(1466,7626485626920758319577906935300162),(1469,103367400792108542871592982),(1471,1666456664415027250),(1472,32040223946947669793529928),(1473,1441235451695824951),(1475,129207382007995),(1480,927825094242844729),(1486,6979977264),(1487,129205234262173),(1489,118761684885527),(1492,127558851780647),(1493,13651113095329265180691),(1495,8560329705972183711912),(1498,127558852329543),(1499,8634112154473641828406),(1500,15089887045796214743074),(1501,13577844094016214917191),(1503,65288746528717261354746001),(1504,109411734719749163661615131),(1505,86871888756769),(1506,968388282986971311),(1507,968374537144442910),(1508,193520220766225),(1513,193519952715808),(1514,175925887361056),(1517,87971601817742),(1519,194071050715184),(1521,102816284008621),(1524,129206576603278),(1526,129206576603281),(1527,127006881923171),(1531,7600896314764337471503),(1533,166029410254886),(1535,1414162721406165018),(1536,995409330659524750),(1539,12765628834200420999194),(1542,1657391190574424112),(1543,1657391190574424111),(1545,7018293144695921571928420030791706),(1547,981870490338172944),(1549,13355929156955920621615),(1551,15052993573043837698114),(1552,11812593830),(1553,1585314902959194137),(1555,1058472916629209118),(1556,87971601817615),(1557,846853145309220564801958363154),(1558,7600878300365559554063),(1559,8080367507011749019670),(1563,12322906976431257542670),(1564,129207784308911),(1565,2028436574840827119644608366379039),(1566,1035945575932321934),(1567,11812593819),(1568,127008760987814),(1569,824246703410593945),(1571,128658296356969),(1573,1058472370632253582),(1574,129207784562863),(1575,13355924648408021327914),(1576,1058449279075877039),(1577,968374535332282392),(1581,111613048217770),(1582,1693419988130259000),(1585,120410080764061),(1586,3357573164031870754841),(1588,6899870500373311791134),(1589,11437373171306787553299),(1593,127008761110703),(1594,1040432681274720431),(1596,8523413693231168676009),(1597,202317387923503),(1598,1040418382992457758),(1599,11437499272096421175318),(1600,12987345580990401036320),(1603,927840490828922958),(1604,8486430115490425069607),(1605,8043618172539943247899),(1608,8633913996085943459883),(1609,1058448728514699406),(1612,927827290380279867),(1613,11141234737),(1615,416),(1616,1035927977906790439),(1617,23878056036510077672480790),(1618,199018853261347),(1620,1288061931101593622),(1621,103366643761295),(1622,432),(1624,66524144861216),(1626,32989308665882),(1627,413),(1628,4026990624),(1629,11437526291494759424041),(1632,117570471193471488694116358),(1634,8634004010904221769771),(1635,6493965560761608634401),(1636,503637843795665278203456558679590902759458),(1637,481918149437284378),(1639,122406174417886809864421391),(1640,7870322672225898957079418149060642),(1641,1062978719843836079),(1642,747805852612901954708832616486),(1643,6863017558368784269427),(1645,1040455771018879144),(1646,8043618185727237677083),(1647,3758489632),(1651,11585037196439035723823),(1652,59485062437019639940397353020015870024),(1653,1058472918307430542),(1654,2454441465010640245104871706296354),(1655,8670902060383414247575),(1657,113652751966364216383176756),(1658,936862535235256395),(1661,113257751445536),(1662,100066027577372),(1663,932341340938920081),(1665,247606446115877198397983440924),(1666,113811198918825),(1668,108202661326189092844003375),(1671,13825605713),(1672,8117288054694178029595),(1673,9664659489),(1674,725166959234351120),(1677,8634112156672665083962),(1678,66526292607008),(1679,8486434619096563007647),(1680,123616354679158742280585245),(1682,91277847448039477437923375),(1683,100065222270992),(1684,129758144454826),(1688,65889888668765151050661916),(1689,15052993575241854238749),(1692,30225580672271335360290833),(1693,8043708243427744768027),(1695,206716307021912),(1696,7859263322892843270280),(1698,1035914781082902561),(1699,8043744286519219970071),(1700,1657368647431479341),(1704,11409670193),(1705,584374197137547170308611612812),(1706,3758481440),(1711,7674566196924947480712),(1712,66525822574624),(1714,10470162465),(1716,113261912113209),(1721,539769061058762446553242501160),(1725,856725236208822013031818412063),(1726,108203104088588605979025455),(1727,13872987473606244515896),(1728,1053944575439527979),(1730,10604445729),(1732,113259898937422),(1734,684626316318416912),(1745,129207784521915),(1753,1040455771018895529),(1755,120407261962385),(1757,113810125045910),(1759,13577839586018541125680),(1762,117660227149882),(1763,119854821253149),(1766,129204428857489),(1770,788217356233130129),(1776,12550791325),(1779,102815075917981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a62212c53b17d9 0xfac400443b86f2 0x161411f444f940e 0x19143178aca88db) (w 0x28bc4b088de88f3 0x123e00b870b12fe 0x2dfa0bbc1770175 0x5c513449d884e)) (q (w 0x14be00b860a8987 0x14322b7c0170c1d 0x5c237450d802e 0x161600b86ae88df) (w 0x1ac22e4c0171379 0x5c32a45e7802e 0x180600b86008c17 0x1d72302c0170c09))) (q (q (w 0x5c398460f802e 0x188e00b86408c3b 0x2dd20f9c01703e5 0x5c4a0462d802e) (w 0x18c600b87528c5f 0x22c2319c017199d 0x5c1344641802e 0x191600b8cc084d3)) (q (w 0x34ca2cac0170b29 0x5c27b4655802e 0x9f600b827c89ef 0x25da080c0170201) (w 0x5c01a4659802e 0x198e00b8ace806b 0x293a334c01715b9 0x5c180466b802e)))) (q (q (q (w 0x1e00b80068603 0x12b2337c0171875 0x5c60f44ad802e 0x166e00b859a8cef) (w 0x47233ec01714a1 0x5c69c411d802e 0x129600b84a48d1b 0x13b22b9c0170ae5)) (q (w 0x5c52c44ed802e 0x5e00b808e8d23 0x23e06882470485 0x1e5a354c1311915) (w 0x4fc53d46af821e 0x1ac6105895c827f 0x135a232c4650c6d 0xefc088868f003e))) (q (q (w 0x74410d82e88d1f 0x258c24d829501aa 0x4f45ce85a91aaa 0xd7420182510902) (w 0xac41df840107fa 0x1ca40138061084e 0x188437d8993196e 0xdfc068868f0216)) (q (w 0x2c1455b40d58812 0x1ee43d4868c83a3 0x1f9434642e98ece 0xba40e88771105a) (w 0x1e9c127889c83a3 0x18840e887690f96 0xbe411a41d181a2 0x269c09d82e9867a))))) (q (q (q (q (w 0x190c65689b50d46 0xabe1df82ae85f3 0x3b4021806903a1 0xabc1a5805d07d2) (w 0x9c3c641d18d1e 0x74406a83ef03a2 0x7c3f940d5877e 0x3541df84d703a3)) (q (w 0x135408d878a855f 0x3541df816f022a 0x135408d82ae82df 0x5bc06a83bf0282) (w 0xffc1cc848a8237 0xabe26681c106e6 0x2a7415781d1099d 0x9c0b780d5077e))) (q (q (w 0x179451d41d18236 0x35545ce88df027a 0x190c29f8d510dbe 0x2014310819d0aa6) (w 0xb4068868f0806 0xd7421380610216 0x133c00f87f30802 0xefc06a816f03a2)) (q (w 0x46c57a811b004e 0x74445281c083a3 0x46e1df811b004e 0x14fc4d9889d08ad) (w 0x914123852b033a 0x42c61f862113da 0x2c6c1da835d005a 0x1a3c0b7811b00d2)))) (q (q (q (w 0x291c06ac3bf01aa 0x46e03483bf153a 0x22f419d825d1a4d 0xed20b7ccad0d46) (w 0x46e03483bf0236 0x11a4054896b132d 0x7455282ef03c2 0xd74452853b1786)) (q (w 0x42c079806107fa 0x29d406a8111019a 0x46c58d802d187e 0x281a00ec3bf00d2) (w 0xfbc6a086f312d6 0x284c67f807300c2 0xff41ae88a5003a 0x30fc06a8111019a))) (q (q (w 0xefc034811b1636 0x2dc4ca86bc803b 0x1a400e83b480e7 0x2f243b7401d877e) (w 0xd2c03381968153 0xfe420186168237 0x46c1df84d509b2 0xefc26b843d0446)) (q (w 0x207c20c800283a3 0x25ac3bb40038ede 0x1c741cb809f0de6 0x334030811b08a2) (w 0x7441a5806701aa 0x13bc0e084d708be 0x273204fc3bf09aa 0x1f243b487d9034e)))))) (q (q (q (q (q (w 0xcee05b8512855f 0x240c15780030086 0x344277817d013e 0x19c02e8043003a) (w 0x354030811b0696 0x135426c81d10282 0xabc0684003877e 0x100c4598aee813f)) (q (w 0x2f7a157c4790a0e 0x1dbc054841904a6 0x163c03080d1055e 0xa42c586e3013e) (w 0x109c26a84d90006 0x46c0e8814109ae 0xd2c021805d00ce 0xe1df80d5003a))) (q (q (w 0x14ac2ba84e70e55 0xefc29f858b1896 0x27e0018027005a 0x27c29482a70a35) (w 0x2a606a8003022a 0x104c36185910755 0x3244407856f1836 0x2bc3f18bb7103e)) (q (w 0x46e64f8717016e 0x32443d68bff101d 0x32b430c810b01e6 0x27c06a8003022a) (w 0x201a0e8c01d01a2 0x69c2b785610d72 0x2ae441887e5148a 0x1efc18d896e84a7)))) (q (q (q (w 0x74405682531066 0x2a6c09d800b0236 0x190c37d87a1136a 0x3cc25c83e90152) (w 0x27c00e80d10216 0x2a606a8003022a 0x1b441b5800b1855 0x934030860704d2)) (q (w 0xa4413882150dbe 0x190c31c88df054e 0x69c55c87611996 0x1f6c3ec87cb03e2) (w 0x12e43e487d50f8a 0x42c310411b8a52 0x27c08d80a903a3 0xc07981150222))) (q (q (w 0x27e06a801d01a2 0xb02054c1570f5d 0xb0c054411b84ea 0x42c08a80f31622) (w 0x85c05b801d01a2 0xefc04f8a9d00c2 0x2a606a8003004e 0x11ac073894d0859)) (q (w 0x56c30a844115d2 0x33408a810b1786 0x44406a8027153a 0x27c00183bf02a6) (w 0x147455883ee81cf 0x1bec3ed87390a7e 0x1f2c0abcab904e6 0x34410b80e70152))))) (q (q (q (q (w 0x44408a80f3003a 0xc01383bf114a 0x109c1f740a981aa 0x740ab80d081cf) (w 0x3543e488a501e6 0x4443e58027077e 0x332a0abc003022a 0x1f2c0ab8c7d0636)) (q (w 0x3cc00e80d10f4e 0x27c08881150216 0x39c039401d8006 0x10041ae88a501e6) (w 0x2a74030801d0152 0x27c0018027077e 0x7468e8822803b 0xff403084030152))) (q (q (w 0xc013809f153a 0x134a001c3bf01aa 0x186c4fb401d8812 0x84c0f9407392f2) (w 0x27e1d48c4f0af6 0x2a6127804b0469 0x11d430787fd0ced 0x16cc15e40d58162)) (q (w 0xa7a073c2d90bd6 0xb842e9809504da 0x1814305864f062e 0x1e8204ac1ad0cba) (w 0x1820abccb5056a 0x1804303415b8736 0x84e21a8862835b 0xbfa126c1630f95)))) (q (q (q (w 0x184c30c8c7f0666 0x93e13986fb195a 0x34a2129c54306f5 0x8263ac85f50412) (w 0x2f4c14a838d0431 0x1a6c37a833d067e 0xb74053840c8433 0x9b61508af084d3)) (q (w 0xe2a134c27304d1 0x15ca138ca77129e 0x18fc08e429f8c82 0x146430b8675117a) (w 0x3de07b811d9692 0x10141f883cb0c2d 0x862150c6430d9a 0xabe2d585a90436))) (q (q (w 0x3c1c286010ae5 0x3f425f889707e2 0x2f630280bc81fb 0x19041fa84a30b91) (w 0xb7611d80d08587 0x66a1a5c6631959 0x331c09380190132 0xe402d8153187e)) (q (w 0x1ad21bdc62116c2 0x28415f437f8c0a 0x2ba2039c1a700e6 0x1f741bb83858382) (w 0x9403743ab8812 0xee425b40258736 0xefe0b9877e876b 0x90c12281dd043d))))))) (q (q (q (q (q (q (w 0xf2e29e8620843f 0x14c1398b15150d 0x28406188b7042e 0x77406880ef03e2) (w 0x1dc20182470ce6 0x5fc0cd801b00f2 0xfc46984430332 0x7404c809b0e4e)) (q (w 0x42c1e1802b0772 0x13bc01c83810006 0x2d843108d8502a6 0xe061e583a3049a) (w 0x5260a980c10291 0x5240a98db70a8d 0x20546b241498702 0xe040a9814914ba))) (q (q (w 0xff20a4c3810222 0x54c4ab43818a76 0xf2e24a806e8773 0xee21f7cacd02fd) (w 0x6415443b98ebe 0x2aba074c0eb01d2 0x1122075c96f0666 0xd5c20f42a986ae)) (q (w 0x66a1abc3430892 0x2164197c32f065a 0x2afc1d486c713c6 0x2efc01c835711a6) (w 0x100c0a984270906 0x5244628b610c42 0xe441be835d0e4e 0xd5e1dc8d850186)))) (q (q (q (w 0x52446284030a99 0xfc61dc835d0e4e 0xd0c3ab85531009 0x6641f083f111a6) (w 0x36140618357091a 0xd5e1c8837d0772 0x1232171c09b05c5 0x107c55780a10552)) (q (w 0x234c1268757086a 0x100c1ae82170a9a 0xe441be88c50e4e 0x107a1f8c1490772) (w 0xb6427a440587c2 0xd5c10b840507e2 0x225a1f8c3910772 0x2d1c36687390982))) (q (q (w 0x2c740f486430df6 0x10d413983f10332 0x234c20287570a3a 0xdf41ab82170a9a) (w 0x3614201835d0722 0x1c9c0a488c5049a 0x19cc61043578772 0x234a1c8c26d0372)) (q (w 0x285c021858b186e 0xce400c824700ee 0x1b342fe8315065e 0xb642fc86430b9a) (w 0x2d843108d8502a6 0x24cc19785fc87e3 0x1e2c34c85270a5a 0x124c15483f1042e))))) (q (q (q (q (w 0x125446286210806 0x12bc16684f50326 0x36140cc83e107c6 0xce41238cc68327) (w 0x49c16c8315004e 0x30c06f82170042 0x5240a9819301c6 0x13d41ab87270c42)) (q (w 0x36140cc83e3059a 0x10fc24540df8772 0x117c68880ea81c7 0x54c248848b0142) (w 0x17dc3d1419381c6 0x3444e188d31a8a 0xac02d8027186e 0xe446284030086))) (q (q (w 0x80a154cb610c42 0x9346a2839f17de 0x2c32101c727118a 0x30841228673005a) (w 0x674154820301a2 0x100c27a82d9057e 0x188401c82170e4e 0x1b344da80a116c2)) (q (w 0x1c6c65686870c86 0x12446c283510e16 0x37c245813f0bb2 0x4fe0a483570772) (w 0xe409f809b0325 0x85c1268b610c42 0x36141ab80df06a2 0x7c07440df8772)))) (q (q (q (w 0x173418585fd1696 0x1d1c2d28c5d0b1e 0x28b42af8cb70e52 0x2d840a984f50f16) (w 0x58c3108d850136 0x14ec0cc806f0d12 0x36145b0841b083a 0x37e06f84030772)) (q (w 0x1882074c01f0915 0x2f14068413f8616 0x1e2c10b8a2d00e6 0x1bec3438a9b02c6) (w 0x1a2427a80df195a 0xee46c240738772 0x80e30885e68327 0x159c2db85d10b9e))) (q (q (w 0xd841a8821704e6 0x16442c98b1f06ba 0x2a6c2af889f0a3e 0xea42bd85350df6) (w 0x163c46e42a98a3e 0x157c15488d30eae 0x1ca427a88c50a56 0x327c39b8717196e)) (q (w 0x64c12687270d12 0xaa60a483b900e6 0xcb4015867300f9 0x163c0688d5307ce) (w 0xea44d0857b03e2 0x9340a988d30a3e 0x2d840208727118a 0x165c3ab40418c42)))))) (q (q (q (q (q (w 0x6641858041059b 0x327c38b82a90962 0x52429586210d12 0x64c03980df0772) (w 0xaa61dd8b308083 0x128451682470671 0x132418a80f30f16 0x234c1d488e710b2)) (q (w 0x1bac0a981990552 0xaa65b080390c86 0x774013803f0335 0x3bc04080790556) (w 0xaa4248837d072e 0x37c0a98aa1084e 0x524462824d000a 0x1cc0c980390e4e))) (q (q (w 0xee45b080410c42 0x10c47680d0807f 0x20403c82470ce6 0xaa601c809901ba) (w 0xcb603c8019065d 0xd5e093812f004e 0xfc06182170552 0x54c5b086890072)) (q (w 0x141dc862101be 0x1cc0c980410292 0x1061978020807f 0x188400287c10615) (w 0xee401f806f0292 0x112404d804080e7 0x54c0618bbf091a 0xee45b086210292)))) (q (q (q (w 0x17dc095404180e6 0x1e4015802707ce 0x11240bf848d01ba 0xe406f81530136) (w 0x1cc1dc8b610c42 0x64e01f81490f82 0x84079831512dd 0x10410b8193024e)) (q (w 0xe4126814902a6 0x1cc1dc8b610c42 0x37c0a983568083 0xee45b086210072) (w 0x102c524412780e6 0xa406886e311a6 0x91c33980430056 0x54c06e808100f2))) (q (q (w 0x524462824d01be 0xe401f806f0e4e 0x49c04c804116c2 0x3ba01fc3b90c42) (w 0xcbc00c808103ba 0xe406f8153007e 0xfe1dc862116c2 0x66c0bf82291aa5)) (q (w 0x1e403e80190036 0x26c01f89c3004e 0xe403981270132 0xee40a9862116c2) (w 0x9c072403f81be 0x18840a989c3025e 0x12c406f830b16c2 0xfc5b086210072))))) (q (q (q (q (w 0x29e446940418772 0x4fc1f3858f0b2e 0xe41268c9f0e2e 0x1c9c0688b610c42) (w 0x37c0cb802b00b6 0x12c40bf8149118a 0xee401f8b61095e 0x2d8401c8041065a)) (q (w 0x37c1dc81530c42 0x357a01fc3b91b0a 0xb7c00d839d0056 0x54c086801d0b86) (w 0xfc5b086211b0a 0xe4002812a8037 0xfc0a98109084a 0x18845b0801b0656))) (q (q (w 0x18846c2872f007e 0x1ce19589c28083 0xcc0cb807d800a 0x2d8401c81090036) (w 0x492019c621007e 0x1f2040c0990646 0x77427e809b0a76 0x66c00c8a1700f2)) (q (w 0x20400d81ff0052 0x18840848b610072 0x1f60a9803f1b0a 0x77429d809b09f9) (w 0x6403c8077078a 0x1141b9817e80ef 0x49401e80050136 0x1dc0cd83270256)))) (q (q (q (w 0x20403e80330056 0x6c08480390082 0x18846c2803f02a6 0x2d6401f401b96c2) (w 0xc4401f40338c42 0x1060618bbe807b 0x1884084832b0079 0x318c3e0403d807e)) (q (w 0x85c46f81a70d12 0xfc0a983990082 0x6c5b086211b0a 0x5fc1ef80728037) (w 0x77427e809b0036 0x285c0688079048e 0x7a410280310052 0x2040cd8019007a))) (q (q (w 0x361401f81530212 0xe40198b610c42 0x52a00dc62116c2 0x54c52e80c10d5e) (w 0xd2a00dc03f0036 0x112c249402984a2 0x47c3df40338922 0xf646988ab02da)) (q (w 0xb0a01fc4a70a19 0x32dc37a864d1566 0x3f416187a08083 0x129c30b86cd09ba) (w 0x214c484840b0c86 0x11601e88770fe2 0x1652039c04f0c45 0xa4c2f8407783d6)))))))) (q (q (q (q (q (q (q (w 0x1e62c287410baa 0x1ca42ef85950b49 0x142c25184a7196e 0x27fc2a2852080fb) (w 0x195426e86950242 0x184435985850e0a 0x2e8c2dc4081831a 0x73c040826b057a)) (q (w 0x21dc3f8807d0bd2 0x327c39b8cb70e8e 0x129c24a8cad0d0e 0x85424d88610946) (w 0x2662d185e880fb 0x185c04c85d10595 0x128c3628cb900fa 0x1a6c15888770fe2))) (q (q (w 0x201a03eccb70e8e 0x2b0a007c00d001e 0x45426840998396 0x37e1688cb881bb) (w 0x342072ca8501a1 0x113c289410d9926 0x49618c8ad68243 0x342093c3190679)) (q (w 0x1bdc068412f837e 0x264c073847c827f 0x2d6a073c8af0c26 0x15ca0a4cb4909da) (w 0x1db41c184cb0cf6 0x190c28c88010dbe 0x64e297865e8297 0x6ba0dfc33104fd)))) (q (q (q (w 0xb0416d81938326 0x32b4343827318fe 0x72e3778cda835f 0x7763ef8a2d0979) (w 0x19dc05780b50add 0x7fe0a5838f0792 0x215c44583a90dad 0x200213fc49b13ea)) (q (w 0x60c11c42a9882a 0x33740ff4239830a 0x10bc64f873705d6 0xb6c05b838e85b7) (w 0x327c39b85ad05d6 0x57216dc061085e 0x371455543239362 0xcb635e8c12864f))) (q (q (w 0x2bc2197c49b0cb1 0x1964411434b843e 0x1b221abc81d1032 0x221c445837d8816) (w 0x12ea1cbc85710e2 0x221c2058ad306ca 0x207a1ccc85710e2 0xe762098cdf146a)) (q (w 0x1e121cfc0b70f41 0x26d43ef8857141a 0xfca1dcc6431a3a 0x11d43ef88570d6e) (w 0xee44008d1d0d9a 0xd3c40943b98c86 0x73442b434f816e 0x5c42b43bb8846))))) (q (q (q (q (w 0x2bda00bc7f5110e 0x15bc38243c5967a 0x94411b43df8a4a 0xf8e69f887e87c3) (w 0x9b60dc826d0695 0x1e8409d80a10086 0xb0a1a5c643136a 0x20b441b880f164e)) (q (w 0xb0e32189651566 0xfd41f8c641080d 0x101643f88231116 0xea420dc1c90c01) (w 0x107e40c881f0b92 0x28405b834300c1 0xd6e021835a884b 0x2bc5af82eb1559))) (q (q (w 0xe6c030842f07ca 0x1cdc0508043009a 0x327c32685030dd6 0xc02216c0ff0c86) (w 0x27fc0598319038a 0x193428182711962 0x233442b88131ad2 0x4c442687e7104e)) (q (w 0x182217ccad0d0e 0xd6c28143cb8796 0x34c6c4435b8c9a 0x10f636c83fe81a7) (w 0xcfa034c06906cd 0xd9e0dc86a30fd2 0xffc0ce8043145d 0xde4034443f8ab6)))) (q (q (q (w 0x34407e834a80d3 0x190c6b086170d9a 0x209c41b840b1212 0x1106415882d0fca) (w 0xb74225c0ff0695 0x2844d642dd81fe 0x11461a580d0889f 0x72222fc05b19d5)) (q (w 0x1aec234c1f1075a 0x7fc3038ad7017a 0xb841728319134e 0x32b41e4804d05ce) (w 0xa46aa89630c9a 0x215c22580d104a2 0x150416e884d0fce 0x492225c0ff0562))) (q (q (w 0x8ec228446b85c2 0x11d60dc880488a3 0x2a3406880610186 0x102c4848d611a3a) (w 0x1104225884b10e2 0x17c413582fa8883 0x128c65882c31972 0x209c41b880f144a)) (q (w 0x112e41687e51556 0x96c23cc6410c0d 0x19bc3268319062e 0x1fd44118273196a) (w 0xfd223ec0ff10fe 0x82020c041094e 0x5ec246844908c6 0x177c5d58ae08043)))))) (q (q (q (q (q (w 0xbac2ca88dd0a66 0xd74213854d1132 0x18412b8491091a 0x1ca439b804f0142) (w 0x129c251893d0d9a 0x193430b8d1d092a 0x190c65b8c9f0a06 0xfd623e840b1212)) (q (w 0x1dd412e829f0459 0x2843e0830b0042 0x32640308495094e 0x12f42068795062a) (w 0x9cc13482710bb6 0x1f9c42b88131ad2 0x3fc09883f5109a 0x82116c4410896))) (q (q (w 0x1de426c80a1062a 0x17c465c890700c2 0x97430b8495151a 0x9cc16c85db0d46) (w 0x32b4658840b1212 0x212c4158871102e 0x8b60988441045a 0x9a612e841909e5)) (q (w 0x1e4408b8a89000d 0xe3c0218061004a 0x20b41f485410a26 0x190c4da863d0fca) (w 0x9b2003ccad0d46 0x4dc01480d100c6 0x1f9441680070142 0x20dc65b82690ee2)))) (q (q (q (w 0xe6c0ff8060800f 0x4ec138c0a10086 0x190c4da80070f42 0x1f9441683e90a82) (w 0x12540378dc4800f 0x8b4003882a853f 0x140c138864c800f 0x1fd407f83e90a82)) (q (w 0x61c56b427190fe 0xc642d68b3703e2 0xe6c128842d05c2 0x284068860d17aa) (w 0x1a8c4d387370086 0x327c281864d0696 0xac41f48541195a 0x1bc030418781fe))) (q (q (w 0x12f4185c4950936 0x8b40c38270871f 0x33ac2214187800e 0xda138c1cb00c6) (w 0x35cc4368037889a 0x10540f883ff07fa 0xb9456b8a8f0806 0x35541288d610086)) (q (w 0xc5c13880d10052 0x9a452f87790632 0x32b465b86a3134e 0x1c158822d0a82) (w 0x61c43888670fd6 0x20dc51284bc800f 0x1bc24a835b030f 0x8b41f4854105b6))))) (q (q (q (q (w 0xa7c0c34271800e 0xb641e584bc85b7 0x9c443888170bb6 0x1e0b18007045a) (w 0x8b628180430049 0x16aa020c0410c99 0x34210cc40b0432 0x136c2c2427184da)) (q (w 0x2ee42f3435b831a 0x103621a8c7287eb 0x10b642b82dd106d 0x242430b86cd01f9) (w 0x1f9420584510c86 0x18ca16ec2dd105a 0x63455386ad08d2 0x94417082e50632))) (q (q (w 0x3444d38d5512c6 0x140c1a58cad0792 0x21343f38827119a 0x1504098842d05ba) (w 0xe443bc42dd8562 0x271c03080d10186 0x242468e8d61151a 0xb744f988711096)) (q (w 0x128c14882fa85bb 0xb0c6588cb90be2 0x20dc3f2882d1212 0x10121c8ca25101e) (w 0x10163fa8823084a 0x109c20f88e70089 0x1841a1848d0952 0x11542028b271a3a)))) (q (q (q (w 0x24241e48423092a 0x140c02780ff0816 0x32dc37a864d0142 0x327c38b86430dd6) (w 0x11600382dd0722 0x1ac00580ad0b35 0x209c3f385030c9a 0x11440983471ad2)) (q (w 0xd743fe404585ba 0x28418d84911a62 0x125425384a300c2 0x185c1198cb90d9a) (w 0x20ac32189090bb6 0x205c4f9839185b2 0xb74022884b10e2 0xb7621d806e808b))) (q (q (w 0x10c050826d1475 0x15cc5c0841a880b 0x134208841509b6 0x3440148d610a32) (w 0x1f9441b829f081a 0x106e2b883e9105a 0x18041e4871f0be5 0x21fc3fa8a4115ae)) (q (w 0xc646aa829504a2 0x1ca465689a712c6 0x614182441f996e 0xf8c21e827b0852) (w 0x78c24d8403082a 0x1bd465686190792 0xb9413dccb70e8e 0xd0c03080af083e))))))) (q (q (q (q (q (q (w 0xc64021804d0142 0x258c281864d052a 0x3fc20680d11aaa 0xc1615885410836) (w 0x167429182110af9 0x18b452f86570c22 0x1d1c38b85c90bce 0x104420a84db0d46)) (q (w 0x32dc64f82e105ca 0x12f44008519195a 0x1f9441b829f1066 0x220dc541105a) (w 0x237c04c8319062e 0x297c306856504a2 0x269c30c80d11476 0x222c656834b0d46))) (q (q (w 0x3fc158854110fe 0x266057827a8003 0x10c050839b00c2 0x193417082e50632) (w 0x258c12882f9009a 0x41a580d11aaa 0x1c182841b01fe 0x169a000c0450562)) (q (w 0x35ca13dc5330a6a 0x10541ff83fd006e 0xc6402184030822 0xbe46b082e105ca) (w 0x3446aa896304a2 0x31d201bc871081a 0x90c16886730502 0x2b5a182c06306ce)))) (q (q (q (w 0x3446aa825103e2 0x1de418c8317060a 0x269c1348a5f0ada 0x21b46568cb70d46) (w 0xac40038541006e 0x20ac43387eb008a 0x112000c00110e2 0x193201bc00105b6)) (q (w 0x1c0008823084a 0x31340224305806e 0x12f21b3c007086a 0x22bc0e9441b9362) (w 0x674323826711ae 0x109413788c71632 0x18407f84350836 0xc64021809883a7))) (q (q (w 0x94417c804d0c9a 0xb941b380d112c6 0x1840e982d905c2 0xdc07f830505ba) (w 0x40228007086a 0x28405b815a800f 0x208c281864d0086 0x12f411689a28133)) (q (w 0x19aa0adc06f092a 0x105405785e70516 0x347432683c909b6 0x20643f1881f11d2) (w 0x3fc16c82e105ca 0x106c05b864c815f 0x2640ad8061015e 0xdc0038001008a))))) (q (q (q (q (w 0xde2ed8060800f 0x351c3bc80630735 0x8cc03580d10142 0x21c440b82d904c6) (w 0x11400080071056 0x32416381048003 0x9b4339802d0072 0x1e0dc824313da)) (q (w 0xcda000c1630001 0x2fec0cd81e90b32 0x11643d819d036e 0x2642031c063000d) (w 0x1144024894916de 0x190c36688270ee2 0x26629786668093 0x197c381898115ed))) (q (q (w 0x41622f80d08193 0x102c41b80491ac2 0x22c21b4049904e 0xa442dc82bd0192) (w 0x165446e85df0102 0x1a1c39b825704b6 0x32e425384a30e52 0x327c30b8d1d1962)) (q (w 0x98c0c38cb7195a 0x102c41b87e5105a 0x15040248a25101e 0x209c2b880010972) (w 0x20639482188093 0x1fd42a08319196e 0x11bc07a8b6a8193 0xe3422a83d50b2a)))) (q (q (q (w 0x25942d5842317a6 0x1a7c350868b141e 0x32452f87450d36 0x102c43f85710972) (w 0x3446e687848193 0x324123825104ba 0x6e423684d48193 0x136407982470396)) (q (w 0x185c228893d01a2 0x32420589091ac2 0x32e2064c0490002 0x1cdc0df8cc9062e) (w 0x94412b825b0c32 0x9cc3378cad193e 0x56e43f87f51046 0x1ad42da87e30c9d))) (q (q (w 0x1ff4027837106b2 0x36c18b846f0542 0x14cc2f285df1972 0x95c12d859511ba) (w 0x136434d87290d9a 0x347425384a3127a 0x358430b8cb70c86 0x3240ad840b1212)) (q (w 0x42b884b90a82 0x34c03040c98092 0x652069c8570936 0x12f41688cd7111a) (w 0x34e42b81b901a6 0x1e8404585cf1755 0x184432286010bce 0x13418c87370c0e)))))) (q (q (q (q (q (w 0xb841728411082a 0x35840148963193e 0x4d43d9415b9aaa 0x656139868b043a) (w 0x16ec213810b09a5 0x148457b867f0e6e 0x181c27786570cb6 0x95c12d83171932)) (q (w 0x65434d833f0716 0x34c4098d6904e6 0x1f9c42b815b01a2 0x15c42a080c9109a) (w 0x3582024c0490002 0x72c06840c98816 0xc5c12d83c481a7 0x1b3c4c241958632))) (q (q (w 0x9442c386630746 0x14c43f87f50816 0x86630484e883a7 0x119c10c869700c1) (w 0x74c000843515f6 0x12421a840d01a2 0x96c02783008433 0x8b6337851304ae)) (q (w 0x20634d81270101 0x10d40e986db01a1 0x49c24d8120824f 0x421a82a700c2) (w 0x8641538061069e 0x48602484350002 0xe52093c0f30e69 0x15dc16288d71496)))) (q (q (q (w 0x32620e9c4350686 0x1144c64219826a 0x297c34d88d1008b 0x74c20680d10432) (w 0x1240908001104e 0x204c153803683a7 0x10d4090885703a6 0x400180010092)) (q (w 0x12616c8232806f 0x13e07d804f035d 0x3ee1ba841d07f1 0x4c431081350001) (w 0x17fc4134037806e 0x260c64c811c8243 0x108c42687e70f66 0x4840988cb70dea))) (q (q (w 0x13c3d6411d89b2 0xd5417587c30f66 0x109c65487a10a26 0x26d4248848b0142) (w 0x13e37d87390c86 0xab400084ef0239 0x56208ec0010262 0x42e08584d3076a)) (q (w 0x208c3e182730439 0x10141814135906e 0x22cc3458ab70b8a 0x3d418d8a5f0d36) (w 0x234411a4159906e 0x28ec02982510102 0x3443fa8857106e 0x3260648826835f))))) (q (q (q (q (w 0x74e029825105f1 0x74c42687e702b5 0x3440d780c902b7 0xdc22185410396) (w 0x12441bb810a8193 0x125405080b700c2 0x208c67d8135045a 0x21fc3fa8857106e)) (q (w 0x248a085ccad0c32 0x4aa0e5c655063a 0x1ebc0bd89730072 0xe2c3b883150396) (w 0x2c9c64082691962 0x1f94413880f0242 0x1bd434d84b9105a 0xb46a84039996e))) (q (q (w 0xfcc1d1804309aa 0x1504027835d1132 0x125420586430d9a 0x2eec3fe404f9212) (w 0x14d446e412b87aa 0x46423741cb8a66 0x108c22a84b9009e 0x1ca40e589090dea)) (q (w 0x13cc030812b196e 0x108c484840b0936 0x1bd42218001164e 0x190c3668cb70e52) (w 0x9cc0ca404f806e 0x204c1a38675067e 0x13c42687e71ad2 0x1bec3098cb70d36)))) (q (q (q (w 0x6541c5404f8a82 0x42c02780388257 0x58c08e80010192 0xd74215813c8073) (w 0x10541f183ff08de 0x73424d8a8f0806 0x32dc3a386f51a3a 0xe2027c6430dbe)) (q (w 0x2f0201cc0010006 0x1c5426a8a5f0746 0x1bfc37a80f30d46 0x11ba042cbd3010a) (w 0x327c30b87170dda 0x1840428499092e 0x31cc277851d1646 0x6bc0ac840b0f86))) (q (q (w 0x425c854110ae 0x4c427a887f0072 0xc01b888b106e 0x55c06d40858002) (w 0x32dc34d80f50636 0x2dc45c80608193 0x33ec11684950142 0x21fc01c800110ae)) (q (w 0x20dc09884f50fea 0x72042c0851046 0x14643d084d901e6 0x4001808481b7) (w 0x34443789ec810b 0x10240ef804317ee 0x102c36988270262 0x42e0008039104e))))))))) (q (q (q (q (q (q (q (q (w 0x704273839309d1 0x4762048ae909d6 0x134c6178527089d 0x14641a584d901e6) (w 0x31cc08e80610936 0x102c0ef411d8372 0x94439a415780a6 0x214c4c18c9903e2)) (q (w 0x2ba20abc13102ae 0x10240ab840909de 0x258c2358d5482af 0x214c4d381f104a2) (w 0x1a5c656884d0fce 0x474068815700c2 0xac401b80010a82 0x58c08580850072))) (q (q (w 0x12605b80488217 0x1b4c0c384950755 0xe400088270816 0x125425e411d8216) (w 0xb6411980a11172 0x124191415786a6 0x408e815700c2 0x58c08580850072)) (q (w 0x1e840798c2e8073 0x2160c18bfa8093 0x600080030071 0x1e8201cc49b0091) (w 0x15ba024c51300e6 0x1ce02480b3015a 0x36a085c4d915d1 0x102424a84930142)))) (q (q (q (w 0xa206dc06f06f2 0x21fc3fa885700a6 0x8e43228712823b 0x209a0abc13b05d2) (w 0x27720acc82b1af6 0x1ee4020419593c2 0x32464c81850f6e 0x56409a8a77168e)) (q (w 0x190c37582b10d52 0x340a09accad0c32 0x26842b385f1041e 0x346c1618cb10716) (w 0x20dc4198a251062 0x20ac41687e5104e 0x2a6c65b869b0562 0x464f87170df6))) (q (q (w 0x212a09ac1350232 0x19540a34159885e 0xc740c686110b0a 0x6be11e80d0828f) (w 0x3cc07a847309a9 0x74e13b80bc8383 0x35fc25185d105f5 0x28940c38cb10716)) (q (w 0x1d1c18381df901e 0x20dc4158cb70d36 0x83e000882d0fca 0x143210cc78b1045) (w 0x108c59384a30816 0x2074409881902ba 0x1ca437a82190f16 0x215a10ec001196e))))) (q (q (q (q (w 0x181a121c87108fa 0x4c446686450396 0x2d1c021823c84db 0x440e2826d0276) (w 0xc5c18c819d0306 0xe2c4a282470466 0x3441218cb105b2 0x874158827304aa)) (q (w 0x26d465b87290d36 0x437d86130c86 0xbf430681f4843b 0xc6429786010cce) (w 0x208c5a3896f015a 0x3fc281800b0f16 0x21fc3fa88711186 0x32dc34d8cad0262))) (q (q (w 0xeb20fac643136a 0x15c0e486270d4a 0xc64676423d8b36 0x258c6aa8c0f062e) (w 0xf24134800b047a 0x205c66e85030c9a 0x1ca440e88190fc6 0x181a11ec001196e)) (q (w 0x9b607f864510ce 0x2d1c021822f035d 0x440e2826d0276 0xc5c18c819d0306) (w 0xe2c4a282470466 0x8f41398cb105b2 0x32dc34d81f50f16 0x1bec3098643136a)))) (q (q (q (w 0x15c410e83e90002 0xc5c23c4011841e 0x6fc12b825b1972 0x1e2c411866f045a) (w 0x1fd443f8857023a 0x4766568619106e 0x7040f48b470431 0x20dc08e83bd0b1a)) (q (w 0xfa08ec5710a56 0x242401fc7290946 0x102c4168cb70242 0x4408e8571104e) (w 0x14ac29f80011062 0x27c20d7c0010022 0x95c12d80b3062e 0x32c4116838b128a))) (q (q (w 0x21cc3f7881d04e6 0x184c65b869b10a2 0x128c28641f58df6 0x102c4848423164e) (w 0x19f4286420f8396 0xc5c25184a70596 0x35a4658838b097a 0x227c107884d1026)) (q (w 0x56c3c581f50abe 0x1a6c008811d0ae2 0x2a6c65b87290dea 0xc00081af0df6) (w 0x43c540118022 0x56e1218836823b 0x4d60088135101d 0x179c04a86410091)))))) (q (q (q (q (q (w 0x152437683690b92 0x147c0c1825704b6 0x28e449e84a30abe 0x102c484842303ea) (w 0x2c9c09a821d0396 0x47412a815902b6 0x2a6c65b87290dea 0x464f87170df6)) (q (w 0x20dc0ef882a8093 0x1d1c34d882d0fca 0x9641804135996e 0x2ae45a381ef0b36) (w 0x3fc28180b3015a 0x21c444588c31046 0x1a6c098887f0fea 0x56632189b5196e))) (q (q (w 0x10041d181c90b35 0x56e02183e90456 0x159405782e703a5 0xd740ad80d11aaa) (w 0x2bfc3268b1f001e 0x20743f18817176e 0x1bec54d8131103e 0x5641348cad0c32)) (q (w 0x1241f4811d026a 0x2be0008011196e 0x2b4136859b0275 0x96c18b81830166) (w 0xe2c4a282bd04ae 0x9cc65882d904c6 0x4d40ac8269015e 0x1a6c02483e9023a)))) (q (q (q (w 0x184c32189b5196e 0x12600080110df6 0x128c12b814708dd 0x1bb4658838b0ace) (w 0x4844078aab164e 0x20cc4188d1b104e 0x1a6c41687e5106e 0x1bec54d8cb70dea)) (q (w 0x139403986f0815f 0x108c22a80c90dda 0x215c67d88230a3e 0x1bd43fa88871116) (w 0x5404a4073996e 0x2c7c376825704b6 0x2c9c2058423173a 0x204c40c8bb71472))) (q (q (w 0x1c5c65b86f5103e 0x1bec54d855f113e 0x1f428f8070802b 0x12f403080a1092a) (w 0x9cc16c85db057a 0x1cc0fa855f002a 0x184c08e8255015e 0x1c5c37d87391536)) (q (w 0x12e40008011193e 0x98c09540118092 0x20741398cb105b2 0x32dc34d88730fde) (w 0x4200ac6fb0c26 0x123a008c0490006 0x86c38040498c5e 0xb941988c0d0b56))))) (q (q (q (q (w 0x108a039c55f05c2 0xbea03ec40b01fa 0x32c41c58d7f053a 0x128c3c5880f144a) (w 0x20dc3f2882d0cb2 0x1d1c34d882b1062 0x2560008011196e 0x2cc13681a31289)) (q (w 0x8cc10a831705ee 0x1fac65882d90716 0x184c65b869b01fe 0x1e2c66e40af8df6) (w 0x3fc438886b015e 0x209a04ac001012a 0x88426c82230846 0x12546e2801d0fba))) (q (q (w 0x1bd441b882d0cb2 0x440008831196e 0x1b5c0018856815f 0x18432186cd0746) (w 0x7043e184ef003a 0x3f607a80f3110e 0x108c24a81330f65 0x1cec1fd84d90a32)) (q (w 0x32dc37a8409003a 0x3445a28356803b 0x17e416882e102ae 0x4f41c1846f08b6) (w 0x2dc05a84d3084e 0x13641e780a1026e 0x34740e683e3185e 0x12e400e80610936)))) (q (q (q (w 0x1d1c37a869b01ea 0x190c36f89b5196e 0x2bc07e8cad134e 0x4008809501e6) (w 0x25606b81e2803b 0x96c12b829d0f8d 0x32c465c89791afe 0x1d1c3c5880f144a)) (q (w 0x1f944168011196e 0x2be0008831106e 0x2d629d89e502fd 0x183407ac8910d39) (w 0x18443a18cf281fb 0x96c12b830081ff 0xad403541218cde 0x22fc0f487850ec2))) (q (q (w 0xcc1b9817f0e32 0x190417e412b8142 0x1ae3d08cad00d6 0x4ce3fa822b0b35) (w 0x4cc0688a3b07ed 0x48442b812b00d6 0x1f0c3d280610e5e 0x2dc05680b30086)) (q (w 0x140c0648c65134e 0x1e2c4118cad0f42 0x21fc3fa888710e2 0x2bc00e80110002) (w 0xc64044804880d7 0x7c46658b37062e 0x2144429884d0fce 0x204a024c7a10476))))))) (q (q (q (q (q (q (w 0x48640b881f180e 0x214442687e700e5 0x1a6c11d8bd50c1a 0x87a095ccb70e52) (w 0xb3a099cb4516a2 0x3445a881330502 0x2842b8812b0267 0x26d409d80430f42)) (q (w 0x124099412b8c86 0x28409d80430256 0x432187a1136a 0x74057806b0022) (w 0x2074020886a8093 0x1bd410781cb0fde 0xfd2020ccb70e52 0x32e466f84a3094e))) (q (q (w 0x21343f386590792 0x104428884b1ad2 0x239c20583908083 0xc02095c6430dd6) (w 0x4ac42687e704b6 0x484658838b042a 0x32dc34d8863084e 0x26d409d800b0dd6)) (q (w 0x15c429487a10c86 0x4400080490082 0x10600e80af00d6 0x2d2024c2e51175) (w 0x29c45f879f11fa 0x2d6050881d0efe 0x2c7c28e8afd0385 0xd741b98269016a)))) (q (q (q (w 0x1bec54d8cb70066 0x190c4da813b0086 0x354a05ac7a10142 0xf6c1ee83d902f6) (w 0xe043de879f062a 0x324053838b0a76 0x32dc34d881d0efe 0x182c31380568257)) (q (w 0x14c432c84a3094e 0xd741e3812b163e 0x8ac341803302fe 0x10c37d8a9b07d2) (w 0x32dc13480a10016 0xc6402487608067 0x32446aa8819062e 0xcc068826312c6))) (q (q (w 0x4405a85290c12 0x1e8402080af00d6 0x47432189b50276 0xd5a019c01d0002) (w 0xcc03086bd0936 0x26d400e806b0022 0xce000811d0c86 0x18445c849512f1)) (q (w 0x20c44078a25016e 0x2840088001106e 0xfbc1db85288083 0x1cbc20482a70e56) (w 0x1f0c03087a509de 0x208c06480b7014e 0x2b341c240498142 0x206419740578812))))) (q (q (q (q (w 0x15c03086bd1652 0xcc09880410092 0x190c4da80a10022 0x74000811d0f42) (w 0x108c26c893a8023 0x66454b817e803b 0x242401f86168067 0x2dec438403f996e)) (q (w 0xf3c2864041910e 0x127c1124049869a 0x4202bc01b00c2 0xd8c580401182c6) (w 0x269c11c866280d7 0x2be12d833e814f 0x2ba05ac40b104d 0xda44f540af85aa))) (q (q (w 0x102408584228193 0x1ca415788bc8217 0x286c400411d996e 0x119a095c3410a26) (w 0x12430b41338966 0x6241ef40498822 0x51e25382a8826f 0x2cc056837f06d9)) (q (w 0x9ac2614157816e 0x144c160804d04ea 0x9f20acc6fb0c26 0xdac261415b851e) (w 0x158c13a826b04a6 0x69c52282c11366 0x20cc4078831105a 0x5ee37d8a9b0c26)))) (q (q (q (w 0x134160815b057d 0x1ca4024415b834e 0x3a40194049996e 0xce0bf83730332) (w 0x4e2074cafd0c12 0x23d4343809702b6 0x1543028626812f 0x21c0c4c00b0273)) (q (w 0x14640e683ca8347 0x218a0d7c64312ca 0xb468f41c1803e 0x1d44687402d92be) (w 0x16ba0e1caeb0c2e 0x102c21183650396 0x1f820e4c499092e 0x2a2455541d39496))) (q (q (w 0x4441e1814083bf 0x109c5bf8a4a8223 0x5061e184cf09aa 0x137426d814719d1) (w 0x212c42b851f0abe 0x1bec54d8851109a 0x101c33d875a83df 0x190c36687d30872)) (q (w 0x2c8c03041f58faa 0x1f7c30b8d1d09b2 0x1bec39c8140842b 0x506383861709b2) (w 0x9cc63f80a100e1 0x2a6c656868713fa 0x103a038c6fb0e72 0x81c0684219850e)))))) (q (q (q (q (q (w 0x87611f80d0840f 0x34210fc24501a1 0x6e40684205840a 0x19603280d08373) (w 0x34202fc05f01a1 0x6d4068405b80b6 0x88613080d0836b 0x342111c25f01a1)) (q (w 0x29fc068422594e6 0x8ce53a80d0845b 0x34211cc22b175d 0x291c068423d93b2) (w 0x90e41080d0847f 0x342122c22b14dd 0x2744068425393f2 0x97e48a80d084b3))) (q (q (w 0x342130c9fb01a1 0x27b4068426d93b6 0x9de5f180d084df 0x34213ecc7301a1) (w 0x341406842819872 0x7e60fc80d0850f 0x342145c22b1271 0x2ec068428f93aa)) (q (w 0xa4650a80d08177 0x342150ca8101a1 0x7f406842a988f6 0xab64af80d083fb) (w 0x342157ccd301a1 0x1d4406842b598a2 0xb166ea80d08587 0x342163ccef01a1)))) (q (q (q (w 0x2b6406842dd98d2 0xbae48280d085d3 0x224a14dc29b01a1 0x347c068422b8456) (w 0xbe651e80d085ef 0x34217dc7d701a1 0x3e406841c7838e 0x6ce0d980d081f3)) (q (w 0x342048c09101a1 0x29406842fd9bc2 0xc065a880d0814b 0x342181c3b101a1) (w 0x38406843059016 0xc1e48e80d081c3 0x34218ec9c501a1 0x2984068434187a6))) (q (q (w 0x57e0af80d08697 0x3420bbc17701a1 0xdec06842098412 0x70e0e180d0869b) (w 0x3421a7c47501a1 0xb4068435593de 0x1a603480d0805b 0x3421acc78301a1)) (q (w 0x1c068406380c6 0x34600d8060800f 0x24421b1c0671895 0xb7a1b3c53f093a) (w 0x3ee1b383bd01f6 0x161412b829d0319 0x2bc2f4838b0092 0x34425184a7067e))))) (q (q (q (q (w 0x2c844bc869b0e8e 0x157c3ea87c5196e 0x1f7c3ec82b1145a 0xfa024c5710022) (w 0x282201fcb2101a2 0x25140ce81a700ce 0x32c400a8687048e 0x4d413982b1195a)) (q (w 0x20c209ac0490562 0x2d7c6df42df9642 0x16242c6858f0746 0x2d1c53b81e9066a) (w 0x1864050894b01e6 0x32b42f887290dd6 0xb642958cb70c86 0xb7c19fc27301a2))) (q (q (w 0xc16c813501a2 0x67404741358092 0x32b434389ff19be 0xd9e0ba89b6811f) (w 0xda6033808f11de 0x162402a858f082d 0x334400581e90c4a 0x69c47689170582)) (q (w 0xfa41b482510c1a 0x32dc394869b04e6 0xdb66568687134e 0x1f0c1b6836714b9) (w 0x21fc4388887006a 0xc09a88370fea 0x4d629580490022 0x20c405a803f104d)))) (q (q (q (w 0xc7201fc2d9105a 0x4421b6c2b104aa 0xdb2088c36d0036 0x15c401f8111067e) (w 0x1e1201fc1350092 0x337c047825d00be 0xc642b085948223 0x6fc45e8b9d0b52)) (q (w 0x33ec30b84550222 0x21fc2b882b104aa 0x1ca442b840b110e 0xcfe6568619196e) (w 0xe9433b80b10c1d 0x118443883990082 0x238c36b83650746 0x1b3436f833f01a2))) (q (q (w 0x32dc20586430dea 0x1fd443f8857110e 0x12409a803f106e 0x1061618770807f) (w 0x1841348a8904c6 0xb7c65b897901a2 0xac451288371062 0x124158831c826b)) (q (w 0xac451280fc85bf 0x3f60d388370abe 0x283c1ff84030b55 0x28ac47d874d06ba) (w 0x3440b988290bda 0x69c12880fd0036 0x20dc512855f05be 0xfc00882b11062)))))))) (q (q (q (q (q (w 0xc5c07f40fd87d2 0x32e43a3825b04ae 0x3fe16c8cb71962 0x4a12dc26305bd) (w 0x1cfc35a85d508a6 0xc5c009c6530c9e 0x18a43f7831d8632 0x126c59085690ad6)) (q (w 0x6c1b1433f8a66 0x96e024825b06c7 0x2c2f9841700a9 0x194416086250e42) (w 0x1a1c18c82f519a2 0xb4c3948a8f134e 0x258c47688df05aa 0x9446aa8cb7195a))) (q (q (w 0x21fc3fa83e90022 0x221c16f8ca106c6 0x12415880fd04b6 0x96e18d845681fb) (w 0xac416f80fd04a9 0x23c422d859486c7 0x18a419f8319169a 0x1a6c394849b0ad2)) (q (w 0x32dc4df85f90dbe 0x126c16c81350c86 0xb7c1b180d10092 0x952024c571007e) (w 0x4dc68443638562 0x1bec3438a9b18d6 0x34447c8051195a 0x3284205825106c6)))) (q (q (q (w 0x12441b8857110e 0x15c415880fd05be 0x23f4019403f807e 0x3f60ce821e8093) (w 0x4de15d85cd02cd 0x28405582c50f21 0x28243b8819d057e 0x1a1c66f824704ba)) (q (w 0x6fc04040ab995a 0x14dc29885b682cf 0x7dc0448098858b 0xafc00581850422) (w 0x23b448b89ff0576 0x67c6644099834e 0x9cc18c89ff062e 0x18a404c88310fde))) (q (q (w 0x26431441f784a2 0x17c3b8409984a2 0x2ae66f80ab04ba 0x31ac160800b0c01) (w 0x332430381a711da 0xb4c17f818503d6 0x9440fb833305aa 0x7de13982c501a2)) (q (w 0x5da16fc427099d 0x273c0b987710206 0x38607980e082ef 0x7721b1c0a11295) (w 0xc1a1b6c7df0936 0x126c0a5430786f2 0x6fc4aa8cfc86e3 0x1ce42d68369011e))))) (q (q (q (q (w 0x15c465686fb0c32 0x21c20dfc0670562 0x6fc1b643698bb6 0xdc16d800300c2) (w 0xfc18382b1007e 0xc9c4e38040837f 0x2d441b818703be 0x77e01b87cb016b)) (q (w 0x1e9c26c81410041 0x185c24a83890142 0x7542f883150636 0x1994470870703ba) (w 0xfc01b82b10fbe 0x9746c6402184e6 0xc144d189d70222 0x343c08f82b11002))) (q (q (w 0x5a422b4141823e 0x5a66878617182e 0x17c16189a3011d 0x84104814102d2) (w 0xfc0df82b103be 0x1fd40b381108043 0x15042b883d71a3a 0x32b430c8cb706da)) (q (w 0x9cc37d8739058a 0xdc15881bf03be 0x6fc6878111807e 0x142c16c8cfa8283) (w 0x17c1dd808f0222 0xdb465b81410dea 0xdc0df82b103be 0x860108061007e)))) (q (q (q (w 0xc5c0e281830789 0x32e466f89ff0632 0x1ce41628cad0d0e 0x1542047c2730df6) (w 0x2e4058856b0326 0x32b42f889bf0d0e 0x1504088c49b04e6 0x1f7c332802101a2)) (q (w 0xdc3e287cb0562 0x6741164141807e 0x9cc6568687128a 0x17c07080ba82cf) (w 0x5dc0a981671a26 0x6b2010c0210282 0x2c418c83171976 0x34419c86870172))) (w 0x9441398cad0be2 0x1f2c3e287d51aaa 0x2ee15887df0cca 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503671327),(1,1794255),(2,995415378846400626),(3,4685766512094609927817406190829614),(4,247724370401951767),(7,517972787932028935),(8,1523743),(9,31240902246727872919410604264603706307752577269794),(10,69519949787682791498407968),(11,4665464276408050625640604620808214),(13,1761313),(14,106394143082208534408585248),(15,14161666199),(16,1058448174731419694),(18,1040449725315358862),(20,3689560502618242146318),(22,8486434619095556284462),(25,968390482010407065),(26,450409994475814941),(27,129208119935007),(28,8080218887670598983702),(29,114363102503057),(30,15704342561),(31,129208052826167),(32,64986625709238195377782800),(34,747786816643631691139134668847),(35,819741996754403358),(36,7933032308978427805810),(39,4198810399501302025606436539858972),(43,66525755678753),(45,9731956782),(47,87420906364974),(48,1753174),(49,4685766519349013404740321694326830),(50,10671480878),(52,1040449725315604526),(53,7018226289886809605346773397331994),(55,127008090284239),(56,318540188954993883128265057253411095240734),(57,911160442831256894226009890850),(59,269902968529905427266192924715),(60,2373324204182447391987775830417430),(61,282280555275775397087943393303),(62,58492806386959432269037645012521967643),(64,1020098863909233393238244868128),(65,56826525286097205461726660409856114694),(66,166029410254883),(70,100065759060000),(71,34760380715454793553133600),(72,932347938612379694),(73,824246153520562329),(74,106393073004367394183233568),(75,8782565639842110285384908540207126),(76,6491138687271034080913202864381999),(79,7342497225312352008643822783447046),(81,130872972157180921396854798),(82,571983915489767939386496106526),(83,130869909538296972857040910),(84,1360130521329647633),(85,460561752625485852166035193888),(87,175925551767584),(90,62266542718691369699098656),(93,6862900427386687709214),(94,25993897523210070901538822),(100,100949106322925775902466055),(104,704545),(105,8523413677836461826094),(106,55497297295264351977437296352259489815),(107,113261912137782),(108,119309226369078),(109,69823546725036846611693599),(110,120409074098344),(111,12415631392),(113,972895731307823218),(114,842268248410013742),(115,127243907144467899847467030),(116,8670987646370667765874),(117,4243016879569996300310),(118,102816619053134),(122,97020761649607368019206182),(123,247615816508504847537469120541),(124,8486344540505536135214),(125,7505073454993128874570249447301170),(126,93468018196519),(127,299615947730294203190675259424),(128,14942272559708702466054),(130,1058472918307184686),(133,12987494234415069519904),(134,1058448728111824942),(136,253196335696551287986946716264557739098146),(139,102264782405689),(141,11437499269896189689875),(142,36271538084561316110155808),(143,10671595665),(144,856725237389638863758578597914),(145,108207347285611608764243998),(146,3367551376800415157656411500290138221190660130),(147,5718760911266417819680),(149,69823103431138356519755798),(151,708172733762614003680923615263),(153,1058472920589451378),(154,1035930179547381815),(155,93700089475438910080737318),(156,23575307996200166655909894),(157,1288047087694594062),(158,1540279456911474758),(159,11806758473766678151200),(161,842273745968218226),(162,106393515726244408491163680),(163,8120770592),(164,284756435538831614969550995487),(165,284757040333796326963105349664),(170,842273197487636595),(171,23576710133417695477227543),(172,156547669236452464418905822690118446866454),(173,51509897286393485911977136659542229007),(174,113261912195126),(175,8671005645374336647214),(176,235859405758615),(178,8486322008206566809616),(181,1040434328931033134),(183,100065222295584),(187,837756945758011425),(189,4746653355894327899014987094810646),(191,14228750536),(195,837769592155095072),(196,23575307996202915569205263),(197,13578425000093626638381),(198,14905419600110310195234),(202,579425459663894030720105799722),(203,113810057846817),(204,119311441690777),(205,12081004712),(209,23575307996205114928005135),(214,30225064149929771279728646),(215,1040445321496985632),(216,1693419988130259031),(217,102813934747694),(218,127004935774254),(220,127005875298350),(221,8670789469293285531807),(222,468422745127247904),(224,8338860668706379456626),(225,7933027780635694317600),(227,69823841746828046554710062),(228,61151628041262602118852817595830755360),(229,24696889423),(230,1585333595462623264),(232,120407127711777),(233,129207784177823),(235,968374535870193809),(237,1040455773166624883),(238,819741999505866782),(240,819742003263963166),(241,1585333595127021600),(242,127008761127078),(243,1908873),(247,4665494012960935566534372699521056),(249,2140029502325308669958),(250,2609483940706461353047377142574505476259119134),(251,276896103710351863370182180961610052517697612690087969),(252,842268247806033966),(253,8486484176836486152307),(254,571992983282032842037309366318),(255,19109721492803252272932525194952826906),(257,247613398103517349159771635746),(258,12550758446),(259,129205167022126),(263,111234162457367611538268192),(265,8671010161618616500338),(266,8080385535703439900702),(267,12214255649),(268,9003029023752843591794),(270,96768433111086),(271,93469629595694),(272,97318121644078),(273,97318390079534),(274,103915459821614),(277,79168595681312),(278,129203757637678),(281,93469830922286),(284,8560329705972183662639),(285,355810211233259546),(286,1062978718233223214),(287,1035927980256378926),(288,47834259308566),(289,842273196212117550),(290,8523413693780991590447),(293,25841274978329),(294,102265185058849),(295,4243016879570600337430),(297,846779546095403054),(298,1035941176207073312),(300,96768433020974),(301,10469482555),(303,1058448727910498350),(304,103366643630126),(305,66524144853024),(308,226507515756561),(310,932332544376094766),(311,1040432130646196270),(312,1040432129304018990),(315,102816283992110),(316,1378133375638200343),(317,24696889392),(318,127008761110574),(319,100953939995946007535493207),(320,129207784308782),(321,102816485367922),(322,102816619585650),(323,113810863366190),(324,100067639189619),(325,747786512751717532398302511118),(327,87421510402094),(328,1058470169864003630),(331,12215115830),(332,130872971697813208642543630),(333,1058440481707704366),(335,1040445325859037242),(336,129207784284206),(337,55616786528941771532173456),(338,247614607139954375086970241052),(339,8338914727845095194738),(340,102816418095150),(341,7969808679346279465096),(342,932333094467485742),(343,1062978719843835950),(346,1058449279075876910),(353,968361341327908910),(354,203417369485362),(355,8670902060382340440110),(357,30226540069611199218982946),(358,15772434637),(366,6899793932026177134622),(367,120960977551443),(369,8117526745474831425681),(372,1058472919918108718),(373,113810863341614),(374,11812429870),(376,13960339627),(379,8486434619096227373102),(380,8523413693231168675886),(381,1035941726299537454),(382,12550643758),(384,12282290222),(385,8523413693228484124718),(386,87421711753262),(389,127007485534297),(398,31240902246727872919410604264603706312701386227746),(400,66524211839001),(401,117661570089014),(404,102815948423322),(406,470998320466051795553780915749505871372314),(407,4464625532826792157216),(411,1062978720179241074),(412,4026990640),(413,391843406298734606),(415,3813863028596154698526641595072245870673461295),(416,118210050646062),(417,1058472920454709362),(418,981897974370271261),(419,927841584031326240),(420,14351922699557398528015),(421,91269868142638),(422,66497414107424557965361185),(423,8523233532199884972078),(424,972895730301067417),(425,986406528108871734),(426,1040443126634889262),(427,8486321991716643979296),(428,120407261962286),(429,2028471244718340748745637368234018),(431,297137346941367964621597106216),(433,87421509443607),(435,113810125070489),(436,981834202628939808),(438,819741999438757918),(439,12027736552154121953286),(440,299616249887962148147464618016),(446,481941791085092943),(448,954876934013198478),(452,86871619870750),(453,1441218405239021600),(455,1040445321496690720),(459,8634112174270958207063),(461,1040449725315334286),(462,70728875503692085631205408),(463,391843406298734618),(464,396360201676382240),(471,517967839459205205),(476,7600770206280136130592),(477,1585380324706803744),(479,126453501706273),(484,50032946708506),(496,166029410222094),(497,25233760344),(498,517964540790104090),(503,968390482211733654),(504,17780452914867968620484037831054057495),(505,1504246261309030414),(516,120410953375858),(519,134155586650226),(521,58830449360938),(528,14027440272),(529,193520221151264),(536,517963990832963606),(538,129208120270962),(543,6125859696912937899834266526113839),(545,15705333875),(547,117661972979827),(555,1277980),(556,118211795632242),(558,7890704121567751854611087714009160),(560,120410080534685),(562,986391685038006431),(567,30226576990133590396829724),(572,247604632505755320172889235479),(575,1540279456911376406),(578,842273747646120104),(579,8523238036351483216022),(594,15052993574142812094489),(598,297135835857889432578000748568),(602,986406526230118514),(606,66526359519264),(609,264949393471234821048244518918),(610,193520221159456),(611,10200817688),(633,1855549572299227168),(634,10604183585),(635,34760307072588737579048989),(636,1585317652208025617),(637,1360145915297783822),(639,827014676889565655717609332750),(640,968361341327909006),(642,36573806464478870050832398),(644,355810211233259542),(648,284756435391235138336973930502),(649,17594266599438),(650,14508844000472858901004302),(651,2066251526631850164238),(656,194620672491619),(657,194621209362531),(660,15705358563),(661,15436898419),(663,222653386473478),(668,102816619495583),(669,116562259992721),(675,10201727009),(678,481935193277063238),(695,224852409729030),(697,1747451637243011144),(700,6369256027704488171994453201109019),(705,193519952330769),(706,1824012830304206920),(717,23575750736072334194630662),(726,1666451723256750181),(728,123617129618055172626784290),(734,16443416690),(735,134704066871402),(736,16443400371),(739,1058448729051447410),(740,1747451636638908488),(741,1017933376915914866),(746,1675403390463148084),(747,112443752355270242096021554),(749,66526292402208),(750,986391685037965471),(755,1837523629186318408),(758,1693419987324821559),(759,3691380761),(760,30790016974870),(761,13429720619805338624043),(764,66528238829624),(769,36573843362457421347078166),(771,14315123789751604543522),(772,124259244089458),(773,1769969634775760968),(774,175925618925600),(776,15089887040847405711394),(777,3449143),(779,6174670880),(780,3547451),(782,14942272545964605792262),(783,1058472920723611762),(784,10604478497),(786,3186959),(788,175925887434799),(789,3318031),(792,411077715827796721407849408258558233034758),(793,14942074387581001416719),(794,269898132273184108093777444898),(795,103366643867762),(797,134155183431741),(800,1751930493898842135),(801,428),(804,886412824941440133422039556126),(805,124807254859944),(809,14794739135668052885538),(810,1837523629790265373),(811,3187043),(812,4464625532826792165408),(816,11031603344631304355874),(818,819742001720664094),(820,8782530964222715566986650928168974),(832,409871548636438542),(835,3547447),(836,126454441230369),(837,3383611),(840,30226503194136351066046496),(841,13208332681418425950255),(842,247606446115881701997610811420),(849,3547457),(851,129206576603295),(853,3318087),(855,12550627361),(856,129208119943282),(862,10551929453568162258970),(864,396364600662482975),(866,11806970149549589790752),(869,3481935),(870,3514703),(875,1504258906229694538),(879,3514711),(880,968376736504078450),(885,3514715),(886,1630361895557636173),(889,963870386419859479),(893,420),(894,1441184320109936669),(899,113260301525022),(901,424),(905,14315123789751940145186),(907,3416427),(908,129206509478058),(909,3481963),(913,1058473471284658290),(915,113260301500449),(922,2213875027614258954266),(923,3416435),(924,3449203),(925,120410617389210),(933,573055446647536724749984978595671617896482),(938,7896026206101379940494),(939,15839617250),(945,824246703410585742),(950,12618090910408166268998),(965,1884343),(971,102814941667361),(976,17594266632214),(1019,932333094467453073),(1024,5906235424),(1025,113260167397464),(1027,517972787932479526),(1028,1441251946517626912),(1030,63779392733266),(1044,963872582959571002),(1050,1099002568590942322),(1058,1099002566443196530),(1066,842274297670320242),(1085,1058472918307479666),(1090,9039972078437486870642),(1092,1099007517198532722),(1100,183623744045126),(1101,113259361976353),(1105,12765628834200219279389),(1107,9664659505),(1108,69823841881953629843873951),(1110,1360112928807968785),(1113,3383583),(1116,986407080079573106),(1118,4026925088),(1119,1058459725644046478),(1122,119857371365409),(1124,481918149437308975),(1125,4464575984981600755744),(1128,3383599),(1129,128653464518689),(1130,12617969311018801094687),(1131,1058473471284396146),(1132,1040455772025569327),(1134,202317388120143),(1135,26391433527334),(1136,819741997626818590),(1137,10469965857),(1141,8338910223695779127410),(1143,10201014327),(1144,6174736463),(1145,3246987262537337356310),(1146,3547423),(1148,255041945181199821217651351566),(1149,36573843430029008950460454),(1150,968391028141899890),(1152,86871082934302),(1156,5906227232),(1157,7505070978810781986970028349177906),(1158,3481959),(1159,1040455773166624918),(1161,269902968788123804504984715298),(1163,11142297321521979711530),(1165,66527366348848),(1167,842273747042017394),(1169,1842027226665984034),(1170,114363101986887),(1174,12618090908207934595091),(1179,11142315338119512449038),(1182,544984488548368416),(1183,252227419736555537),(1185,968374535870169230),(1189,87421510402081),(1194,3959816221),(1201,4026916896),(1202,3514721),(1203,176477522493472),(1205,10201276503),(1207,517946946456313882),(1210,1040449725382910154),(1213,1630427866859126826),(1215,3481903),(1219,14362542169),(1220,3383607),(1221,3209985700644386029599),(1223,2810167),(1225,3449175),(1229,3088727),(1232,109412029908202684592807978),(1233,12215058489),(1235,3547439),(1240,117659958714422),(1242,3514655),(1243,113810192195741),(1244,113812004143263),(1247,66527433523256),(1251,544984488548237329),(1252,12617998514),(1253,10551893420373096783894),(1255,102265050841121),(1268,13960339654),(1273,119860592590929),(1279,11437499272096421175334),(1280,116560246309013),(1282,96768432914478),(1284,96768164479022),(1287,3481969),(1288,6973711533054328791094),(1289,14295900304),(1294,102816753819802),(1297,87971601793169),(1298,102266795671609),(1302,100066161795102),(1304,61146921947822517541241761887934545954),(1308,13208413755560050876454),(1312,7464223872398003729398358012690466),(1313,1040455773099507878),(1314,7261682063565781206096727329161263),(1317,15772434587),(1321,102816485359770),(1322,911194594874894963669297659948),(1325,747785303825726813419417763887),(1326,1245217),(1329,101717040857255),(1332,102816485294234),(1333,126454307012641),(1334,120407261962382),(1340,109411771653779054783848495),(1345,986391134678106271),(1348,102264782659642),(1349,85772108242972),(1351,226504563097632),(1353,120960977551519),(1356,120906233092572646318964786),(1357,3449191),(1358,1040449725315760270),(1359,14508844000472858901004305),(1362,12148154512),(1363,411078048925814595148352666896638757109794),(1364,3023159),(1368,1666447868322136114),(1369,1585317101915709472),(1370,134156257820765),(1372,4243233054552609906714),(1373,11806974655894640771104),(1375,12322906976431257542726),(1386,15772377298),(1387,411078048925822023393198867443441444667426),(1389,124807925784691),(1391,129207314407581),(1398,120409073991837),(1401,1040449725517127830),(1402,13960339611),(1408,66526628208720),(1410,287),(1411,932332544308986001),(1413,119857237147681),(1415,986376289995956366),(1423,1612355193965133894),(1424,66527366406200),(1428,8486322015906839584791),(1435,481917599077490714),(1439,114363102126230),(1443,517946396431958042),(1446,202317387915311),(1454,86871619608606),(1455,12765664862997775466522),(1456,10604380193),(1457,1053908291220725859),(1460,103366643679391),(1473,1441235451695824951),(1475,129207382007995),(1480,927825094242844729),(1486,6979977264),(1487,129205234262173),(1492,127558851780647),(1498,127558852329543),(1499,8634112154473641828406),(1505,86871888756769),(1507,968374537144442910),(1513,193519952715808),(1514,175925887361056),(1517,87971601817742),(1524,129206576603278),(1526,129206576603281),(1533,166029410254886),(1535,1414162721406165018),(1536,995409330659524750),(1543,1657391190574424111),(1549,13355929156955920621615),(1553,1585314902959194137),(1555,1058472916629209118),(1556,87971601817615),(1558,7600878300365559554063),(1566,1035945575932321934),(1568,127008760987814),(1569,824246703410593945),(1571,128658296356969),(1575,13355924648408021327914),(1577,968374535332282392),(1581,111613048217770),(1582,1693419988130259000),(1585,120410080764061),(1596,8523413693231168676009),(1597,202317387923503),(1599,11437499272096421175318),(1603,927840490828922958),(1604,8486430115490425069607),(1608,8633913996085943459883),(1612,927827290380279867),(1613,11141234737),(1615,416),(1616,1035927977906790439),(1617,23878056036510077672480790),(1618,199018853261347),(1621,103366643761295),(1622,432),(1624,66524144861216),(1626,32989308665882),(1627,413),(1628,4026990624),(1634,8634004010904221769771),(1636,503637843795665278203456558679590902759458),(1642,747805852612901954708832616486),(1647,3758489632),(1651,11585037196439035723823),(1658,936862535235256395),(1661,113257751445536),(1662,100066027577372),(1671,13825605713),(1674,725166959234351120),(1677,8634112156672665083962),(1678,66526292607008),(1680,123616354679158742280585245),(1682,91277847448039477437923375),(1683,100065222270992),(1693,8043708243427744768027),(1700,1657368647431479341),(1704,11409670193),(1706,3758481440),(1712,66525822574624),(1714,10470162465),(1716,113261912113209),(1721,539769061058762446553242501160),(1726,108203104088588605979025455),(1728,1053944575439527979),(1730,10604445729),(1745,129207784521915),(1753,1040455771018895529),(1757,113810125045910),(1762,117660227149882),(1763,119854821253149),(1779,102815075917981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84070c263106d 0x59e13180208283 0xb5416983190e95 0x21fc6aa89630df6) (w 0x15042b881670fea 0x5041398021007e 0x3ec1f2882a8283 0x8d4413850f0346)) (q (w 0x84415c8b4d18f6 0x2c434a86310436 0x39c14e856b0172 0x26fc39489a70e72) (w 0x1bec19c87710bf2 0x5cc0b68cb7195a 0x20b46e289cf04a2 0x8401f80370fca))) (q (q (w 0xb640a080d10036 0xcd4118866881f7 0x252c0798cb5168e 0x2c44ff82c50306) (w 0x17c434387390142 0x9cc0688cad0df6 0x8405d80fb02cf 0xb640a0803f006e)) (q (w 0x14bc21985ba81f7 0xb0432b81a50a42 0x7ac1b1818d0c0e 0x1ce465a82ff01e6) (w 0xb5416986870c32 0x59c65686fb0666 0x20dc3fa887f04e6 0x2ec0a080d101f6)))) (q (q (q (w 0xfc01b85410ae2 0x69416040218042 0x2aa42d340bb8172 0x91c2c7855d057e) (w 0xa043ab8723033a 0x84c4d18489045a 0xac41a180a10182 0xdc0108c27086a)) (q (w 0x5e406540fb807e 0x292c0e98265051e 0xc0c0da819b0376 0x309c07d84350542) (w 0x84158803f006e 0x50620186a681f7 0x28423f835d11b1 0x5a613180fa82cf))) (q (q (w 0x29020c9cd5501f5 0x1ca454783191226 0x21fc3fa8cb712c6 0x64c16a82d304a2) (w 0x15042b88169106e 0x209a0b4c03f01f6 0x1a1c09b41938742 0x8e209bccad0bf2)) (q (w 0x10d40f388d703b2 0x3bc1558a628347 0x59c4c782be8377 0xac40ce81bb0142) (w 0x17b44cd8166837f 0x235c0f2855d01de 0x5c424d84c7037e 0x68c0688153086a))))) (q (q (q (q (w 0x1a12077c2d90562 0xafc10988d902c2 0x54c0ce81bb0142 0x3ec21a81a302d2) (w 0x586158803f0042 0x6443ab88850431 0x8421a81611882 0x3ea0b0c2b1007e)) (q (w 0x5a400d813301de 0x1112077c021007e 0x3c404d821315be 0x5c4263816105a2) (w 0x309c09980ef11c6 0x5a400d8153006e 0xfc01080fb0346 0x9442d340218562))) (q (q (w 0xfe0bb824c806f 0x1c204dc19d1769 0x77403084950abe 0x1f643e58a2d06da) (w 0x8415880110fbe 0x13d45168b2080e3 0x344344801101df 0x4d4038c2b100e2)) (q (w 0x41c12d896e81e3 0x3044d140fb81e6 0x9b40508c7f187a 0xbdc0f48b4701e6) (w 0x32b434382b100ce 0x214c1078882820f 0x32dc39486f51116 0x3ee07d84d28267)))) (q (q (q (w 0x5860e183bb00c1 0x1ce42dd842701f5 0x221a07dc2730df6 0x13640b04015802a) (w 0x4cc00a851f01f6 0x41c65b86f50562 0x3ee010807101e2 0x22c12b83170359)) (q (w 0x337c65c81830356 0x32b434389ff18fe 0x1bec39c8273058a 0x59e65b869b015e) (w 0x21c425683610a99 0x102c0b385e305ae 0x32dc37a81ef17a6 0x16dc2dd8453058a))) (q (q (w 0x1bb413986fb0e72 0x5428f8c9f0e2e 0x176c1cb41678562 0x32dc37a816102ce) (w 0x8408380fb0266 0xd62078c0f100e2 0x3cc07540fb82a6 0x54c0a7814d0142)) (q (w 0x17c68784fe81d7 0x1b3448580eb0086 0x6c37d87390c86 0xfc01680fb04e6) (w 0xac403880f102a6 0x15e44b740718042 0x186465b869b0716 0x3c61398021195a)))))) (q (q (q (q (q (w 0x130c32982751531 0xf845fd8211001e 0x157c2b18bd505a6 0x29144198d55034e) (w 0x1f9441688311a36 0x269c65b869b0562 0x1bec39c8a9b195a 0x222a007c0710042)) (q (w 0x3ee010807104c6 0x69c692833113fd 0x54083c2731192 0x269c158800f01f6) (w 0x3e0388cad0d0e 0x130c2dd82931019 0x2e40588bfb08ee 0x5ec0d386930ac6))) (q (q (w 0x20c468d8a451066 0x32b44d382b1105a 0x8437d87391536 0xb6404c401580e2) (w 0x32dc34d888303ee 0x32b430c8687134e 0x1c401086fb0e72 0x3ee00780d1002a)) (q (w 0x93c07983631651 0x3ec0f88ab9020e 0xac400780d1002a 0x1c46568687134e) (w 0x1840ed80b4801f 0x451287cb0156 0x3c01084430562 0xc6c18287c2802b)))) (q (q (q (w 0x407888ef145a 0x150404782d90562 0x44200ac00f002a 0x427a8a2d0f8a) (w 0x34400785410562 0x3aa038c015007e 0x5401f807100ca 0x540008046802b)) (q (w 0x212000c2b1001e 0x38400a400f830a 0x21612886c480e3 0x33f402181750299) (w 0x94430689371012 0x32b44d38cb70d36 0x3cc15889630636 0x1a6c15880851572))) (q (q (w 0x40108015196e 0x118c223400180e2 0x1c6277873b0252 0x164c11a8b4d0311) (w 0x2e405886950986 0x17ac073856b0ba2 0x28946e285ed0c52 0x1a6c37d82b1106e)) (q (w 0x269c65b87470e52 0x84419882d195a 0x4c40b6817304a2 0x4068801b049a) (w 0x5465689a7001e 0x2c40cf81ac811f 0x93c5fd83170632 0x269c01e81f11192))))) (q (q (q (q (w 0x2ec37d8739058a 0x84656868704e6 0x269c007808f01a2 0x60008015195a) (w 0x9a46e280411511 0x4441b81870f96 0x5607082b1196e 0x52020c8a900dd)) (q (w 0x4d4126403f807e 0x2ea42be408f802a 0x1a540f6859317f6 0x15742b5829d0157) (w 0x37142f683390bf2 0x1f941588837144a 0xfc128801b105a 0x269c65b874702da))) (q (q (w 0x20cc64f8717195a 0x23c00a80d10042 0xfe2af80fe802b 0x1f643ef87c50faa) (w 0x311c07f888a811f 0x9b205ac8770fe2 0xac4033823f0382 0xfa05dc0210a52)) (q (w 0x9743bf877b0ed6 0x1ee432c403f9962 0xb0c08f87bd1516 0x1a6c16c86fd007e) (w 0x9742f7403f996e 0x47c1b08785095a 0x2acc26d87c30a9a 0x215c0e180350816)))) (q (q (q (w 0x221c3fa8cfb10e2 0xa9c05d803f10fe 0x2d465b86f500c2 0x441588529011e) (w 0xfe0108001002a 0xd9c68a825d1011 0x5e45c140bb8232 0x2ec3e1831b02de)) (q (w 0x1a6c158802d0bb6 0x54008808f196e 0xb7c12040e18002 0x1b5c26c80d50746) (w 0x9fc0b0840b06ca 0x221c3fa8cfb10ae 0xfc07085db10fe 0x1bd40008015011e))) (q (q (w 0x4432186cd196e 0x94452d403f8042 0x540008263016a 0xfc0108cad134e) (w 0x34407787d8807f 0x17340d88a6a811f 0x99c2e5840f161e 0x14a400082d90be2)) (q (w 0x34400d8cb70e8e 0x1940a780a10042 0xac4008808f02a6 0x238c5878396816b) (w 0x23c032802d016a 0x54c00880210562 0x2ad2016c03f01a2 0xc545a688f10b1e))))))) (q (q (q (q (q (q (w 0x17e431485cd067e 0x296c2f6849b05b2 0x1ca434d800104a2 0x32b44d38cb70e8e) (w 0xb406886430dbe 0x8401f803d002a 0xb2c10a81f4805b 0xc5c66f87cf0e0e)) (q (w 0x1f540a3830b0946 0x238451687df0f8a 0x841b687db03ba 0xb42a08011002a) (w 0x1d9201fc0010562 0x115c182811f0642 0xb6465886fd04ba 0x202205accb70d36))) (q (q (w 0x356182811f114e 0xc6c0b782c31705 0x1a6c15880d50f86 0x2ec5ed40d5996e) (w 0xc144c340bb80ce 0x29b205dc0bb19f6 0x2e0c1b4805f02f2 0x1f0c18d803502de)) (q (w 0x1fd406a80610176 0x32dc34d80b510fe 0xd601f80150562 0x2cdc1ce81010c69) (w 0x1c140d282b30a46 0x2045fd8a41031a 0x360416983190c22 0x258c04280af10fe)))) (q (q (q (w 0x3c12882631aaa 0x32b434d8729134e 0x841588035196e 0xb42a080150002) (w 0x15f428e8136806b 0x354464d81e9033a 0xfe64f87170b3e 0x17401f831d0671)) (q (w 0x190c36f854107d2 0x17e2fc856b0ad2 0xfc19c863b0b51 0x1c1c47884d900b6) (w 0x17e42e6805f0e4e 0x1f143ea85ed0936 0xac45b084f5145a 0x32dc3a3872901a2))) (q (q (w 0x1ac401403f807a 0x172c26f849b0aa6 0x99c22b88e31616 0x67453682c10206) (w 0x53405080f30696 0x5401f8065029e 0x6c0a98001005a 0x1bac656868701a2)) (q (w 0x4401080350c86 0x116c2ce8b00807f 0x1cfc29185d51836 0xc6430386530cae) (w 0x18a42b585f9062e 0x1f143ea85ed0936 0x34415884f5145a 0x1c5c65b87470d36))))) (q (q (q (q (w 0xe9c237405f993e 0x1ae0f88a790afe 0x172449b80b10691 0x1ac2c8859f00f2) (w 0x26fc2fc856908b6 0x327c38b8cad134e 0x17e42b4801280d7 0x1d1c24d85ed07c6)) (q (w 0xb6432186df196e 0x269c0f88bfb033e 0x18a418c8317195a 0x4e65b869b05b2) (w 0x126c0e5806b11e1 0xc6c0098cb70e52 0x150400782d90c52 0x269c65b869b01a2))) (q (q (w 0x21c2009c03d195a 0xe8c2308055189e 0x1c1431285230b02 0xc5c18c86110c0e) (w 0x339a035c7f510fe 0x69403586290566 0x2fec0b98937033e 0x17c00988e304a2)) (q (w 0x186438b803f03e2 0x32b464f869b134e 0x15040088015196e 0xd401e8001005a) (w 0xdd40bf40018042 0x7b412489168027 0x43c587c8802b 0x1e2c14b40218022)))) (q (q (q (w 0xa5a016c0010042 0xba43e440358002 0xfe01680110002 0x19c01a82c704e1) (w 0x205a01fc02d007e 0x1844d8814b0006 0x110c06981db1032 0x15041f48001007e)) (q (w 0xb44052403f805a 0x18468e838f1202 0xfc3e487df00d2 0xfe0008011005a) (w 0x259c19e405f806a 0x284c04e812d062a 0x1d40c08c01154a 0xab412389870806))) (q (q (w 0x31405f802305e2 0x9bc1a583551412 0x19c02f81b904e2 0x85a011c02d007e) (w 0xb601180010f16 0x54c5b080630c41 0xfe00082170036 0xfc032834b0559)) (q (w 0x54c10b802d0372 0x1ca011c0010046 0x258c6aa8cb70e52 0x85c016c823103a) (w 0x8c00087e31032 0x15201fc78b0ae2 0x63449b862b04d2 0x68418b8319134e)))))) (q (q (q (q (q (w 0x237c65b8cad0352 0x207440f896304a2 0x206410b8c911046 0xfa4000880f0fc6) (w 0xfe01f80230022 0xfa02fc04309f5 0x28459f403f8f16 0x2e741e885f280c7)) (q (w 0x14842db85e1006e 0x184417a87050e4a 0x1ca44d38739154e 0x1bec18b831905ca) (w 0x258c6aa8cb7195a 0x15c4613806784a2 0x8c2a087c50faa 0xfc3ef87cb0002))) (q (q (w 0xc5c09240698022 0x32b44b18d55134e 0x100c4f4406b84a2 0x1aa03ac3791ac2) (w 0x7c43ea87c50a82 0xe8c4bd40798fb6 0x7c41bc8975087e 0x1f2c0348078813b)) (q (w 0x4401f80010046 0x1f4c22e85c880d3 0xc22683d50ad2 0x14ec63d8b01173a) (w 0x9443ea83e90806 0x32dc39486430dbe 0x15045b0830b17da 0xfc61380d10fbe)))) (q (q (q (w 0x1e600880690046 0x157403f84031739 0x31042ab8db30032 0x2e742b4860a8033) (w 0x154201844d0c4e 0xe8c1e683fd0702 0x6428e84131836 0xfa46c28b6100da)) (q (w 0x1c5c0a987d50fbe 0x10c0ce8251193e 0x269c0f88bfb001a 0xfc128828b195a) (w 0x1f6c65689a70f96 0x1f24034802300f2 0x203a006c0110002 0x440c87e300ce))) (q (q (w 0xb941e7835a8033 0x35840d781eb062e 0x1ac4b18d55028e 0x150400c861f102e) (w 0x20643f1880f0ae2 0x441180230002 0x2c1c3b84019807e 0x200408b8419017e)) (q (w 0xfc011829f1aaa 0x5044004055801a 0x1a6006803f0616 0x222400f8a4b1b75) (w 0xfc2b884350b7e 0x92c3d2401f801a 0xbd40818cc90126 0xc5c18c87c30e72))))) (q (q (q (q (w 0x258c4aa86fb00d6 0x1a443f87f504a2 0x1504011800100aa 0x3401f801f0ae2) (w 0xd400640198032 0x1fd46c0806a803f 0x16c42f3406990fe 0x51c348896309b6)) (q (w 0x3c40083cf10da 0x11fa03cccad134e 0xffc030835d00c6 0xf8c03c805f013a) (w 0x1d1c4d387170806 0x327c0d788010dbe 0x1543218cb7195a 0x3400f80190046))) (q (q (w 0x7e01f830b0006 0x400f8069106d 0x6401f85410046 0x7e3b18a5c8033) (w 0x359452e80bf0fed 0x85c0a989b702a6 0x36000800d0032 0x14ec1ff803b0025)) (q (w 0x1e2c08287688027 0x1f3c484840b138e 0x400887df0f92 0x443e44019801a) (w 0x26c1f940238002 0x35843ef403b846e 0x443e7840b007f 0x1e2a00cc00d0032)))) (q (q (q (w 0x8c00c844301a6 0x443e7840b007e 0x2afc3e9403f801a 0x314c1a888b906ba) (w 0x1b3424a84ab0712 0x1f7c20586431212 0x1f7c68e806100ab 0x8c3e787db0816)) (q (w 0x440068019007e 0x1dbc161878e8033 0x32dc0ae82690956 0x3400088230646) (w 0x3141a740238032 0xbe43c5403f8f16 0x8b202fc00d0886 0x8c01f805f0602))) (q (q (w 0x358441140238032 0x34011803f81ae 0x3314413405f8002 0x326439a4063801a) (w 0x344138d3b00c6 0x17e3c5805e80d3 0x213403581f100cd 0x441388570fce)) (q (w 0x1fd408e4067801a 0x1e620582511ac2 0x8c02f854100ce 0x10c12880a28047) (w 0xd400c405f818a 0x1e2c0328270806b 0x19e00c8035018a 0x2e4203fc78b0069)))))))) (q (q (q (q (q (q (q (w 0x25ac66f8cfb1212 0x1941388c9b017e 0x640dc806700c2 0x19e006807f006a) (w 0xfe0068001007d 0x1a464c81270969 0x18c6b08d0f03ae 0x944006882710ae)) (q (w 0x19c01f80c50686 0x1e403f80230032 0xfe03f854100ce 0x209c000806300d5) (w 0x18e006884d0fce 0x31e464385990ead 0x18c43d8435001a 0x1dc2031c5410046))) (q (q (w 0x10c025814f02f2 0x45c0f186ff0146 0x3441b88290326 0x102c00c825100c2) (w 0x1fc01f803500c6 0x3cc5ff404b80ce 0x10c0a781511a2a 0x234434589370152)) (q (w 0x1fd46c0888b0102 0x1a620582511a3a 0x102c27987f50101 0x1a4006804480d7) (w 0x8c025806b11a2 0x6412880610a82 0x1fc01f803500c6 0x3474445404580ce)))) (q (q (q (w 0x2b5c0f481f1066e 0x2d3414a83190b1e 0x269c5078bd5001e 0x1bfc37c85330d46) (w 0xe845e981bd022e 0x102c02280bf12d6 0x64000803500c6 0x18403f85410046)) (q (w 0x660338251007e 0x7f41a682210535 0x85c00d800d0372 0x309c00c8d850002) (w 0x237c1d780768047 0x15642aa819d0a3a 0x144288813d06ba 0x2e741ea855d0076))) (q (q (w 0x13640118251169a 0x1ca44bf86cb0dbe 0x1c2c32180571602 0x1f2c2b88c27196e) (w 0x1c1c3e787d50f8a 0x64068849b001a 0x54c02d80068047 0x6400d8001042e)) (q (w 0xb8418b8338800f 0x2e742c9856b154e 0x1c1288b4d03e2 0x234c3858a0f12fe) (w 0x431087070046 0x1f143e580190fbe 0x3400887cf0faa 0x645b080210a82))))) (q (q (q (q (w 0x54c02c801e800f 0x400c8217000e 0x163c2018c7a801b 0x151c08180928023) (w 0x400c82171aca 0xbcc000c00d000e 0x17941af84ac800f 0x13842d48387039e)) (q (w 0x108c06781cb09c6 0x102c46e88991212 0x2aec6b489a319fa 0x1a6c37a87290d96) (w 0x18840008cb70e16 0x163c57683a3077a 0x81c29582af0b1a 0x724432400d8002))) (q (q (w 0x35a4484801d041e 0x2bb43108abb0006 0x1a6c10385710972 0x1b2c65b87290dea) (w 0x2aea00cc0010e16 0x188440e888705b2 0x341038aed0032 0x1e2c0008cb70d36)) (q (w 0x661028000801b 0x76000803118c5 0x1dbc51c805d01f9 0xb64134881d103e) (w 0x32dc34d8091027e 0x4310870b121a 0x19543f18922803f 0x51c16c82e109e6)))) (q (q (q (w 0x29544434021996e 0x354416988bd063e 0x115401081b31046 0x242421181cb0816) (w 0x7c22b813f1ad2 0x1a6c00c8aed0c42 0x3465b87290dea 0xa0c000401f8002)) (q (w 0x8e19280008043 0x201ac2010001 0x81c000403f8416 0x12e08a8000808b) (w 0x2028c1130001 0x4240004063821e 0x1a6186800080cf 0x2035c3110001))) (q (q (w 0xcac0004077861e 0x206189800080ff 0x2049c2850001 0x171c000409b8612) (w 0x2965c38000813b 0x2054c23d0001 0x90c00040b59422 0x31600381f28177)) (q (w 0x2067cb690001 0x1c13c40d384a6 0x38612f800081ab 0x2072c0e50001) (w 0x287400040e795da 0x3be130800081d7 0x2078c4850001 0x316c00040fb908a)))))) (q (q (q (q (q (w 0x3fe42a800081fb 0x2080c00719a9 0x121c000410384ee 0x41e5298000820b) (w 0x2084c0070d29 0x1e5c000410f83f2 0x44e31b80008223 0x208ac13f0001)) (q (w 0xa4400041179b46 0x4961548000823f 0x2093c5390001 0xad400041299392) (w 0x4360868000825b 0x2098cabb0001 0x192c00040ed81da 0x4de0a18000826b))) (q (q (w 0x209ec5dd0001 0xb74000413f82aa 0x50e65580008283 0x20a7c6b10001) (w 0x23ac000415185f6 0x586370800082ab 0x20b3c1c70001 0x29a400040f981f2)) (q (w 0x5b60d9800082d3 0x2048c0910001 0x2a0c000416f9bce 0x5ce232800082e3) (w 0x20bbc6af0001 0x1c152417b85fa 0x60e1a080008303 0x20b5c16b0001)))) (q (q (q (w 0x247c00041859372 0x57e0af8000830f 0x20c4cb9f0001 0x4bc00041918652) (w 0x27e003809e825f 0x56a000c0dd0001 0x1c04b40dd800e 0x1e00380aa812f)) (q (w 0x16ea055c2330335 0x2b4044808b176e 0x5a407280aa8113 0x2dc01c80168117) (w 0x18425c832306da 0x215c6b48c5c802f 0x1bd43a3810b10a2 0x14a441a85cd196e))) (q (q (w 0xc00f800d002e 0x3400e8620801b 0x5c0738620802f 0x221a006c78b001a) (w 0x2d407b401796c6 0x1f8c40c88170f5a 0xc5403f838b11c2 0x3bc00eccad0d46)) (q (w 0xfc43d0401f801a 0x21c403e80b58846 0x1f7c4118cfb10ae 0x1b3400f887f0fea) (w 0x32dc32181330dea 0x7e0228151001a 0x1c9c344837d1189 0x3400f80d1007a))))) (q (q (q (q (w 0x2a200fc04502a2 0x3e2015c5f70056 0x3403f8621003a 0x213200fc01f00d6) (w 0x2684409403d8396 0x2ad203ec81d102e 0x16842f486170b9a 0x163c65b87470b3e)) (q (w 0x21c2054ccb105b2 0x2a444388571342 0x26c099819500fa 0x1c6c00f81e9008a) (w 0x1f60a8800d0e16 0x1e8403080a103f5 0x1bac65688f5065a 0x32c43e4409b8c86))) (q (q (w 0x34c123809b01cb 0x22404f409b803a 0x5c43887a10166 0x26c3ef882310ae) (w 0x1c2c38d80f30266 0x292c03e86fb0e72 0x3400f81510a56 0xb64107881c802f)) (q (w 0x1a8c2b881311ad2 0x32dc39486f5195a 0x1f40b6815e80fb 0xe9c2e4407d82a2) (w 0x12f425186410b36 0xb640568ca50afe 0x51c385871b0152 0x26e0058cb704d2)))) (q (q (q (w 0x2b404d82570189 0x1ea04dc00b1962 0x48419784a30792 0x26c40e815d102e) (w 0x32b447a87a10276 0x1ca401e86430dd6 0x169203dc147196e 0x1f6438380a90abe)) (q (w 0x4cc00e807b0f92 0x21c200eccb70e52 0x208c67d8857016a 0xf400e87f50fbe) (w 0x32dc09986f50e52 0x3cc03e801702a2 0x502006c00d003e 0x2d8424d83650d82))) (q (q (w 0x34427a86890e4e 0x1e2c0a8800d042e 0x5e24d8148801b 0xc8a00ec05d021d) (w 0xc541c5401f8306 0x1a6c00c80ef01f2 0x340a8801f196e 0x53200fc00d00c6)) (q (w 0x7c0a9806502ee 0x41a006c78b001a 0x3943ef401f8042 0x91c5e188bc807b) (w 0x16e045821d00b6 0x26d409d800b0f41 0x64040400b8c86 0x343c1dc806080cb))))))) (q (q (q (q (q (q (w 0x1f600c819080f7 0x1ac18a817b00b5 0x8403e819b036a 0x6400680bb00ca) (w 0x205c4d8814a80b7 0xdb4030839f1032 0x2aa032c0610a82 0x16c09f8023004e)) (q (w 0x2b6c200407d8032 0x47c0a180fd05d6 0x16a03ec01900fa 0x9c086408b8096) (w 0x1cdc55884928137 0x27e3d08c9f0142 0x27c030812f0645 0x2b6c32189b5007a))) (q (q (w 0x50c123826701c2 0x3cc09a812d00d2 0x1f404d8a4b0a3a 0x19201ec05b0032) (w 0x22c22181db07d2 0x3402d80f3007a 0x27cc49e887080cb 0x1bac6b488a3068a)) (q (w 0x19c22b81150c86 0x10c50282470d8a 0x190c4da80f30276 0x45203eccad0d46) (w 0x6402d807d145a 0x19465686a30116 0xf602d8111007a 0x86010802300d1)))) (q (q (q (w 0x7600e805d0156 0xa8c24d86f311e5 0x18406681031402 0x2ac17784031426) (w 0x9c1438af5153a 0x78404880f3005e 0x19c12c8aa502fa 0x3401e8019003a)) (q (w 0xbb402d401d80b6 0x88c010819a8047 0xf400c80230442 0xddc258848a8043) (w 0x16f41f7817f018e 0x141f385fd0b82 0x8a4113807b0842 0x66c11280fd00d2))) (q (q (w 0x8c552821f036a 0x12c00e8021004e 0x6401e805b001a 0x1aa002c05b0222) (w 0x110c07080450056 0x3400281b904fa 0x6e422180e1004e 0x76006800504fa)) (q (w 0x74049801902cd 0x16006800504fa 0x5ac00f4019824a 0x18c002800d0032) (w 0xa2403b4005800a 0x1fc3108962801b 0x360068005062a 0x1f643ef86650131))))) (q (q (q (q (w 0x1a6c4bf861302c6 0x1465b870b0df6 0x19840804019842e 0xb4c15d401d8422) (w 0x1fc038401f84d6 0x8600d81530c42 0x32c43898641057d 0x35a442687e7003e)) (q (w 0x8e02986fb0c26 0x9e006803f02d1 0xae007887f0c61 0x55a017c0731045) (w 0x5646be8807070e 0x2fec19883e904f6 0x183400782d5010a 0x1ca434d896304aa))) (q (q (w 0x1c2c486897f196e 0xb64443403d834e 0x32dc34d803d0c1a 0x1f6432487da807b) (w 0xf6385890d007a 0xd742018cf50825 0x28e458f891b0462 0x116021870b121a)) (q (w 0xa41288c2d1046 0x20743e48bb7103e 0x9c01e87e31032 0x2b408d4027800a) (w 0x6341b587df0a5e 0x28e400785330ac6 0x646be8015100e 0x24343098689034e)))) (q (q (q (w 0x85c38586fb12fe 0x34146802701a2 0xadc318400d800a 0x2f5412880af05a6) (w 0x1fbc43980198c1a 0x944057802a804f 0x69c4b1801f04c6 0x32dc34d800b004e)) (q (w 0x1bec309870b12fe 0x3cc00287a1015a 0x745ea400b801a 0x7612880af17f6) (w 0x1a6c4bf8613003e 0x15c465b870b0df6 0x1f640d387d50f8a 0x258a005c0050016))) (q (q (w 0x32dc3948d55005e 0x207440c87e30ae2 0x12005c00b000a 0x175a00fc00b007a) (w 0x94406a8295008a 0x32dc34d860d12c6 0x20745db86fb0e72 0x19e411d8813103e)) (q (w 0x1e8404486330e82 0x3cc09d86fb0e72 0x1465688f5001a 0x7c3e487e30016) (w 0xe6c42680188017 0x1af405080ad00c2 0x14c02680430f42 0x3c47a8cb70d36)))))) (q (q (q (q (q (w 0x63200cccad134e 0x187400fc7110316 0x8c1178cb0804f 0x29a011c05310ae) (w 0x2411b402b84a2 0xbe02380048013 0x1440c87e30051 0x1952022c7c9007b)) (q (w 0x105400b804f1a42 0x208c1728d61039a 0xa5412888190fc6 0x1bd40028d5512c6) (w 0x1c1c0f14017996e 0xfc2c5404b8fa2 0x944004405b8786 0x266568513134e))) (q (q (w 0xbc011802f000a 0xdbc46a4023800a 0x1aac3198433125a 0x1ca4007827b003e) (w 0xb5416986df134e 0x258c3218cad196e 0x19602682511aaa 0x10c01288ef1aa9)) (q (w 0xbc00580050012 0xcec03040098046 0x192034c02f0012 0x1504002806904c6) (w 0x8c1f4802f0016 0xf2004c00900c2 0x243e48005185a 0xbe00480448047)))) (q (q (q (w 0x1840178043002d 0x3643e4802300de 0x16a004c00b0012 0x1e2005c0a50bea) (w 0x6243d940178a82 0x212c4b184f7062a 0x1400b884d0fce 0xa64284400b8016)) (q (w 0x66a011c053195a 0x20407581b7006a 0x1f3a017c2c9059e 0x1e2c002800b002e) (w 0x129405e400b8012 0x1bfa00bc0870ade 0x9440114035814e 0x42427b884a8047))) (q (q (w 0x21340c7820d0002 0x30c52140018fce 0x4a40788105036e 0xb4418a87950002) (w 0x258c17282e705c2 0x110c01188571aaa 0x2c00280090f16 0x1c1c6b0811c8003)) (q (w 0x412887cf0f8a 0x28a011c541000a 0x246c3e883eb0186 0x1f7c5ae8123163e) (w 0x32b437d8d551536 0x94401187d90a3e 0x2c00087cf0fb6 0xda000c009000a))))) (q (q (q (q (w 0x2ac2005c5330a6a 0xbc579851d04ce 0xac6564023921e 0x3cc01180030b5a) (w 0x26d439c80a10276 0x1432186fb0a26 0x35ca011c0010012 0x2a3c0e6831f09c2)) (q (w 0x21c402782e5028e 0xa543218965196e 0x2fa4008858a8057 0x1ca400283c1007e) (w 0x40118043196e 0xc2d680288023 0x269c00786fb0e72 0x3522011c005195a))) (q (q (w 0x7a41788ad70806 0x7fa017c29504a2 0xac017806b01e6 0x35544b18251062a) (w 0x1ca41f482b100c2 0x32b44d3800f196e 0x1bec39c85ad0086 0x76c01180050006)) (q (w 0x400885410886 0xf0408b40118012 0x24008878a8047 0x403a87de8023) (w 0x1f7a015c0050022 0x1f4400187d306e2 0x443ea83e90056 0x243c580010a82)))) (q (q (q (w 0x40e880208003 0x460b180008013 0x4c03384f105c5 0x36143108b61032e) (w 0xfb40438b5e8027 0x15cc3b6803b0692 0x1b7c37589a70aba 0x2e7402b8b010d9a)) (q (w 0x1f4c3218cad0862 0x3443ef849b0012 0x9443ea87c50002 0x4438387cf000a) (w 0x32004c0010026 0x1e2c00480010222 0x18c51140018012 0x5e402c87548013))) (q (q (w 0x17c4a1400d9446 0x3592009ccad0023 0x54c00d816f001a 0x1e41a340218002) (w 0x14015c2550a82 0x36ec060808c805f 0xde0178001000a 0x349c1318dc709f1)) (q (w 0x5d466f814519fa 0x61400680cb04a2 0x190c4b280611b76 0x400280370006) (w 0x35846e34037805e 0x25946aa8cfd098a 0x18c01b403b8c86 0xc540b940378002))))))))) (q (q (q (q (q (q (w 0xdc000800512c6 0x212c1b88848807b 0x1e2c2a0807910ae 0x4c65b87290016) (w 0xf401b8001000a 0x100c178806a8027 0x36ec05f89871002 0x32b44b183150022)) (q (w 0x401b8013000a 0x82008c00100c6 0x4e000801100c6 0x860a98c4314b9) (w 0x4400080630026 0x460a981848003 0x1421a837711b1 0x40a740138002))) (q (q (w 0xf61c483a0806f 0x4ec05080f3026d 0x407680051396 0x4076800500a6) (w 0x13e01b878a808b 0x141a385090009 0xba02bc001184e 0x25c656405b9b0a)) (q (w 0x24c5e3803c80bf 0x26d4022800101da 0x16c6c280050c86 0x1f443838c22807b) (w 0x1143c48965007a 0x16c6c28643136a 0x16e2048ad4807b 0x3552032c2550009)))) (q (q (q (w 0x19e00289a314ba 0x49c0db80df01fd 0x17ec07d85290002 0x27401883151526) (w 0x1440b8813d0042 0x40338093007a 0xc602780668043 0x403381610079)) (q (w 0x44c0db8134807b 0x14a46aa82d101fe 0x14018803d02aa 0x2974010800100ce) (w 0x421a80228043 0x268c6aa80048047 0x401083e901da 0x17c002402194ba))) (q (q (w 0x14c64440318002 0x16a01ec98b0a2e 0x328465140518002 0x94401e8d6905b2) (w 0xf60308005016e 0x7634d82d30039 0x1f643ef849b1195 0x37435e405b945a)) (q (w 0x14459898900bf 0x1412033c0b70002 0x2074616825101ae 0x16a034c8231026) (w 0x1440308069007a 0x13c0018005006e 0x3c2c2801e806f 0x25fc24c84970016))))) (q (q (q (q (w 0xb541698729151e 0x258c65b870b0256 0x2dc2a082511aaa 0x184c4da805e803f) (w 0x4002866d0ce2 0xb340bf403d816e 0x421a86090026 0x309c05b80568027)) (q (w 0x4c03080230002 0x35c340818080a3 0x204c40b8c2d1362 0x1402887e31032) (w 0x8c0008c27006e 0x328c42b40138026 0x322415f40239942 0x145c34d80531312))) (q (q (w 0x94401182d90c1a 0x66407180328047 0x10c2a788bf06ba 0x2a7c28a870f0f0a) (w 0x144438ca1012e 0xca01bc0010042 0x59413388bf08b2 0x10c4c482bf057a)) (q (w 0x183449f85170d36 0x3a428e803705b2 0x1412880210046 0x15840ab40238002) (w 0x19b454d854f0a96 0x221c3fa8ca1122e 0xe040b2403787d2 0x2fec11a88ad0086)))) (q (q (q (w 0xb64306869b11a2 0x1c641d981e9006e 0xbc07480490a3a 0x401180a111fa) (w 0x1412880130042 0x19c01e801c8047 0x1fd465085151316 0x14128887f110e)) (q (w 0x8c0308263016e 0x7600280130ae2 0x743f188190059 0x7600980050ae2) (w 0x18340d3855f01e9 0x1f2451687d90fbe 0x140098001003a 0x760b18013809e))) (q (q (w 0xd944d38139046d 0x23ec3a780b90162 0x69c2af85ed0c06 0x1f6451682510936) (w 0x13d400e87c5184e 0x2d840368001000a 0x7600980d1042e 0x74000803f030d)) (q (w 0xaa009c0130c42 0x76000800501b6 0xe4284801f068d 0x1400e8061016e) (w 0x1340138018803b 0xa4057887105a6 0x258c2a082631aaa 0x32dc394800b0d36)))))) (q (q (q (q (q (w 0x14385897f001e 0xd404a4019803a 0xc1288819185a 0x14000835300c2) (w 0x9200ec0191046 0x20a00fc02100ba 0x264c021804d124a 0x1844d886fb0052)) (q (w 0x1054208876f003e 0x358420180d70832 0x2064411801d102e 0x6600280190fc6) (w 0x196200ec00300ca 0x5423c401f9362 0x2bc44382d30062 0x2c00782631aaa))) (q (q (w 0x32dc394869b010a 0x4c002870b12fe 0x32400b400b8032 0x204c09d85130752) (w 0x1b2c40c87e3185a 0x164c10140158e16 0x51c1ab8c0f0946 0x35541e382e505c2)) (q (w 0x11c430480150066 0x1f8c29480210002 0x205c411881f1032 0x1465b8729103a) (w 0x207432189b5003e 0x400588191046 0x11c00e80190026 0x2c14022400b800a)))) (q (q (q (w 0x15407640158016 0x32dc37a804b0002 0x1f7c00080ed07d2 0x4c00580150fb6) (w 0x1a00ac1630017 0x234c314856b053a 0x1f543e286210232 0x32dc34d8c9f0e2e)) (q (w 0x15742fc870b12fe 0x4c0028a2d137e 0x34427a80150936 0x2c00a808f0016) (w 0x1c03f8112800f 0x1e000800b0c42 0x912005c0630019 0x30447e802b0082))) (q (q (w 0x1c0108001000a 0x840bc80ce8027 0x12645184015800e 0xb4c69384190b06) (w 0x9446aa8263015e 0x32dc39486f50d36 0xc540078297002a 0x184385896312fe)) (q (w 0x142a080070026 0x35940bb800c801f 0x3c0a9801b02de 0x164280400d800e) (w 0x1c0058021000e 0x840ba816e8017 0x840bc8008801f 0x10646934009800e))))) (q (q (w 0xbc001822b0076 0x14003800f0012 0x343c61488f88007 0xefc1288d651136) (w 0x34410b80110016 0x1c002800302a6 0x18c09b4003801a 0x40038003017e)) (w 0x42 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h67 h69 h73 h95 h97 h112 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4024,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1058,(R (R Z2010 u111 111) u119 119),Z3317⟩,⟨⟨Z405,(R Z4150 u124 124),Z405,Z405⟩,Z1265,(R Z2196 u59 59),Z3575⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3765⟩,⟨(R (R Z829 u96 96) u112 112),Z1799,(R (R Z2726 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4047,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u82 Z1107 82),(R (R Z2061 u112 112) u120 120),Z3375⟩,⟨Z512,(R u82 Z1316 82),Z2233,Z3618⟩,⟨Z703,(R Z1525 u62 62),Z2511,Z3813⟩,⟨Z924,(R u98 Z1841 98),(R u56 Z2875 56),Z3935⟩⟩,⟨⟨⟨Z288,Z4091,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z2096,Z3458⟩,⟨Z545,(R (R Z1367 u31 31) u59 59),Z2294,Z3668⟩,⟨Z751,(R u34 (R u1 Z1663 1) 34),Z2594,Z3848⟩,⟨(R (R Z969 u67 67) u81 81),(R u69 Z1894 69),Z2948,Z3958⟩⟩,⟨⟨⟨Z335,Z4119,Z335,Z335⟩,Z1214,(R u98 Z2151 98),Z3517⟩,⟨Z598,(R u32 Z1407 32),(R u48 Z2342 48),Z3726⟩,⟨(R u48 Z786 48),Z1752,(R u56 Z2653 56),Z3885⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z3086,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u69 Z1065 69),(R u56 Z2017 56),Z3324⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1285 u73 73) u81 81),Z2211,Z3582⟩,⟨(R u69 Z652 69),Z1481,(R u63 Z2402 63),Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4054,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u82 Z1115 82),Z2065,Z3385⟩,⟨Z519,(R u82 Z1325 82),(R u48 Z2241 48),Z3633⟩,⟨Z720,(R u126 Z1535 126),(R (R Z2537 u81 81) u97 97),Z3826⟩,⟨Z936,Z1866,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3941⟩⟩,⟨⟨⟨Z309,Z4103,Z309,Z309⟩,(R u32 Z1184 32),(R (R Z2115 u73 73) u97 97),Z3464⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3683⟩,⟨(R Z772 u111 111),(R u34 Z1714 34),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R u18 Z973 18),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4126,(R u69 Z342 69),(R u69 Z342 69)⟩,Z1236,(R u98 Z2158 98),Z3536⟩,⟨Z613,Z1418,Z2362,Z3738⟩,⟨(R u32 Z791 32),Z1765,(R u56 Z2664 56),Z3897⟩,⟨Z1023,Z1958,(R (R Z3093 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),(R u56 (R u48 Z2025 48) 56),Z3328⟩,⟨(R u1 Z426 1),(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3595⟩,⟨(R u69 Z659 69),(R (R Z1497 u95 95) u125 125),(R u48 Z2453 48),Z3799⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R u56 Z2756 56),Z3924⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4059,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1141,Z2077,Z3397⟩,⟨Z528,Z1341,Z2258,Z3641⟩,⟨Z724,(R u32 Z1617 32),(R u34 (R u18 Z2551 18) 34),Z3831⟩,⟨Z941,Z1880,Z2921,Z3947⟩⟩,⟨⟨⟨Z319,Z4108,Z319,Z319⟩,(R u56 (R u32 Z1191 32) 56),(R u34 Z2122 34),Z3489⟩,⟨Z571,Z1394,(R Z2324 u111 111),Z3697⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2623,Z3866⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z2969,Z3970⟩⟩,⟨⟨⟨Z378,(R Z4131 u124 124),Z378,Z378⟩,Z1247,Z2170,Z3542⟩,⟨Z617,(R (R Z1446 u96 96) u124 124),(R u126 Z2374 126),Z3749⟩,⟨(R u48 (R u32 Z796 32) 48),Z1770,Z2700,Z3902⟩,⟨Z1038,(R Z1982 u55 55),(R u128 (R u126 Z3215 126) 128),Z4007⟩⟩⟩,⟨⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R u18 Z1089 18),(R u56 (R u48 Z2031 48) 56),Z3339⟩,⟨Z497,(R u18 Z1303 18),(R u48 Z2228 48),Z3613⟩,⟨Z671,(R u32 Z1502 32),(R (R u48 Z2460 48) u64 64),Z3805⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),(R u126 Z2788 126),Z3930⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4079,(R u69 Z275 69),(R u69 Z275 69)⟩,(R (R Z1155 u31 31) u55 55),Z2088,Z3424⟩,⟨Z532,Z1355,Z2276,Z3651⟩,⟨(R Z747 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨Z961,(R u69 Z1887 69),(R (R Z2935 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4114,(R u69 Z328 69),(R u69 Z328 69)⟩,(R u32 Z1199 32),(R u34 Z2132 34),Z3496⟩,⟨Z588,(R u32 Z1401 32),Z2329,Z3718⟩,⟨Z782,(R u98 Z1742 98),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),(R u126 Z2997 126),Z3975⟩⟩,⟨⟨⟨Z401,Z4144,Z401,Z401⟩,Z1256,(R Z2191 u59 59),Z3560⟩,⟨Z628,Z1455,(R u63 (R u48 Z2388 48) 63),Z3761⟩,⟨Z808,Z1789,Z2719,Z3908⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),(R u128 (R u126 Z3219 126) 128),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4026,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u69 Z1059 69),Z2011,Z3318⟩,⟨⟨(R u1 Z411 1),Z4153,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1268,Z2198,Z3577⟩,⟨(R u69 Z646 69),(R (R Z1471 u31 31) u61 61),(R u63 Z2398 63),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z2732,Z3915⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4048 u124 124),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u82 Z1109 82),(R (R Z2062 u112 112) u120 120),Z3380⟩,⟨Z513,(R u82 Z1319 82),(R u48 Z2235 48),Z3619⟩,⟨Z715,Z1532,Z2512,Z3816⟩,⟨Z926,Z1852,(R u56 Z2878 56),Z3937⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),Z2102,Z3460⟩,⟨Z548,Z1369,(R Z2297 u61 61),Z3670⟩,⟨Z752,(R u34 (R u1 Z1666 1) 34),Z2597,Z3849⟩,⟨Z970,(R u69 Z1898 69),Z2958,(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z336,Z4121,Z336,Z336⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2152 98),Z3519⟩,⟨Z600,(R u32 Z1411 32),(R u48 Z2344 48),Z3733⟩,⟨(R u48 (R u32 Z787 32) 48),Z1754,(R u56 Z2654 56),Z3886⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),Z3087,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4031,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u69 Z1069 69),(R u56 (R u48 Z2019 48) 56),Z3325⟩,⟨⟨(R u1 Z421 1),(R Z4160 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3589⟩,⟨(R u69 Z653 69),(R Z1494 u95 95),(R u48 Z2446 48),Z3789⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3920⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4055,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1129,Z2067,Z3388⟩,⟨Z522,(R u82 Z1328 82),(R u48 Z2242 48),Z3635⟩,⟨Z721,(R u126 Z1536 126),(R (R Z2538 u81 81) u97 97),Z3828⟩,⟨Z937,(R Z1874 u5 5),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3943⟩⟩,⟨⟨⟨Z310,Z4104,Z310,Z310⟩,(R u32 Z1187 32),(R (R Z2116 u73 73) u97 97),Z3465⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1391 u123 123),Z2307,Z3684⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1715 34),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨Z346,Z4127,Z346,Z346⟩,Z1239,(R u98 Z2160 98),Z3538⟩,⟨Z614,Z1423,(R u126 Z2363 126),Z3739⟩,⟨(R u48 Z792 48),Z1766,(R u56 Z2665 56),Z3898⟩,⟨Z1025,Z1965,(R (R Z3094 u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4038,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),(R u48 Z2026 48),Z3333⟩,⟨Z459,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3596⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3800⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),(R u56 Z2757 56),Z3926⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4060,(R u69 Z244 69),(R u69 Z244 69)⟩,(R (R Z1151 u31 31) u55 55),Z2080,Z3399⟩,⟨Z529,Z1343,(R (R Z2270 u112 112) u124 124),Z3642⟩,⟨Z725,(R u32 Z1618 32),(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨Z948,Z1881,Z2922,Z3949⟩⟩,⟨⟨⟨Z320,Z4109,Z320,Z320⟩,(R u56 Z1192 56),(R u34 Z2125 34),Z3491⟩,⟨Z574,(R u32 Z1395 32),(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨Z777,(R u98 Z1735 98),Z2636,Z3868⟩,⟨(R u18 Z986 18),(R u34 Z1918 34),Z2981,Z3971⟩⟩,⟨⟨⟨Z398,Z4141,Z398,Z398⟩,Z1248,Z2174,Z3543⟩,⟨Z618,Z1447,(R u126 Z2375 126),Z3756⟩,⟨(R u48 (R u32 Z797 32) 48),Z1777,Z2706,Z3904⟩,⟨(R Z1044 u5 5),(R Z1983 u55 55),(R u128 (R u126 Z3216 126) 128),Z4011⟩⟩⟩,⟨⟨⟨⟨Z185,Z4043,Z185,Z185⟩,(R u18 Z1094 18),Z2041,Z3341⟩,⟨Z498,(R u18 Z1305 18),(R u48 Z2229 48),Z3614⟩,⟨Z680,(R u32 Z1503 32),(R (R u48 Z2461 48) u64 64),Z3806⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1837 98),(R Z2802 u120 120),Z3932⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4081,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1161,Z2089,Z3434⟩,⟨Z534,(R (R Z1363 u31 31) u59 59),Z2281,Z3661⟩,⟨(R Z748 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3841⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1888 69),(R (R Z2938 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4116,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u56 (R u32 Z1200 32) 56),(R u34 Z2134 34),Z3498⟩,⟨Z590,Z1403,(R u48 Z2330 48),Z3719⟩,⟨(R u32 Z783 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R u126 Z2998 126),Z3976⟩⟩,⟨⟨⟨Z402,Z4147,Z402,Z402⟩,Z1259,Z2192,Z3564⟩,⟨Z630,Z1464,(R u63 (R u48 Z2390 48) 63),Z3762⟩,⟨Z814,(R (R Z1794 u67 67) u97 97),(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨(R u69 Z1052 69),(R Z2006 u111 111),(R u126 Z3222 126),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4027,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u69 Z1063 69),(R u48 Z2013 48),Z3319⟩,⟨⟨(R u1 Z415 1),Z4155,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1274,Z2200,Z3578⟩,⟨Z647,(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2745,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4051,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u82 Z1113 82),(R (R Z2063 u112 112) u120 120),Z3382⟩,⟨Z517,(R u82 Z1322 82),(R u48 Z2236 48),Z3620⟩,⟨Z718,(R u126 Z1533 126),Z2513,Z3817⟩,⟨Z934,Z1854,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z305,Z4097,Z305,Z305⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z3462⟩,⟨Z557,Z1381,(R Z2299 u61 61),Z3680⟩,⟨Z755,(R u34 (R u1 Z1668 1) 34),Z2598,Z3854⟩,⟨(R u18 Z971 18),(R Z1899 u97 97),(R (R Z2959 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z4122 u124 124),(R u69 Z340 69),(R u69 Z340 69)⟩,(R (R Z1234 u96 96) u120 120),(R u98 Z2154 98),Z3521⟩,⟨Z606,(R u32 Z1412 32),(R Z2354 u62 62),Z3735⟩,⟨(R u32 Z789 32),Z1763,Z2655,Z3895⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z3091,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4032 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,(R u48 Z2020 48),Z3326⟩,⟨⟨(R u1 Z423 1),(R Z4165 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3591⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R u48 Z2448 48),Z3791⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4057,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1132,Z2070,Z3390⟩,⟨Z524,(R u82 Z1332 82),Z2247,Z3637⟩,⟨Z722,(R u126 Z1545 126),(R (R Z2539 u81 81) u97 97),Z3829⟩,⟨Z938,(R Z1875 u5 5),Z2912,Z3944⟩⟩,⟨⟨⟨Z317,Z4106,Z317,Z317⟩,(R u56 Z1189 56),Z2117,Z3467⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1392 u95 95) u123 123),Z2309,Z3686⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3862⟩,⟨(R u18 Z982 18),(R u34 Z1911 34),Z2965,Z3967⟩⟩,⟨⟨⟨Z353,Z4128,Z353,Z353⟩,Z1241,(R u98 Z2161 98),Z3539⟩,⟨Z615,Z1428,Z2364,Z3745⟩,⟨(R u48 (R u32 Z793 32) 48),Z1768,Z2671,Z3900⟩,⟨Z1027,Z1971,(R (R Z3096 u59 59) u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1087 18),(R u56 (R u48 Z2028 48) 56),Z3335⟩,⟨Z469,(R u18 Z1299 18),Z2223,Z3602⟩,⟨(R u69 Z664 69),Z1500,(R (R u48 Z2458 48) u64 64),Z3801⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R Z2778 u62 62),Z3928⟩⟩,⟨⟨⟨Z247,Z4062,Z247,Z247⟩,(R (R Z1153 u31 31) u55 55),Z2083,Z3417⟩,⟨Z530,Z1344,(R (R Z2274 u112 112) u124 124),Z3644⟩,⟨Z729,(R u32 Z1620 32),(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨Z950,(R u69 Z1882 69),(R (R Z2933 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4111,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u32 Z1196 32),(R u34 Z2128 34),Z3493⟩,⟨Z575,(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨(R u32 Z780 32),(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),(R Z2990 u62 62),Z3973⟩⟩,⟨⟨⟨Z399,Z4142,Z399,Z399⟩,Z1251,Z2179,Z3553⟩,⟨Z621,Z1452,(R Z2377 u112 112),Z3758⟩,⟨Z804,Z1778,Z2707,Z3906⟩,⟨(R Z1046 u5 5),(R Z1984 u55 55),(R u128 (R u126 Z3217 126) 128),(R Z4013 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4044,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1095 18),Z2044,Z3352⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1306 18),(R u48 Z2230 48),Z3616⟩,⟨Z694,(R u32 Z1512 32),Z2488,Z3809⟩,⟨Z917,(R u98 Z1839 98),(R u56 Z2871 56),Z3933⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4083,(R u69 Z282 69),(R u69 Z282 69)⟩,(R Z1176 u95 95),Z2091,Z3437⟩,⟨Z536,(R (R Z1364 u31 31) u59 59),Z2283,Z3663⟩,⟨(R Z749 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3842⟩,⟨(R (R Z966 u67 67) u81 81),Z1892,Z2946,Z3955⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4117,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u56 (R u32 Z1202 32) 56),(R u98 Z2145 98),Z3500⟩,⟨Z593,Z1404,(R u48 Z2331 48),Z3721⟩,⟨(R u48 Z784 48),Z1746,Z2647,Z3883⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R Z3015 u124 124),Z3978⟩⟩,⟨⟨⟨Z403,Z4148,Z403,Z403⟩,Z1260,(R Z2193 u59 59),Z3572⟩,⟨Z631,(R Z1468 u31 31),(R u63 (R u48 Z2392 48) 63),Z3763⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z1795 u67 67) u97 97),(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨Z1053,(R (R Z2008 u111 111) u119 119),(R u126 (R Z3228 u125 125) 126),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4028,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,(R u48 Z2016 48),Z3321⟩,⟨⟨(R u1 Z417 1),(R Z4156 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1282 u73 73) u81 81),Z2205,Z3579⟩,⟨Z648,Z1479,(R u63 Z2401 63),Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4053,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u82 Z1114 82),Z2064,Z3384⟩,⟨Z518,(R u82 Z1323 82),(R u48 Z2240 48),Z3632⟩,⟨Z719,Z1534,Z2525,Z3823⟩,⟨Z935,Z1855,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3940⟩⟩,⟨⟨⟨Z308,(R Z4099 u124 124),Z308,Z308⟩,Z1182,(R (R Z2114 u73 73) u97 97),Z3463⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3682⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1669 1) 34),Z2610,Z3858⟩,⟨(R u18 Z972 18),Z1905,(R (R Z2960 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4125,(R u69 Z341 69),(R u69 Z341 69)⟩,Z1235,(R u98 Z2157 98),Z3524⟩,⟨Z612,(R u32 Z1413 32),(R u126 Z2361 126),Z3737⟩,⟨(R u48 Z790 48),Z1764,Z2656,Z3896⟩,⟨(R u82 Z1012 82),Z1955,(R (R Z3092 u59 59) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),(R u56 Z2021 56),Z3327⟩,⟨(R u1 Z424 1),(R u18 Z1290 18),(R Z2220 u123 123),Z3594⟩,⟨(R u69 Z658 69),(R (R Z1496 u95 95) u125 125),(R u48 Z2450 48),Z3792⟩,⟨(R u82 Z906 82),(R u34 Z1814 34),Z2753,Z3923⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4058,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1135,Z2076,Z3395⟩,⟨Z525,(R u82 Z1334 82),Z2253,Z3639⟩,⟨Z723,(R u126 Z1546 126),Z2541,Z3830⟩,⟨Z940,(R Z1877 u5 5),Z2920,Z3945⟩⟩,⟨⟨⟨Z318,Z4107,Z318,Z318⟩,(R u32 Z1190 32),(R u34 Z2119 34),Z3488⟩,⟨Z565,(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3688⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1723 34),(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z2968,Z3969⟩⟩,⟨⟨⟨Z377,Z4130,Z377,Z377⟩,Z1242,Z2166,Z3540⟩,⟨Z616,(R (R Z1442 u96 96) u124 124),(R u126 Z2365 126),Z3747⟩,⟨(R u48 Z795 48),Z1769,(R (R Z2699 u120 120) u124 124),Z3901⟩,⟨Z1032,(R Z1979 u55 55),(R u128 (R u126 Z3214 126) 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4040,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1088 18),(R u48 Z2029 48),Z3337⟩,⟨(R Z483 u2 2),(R u18 Z1302 18),(R u48 Z2224 48),Z3603⟩,⟨(R Z667 u73 73),(R u32 Z1501 32),(R (R u48 Z2459 48) u64 64),Z3803⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),(R u126 Z2787 126),Z3929⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z4063 u124 124),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R (R Z1154 u31 31) u55 55),Z2086,Z3422⟩,⟨Z531,Z1349,(R (R Z2275 u112 112) u124 124),Z3649⟩,⟨Z735,(R u32 Z1623 32),(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨Z952,Z1886,(R (R Z2934 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z4112 u124 124),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u56 (R u32 Z1197 32) 56),(R u34 Z2131 34),Z3495⟩,⟨Z581,(R u32 Z1400 32),(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨(R u48 Z781 48),(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3880⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R Z2991 u62 62),Z3974⟩⟩,⟨⟨⟨Z400,Z4143,Z400,Z400⟩,Z1254,Z2185,Z3559⟩,⟨Z622,Z1453,(R u63 (R u48 Z2385 48) 63),Z3760⟩,⟨Z805,Z1780,Z2710,Z3907⟩,⟨(R Z1048 u5 5),Z1997,(R u128 (R u126 Z3218 126) 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4045,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u82 Z1103 82),(R (R Z2058 u112 112) u120 120),Z3353⟩,⟨(R (R Z510 u66 66) u73 73),Z1311,Z2231,Z3617⟩,⟨Z695,(R u32 Z1514 32),Z2499,Z3810⟩,⟨Z922,(R u98 Z1840 98),(R u56 Z2872 56),Z3934⟩⟩,⟨⟨⟨Z287,Z4088,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2093,Z3456⟩,⟨Z544,(R (R Z1366 u31 31) u59 59),Z2285,Z3665⟩,⟨(R Z750 u31 31),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3847⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1893 69),Z2947,Z3956⟩⟩,⟨⟨⟨Z334,Z4118,Z334,Z334⟩,Z1211,(R u98 Z2148 98),Z3505⟩,⟨Z595,(R u32 Z1406 32),(R u48 Z2333 48),Z3722⟩,⟨(R u32 Z785 32),Z1751,(R u56 Z2652 56),Z3884⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z3085,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z404,(R Z4149 u124 124),Z404,Z404⟩,Z1262,(R Z2195 u59 59),Z3574⟩,⟨Z634,(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3764⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z1796 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R u69 Z1057 69),(R (R Z2009 u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
