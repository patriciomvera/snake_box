import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1872382 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1875992) (lf 90119) (lf 90119)) (lf 11879686285) (lf 15906480331) (lf 62129722695729)) (node (node (lf 43433863553039) (lf 131953073193006) (lf 43433863553039) (lf 43433863553039)) (lf 3825639475) (lf 14564368595) (lf 136904768684216)) (node (node (lf 10330573028832560971784) (lf 126458199326806) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 103366643826858) (lf 139103053766869) (lf 3522881)) (node (lf 1876141) (lf 56630687899719) (lf 136904835915977) (lf 3506539))) (node (node (node (lf 11208351879) (lf 119857237147676) (lf 11208351879) (lf 11208351879)) (lf 96218744414351) (lf 62127843434573) (lf 1666395641519685682)) (node (node (lf 26939175854093) (lf 136351656640566) (lf 26939175854093) (lf 26939175854093)) (lf 1499191) (lf 119311441748119) (lf 3195139)) (node (node (lf 12550627467) (lf 15704342629) (lf 12550627467) (lf 12550627467)) (lf 103916399665309) (lf 193520221225040) (lf 3457357)) (node (lf 8486285992611741450374) (lf 1646665) (lf 1630362445917470762) (lf 3539315))) (node (node (node (lf 1138699) (lf 12886237248) (lf 1138699) (lf 1138699)) (lf 97318524493969) (lf 1728595) (lf 68727329415221)) (node (node (lf 10403094675) (lf 113262583201856) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 136903762043093) (lf 3522835)) (node (node (lf 121508719730843) (lf 136355146301546) (lf 121508719730843) (lf 121508719730843)) (lf 532535) (lf 1908965) (lf 3490135)) (node (lf 15637815465) (lf 1663051) (lf 68726792478797) (lf 3539325))) (node (node (node (lf 13624500363) (lf 16241680498) (lf 13624500363) (lf 13624500363)) (lf 63225610002451) (lf 133605361361107) (lf 9298276040562678857908)) (node (node (lf 47830433718291) (lf 16107044931) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184553) (lf 120960977617050) (lf 3326251)) (node (lf 352291) (lf 680003) (lf 15504007335) (lf 3162467)) (node (lf 8633913991695816810658) (lf 129207314768011) (lf 8855504637150434525356) (lf 126453501706256)))) (node (node (node (node (lf 1138823) (lf 16241279000) (lf 1138823) (lf 1138823)) (lf 8707709976289488486540) (lf 14832738445) (lf 1657386792527724592)) (node (node (lf 9731956871) (lf 102266795671606) (lf 9731956871) (lf 9731956871)) (lf 7852204085) (lf 14832836821) (lf 1711436585663037500)) (node (node (lf 32437539397643) (lf 136353804124246) (lf 32437539397643) (lf 32437539397643)) (lf 1548349) (lf 139103053766813) (lf 3260741)) (node (lf 56628540137479) (lf 56630687883271) (lf 136905372803241) (lf 3285391))) (node (node (node (lf 13356032135) (lf 128653330300956) (lf 13356032135) (lf 13356032135)) (lf 792729753094504590) (lf 62127843434513) (lf 134706483585203)) (node (node (lf 10035389090457605750792) (lf 113262180548666) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3691405335) (lf 118761685827734) (lf 3326211)) (node (node (lf 120409073868939) (lf 16242221170) (lf 120409073868939) (lf 120409073868939)) (lf 139100906021021) (lf 106994141352965631956762658) (lf 3457359)) (node (lf 3288670247) (lf 7047028745) (lf 15906726091) (lf 3252619))) (node (node (node (lf 5033385995) (lf 14362001443) (lf 5033385995) (lf 5033385995)) (lf 132504104607917) (lf 63228026200147) (lf 112434528969722038816768052)) (node (node (lf 12013756563) (lf 15369502784) (lf 12013756563) (lf 12013756563)) (lf 31339772715033) (lf 136354006221000) (lf 3178789)) (node (node (lf 8117414155484147122316) (lf 138554572243056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 450607) (lf 57731273482311) (lf 3440987)) (node (lf 8560118009301034123400) (lf 58829979623499) (lf 68727060930605) (lf 9663963152))) (node (node (node (lf 24740957888523) (lf 16912769148) (lf 24740957888523) (lf 24740957888523)) (lf 100617462112403) (lf 133605361344659) (lf 1693419988130267224)) (node (node (lf 12282159251) (lf 119860592590926) (lf 12282159251) (lf 12282159251)) (lf 1116998273120780456) (lf 6241869909) (lf 3162419)) (node (lf 1400995) (lf 696397) (lf 66528037642343) (lf 3408231)) (node (lf 1417261) (lf 1053962173263995018) (lf 1974503) (lf 136349106503696)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (lf 3154436111) (lf 1504246261309063182) (lf 16175145169)) (node (node (lf 11745222795) (lf 117659958689846) (lf 11745222795) (lf 11745222795)) (lf 12416622771) (lf 14832803989) (lf 139104664395965)) (node (node (lf 10537361547) (lf 126458467762266) (lf 10537361547) (lf 10537361547)) (lf 68723570860061) (lf 995415378645057692) (lf 3342663)) (node (lf 96218610196615) (lf 118210990497927) (lf 8855486620552901755048) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 138548935098396) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688721) (lf 7583965201) (lf 134156727763122)) (node (node (lf 1204243) (lf 15369453626) (lf 1204243) (lf 1204243)) (lf 101717107957911) (lf 5973401673) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 16913309820) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 139101174472861) (lf 1089997568963535010) (lf 3293523)) (node (lf 7046832169) (lf 15638012103) (lf 15772442827) (lf 3506553))) (node (node (node (lf 10403029131) (lf 1876003) (lf 10403029131) (lf 10403029131)) (lf 132503030800529) (lf 50033618214931) (lf 136905641320629)) (node (node (lf 15944596496403) (lf 133053792796736) (lf 15944596496403) (lf 15944596496403)) (lf 66524279021593) (lf 1558296054712647754) (lf 3309861)) (node (lf 10335993998) (lf 1441187618913452080) (lf 1612345848116297766) (lf 3318163)) (node (lf 90068884532267570048622626) (lf 58829174300683) (lf 132507057873101) (lf 102264245534736))) (node (node (node (lf 95118293049483) (lf 11677491246) (lf 95118293049483) (lf 95118293049483)) (lf 102816619585683) (lf 1089990970819895442) (lf 136905641238745)) (node (node (lf 14429642887) (lf 128656685744206) (lf 14429642887) (lf 14429642887)) (lf 4094124059) (lf 51133398294557) (lf 3522871)) (node (lf 10773348927599370633250) (lf 1876169) (lf 66527500754985) (lf 3178857)) (node (lf 7315267629) (lf 6241755211) (lf 1925327) (lf 11677319192)))) (node (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (lf 11879702699) (lf 13893197967) (lf 64329148555347)) (node (node (lf 13892968591) (lf 126456051843126) (lf 13892968591) (lf 13892968591)) (lf 12416622741) (lf 1540279456911474710) (lf 139104597278908)) (node (node (lf 102814874558603) (lf 136354072559706) (lf 102814874558603) (lf 102814874558603)) (lf 106115557187765) (lf 193520221225040) (lf 3293515)) (node (lf 127005875364007) (lf 1035945575865450695) (lf 59930565173323) (lf 3391859))) (node (node (node (lf 92368641532038) (lf 12215148598) (lf 92368641532038) (lf 92368641532038)) (lf 91880723694654925561987088) (lf 132505178579089) (lf 68727597867123)) (node (node (lf 3422773267) (lf 133053390143546) (lf 3422773267) (lf 3422773267)) (lf 101167352135846) (lf 66526426882073) (lf 3244303)) (node (node (lf 10478164998020038557708) (lf 136354877866086) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 9298023808194401632412) (lf 860261) (lf 3359063)) (node (lf 12416524455) (lf 15638143177) (lf 1941613) (lf 3391869))) (node (node (node (lf 11476787339) (lf 15704342563) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 102158438002440724053245970) (lf 139104933028021)) (node (node (lf 116560313360530) (lf 14630469699) (lf 116560313360530) (lf 116560313360530)) (lf 106115288719529) (lf 121510733439179) (lf 3309863)) (node (lf 12953297041) (lf 12953526449) (lf 128108608643271) (lf 3473761)) (node (lf 129205167038635) (lf 120410282221707) (lf 130307900154029) (lf 117657408552976))) (node (node (node (lf 918828892453732493) (lf 11677769774) (lf 918828892453732493) (lf 918828892453732493)) (lf 6863008549520194945170) (lf 7852433491) (lf 136905574121688)) (node (node (lf 48929945346069) (lf 138552290541646) (lf 48929945346069) (lf 48929945346069)) (lf 103916399648923) (lf 8389369941) (lf 3162431)) (node (lf 1417385) (lf 125358554317000) (lf 62129453998121) (lf 3359083)) (node (lf 12684992683) (lf 7315496973) (lf 1695919) (lf 548888))))) (node (node (node (node (node (lf 286727) (lf 15435874328) (lf 286727) (lf 286727)) (lf 15906250925) (lf 14832771277) (lf 62129454063665)) (node (node (lf 9961448974183116652550) (lf 133052584837166) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 7852171315) (lf 14832804051) (lf 1121530463204868280)) (node (node (lf 1269787) (lf 128657222615126) (lf 1269787) (lf 1269787)) (lf 103366643826842) (lf 121510733455517) (lf 3547567)) (node (lf 1876149) (lf 56630687948871) (lf 136904835915945) (lf 3178861))) (node (node (node (lf 13355835527) (lf 10469810204) (lf 13355835527) (lf 13355835527)) (lf 11745452199) (lf 5436465225) (lf 1666395090623021106)) (node (node (lf 26939175854089) (lf 138550679928886) (lf 26939175854089) (lf 26939175854089)) (lf 3825655859) (lf 119311441649815) (lf 3227907)) (node (node (lf 14698111115) (lf 15705350250) (lf 14698111115) (lf 14698111115)) (lf 139100906021045) (lf 1859683) (lf 3359055)) (node (lf 8486322021408760414342) (lf 5436416071) (lf 1630362445917274154) (lf 3277173))) (node (node (node (lf 1812062219) (lf 1335363) (lf 1812062219) (lf 1812062219)) (lf 106114751783057) (lf 50033618231379) (lf 68727597867093)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 31339772813337) (lf 136903762043081) (lf 3522841)) (node (node (lf 12684861581) (lf 138554169589866) (lf 12684861581) (lf 12684861581)) (lf 532527) (lf 1941733) (lf 3539287)) (node (lf 12416524425) (lf 50033081294923) (lf 68726792478765) (lf 3383707))) (node (node (node (lf 7453250302387237781643) (lf 16643981347) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878437907) (lf 133605361377491) (lf 2039929)) (node (node (lf 30238247673863) (lf 16643981379) (lf 30238247673863) (lf 30238247673863)) (lf 864792845495992488) (lf 120960977551514) (lf 3506477)) (node (lf 417827) (lf 811075) (lf 15503777959) (lf 3309923)) (node (lf 8633859947400709554314) (lf 1053962173398221003) (lf 9298226494919463764140) (lf 128652524994576)))) (node (node (node (node (lf 1204359) (lf 16643981336) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 8707854109071898132620) (lf 1657386792259289136)) (node (node (lf 96216999387271) (lf 105565330604086) (lf 96216999387271) (lf 96216999387271)) (lf 7852236853) (lf 16443449557) (lf 1711436585662906428)) (node (node (lf 50029725442059) (lf 138552827412566) (lf 50029725442059) (lf 50029725442059)) (lf 35738222026781) (lf 139103053717661) (lf 3293509)) (node (lf 88858040197222780681601030) (lf 98531217821732469624815622) (lf 136904835670185) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 7583965261) (lf 133605898215603)) (node (node (lf 10035389090457605734408) (lf 117660227125306) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3691307031) (lf 118211594469526) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 16643981413) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 139101174472885) (lf 106994141370980030466244642) (lf 3490127)) (node (lf 3825541159) (lf 99135754527527676485877768) (lf 15906726059) (lf 3375481))) (node (node (node (lf 5033517067) (lf 14362632278) (lf 5033517067) (lf 5033517067)) (lf 132503030833297) (lf 50033483997203) (lf 112434676543674628493180980)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 66524279136281) (lf 136354006204616) (lf 3195173)) (node (node (lf 1269911) (lf 136355683172466) (lf 1269911) (lf 1269911)) (lf 1432179869768663086) (lf 57731273482279) (lf 3473755)) (node (lf 1400875) (lf 58829040082955) (lf 68726792233005) (lf 10939924496))) (node (node (node (lf 24740957921293) (lf 100067235512366) (lf 24740957921293) (lf 24740957921293)) (lf 133602945179827) (lf 1089990970954121427) (lf 1693419988130267192)) (node (node (lf 14429642899) (lf 13825253454) (lf 14429642899) (lf 14429642899)) (lf 1116998273120764072) (lf 8389369947) (lf 3277107)) (node (lf 1466531) (lf 11953940565911115726914) (lf 62129454243913) (lf 3424615)) (node (lf 3288703019) (lf 1053962173398212746) (lf 1974479) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 95667980976156) (lf 1335443) (lf 1335443)) (lf 11142049619144025096206) (lf 1504246261309030414) (lf 16175145137)) (node (node (lf 13892706443) (lf 119858981978166) (lf 13892706443) (lf 13892706443)) (lf 12685058227) (lf 16443416725) (lf 139104127525053)) (node (node (lf 12550643867) (lf 128657491050586) (lf 12550643867) (lf 12550643867)) (lf 68723839311901) (lf 1135028616763703452) (lf 3424585)) (node (lf 100616656707719) (lf 127008023109831) (lf 9150634525732254580904) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 11677319203) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672337) (lf 132505178595533) (lf 1099011914909499570)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 8120901719) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 128658296356966) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 139100905971869) (lf 1089999767986790562) (lf 3342675)) (node (lf 7046897705) (lf 13490512009) (lf 15772442795) (lf 3187075))) (node (node (node (lf 11476770955) (lf 1876131) (lf 11476770955) (lf 11476770955)) (lf 8855301943827497320616) (lf 63227757748243) (lf 139104664576213)) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (lf 94298575369917379513745432) (lf 1558296054712647706) (lf 3326245)) (node (lf 1286289) (lf 106115557171377) (lf 1612345848116068390) (lf 3375457)) (node (lf 102816082665643) (lf 58829979607051) (lf 132507057873069) (lf 105562780467216))) (node (node (node (lf 774704907479523466) (lf 113261375242286) (lf 774704907479523466) (lf 774704907479523466)) (lf 133603213631667) (lf 1089990970954113170) (lf 136905641238713)) (node (node (lf 14429905047) (lf 131955220676686) (lf 14429905047) (lf 14429905047)) (lf 3959840795) (lf 68725718605901) (lf 3211577)) (node (lf 1384611) (lf 1745101) (lf 57731273269289) (lf 3211625)) (node (lf 7315365933) (lf 7315497035) (lf 1925295) (lf 12214255640)))) (node (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 13893165199) (lf 64329148424243)) (node (node (lf 7600842263877932630150) (lf 128655075131446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16443187381) (lf 1540279456911376406) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 138553095848026) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187757) (lf 23623073880) (lf 3342667)) (node (lf 127005338427527) (lf 963883583378350214) (lf 59930565173291) (lf 3424627))) (node (node (node (lf 109960827576454) (lf 12482723875) (lf 109960827576454) (lf 109960827576454)) (lf 106114751783085) (lf 941365585509941392) (lf 66528306159701)) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (lf 101167352135830) (lf 5973385241) (lf 3375377)) (node (node (lf 10537361549) (lf 138553901154406) (lf 10537361549) (lf 10537361549)) (lf 9298010295745849426076) (lf 893029) (lf 3408215)) (node (lf 15637749927) (lf 14564270217) (lf 68727060930667) (lf 3416479))) (node (node (node (lf 13624270987) (lf 15704809578) (lf 13624270987) (lf 13624270987)) (lf 63225610018867) (lf 102158438020455122562727954) (lf 9298276040563618513076)) (node (node (lf 116560313417877) (lf 1876035) (lf 116560313417877) (lf 116560313417877)) (lf 136902151184567) (lf 121510733439131) (lf 3162411)) (node (lf 12886179984) (lf 106115490054320) (lf 15638257863) (lf 3490145)) (node (lf 102816082649227) (lf 129206375243915) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 1171471) (lf 15369355310) (lf 1171471) (lf 1171471)) (lf 8929043885775664726162) (lf 5704933397) (lf 136905574121656)) (node (node (lf 10330573011789929414664) (lf 119861129461846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103916399583387) (lf 6241820701) (lf 3277119)) (node (lf 1482921) (lf 1630279) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 11611234445) (lf 100344827939109294114947084) (lf 1080992568866095278) (lf 13825064984))))) (node (node (node (node (node (lf 548871) (lf 15704342552) (lf 548871) (lf 548871)) (lf 12684992653) (lf 14027432077) (lf 1657386792527921232)) (node (node (lf 9731956875) (lf 136351119769646) (lf 9731956875) (lf 9731956875)) (lf 4094107701) (lf 16443416787) (lf 2072701)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (lf 103366643761306) (lf 139103053766861) (lf 3178821)) (node (lf 1026919682631073954) (lf 47834057990151) (lf 128108608430249) (lf 3244397))) (node (node (node (lf 11208417415) (lf 15369207836) (lf 11208417415) (lf 11208417415)) (lf 11745452175) (lf 7583965263) (lf 134706483716307)) (node (node (lf 26939175837705) (lf 105565599039546) (lf 26939175837705) (lf 26939175837705)) (lf 31339772796951) (lf 118761685926086) (lf 3260675)) (node (node (lf 14698373275) (lf 16107044965) (lf 14698373275) (lf 14698373275)) (lf 103916399599773) (lf 63229100089443) (lf 3408207)) (node (lf 8486322024707295297670) (lf 7047028807) (lf 1630361895557480490) (lf 3309941))) (node (node (node (lf 2885804043) (lf 13825064995) (lf 2885804043) (lf 2885804043)) (lf 132504104607919) (lf 63227757764691) (lf 68727597867061)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (lf 35737953558553) (lf 119311374647496) (lf 3244315)) (node (node (lf 14832345229) (lf 133057014022256) (lf 14832345229) (lf 14832345229)) (lf 483383) (lf 2007269) (lf 3359067)) (node (lf 15637881001) (lf 58829174317131) (lf 59930564993069) (lf 9663873040))) (node (node (node (lf 1155085) (lf 16644333688) (lf 1155085) (lf 1155085)) (lf 92484965266054652776169490) (lf 120410953375891) (lf 66528306077785)) (node (node (lf 47830433718279) (lf 16912449603) (lf 47830433718279) (lf 47830433718279)) (lf 1116998273120780468) (lf 120410617757850) (lf 3522863)) (node (lf 811043) (lf 630857) (lf 1044962122311188646) (lf 3342691)) (node (lf 8633913990596238000266) (lf 981897982156300426) (lf 9298240007367613317292) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 16912449560) (lf 1335431) (lf 1335431)) (lf 26941189349391) (lf 1695823) (lf 16175177961)) (node (node (lf 11745239183) (lf 12214362166) (lf 11745239183) (lf 11745239183)) (lf 7852171285) (lf 14564368533) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 14630559834) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311931) (lf 139103053652125) (lf 3342661)) (node (lf 88859811120682653817520134) (lf 118211393167559) (lf 9150666052579048063176) (lf 3408241))) (node (node (node (lf 1122313) (lf 133051376877596) (lf 1122313) (lf 1122313)) (lf 35737416622097) (lf 7583965257) (lf 134156727894226)) (node (node (lf 11879456909) (lf 119859250413626) (lf 11879456909) (lf 11879456909)) (lf 11437233557518980268054) (lf 1777753) (lf 3449251)) (node (node (lf 1286173) (lf 16644874360) (lf 1286173) (lf 1286173)) (lf 106115557073053) (lf 133606435250403) (lf 3539279)) (node (lf 7046766631) (lf 14027399367) (lf 130307900334251) (lf 3424633))) (node (node (node (lf 80396297311661228071944203) (lf 14630469667) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 106114751733905) (lf 63227623530515) (lf 139104933028083)) (node (node (lf 14161436819) (lf 128655746220096) (lf 14161436819) (lf 14161436819)) (lf 66524279119897) (lf 1794139) (lf 3227941)) (node (node (lf 1269903) (lf 138554706460786) (lf 1269903) (lf 1269903)) (lf 1581121) (lf 57731273252903) (lf 3490139)) (node (lf 58826892337163) (lf 58829979639883) (lf 110016824868412175078228012) (lf 95667175669776))) (node (node (node (lf 42333143965709) (lf 102266258800686) (lf 42333143965709) (lf 42333143965709)) (lf 102816485367955) (lf 981902380739747986) (lf 1693419988130136120)) (node (node (lf 118209782145171) (lf 15369617486) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 6241869853) (lf 3309875)) (node (lf 1859747) (lf 1679561) (lf 62129454243881) (lf 3457383)) (node (lf 4094009387) (lf 1679437) (lf 1974447) (lf 10469212184)))) (node (node (node (node (lf 89070240874630) (lf 100066027552796) (lf 89070240874630) (lf 89070240874630)) (lf 97318524510375) (lf 1504245711217672206) (lf 1085497268139327664)) (node (node (lf 11745222791) (lf 12214640694) (lf 11745222791) (lf 11745222791)) (lf 16443154611) (lf 1761367) (lf 139104597410012)) (node (node (lf 14698127515) (lf 131956025983066) (lf 14698127515) (lf 14698127515)) (lf 68723570810909) (lf 1135028616763637916) (lf 3457353)) (node (lf 127005875314855) (lf 118211393151111) (lf 9150666052578913616040) (lf 3506545))) (node (node (node (lf 92918464454791) (lf 11678277678) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 132505178595529) (lf 133605831098546)) (node (node (lf 3422740499) (lf 128655343566906) (lf 3422740499) (lf 3422740499)) (lf 100617327796375) (lf 5973401625) (lf 3383707)) (node (node (lf 10478164998020038606868) (lf 131956831289446) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139100905906333) (lf 1876069) (lf 3391829)) (node (lf 7046766601) (lf 14564335817) (lf 129207851638955) (lf 3219847))) (node (node (node (lf 13624254603) (lf 15435874339) (lf 13624254603) (lf 13624254603)) (lf 8855234388183685070992) (lf 63228026183699) (lf 139104664576181)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (lf 106115288719541) (lf 1558296054712582170) (lf 3162407)) (node (lf 1581213) (lf 12953559225) (lf 1612345298024710182) (lf 3408225)) (node (lf 96218878664843) (lf 99740291233316286277107722) (lf 139104127639757) (lf 9664225296))) (node (node (node (lf 918820095555379338) (lf 117659421818926) (lf 918820095555379338) (lf 918820095555379338)) (lf 133602945163411) (lf 1744981) (lf 136905641107641)) (node (node (lf 118209782145159) (lf 133054732320846) (lf 118209782145159) (lf 118209782145159)) (lf 11584825526706189451290) (lf 51133398229021) (lf 3359035)) (node (lf 1417379) (lf 1876173) (lf 66528037642313) (lf 3309929)) (node (lf 90673421238059478307651596) (lf 6241787981) (lf 1892559) (lf 12482723864)))) (node (node (node (node (lf 13355786375) (lf 113260167282716) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 936862535504150670) (lf 1666395641519816786)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 16443220149) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 12550627475) (lf 15435874405) (lf 12550627475) (lf 12550627475)) (lf 106115557187741) (lf 23623073872) (lf 3391821)) (node (lf 127005875298439) (lf 1035941177416278150) (lf 59930564976683) (lf 3473779))) (node (node (node (lf 109962438189190) (lf 12483584058) (lf 109962438189190) (lf 109962438189190)) (lf 97318524526737) (lf 1080978823360118928) (lf 66528306159669)) (node (node (lf 5570453523) (lf 138550948364346) (lf 5570453523) (lf 5570453523)) (lf 101167352037526) (lf 5973286937) (lf 3490065)) (node (node (lf 12684861595) (lf 131957099724906) (lf 12684861595) (lf 12684861595)) (lf 9298023808193998979228) (lf 958565) (lf 3424599)) (node (lf 12416589993) (lf 15638012041) (lf 62129722712141) (lf 3441021))) (node (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 120410953392339) (lf 9150688575524852891828)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 121510733373595) (lf 3244331)) (node (lf 1335331) (lf 581699) (lf 15638257831) (lf 3514795)) (node (lf 129205167055019) (lf 129207314800843) (lf 139104127393965) (lf 9664503824))) (node (node (node (lf 43431850270731) (lf 126455514972206) (lf 43431850270731) (lf 43431850270731)) (lf 8929061900174174208146) (lf 7852433429) (lf 136905573990584)) (node (node (lf 10330573028832560988180) (lf 14362124374) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 102816351084699) (lf 6241755165) (lf 3350935)) (node (lf 1876137) (lf 47834058006599) (lf 108807751488355205353373736) (lf 3441003)) (node (lf 15906218155) (lf 14027432139) (lf 1974385) (lf 14362001432))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044888) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 15906611405) (lf 1657386792527921200)) (node (node (lf 96216999387275) (lf 138550143057966) (lf 96216999387275) (lf 96216999387275)) (lf 3825639445) (lf 14295916693) (lf 1711436585663037532)) (node (node (lf 50029725442067) (lf 133055269191766) (lf 50029725442067) (lf 50029725442067)) (lf 102816283967642) (lf 121510733389981) (lf 3195205)) (node (lf 1368103) (lf 56630151012359) (lf 136905372803273) (lf 3342701))) (node (node (node (lf 13355901063) (lf 126454307012636) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 5436465169) (lf 134706483716275)) (node (node (lf 10035389090457605750796) (lf 12482797626) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3825655847) (lf 118761685926038) (lf 3293443)) (node (node (lf 120409073868947) (lf 16108003440) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3440975)) (node (lf 1384489) (lf 4899528713) (lf 15906726115) (lf 3342709))) (node (node (node (lf 5033287691) (lf 13825761358) (lf 5033287691) (lf 5033287691)) (lf 106114751766673) (lf 47834460741651) (lf 68727329169461)) (node (node (lf 14161207443) (lf 12885729344) (lf 14161207443) (lf 14161207443)) (lf 66524816023607) (lf 136354006221012) (lf 3522845)) (node (node (lf 14832607389) (lf 136355548954736) (lf 14832607389) (lf 14832607389)) (lf 483375) (lf 1892455) (lf 3391835)) (node (lf 15637749897) (lf 43435877294091) (lf 68727060930637) (lf 85771570872336))) (node (node (node (lf 15944059559947) (lf 16912449571) (lf 15944059559947) (lf 15944059559947)) (lf 102816619602099) (lf 133605092909203) (lf 66528306077753)) (node (node (lf 47832447000599) (lf 117661569302606) (lf 47832447000599) (lf 47832447000599)) (lf 1116994424628740264) (lf 1810525) (lf 3211569)) (node (lf 1368227) (lf 696393) (lf 1908841) (lf 3359079)) (node (lf 8633913991695749628042) (lf 1053955576194228362) (lf 1974507) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 10469269532) (lf 1204363) (lf 1204363)) (lf 3288719375) (lf 1504246261309063238) (lf 16175177905)) (node (node (lf 13892722831) (lf 113261912113206) (lf 13892722831) (lf 13892722831)) (lf 93091568025198314593337364) (lf 16443482325) (lf 139104664527037)) (node (node (lf 10404224881745549475850) (lf 15369715802) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 33539064504349) (lf 1135028616763703500) (lf 3211591)) (node (lf 100617059377319) (lf 127008023060679) (lf 9150666052579048063144) (lf 3441009))) (node (node (node (lf 13745036271623) (lf 136349911810076) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446959) (lf 5436416017) (lf 134156727894194)) (node (node (lf 7674638247921714299016) (lf 12483076154) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107957927) (lf 48934106603545) (lf 3482023)) (node (node (lf 33537051025429) (lf 16912449637) (lf 33537051025429) (lf 33537051025429)) (lf 139101174472877) (lf 1053968771944571042) (lf 3277139)) (node (lf 3825606697) (lf 14564270279) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 9597722763) (lf 14631067738) (lf 9597722763) (lf 9597722763)) (lf 132504104607913) (lf 63228026216531) (lf 136905641320661)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023577) (lf 51133398212635) (lf 3260709)) (node (node (lf 1237135) (lf 138555109113976) (lf 1237135) (lf 1237135)) (lf 4362575929) (lf 1612345848116297798) (lf 3539291)) (node (lf 90067113590792198824411146) (lf 50033081278475) (lf 139104396091627) (lf 100065222246416))) (node (node (node (lf 95117487743115) (lf 105564793733166) (lf 95117487743115) (lf 95117487743115)) (lf 133603213615283) (lf 1089988771796639890) (lf 1693419987324829752)) (node (node (lf 12282159239) (lf 126457662455886) (lf 12282159239) (lf 12282159239)) (lf 4094124075) (lf 68725718605909) (lf 3506485)) (node (lf 335907) (lf 1745097) (lf 66527500755017) (lf 3506535)) (node (lf 4094042157) (lf 5436448843) (lf 1925351) (lf 1335320)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 97318524510351) (lf 13893198023) (lf 1990771)) (node (node (lf 13892706439) (lf 15369420854) (lf 13892706439) (lf 13892706439)) (lf 12685090997) (lf 1540279456911474758) (lf 139104597409980)) (node (node (lf 102814874558611) (lf 133055537627226) (lf 102814874558611) (lf 102814874558611)) (lf 68723570745373) (lf 1135028616360984732) (lf 3162443)) (node (lf 100617059360903) (lf 127008023044231) (lf 1925227) (lf 3359091))) (node (node (node (lf 110512261177481) (lf 12214255651) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446929) (lf 132505178595473) (lf 2007157)) (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (lf 828762948696850582) (lf 48934106505241) (lf 3358987)) (node (node (lf 10478164998020038606860) (lf 133056342933606) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 9298023808194401697948) (lf 827491) (lf 3424597)) (node (lf 11879653543) (lf 15638077641) (lf 1062978719843958954) (lf 3375485))) (node (node (node (lf 10403045515) (lf 15436374118) (lf 10403045515) (lf 10403045515)) (lf 8855301943827363070096) (lf 102157552558725185994768402) (lf 139104933028053)) (node (node (lf 116558702747794) (lf 14362001475) (lf 116558702747794) (lf 116558702747794)) (lf 136901614297269) (lf 1558295504352788506) (lf 3211559)) (node (lf 1581201) (lf 12953559217) (lf 15638257891) (lf 3440993)) (node (lf 102815948431499) (lf 129207314784459) (lf 139104127639725) (lf 113259361976336))) (node (node (node (lf 918828891648401546) (lf 119858445107246) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213598867) (lf 6241820755) (lf 136904835801273)) (node (node (lf 963870385950048390) (lf 136353267253326) (lf 963870385950048390) (lf 963870385950048390)) (lf 103916399648939) (lf 68725718605853) (lf 3522875)) (node (lf 1482915) (lf 1876181) (lf 66528037642281) (lf 3342697)) (node (lf 11879686315) (lf 7315529805) (lf 1892527) (lf 12885426200)))) (node (node (node (node (lf 10134610055) (lf 117658213859356) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 1712209) (lf 1666395641519816754)) (node (node (lf 9346855575561) (lf 133053121708086) (lf 9346855575561) (lf 9346855575561)) (lf 9002857885867424759956) (lf 119311441748167) (lf 3187075)) (node (node (lf 14698111123) (lf 15436914790) (lf 14698111123) (lf 14698111123)) (lf 139101174472891) (lf 23623041104) (lf 3440973)) (node (lf 8486322024707362447522) (lf 1035945575865442438) (lf 1630362445917470794) (lf 3506547))) (node (node (node (lf 109962438246537) (lf 12885426211) (lf 109962438246537) (lf 109962438246537)) (lf 106114751783081) (lf 1080978823360086160) (lf 68727329415253)) (node (node (lf 82814444134824463330082835) (lf 12885450816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 100617260679318) (lf 8120901657) (lf 3522833)) (node (node (lf 14832345243) (lf 133056611369066) (lf 14832345243) (lf 14832345243)) (lf 532539) (lf 1876195) (lf 3473751)) (node (lf 11879653513) (lf 8560262142083443769480) (lf 62129722712109) (lf 3506557))) (node (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (lf 63225475784723) (lf 133605092925651) (lf 9298262528114529304756)) (node (node (lf 30238247673875) (lf 15704342595) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184565) (lf 120960977617098) (lf 3309867)) (node (lf 319523) (lf 614467) (lf 15504007367) (lf 3539297)) (node (lf 129205167022219) (lf 120410416439435) (lf 9298240007368016167084) (lf 15369109520))) (node (node (node (lf 43431850270727) (lf 128654538260526) (lf 43431850270727) (lf 43431850270727)) (lf 1482805) (lf 102762974726248130400632852) (lf 1121530463204868280)) (node (node (lf 10330573028832560988168) (lf 15369683030) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 846779546229620890) (lf 8389369885) (lf 3408193)) (node (lf 1482925) (lf 56630151028807) (lf 136905372803303) (lf 3457387)) (node (lf 12685025453) (lf 14832738507) (lf 62129722695761) (lf 14630469656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17324a8c4630949 0x8dc43749538a76 0x8bc3e949558462 0x103a4aac9550f9a) (w 0xd8c2a74957884a 0x5942a8495986ba 0x1f0c3b3495b82be 0x257e25f880292bb)) (q (w 0x12fc40349618ad2 0x1acc3804963928e 0x257e4af89388e03 0x1e3a4b2c7af0f59) (w 0x132a4b3c7ad0f5e 0x15a443e4969876a 0xd0c1a0886a92d7 0x25be3d7875692db))) (q (q (w 0x25ce28f89718f5a 0x15a433449758cda 0x25e63e187aa92ef 0x153c4bdc95d0f55) (w 0x1bd24bec56912ee 0x10c43f046f58f86 0x1abc3b6497f926a 0xaea4c0c5550edb)) (q (w 0x12fc3fe49838372 0x261e3e1878a930b 0x1af24c4c40b06f1 0x9cc18046bd8eba) (w 0x2636218851e9317 0x22224c7c34710dd 0x21b24c8c33f0682 0x26124c9c343067e)))) (q (q (q (w 0x524cac51f0966 0x1ba24cbc16b04ee 0x3cc0a846e98f66 0x266e14d86609333) (w 0x26761d683b50951 0x267e30289870ecd 0x268633789670c0d 0x12a24d1c5bb0ad2)) (q (w 0xa4413c49a58ac6 0x7e40fe8696934f 0x235418e88bc9353 0xcc419488a49357) (w 0x1eec3aa49ab9356 0x212c00a49ad8f72 0x21ac04c888e935f 0x26ce04880149363))) (q (q (w 0x221a4dac86b1072 0x1d6a4d9c8691366 0x1e4c39449b78eba 0x1cae3ae872a8e53) (w 0x1d4c4dcc7c30e89 0x213e42780149377 0x524dec9b90f6d 0x210400a49bf90d2)) (q (w 0x20f641e80149383 0x1b4c1b586ab0e19 0x27161ef88c09387 0x271e46085f910dd) (w 0x52429c8530029 0x1a524e4c11f0246 0x1cf24e5c5430a8a 0x1f0c39c49cd8f5e))))) (q (q (q (q (w 0x20e641c8014939f 0x1c9a372c6b30dc9 0x14141bc49d1939a 0x275625988a093a7) (w 0x1ee24ebc9cf0ea5 0x6ec0c249d98f76 0x277604c815093b7 0x1ac6358875b0a39)) (q (w 0x21d418c823f0309 0x7fc45588ff1096 0x278611d818493bf 0x212e47f884b0309) (w 0x1a5a4f1c70506d5 0x6124f2c5430a8a 0x265a434c93110d2 0x1aac36949e78242))) (q (q (w 0x1ce424d46ab82e2 0x27a6326867c8da7 0x27824f5c9a5057d 0x7dc18049e1847e) (w 0x276a4f6c31b06b6 0x19f434085450ca2 0x151431749db82ce 0x27c618f830293df)) (q (w 0x5424f9c059060d 0x24c4e049f5824a 0x24c048887293ef 0x59c0b582be93f3) (w 0x48408e884e93f7 0x2440a849fd824a 0x2302500c12113ff 0xd2443749f793ee)))) (q (q (q (w 0x230444580991407 0xd0c1a089b0940b 0xd0441c4a05940a 0x47400a4a079382) (w 0x26b42904a098242 0x2836326862e9417 0x1c8a507c11f0029 0x284e3a98a118f86)) (q (w 0x1eec3a34a158826 0x134c50bc73b0e8f 0x286e3b585529433 0x286a50ec64d0cf1) (w 0x5ac15c4a1b8d5a 0xa4c15c4a1f82ce 0x278650f89e1043a 0x137a50fc7af0e4d))) (q (q (w 0x113c4884a2187be 0xc2c4184a23926e 0xc4c443430b861a 0x15a42a94a259026) (w 0x126c20988e6944f 0x28ae41a80149453 0x524fdc9fb0029 0x15143164847908e)) (q (w 0x59c0d04a2d8a7e 0xc641338300945f 0x15042a2867a9463 0x1abe35787909467) (w 0x21d43c8c4b31109 0x28de3e18778946b 0xb9251cc9670cdd 0xb9a172c2e902f6)))))) (q (q (q (q (q (w 0x1392174c17902fe 0x1e6a51dc3c10882 0x1f0c3cb4a3d8f5e 0x13941ff83e6947f) (w 0x290e04c8a4189c2 0x67a522c2710605 0x25c4290419f8372 0x29263d5866e948f)) (q (w 0x1eb434586ad0f79 0x3c407580148d5b 0x178e2a185e29497 0x293614882970605) (w 0xc0c18381f903c5 0x24c04b8a09149f 0x29463d9869c9413 0x294e0b880070d92))) (q (q (w 0x19b252ac63b0cd9 0xc241814a57897e 0x296e3dd879894b3 0x187c52eca3f0f55) (w 0x28261388a0894bf 0x1e663cc87bb0ed1 0x1a530c6230aaa 0x5234ec69f0d3a)) (q (w 0xd6a34fc0ef01d2 0x78c531c31b03ee 0x1de42d041e783ce 0x27643c647798d6a) (w 0x299e241851694cb 0xb1616282c71015 0x93c163c33b06b5 0x29ae0bc817b14d3)))) (q (q (q (w 0xde2536c12509c1 0x1acc37b4435886a 0x1bde31c868a8d67 0x29be27f83110d15) (w 0x291c52bc2cb14ad 0x3740a84a47897e 0x5b429f853094e3 0x1bd637a87b68a63)) (q (w 0x19ba539c4ff0d0d 0x182a290c52112e2 0x19ba53ac4310462 0x261c3914a778ad2) (w 0x29e631b8694930f 0x182a53dc4310c15 0xb2c3fe4a399472 0x274e28089d294fb))) (q (q (w 0x197253fc9c909c9 0x16e453c4a818916 0x136c1824a798c3a 0x2a163c9877e9507) (w 0x1a5a3bdc7bb0ef5 0x11ba543c5b90c6e 0xb641ad4a89890a 0x1e6c3d7877c9517)) (q (w 0x2a36047815a8f37 0x1a6a547c125060d 0x15a42904a91891e 0x1ecc38b45218862) (w 0x2a4e31c88f88e2f 0x28aa507ca0f1231 0x139254ac0970132 0x5a45274a9787ba))))) (q (q (q (q (w 0x1a6254cc307149f 0x8ac3044a9b863e 0x220411687e4953b 0x2a7e105822f045b) (w 0x1a32116c9550459 0x273c3c54aa18b76 0x2a962dd88d49547 0x36a553c2cb11a5)) (q (w 0x33e0678299091a 0x129c06dc3af0739 0x118c27242998956 0x2aae2dd86089553) (w 0x28ba556c7af0ed5 0xa425549839306 0x12241bc4aaf804a 0x84014841c9563))) (q (q (w 0x230404b89f69567 0x2ad601484a893ef 0x25e43914ab7804a 0x2ae61ff84e092f3) (w 0x54255dc0eb0955 0xe542554abd823e 0x297652e866c957f 0x1872560c17905d5)) (q (w 0x14c23cbc6b50f2e 0x197a561c5b70bde 0x2b1633c86810536 0x18e4563c4b90cd9) (w 0x2b2e0fc82289593 0x167a420c8411495 0x18dc33c4a7994f2 0x159c3404acd8ace)))) (q (q (q (w 0x2b4614882e2959f 0x19e433e81c50b21 0x2b560dc8a2e95a7 0x5256bc983057d) (w 0x1e3c30547ef8fde 0x1ad43db868c8f1f 0x1c52887048d6b 0xcc017870586d6)) (q (w 0x3f407f80d501a2 0x17dc2f9852e94a3 0x1a4414e866095b3 0x5ce0b9801495b7) (w 0x2b1633c85451589 0x19ea56ec273057d 0x9cc1834adf8ace 0xb540d082b895c3))) (q (q (w 0xc6c18241a182f6 0x270e4e1817095c7 0x1a52572c48b0d29 0xa7419e4ae78c9a) (w 0x14fc2974ae98d22 0x5f401b83788a5f 0xe6e1d7839a806f 0x144e28983730a29)) (q (w 0x129a28ac75d0f29 0x123c3164aeb88c6 0x2bbe23084e115db 0x2bc62c584c30cf1) (w 0x2bce33c81c50cf9 0x18d255ccab909c9 0x9a415d4af584e6 0xc416880fe95ef))))))) (q (q (q (q (q (q (w 0xf0c1e7870495f3 0x137c02f83e695f7 0x18a432e4afd89c2 0x4941814aff852a) (w 0x2c0e1a388891603 0x1ad626886b50e89 0x10443a2ca130a31 0x167a583c425160b)) (q (w 0xecc01e4b098b76 0x147a00ec1c3003a 0x2c3624d8b0b93ae 0x2c3e22884430e09) (w 0x13443bf87930e95 0x194413c477f8b4a 0xc02588c62d0c6a 0x19ba589c295053a))) (q (q (w 0x25ce2b484bf12e6 0x135258ac3930955 0x26ec28d4b1789d6 0x14543ad4b1989a6) (w 0x2c6e139862e8a2b 0x2c762b5842d0c09 0x147c58fca13081d 0x2c8e18483049643)) (q (w 0x2c9643782e10309 0x146a593c0e70fe1 0x181239ec73d12de 0x77c570496f884a) (w 0x2cae25f851a9653 0x153a596c1b7145d 0x1b62597c7630a56 0x6b40c586a70ea2)))) (q (q (q (w 0x1b662aa854f000e 0x13b444383291025 0x1f0c3694b3189d6 0x2cce25f87f08da7) (w 0x146a386c70d06d5 0x2cd63dc87bb0eaa 0x194c44384eb0d0e 0xaac24d4b378c6e)) (q (w 0x1f0c3b787390aaa 0x2ce63ad87530eba 0x153a59dc09302a1 0x169c316499f933e) (w 0x129459fc48b167b 0x2d0e25a87f09683 0x267a5a2c64f1679 0x1d024cfc569084a))) (q (q (w 0x2cdc59e47418eba 0x77c4cb4b478b72 0x2d1451a8b469693 0x21dc2f8839d1682) (w 0x29fe2d4883514fe 0x15a44bb89670c09 0x21b24b3c87d1102 0x25b44378345063e)) (q (w 0x1c0c3784b4190d6 0x2d1641a89c88de3 0x2d2e2528027094d 0x17c44394b3f967e) (w 0x2d1e5a38876969b 0x1e425a7cb4310e9 0x21d45a38b3d0c9e 0x2cf23c8ca7f167e))))) (q (q (q (q (w 0x1e463c884df091e 0x259e440842512cd 0x14623c8c5a90f21 0x2cf63028a7f8a2a) (w 0xc4459fc30110d9 0x1efc3464b478612 0xd6a5a8c75b0eba 0x17bc3c84b53849e)) (q (w 0x159c25686808f23 0x21cc21286050a32 0x25b443782e10be2 0x2d2c1ce84a496ab) (w 0x2d66212851c96af 0x1eec3aa85f110e6 0x18b431b86870f72 0x3cc2554b5b910e))) (q (q (w 0x2d7e16e868096bb 0x22042dc85a716b5 0x175444384eb0ba2 0x2d6e43d879106f2) (w 0x2c925b0c4250c11 0x159c33d829112da 0x20d456984ad167a 0x2cf2592c88110f6)) (q (w 0xb7433d84ad0ace 0x945174b6395a6 0x2d9e15c82bb16cb 0xae415d817b16c9) (w 0x2d6c26f887696cb 0x1e441bc84070802 0x18a4592479190f6 0x1d543c68b54964b)))) (q (q (q (w 0x1a1c0c287b90f76 0x21ec41a86370ca2 0x169c592862e96ab 0x17c4439842516aa) (w 0x2c9644087910b72 0x18a41358b630309 0x1d54256851896ab 0xb743dd82b913b6)) (q (w 0x194434381850f72 0x10945aa862f0c6e 0x20d42d385f110e6 0x22043c885b910f6) (w 0x2d564dd851c8f73 0xc3459f4b5b89a6 0x1ee45924b3f8612 0x17542ec888709d6))) (q (q (w 0x12042428ad28f73 0x1e4443d87b906f2 0x10945998b3c8f73 0x13ac44285f110e6) (w 0x15a42dc85d5110e 0x21f444087b9110a 0x18145518496964b 0x28d45a684250706)) (q (w 0x2c941bc845f10ea 0x22043dc88850ad2 0x1e4422085b910f6 0x125a3dcc5e710fa) (w 0xe0c5a184251616 0x1e4422085f110e6 0xde42e8888110fa 0x118c43a887b08c2)))))) (q (q (q (q (q (w 0x17463c887b910ee 0x12623c8c12510d9 0xae23dcc757139a 0x31c15d4aa385b2) (w 0x1944135862e9617 0x17462f785d0964b 0xaf25b1c29d0605 0xa4013886f05b6)) (q (w 0x21b45ae830d073a 0xf6c2db430d84e6 0x16da1edc0151692 0x255c0a883c105fa) (w 0x3c4255837b0046 0x1a2c1868b1107b6 0x1d743e187bf0e46 0x174441a875b0ea6))) (q (q (w 0x221c27586370c6a 0x17c4439862d0c9a 0xe74255430d9102 0x1464186800b018a) (w 0x21cc2128b57095a 0x13ac31a88810be2 0xc36316864d110e 0x55c1edca510f99)) (q (w 0x19ec2b38551054e 0xc740c2881305c2 0x9bc4f3830515c6 0x25b41a2886f10da) (w 0x21e4419887110d6 0x5402087f110f6 0x189c5ae80dd106a 0x1b0c3b784ab0a46)))) (q (q (q (w 0x1d6c3ae875f0e06 0x21ba4f3c4eb0a32 0x2d1c59f881302aa 0x279c31886370d16) (w 0x14643ad875d0f7e 0x2d024f3c3ed09d6 0x221c326869716ba 0x21f42e8839d13ce)) (q (w 0x21ec1bc830d0b66 0x21cc2128b57095a 0x204a4f3c5f11102 0xf3c089815707b6) (w 0x255c0a882ab054e 0x12ac1bd80230aaa 0xd14437886d1496 0x20cc438886b12da))) (q (q (w 0xa9e0048879106a 0x2b74155c99310dd 0xf6e07a82bd05b6 0x1dbc3618723054e) (w 0x1d4c3ae87030f86 0x13ac28c875b0ebe 0xaaa153caaf084a 0x3d413982bd05b6)) (q (w 0x193431886971682 0x279c55782a7110e 0x148c1f6887d0ba2 0x21cc43d8379061a) (w 0x2d5c3f884ad1102 0xe7455d42a78be2 0xa9e2f882a70016 0xf6a155c3450f21))))) (q (q (q (q (w 0xaac43589c9155e 0xa9c43b8ab9106a 0x2d5a153c87b06f2 0x19d415d430d8be2) (w 0x114400c800687b7 0x125c24d86a7079e 0x1ce43a889570826 0x14ac3e187630e46)) (q (w 0xe0c28c8b390ea6 0x17c44398b43084a 0x165c43c883310e2 0x21d4435887d1102) (w 0xaac55c479189d6 0x21ec1bc879110ee 0x1e46153861710d6 0x221c3268b410d2d))) (q (q (w 0x2cba3c8c5d10f22 0x2c3c353856b0ea2 0xf3c2288019000e 0x255c20984970936) (w 0x1f0c3b787230e72 0x14643ad87530eba 0x164239cc4250706 0x2d0c39c49c98376)) (q (w 0x20cc43885f110e6 0xfb42cb861710f2 0x13ac43a887d1102 0x292e262868093cf) (w 0x21bc16d82bd1392 0x49409189930d3e 0x21ec1bc8ab9106a 0x21ec1bc89e710ee)))) (q (q (q (w 0x1a2a34fc791054e 0x21ca3c8cad30c6e 0x12b42f888770e72 0x2b9c56984e713a6) (w 0x21c434f88870c9a 0x165c30b88791066 0x21ec1bc83ed10fa 0x174444082a710ea)) (q (w 0x1a7e4eb8518854f 0x132c25348358936 0x1c2e385836a93cf 0x1b442a7875106fe) (w 0x6bc31681710a46 0x182c31b86430c8a 0x1dbc3ca89770cde 0x17243ad875d0f62))) (q (q (w 0x10942b48b3d0a32 0x21dc1eb84de8eb7 0x12b43ad84e709d6 0x21c42f8887316ae) (w 0xfb443e88791066 0x2214440887b06f2 0xa543304abb854e 0x2d32588c62d0c6a)) (q (w 0x21c451a84eb0eb6 0x22141f688791066 0xa9c440837910fa 0x1d6a597cabb10f6) (w 0x139c2f88873146a 0x2cbc43b83d709be 0x21e441988711576 0x21ec1bc83ed10fa)))))))) (q (q (q (q (q (q (q (w 0x2aee15388851102 0x17343d781f10f1d 0x19a44b387830f5a 0x18b43b086370f66) (w 0x20cc43885230a56 0x15a42cb861710f2 0x1736440842510fa 0x1d4c28c84e70d29)) (q (w 0x25f43b386370f86 0x109443e85690a9e 0x132c5ab478f9102 0x259e15385f10f5b) (w 0x21cc1c185cd0f1d 0x21f42e88a350be2 0x221c43a888507da 0x21ec1bc8abb12ce))) (q (q (w 0x25c433442a7854e 0x15540d6857c8b9b 0x179c15341ad8a9e 0x1044509851c854f) (w 0x259e50a851e8afb 0x255a4bec4c10619 0x1d4c1e187c30e46 0x221c27585190e72)) (q (w 0x1094256848915ce 0x21cc4408ad30706 0x20cc43885f10bce 0x165c30b887b10f2) (w 0x1c8e327887d0ba2 0x21d23a6c75d0e99 0x1c8e153897d0e46 0x2b4c3aec48909bd)))) (q (q (q (w 0x13924bec5e70b62 0x25f443b4abb8252 0x193c316887b0e46 0x171c39c4723854e) (w 0x179c440497d89d6 0x21cc59b897d165f 0xc3443a8a350be2 0x185c43c883310e2)) (q (w 0x122c43e87230b2e 0xc361538653110e 0x2cbc4ab897912ed 0x2d5c43a8a350706) (w 0x137c1e083dd10e6 0x1c8c442830d10ee 0x123c245863710fa 0x171c59e430d854e))) (q (q (w 0x15a443b84eb0eb6 0x16c444084df084a 0x21e441988710bce 0x1c8c44285f110e6) (w 0x221c256862d10fa 0xc3415384890d2a 0x25f44cf42a78ba2 0x21e44198871146a)) (q (w 0xf7643a8383110a 0xf723adc34510d9 0xf7643e88810c2e 0xf744438a350f1d) (w 0x18b429188850b2e 0x21cc43a83830bce 0x14621eec87d0be2 0x139c51a878f884a))))) (q (q (q (q (w 0x1d4c1ee887709be 0xe0c2a787670f86 0x2d5c44088750ad2 0x17c42f385b110e6) (w 0x1c8c442887d0ba2 0xa9c186862d0a46 0x264c139896c854f 0xf76079896c861b)) (q (w 0x1daa2e8c1251325 0xc241ad4723943e 0x44c18e83028ecf 0x25e60e2835a8ed7) (w 0x103a4becb2710d5 0xe0c4ab499f8706 0x2c9e1c984a4943f 0x21aa59bc5ef054d))) (q (q (w 0x17444374b398576 0x2cfe155886b05b6 0x19f25a0c09b02a1 0x5b42974b4385b6) (w 0x9f60b5827c8a5f 0x19720d2c1670349 0x151432f465d8a8a 0x14ce0b685328cbf)) (q (w 0x78213dc16b04f5 0x5a40f241e182d2 0x78e0b481e283cb 0x196a0d1c1670345) (w 0x5ac13c465b8a8a 0x266e2a2899a84f3 0x1782330c5450cc1 0x15042c745e18a86)))) (q (q (q (w 0x16362a0858c8b1f 0x16522c8c5410b21 0x150c2f245958a82 0x177e2a185de8bcb) (w 0x269a2c9c5410b25 0xd3411649a782d6 0x2a560498a94845b 0x2a020cfc167033d)) (q (w 0x5b456c4a818a8a 0x2bfe2a28afe95b3 0xaaa56dc48f15b5 0x5840e842ab8692) (w 0x192e29e864a83a3 0xf521c5c35d0715 0x14e42bd43d586be 0x192629e86488af7))) (q (q (w 0x62a0b1c16304c9 0xd8422d418b82be 0x115e1b0845684cb 0x73a22cc36108b1) (w 0x57c0c641cf82c2 0x116e0b28528831b 0x14aa293c1650a4d 0x29f4484452982ca)) (q (w 0x79e0b481e68a57 0x682507c865141d 0xd7c57d41a182ee 0x2bee1b08b0e94fb) (w 0x1a504c0131411 0x1aa400346a78d4e 0x1a8635080068d53 0x1a351c6a3000d)))))) (q (q (q (q (q (w 0x1adc02640078d4a 0x2fe36080be809b 0x5c2352c6c902e1 0x1b340b846b78d96) (w 0x1b2636781708d83 0x7d20b8c6d102e1 0x1bbc14741f58dc6 0x1b2e37d834a851f)) (q (w 0xdaa1a5c6f90695 0x1c241b546cd8e0e 0x1b3e38a83aa86d7 0xfea1d5c7130755) (w 0x1c741fd46d18e42 0xfee38f83fa8dc7 0x11fa377c73508fd 0x1eec371447f8e6e))) (q (q (w 0x1bbe3dd86ee8dc7 0x11fa1d5c7af0755 0x1e4c367447f8f5e 0x1b463c986d08d9f) (w 0x1afa026c7c30099 0x1c0c36146bf8e06 0x1b1e38186c68d87 0x1d8205fc703017d)) (q (w 0x1ecc36a46f98f66 0x1b6e3d986da8dab 0x1a821a5c7b30695 0x1ed435b46a18f6a) (w 0x1b363da86cc8d6f 0x1b02351c7a90d45 0x1e2400346c18f52 0x1b263c486c8800f)))) (q (q (q (w 0x1c621b5c78906d5 0x1d4439846fb8ea2 0x1a9e3a886a68e07 0x1b82383c7510e15) (w 0x1bf435446e18dfa 0x59e0b380148d53 0x520bbc1770029 0x57400a416d82da)) (q (w 0x5a60b4801482bb 0x520b5c16b0029 0x210c00a417582ea 0x1c2642b80148dfb) (w 0x52385c8610029 0x204400a471390be 0x1c6643280148e2b 0x5238ec85b0029))) (q (q (w 0x340c240158f96 0x460088184801b 0x116a009c0130309 0xd8c293418586c6) (w 0x149e1b1852888b7 0x116a0c2c5370309 0x14dc293445b8a6e 0x14a629f85328a4f)) (q (w 0x2bfa299c53f15b1 0x151456d471f890a 0x1cc61a989e08e43 0x282239ac3491605) (w 0xf344cf47378132 0x1d863a387248ea3 0xd1443782db10d5 0xd14079886a8f13))))) (q (q (q (q (w 0x1bd637a86888f27 0xafa3d4c0cd0c5d 0x340b547af8042 0x1ea423647b38022) (w 0x17ac43947a98c5a 0x15bc2b889c28f6b 0x1eee339835a8ae3 0xaec15c80ef1659)) (q (w 0x1f2e02e81e28f87 0x204600580c715ad 0x210e00780cb1531 0x138a42bc6a70dd9) (w 0x274420a485b87b2 0x21862418aec90bf 0x219631784850c69 0x21ca4cfca1709ad))) (q (q (w 0x17a444049e18bea 0x2b6608983029413 0x5b256dc9bd09a9 0x11b2576c0ef01d2) (w 0x18dc3164aff818e 0x2c3e29186349607 0x78a5a3c19d0579 0x345154b4d80b2)) (q (w 0x18c25aec0110026 0x2c0954b698882 0x2c3e2208b0e96d7 0x2db613a80e90575) (w 0x12625b7c31f0d35 0x11042704b718882 0x9cc5278ae096e7 0x2dd61cb84aa949f)))) (q (q (q (w 0x2dde03f83870825 0x13425bcc45514f9 0x17bc43f4b7b8ec2 0xc0408e827a96fb) (w 0x1d343ca4b7f860a 0x16ec1e686b49703 0xb7c1708b5c9707 0x1e4c4364b8590f6)) (q (w 0x21b44c987888f27 0x2e1e38083508f13 0x16e454e47c18f82 0x3bc0748a2a953b) (w 0x2e2e24286989713 0x19b25c6c0e70931 0x1c1c3ba46ad8d5a 0x2e4652d861c971f))) (q (q (w 0x2e4e1c185e910f9 0x125c2cf8a850e7d 0x113c1e683830a4a 0x105e20b84a4972b) (w 0x138a5cbc5ef10f9 0x30c5154b99824a 0x270a5cdc4a71696 0x187a5cec5c90b8e)) (q (w 0x16ec3024b9f84b2 0x2e8e31b867c9743 0x1d22408c0cd1021 0x1b0c5284ba5947a) (w 0x2ea601184aa974f 0x129222cc36708b1 0x2eae268837b0882 0x13425aec87b16b9))))))) (q (q (q (q (q (q (w 0x2ebe2208bad879a 0xde25d8c01b0715 0x2c825d9c50b0a1a 0x12245724bb5879a) (w 0x2ede2dd868695cb 0x11c25dccbab12ad 0x2eee25484a5018e 0x103a599cb331109)) (q (w 0x18b25d8c4111762 0x18ba5dec65308be 0xfc42074bbf8caa 0x62c2aa43f187ea) (w 0x11c00c86a887eb 0x1ccc5e0c413081e 0x125c24d80b704ca 0xde42308b369787))) (q (q (w 0xa940b14bc590f6 0x2f1e4db851e854b 0x187c30e80bd08ad 0x103c02383d488af) (w 0x109428f4bc98826 0x2f361b684ca9797 0x132a5bac0f516e9 0x12ac2458bcf875e)) (q (w 0x1dda5e8c0ed0c62 0x11045814bd38d56 0x2f562f3852e9607 0x2cd43454bd78bd2) (w 0x2f6e31c8bb697b3 0x2f76183832703c5 0xc0a5efc31f0609 0x146a5f0c6990c52)))) (q (q (q (w 0x266c5b247b98f72 0x11e44bb4b658cc2 0x273c4b28bc3092e 0x14643a987571422) (w 0x12a25f1c383084a 0xa4c13d4be5872e 0x2fa6183830517cf 0x77c08cc1190609)) (q (w 0x2fb606482ba97d7 0x210a5f7c383092d 0xe0c24d4843819a 0xc0c0fb87ca97e3) (w 0x17bc2dd887e97e7 0x25ae2f7896a97eb 0x2fde18d81d90609 0x108621085c70c09))) (q (q (w 0xae25fcc3e709c5 0xc9c5ae4bfb84e6 0x141c281837897fb 0x2f2438b89e28a07) (w 0x1c5e5c7857a8a0f 0x14725c7c2db06b5 0x2ffe27f831116a2 0x138c22083c114f1)) (q (w 0xa4413e4a7989c2 0x674600c2bf057a 0x13041bc4c0381de 0x3d45f24c058986) (w 0x302632f867c980f 0x302e32c82d70cf5 0x30362eb83270d35 0x303e32c83230d31))))) (q (q (q (q (w 0x30462d5868f16fd 0x73a609c6a90e35 0xafa60ac6a50db6 0x2b343024c1784e2) (w 0x27643ac86af0d0e 0xa7432f4acd8eaa 0x134c2208b9a9833 0x306e2c18b5e9737)) (q (w 0x16da60ec17b0cbd 0x11245bc4c1f8782 0x146c4dd84d496f3 0x308e2278bee9843) (w 0xc021edc3db0c5d 0x2cf2612c27303b2 0x2ee259ec4250b76 0x15ea5dcca111372))) (q (q (w 0x137a613c64906ce 0x2b9a200c4070802 0x12042624c298a0a 0x30b64db87809857) (w 0x100623184011809 0xde25e3cbc70f29 0x9cc1814c2f8806 0x22042128bc89863)) (q (w 0x149c3b185e70df6 0x1cfc394876d0a9e 0x17bc43e8383092e 0x2cdc5e2844107da) (w 0x1bee43b86170b2e 0x18c25d0c4251741 0x153a5e2c65104de 0x10046144c338eda)))) (q (q (q (w 0xe0c5cb4401980a 0x111c60983d4972f 0x125c023801906d2 0x273c4ab84131786) (w 0x146441a87531422 0xca42884447884a 0x255e3268ae70d2e 0x2ff2609c5db0d2d)) (q (w 0xc6c1ad4bfd852e 0x30d61398b669853 0x164261bc1551025 0x18dc33d4c398382) (w 0xdbc32b8ad29877 0x16242bf8a2e987b 0x31062eb8696987f 0x14725c6c4b51719))) (q (q (w 0x14543044c438862 0x25c64b8851a988b 0x2d72623c4410955 0x1442624c32f0656) (w 0x1e9c6134c4b86de 0x6c40f786ab0eee 0xa2e14586050c12 0x2ac2613ca9502a1)) (q (w 0x3745b84c4d87fe 0x119c07684a696e3 0x117c327862c989f 0x30ae6158b3698a3) (w 0x129a219c4330869 0xa4c13c443588ce 0x315613b830698a7 0x1812375c6eb02c5)))))) (q (q (q (q (q (w 0x12cc28f4c57978e 0x316e240847098b3 0x1e7a2e6c5cd0a3d 0xbc07d4c5d8e82) (w 0x31861b985e098bf 0x2634631c5150c15 0x113c24c4c658862 0x31a6227849698cf)) (q (w 0x1272635c9970605 0x1292636c4d1142e 0x19f21c6c463071a 0x31241ad4c6f8cb2) (w 0x31243dd869698e3 0x18362c4860d0c26 0x2e145ae86590cf5 0x1e023ddc249049e))) (q (q (w 0x2e4439d472b8e56 0x31ce2f588809723 0x1a0263ac0cd08dd 0x1a9c3d24c7785c2) (w 0x31ee101869698f3 0x31f6184822b06b5 0x104c36780a30471 0x2e7435b837f0dce)) (q (w 0x21c443c863f0c82 0x181430581f11066 0x13c03940a38d5e 0x102c0ab815502a2) (w 0x2c6426881030782 0x21d422084a1180a 0x28c4418739166e 0x21e443d84eb0d16)))) (q (q (q (w 0xee41a6883310e2 0x27643a989b91422 0x2e8443f84210eaa 0x1d6435786050b72) (w 0x10942b384ad0a3e 0x1bec23188748843 0x28c37dc883166e 0x55440984ff0d16)) (q (w 0x5e40d3842110ee 0xd6c43e85910612 0x182c43f822b0bde 0x284435789d91742) (w 0x147c3a987590eaa 0x12b41a68881084a 0x108633b83b90ace 0x31fe27f8b510a35))) (q (q (w 0xd6c18481551026 0x164443f81c10b76 0x320644085f50be2 0x21cc2108157087d) (w 0xee425688871902 0x2fd434644218cee 0x13fc28d875513b2 0xd6c18481551026)) (q (w 0x16342ca81c1038a 0xee425688871102 0x28c26686fa97eb 0x51c0d3868b0a26) (w 0xd6c43e85910612 0x182c43f822b0bde 0x1abc4ec8425167a 0x1d643aa88731422))))) (q (q (q (q (w 0x220428d8c810ea6 0x159c256834d110e 0x108427386770772 0x35437740a397ea) (w 0x18dc13f8b9d0892 0x13043f8867b0cbe 0x21c443c8c2310ea 0x220c25688871066)) (q (w 0xaac2508b388843 0x197c27184df052a 0x301426083d70cf6 0x111428346fb90f6) (w 0x1bec43a8383092e 0x15b42b5842110ee 0x21c443c85ef10fa 0x16ec43f85c7095a))) (q (q (w 0x221c27f8883110e 0x122c32f4421884a 0x30da37dc67b0a0f 0x273c50887550842) (w 0x1abc304860b0ea6 0x8ac256851f0eb2 0x1086440842506b6 0x21d439c8b97088d)) (q (w 0x11fc22082a70986 0x1a2c18a8b9d01aa 0x5543f8881309fe 0x21f431b856d0ad6) (w 0x108430b85ef0cf6 0x18242dd85c710fe 0x1d5c35789d90c16 0x109428f87590eaa)))) (q (q (q (w 0x20cc438887910e6 0x8ac25688871102 0x30ec343442186b6 0x27642f8887f0b76) (w 0x204c27f851b0eaa 0x12b4443888102aa 0x11fe2f8887e888f 0x2ce62188c451319)) (q (w 0x16dc0fb815704a9 0x145c2f783ff0a62 0x3074244835b02aa 0x118c6154bf58912) (w 0x144c28b836d166e 0x21fc33d8bf502aa 0x1abc30485b90b76 0x1094244851f0eb2))) (q (q (w 0x8ac22388730842 0x12b4443888106b6 0x30ec34544218146 0xa7433d444793b2) (w 0xaf4074827c97eb 0x111c3aa4c1d8572 0x55440984ff0a36 0x111e2568309110e)) (q (w 0x204c615c4ff17b1 0x1082622c30902aa 0x21d2051c0a3088e 0x110439c8b370986) (w 0x2c5c58c86170786 0x21f4439887704f6 0x17c40818b3f023a 0x76418285ef0602))))))))) (q (q (q (q (q (q (q (q (w 0x20cc43888790b2e 0x2e1418d82df095a 0x1a9a210c2db0f12 0x2c8406880e307a2) (w 0xea41d2810101fe 0xf1403686e2888f 0x1c32223c4470e1a 0x17d41f6887d163a)) (q (w 0x21c443c887b180a 0xab42a6857a8dc7 0x3fc586861b074e 0x1b8c43a80e7171a) (w 0x220c31f844710e6 0x198c419887110f2 0x273c3af86f10d86 0x276434386050ea6))) (q (q (w 0x182411a84ff0eaa 0x1d64357887f0b76 0x1ddc21884ad131a 0x4cc0858876874f) (w 0x37c05284630d4e 0x404316887501c6 0x11f42978b8d01fa 0xa2c324854708f2)) (q (w 0x5c43d383a70c2e 0x1a1c11a83150d56 0x21fc2dd86090d1a 0x26e435789d90842) (w 0x1d5436186c7139e 0x13fc3af87530eb2 0x1f344098431131a 0x21c443c815702aa)))) (q (q (q (w 0xb0433184ad1066 0x1fc45c281e90cea 0x220405182db10d6 0x318c28f40a3910e) (w 0x21f421285690517 0x12b42f885ef10e6 0x190c18b89c2874f 0x1a34215842d0aee)) (q (w 0x276430486070d0e 0x146c3ac87550d5e 0x204c5ae84ff04fe 0x1f341268159048e) (w 0x20cc43888791672 0xe9c43f44218456 0xd6c11584210b76 0x153a210c885095a))) (q (q (w 0x1aac1bf87650a4e 0x21f433781af173a 0x17c42f7860110e6 0x20cc4388879074e) (w 0x16ec43f85c9095a 0x25744ec89650d1a 0x146c3a987550eae 0x18e4322864309fe)) (q (w 0xc240aa8c451026 0xe9e44284ad0842 0x187c22682a302c5 0x1d94374845b0c3a) (w 0x10865ce86ab0d4a 0x27821d3c3a71101 0x1d643578609084a 0x10ae4d1887d0b76))))) (q (q (q (q (w 0x73a216c6390d59 0x2c241e5c5a10796 0x1be436d870d030a 0xc5c18886a50d56) (w 0x2e742f7868d10fe 0x18e4322864310fa 0x19b42b485770aea 0x28dc4ec89650cde)) (q (w 0x146c3a987550eae 0x21e40aa881309fe 0xb04256883310e2 0x1a34300866e888f) (w 0x221422383a6889b 0x28e44388810146 0xe9e32286431739 0xc442bb85750841))) (q (q (w 0x19a44bb8317062a 0x1a2c5ed86870cda 0x27643a98a3f0c72 0x10863ab89650eaa) (w 0x19ba223c4810995 0x21fa30dc57705a2 0x1b436885ef0796 0x2b3c30543cb8472)) (q (w 0x1abc0ab87cd0862 0xd6c115851b0eb2 0x1b8c4b588848dc7 0x2ce430585bb10fe) (w 0x8ac0ab87cd0862 0x1d64357888106b6 0x1b8e44380a30a36 0x17bc439837f10f9)))) (q (q (q (w 0x43426947398be2 0xcc39c86ce8eef 0x186c21883a70aea 0x22140ab87f10f9a) (w 0x18dc2dd887f0cfa 0x1b8c1848c450d1a 0x1d543ab89d912ca 0x21c443c851b0eb2)) (q (w 0x221c05188811066 0x1b8e25a88748d9f 0x1a0435785670c15 0x1f34218851d0eb2) (w 0xd6c599822b02ae 0x25ae5d1868a8e73 0x278621881570f99 0x25ac3df89b70a3a))) (q (q (w 0x1b3c59987390612 0x1b3e44380a31102 0x1b3c39cc4ff186d 0x10ac43f46cf910e) (w 0x19bc2b4887d0bde 0x1132215c75712ca 0x1d5c21589d912ca 0x2e6c43b444d8eaa)) (q (w 0x2fdc0818b3f0242 0xa9a4b5c5bb10fe 0x1d458c836d0882 0x82413d88770bde) (w 0x40c59f8121023a 0x21fc5fb81d90602 0xd541ac85b90b76 0x55c16f8b850f12)))))) (q (q (q (q (q (w 0x147456682db02aa 0xa9e0ab87cd0862 0x12d443a896b1599 0x14743a989b9054e) (w 0x1fc40ab87cd0862 0xf2a153c789170a 0x1c3437386db030a 0x1adc352887d0eca)) (q (w 0x15d430186430d56 0x19b40d886010ad2 0xc4421083150cde 0x204c51b896503de) (w 0x1d4c3ac87570856 0x21e428d844d02aa 0x221c440883310e2 0xa9c44282c1069a))) (q (q (w 0x221c05186cf1102 0xa9a0f7c8870e72 0x7bc25f88850e72 0x221c44086cf0fe2) (w 0x31c0b340a38146 0x3c40a841ef804a 0xf2e25a87f2854f 0x1fca215c1db0609)) (q (w 0x2282226c8a1097e 0x7741834603859e 0x1b6e5c3872c8d9f 0x13ac40a81151125) (w 0x77c183473989fe 0x2b3e09284e492d7 0x2cce1828293060d 0x225c00980111071)))) (q (q (q (w 0x2e6e21387ce966f 0x2cda5d1c4ed1631 0x12043164b37801a 0xca41824c378916) (w 0x32060ee8304988b 0x11b2641c6390cd1 0x113c50c4c858902 0x120457f4a1998d2)) (q (w 0x29264e78a4895ff 0x1342643c4271641 0x308a644c51b1376 0x308a42fc38310be) (w 0x125a4cfc44f133e 0xc02645c4d7142e 0x47441c4c8d84de 0x284c2084c8f8242))) (q (q (w 0x131c1b784c89923 0x28443a88bc2898f 0xeac3ab44c9939e 0x2cda649c0330a3e) (w 0x9dc1814b37912e 0x19bc4bd8552992b 0x20524bdc2cf0ad2 0x325e0aa851d09fe)) (q (w 0x326613786510c5d 0x49439a871f09c9 0xf041e686971126 0x2044518411063e) (w 0x17d444d888f0b76 0x182c2b488990bde 0x2ce450886af0b72 0x10c411887530eb2))))) (q (q (q (q (w 0xd1c44488a1131a 0xd0c44581570f9e 0x228c18f87349937 0x1874311863904b2) (w 0x2aa4220889f0a4a 0x2244449812509ca 0x10441c183c1079a 0x1d4c5088a3f0826)) (q (w 0x226421380810a3e 0x179c2f4888f1136 0x1f3c64d889d0bd6 0xd0c44588a102ae) (w 0x2cda64dc3471112 0xc0264ec31b0632 0x3da64fc3050192 0x2345cd4ca1801e))) (q (q (w 0x223a5cdc86b1362 0x70c01f4ca38bea 0x329e4e984e0994b 0x282e2188a0b1541) (w 0x9ea3ccc7990c39 0x16e43044ca9852a 0x12a2656c78b1957 0x1382657c4a503de)) (q (w 0xff421d4cb18912 0x2ae4658837887fb 0x32c625584a7075e 0xcf255ec0eb1579) (w 0x32d60ff8cb38526 0x12a265bc2b5060d 0x3140b54cb998b6 0x138c2418c2e9977)))) (q (q (q (w 0xa5413c4c2f89ca 0x56a65ec6350c5a 0x118c31a4cbf86b2 0x18b414a86349983) (w 0x9e431a4cc388c6 0x132a662c4631986 0x76c5f44cc78722 0x332e25f85209993)) (q (w 0x213a03cc14500f1 0x12aa0a2c0f101d6 0x12042544ccd8836 0x9ea667c395157e) (w 0x334618283070632 0xafc15e82d504f9 0x335620c84e499a7 0xaea1c7c38f06f1))) (q (q (w 0x5ec0dc8cd784fa 0x2b4a66ccc01145e 0x29fc5554cdb893e 0x337604e815a94ff) (w 0x1a6434b84070a21 0x338631782f919bf 0x18d2671c2310fa1 0x28cc4964ce58a5e)) (q (w 0x332e1658cca99cf 0x268a674c5b90b6d 0x1a5a4d1c4bf059e 0x14dc5294ceb852a) (w 0x924614453786c6 0xee41d884a899db 0x33c62d8875c99df 0x2bcc14b835505c5))))))) (q (q (q (q (q (q (w 0x1a4460c4cf38cfa 0x169451d862299eb 0x129c01180da99ef 0x101c2db40db8956) (w 0x17921ebc3d709c6 0x846004cf9840e 0x1c7c34b4cfb99b2 0x33f618283030b56)) (q (w 0x18ec67fc63d1385 0x1636677858c9a03 0x340e08f80c702a1 0x26ba682c64d0c59) (w 0x3282683c0ef01d2 0x2f741814ca18012 0x11bc24184e297bb 0x341c0a84d099576))) (q (q (w 0x343627384e29a17 0xd6c34b82030bc1 0xae40778cba9a1f 0x17c40f14d11857a) (w 0xde42308ca69a27 0x14045c58ca688c3 0x6dc1634b8b86de 0x28bc0bd82c782f2)) (q (w 0x345615d82b901de 0x1ab631c84bf0d59 0x1a2268bc1cb193d 0x1ac5294d198b76) (w 0x34409a4a5380ce 0x149430f4d1b820e 0x347e3268b1a9a3b 0xa4c2db82f704f1)))) (q (q (q (w 0x175434a869707fe 0x136417b85b69a43 0x2a0a26cc6950d2e 0xbe427146938d26) (w 0x16a42d586930d32 0x1ea433d89a709b2 0x34841bc8c050772 0x1934317862d019a)) (q (w 0xc7c17144d9986e 0x150c67382790d2e 0x198c26c818302fa 0x1934317862d019a) (w 0x175c193869689b3 0x269c14885410f66 0x136433e8af30cf2 0x1934317862d019a))) (q (q (w 0x16a61c1841289b3 0xaa349c4250fad 0x10a43054a838732 0x25b4501888a9a43) (w 0x280e2128c5692db 0x109462bcc910a3d 0x22441a488749923 0x21f41a488989a47)) (q (w 0x21cc1a4888e9a4b 0x34a61a488809a4f 0x1042695c4ff0a35 0x4941824d2d884a) (w 0x287c50d87269a5f 0x2d5426a4a1b8706 0x1a9c36f4d3189da 0xb6c4cd41cf839e))))) (q (q (q (q (w 0x9cc432862f0572 0x1c2a36fc8a3129a 0x34ce4948011001a 0x34d611f823b0019) (w 0x34de11f823b0f65 0x20f269cc1f903c9 0x34ee4588011001a 0x34f641c83451079)) (q (w 0x34fe45683451125 0x68a3adc3490eb5 0x350611481a38bee 0x1e7a3b0c7610821) (w 0x12cc58c4d43936e 0x351e2fc8afc9a8b 0x34ea6a4c44f1631 0xf346984d4b8026))) (q (q (w 0x13dc34d88a29a9b 0x4841824d4f89ce 0x136c24184709aa3 0x2aac4c384109aa7) (w 0x2a824c3c429079a 0x1f0618984f70f82 0x355634b848f0cb9 0x2b6c5504d578d36)) (q (w 0x297c3354adb879a 0x4400989c08cd7 0x266a52fc8c9001a 0x27024cdc62f10ca) (w 0x109c6984d59812a 0x2446ac4d5b879a 0x35760868d5a9ab3 0x28ba4b8c9710cd9)))) (q (q (q (w 0x27026afc0210132 0x22926b0c11d0242 0x6744378d61068e 0x35844524d638332) (w 0x25b4445819b068a 0xf342be4d639ac6 0x263c4524d65884e 0x232c1c188c2931f)) (q (w 0x35a614b83009acf 0xc9c2eb8d551819 0x35162278d44981b 0x2dfa4c0c9810e95) (w 0x2a4432e4d55864e 0x101c2f685e09523 0x26a434c869703c6 0x17842f681e29ad7))) (q (q (w 0xdcc247869b03fa 0x32415f4d6d9ad6 0xc1c0ec88429adf 0x35ce2768d649ae3) (w 0x139c27684e310ed 0x35a61488d689aeb 0x35de0de81b90451 0x23ca32dca910cb5)) (q (w 0x20c2548c4270862 0x22b26bcc4eb09da 0x22a43e888171ab6 0x4840918d7b916a) (w 0x47c6bd4d7d8206 0x27f26bdc103023a 0x211c38a883d1ab6 0x35f46bd80150e3a)))))) (q (q (q (q (q (w 0x2dd406d4d7b8206 0x35fe2fc839c9afb 0xebc06482bf0332 0x27ec06584ab094e) (w 0x1a4c28f4d8181e6 0x8c459c4693931a 0x158e2b18ad69b07 0x12ac06482bf1b02)) (q (w 0x360607989fb0196 0x361606d81990135 0x2b5a6afcb151abd 0x361e07989931ac6) (w 0x2e8a6c4c5330c5d 0x20642208d8b895a 0xb5c52f4d8d918a 0x2bc25f823d11a6))) (q (q (w 0xe741d6815b1746 0x23146c684a9003a 0x44408187f71032 0x360402b812300a2) (w 0x66414c84410372 0x363607982af1b0e 0x22ec11e82d71a75 0x2e8c0ad84bf015e)) (q (w 0xe741d688170fea 0x3c08184a9003a 0x6e402b80510222 0x361c0cc82990882) (w 0xcfc45680f3055e 0x362c6c081231b1a 0x363419f8817115a 0x44408182990882)))) (q (q (q (w 0x6640798d810246 0x361c2fc82af1b0e 0x35fc517401d855e 0x111c4ce84a9134a) (w 0x15a45014447933a 0x209c415881d1aff 0x35fc4884d87905e 0x2e8c48c88e9122a)) (q (w 0x6642f68d7f9b0e 0x2e8c4094d8b8206 0x17bc6bd834710ee 0x8242dc8d8b15ae) (w 0x107426583710022 0x40c256849f0902 0xabc09180510222 0x17c0dc84470882))) (q (q (w 0x111e079805700ba 0x22ec6c6c4bf1745 0xd1c3fa8817115a 0x3cc4d28ad69b1f) (w 0x15a421288f6934b 0x1db43a985530a3a 0x3646269874b1372 0x364e41784bf0fd9)) (q (w 0x1ffa6c8c4ed1b21 0x36446cac919097e 0x257c4b18d919b26 0x4410485b91b16) (w 0x17e42f6839d06e2 0x12a41bd89a50332 0x1740818441088e 0x61c09180510222))))) (q (q (q (q (w 0xb5416d82af0372 0x741aa815706b2 0xa6200ec0f31b02 0x3cc0cc84478bf2) (w 0x742558563134b 0x21fa00ec0f3055e 0x204c43987cd1ab6 0x35ec1a3856390ee)) (q (w 0x263a6c5c1030bde 0x36343f8498f9326 0x363644288771026 0x362c14c84411b1e) (w 0xb6c09181110206 0x3cc6c0898f02ae 0x190c32285709b17 0x19b433788bd0792))) (q (q (w 0x26e44b285db09aa 0x14843a98757116e 0x13b40f482090a36 0x22ec69d88b5097e) (w 0x205c45688b30fa2 0x229c457883b0fea 0x148463946438582 0x1f3443e84ed097e)) (q (w 0x221443b88130fe2 0x17d42f88643068e 0xd640ab83551b16 0xb044c782db05b2) (w 0x144088805d0206 0xa446c0800f0246 0x146079801d057e 0x297c321c23d02b5)))) (q (q (q (w 0x1f0445e4c7386b2 0x22dc0ff82030d2e 0x205c4568d3b116a 0xa643148c73067e) (w 0x17dc2f685f90456 0x1446bb85f30452 0x7415f8c010522 0x15c02e81110246)) (q (w 0x3cc1608d81001e 0x1462148972803b 0x36c0668227057d 0x1f06677859280af) (w 0x2e8a639c42712cd 0x17dc02b4d81821a 0x27ec4cc809901e6 0x3cc00e89990122))) (q (q (w 0x1fc425f8d8080af 0xd1c44288771026 0x362e25f8c729b03 0x1fd445487d11176) (w 0x118c0498d811b1f 0x1ec066827d02d6 0x362c4fc4d978882 0xd1c44287f10f9a)) (q (w 0x2b5c1c9809b1b1e 0x129c254837b1b2e 0x36021c9c07b01e6 0x2a5458a84650882) (w 0x295467f4d97868e 0x21fc441861b078a 0x175c1d284631102 0x19bc3368d810bb6)))))))) (q (q (q (q (q (q (q (w 0x259422088870822 0x1d5c2558bff1422 0x147c1bd85b90ea6 0x1642138c730412) (w 0xb0404d8873009e 0x20cc438887900f6 0x1f343f88813110a 0x25ca67fc1e9068e)) (q (w 0x3346664d998862 0x33fc54a8d9715ae 0xb6c079834716ba 0x22b267fc2d905aa) (w 0x174c23188b51ae6 0x1640088cfb0412 0x22a406d800f009e 0x366445b85eb0136))) (q (q (w 0x22c403d80f31166 0x363a2e9c8bb0fa2 0x363e2558b1506f6 0x18dc1d386971179) (w 0x16e44b2866d0c36 0x22dc4c68d830eae 0x120426583a10bd2 0x205c45d85d31b1e)) (q (w 0x20ec3fa886d0fa2 0x12b467f88a7115e 0xd640ab83550726 0x55416d82d505b2) (w 0x266403d8057131e 0x7607982c1003a 0x71467785e90b29 0xe5c15f862b0aca)))) (q (q (q (w 0x3cc601819d16ea 0xa4415f40578016 0xe4e4c782eb032e 0x147c31c87970ea5) (w 0x176c2138525117a 0x185445488b51172 0x25a42f585e708c6 0x54422084810256)) (q (w 0xa40108aaf195e 0x22ec25f800b0012 0x2046b245d38fea 0x22a427688b50f2f) (w 0x118c2f588ad0bce 0x363e0408c7299ff 0x2afc25588a906f6 0x334c2f6886d19fe))) (q (q (w 0x12fc6cc88b70ba6 0x55c40b8d3b0fa2 0xe4c0aa82d506b2 0x2c07982c10f82) (w 0x15c45988bb0fea 0x17cc0f245d3803a 0x6e44c780950452 0x240bc82d9037a)) (q (w 0x12ac2458cc699ff 0x14cc231862d094e 0x2404a81510256 0x118c6c04cc78016) (w 0xf043ae4d978882 0x109c59084cb0256 0x21cc1bd839102a2 0x129c55f84ab1afa))))) (q (q (q (q (w 0x1fc43e684bf1b2e 0x55c1a38cc7110a 0x334c00485d302aa 0x2c0798cff0726) (w 0x3664440475d803a 0x22143f887cd10fa 0x221c2138bfe998f 0x17ac34c85b910e6)) (q (w 0x331c26d8a810c2a 0x36046cb88130f9a 0x55c1aa8969068e 0x12042e9815506b2) (w 0x2abc65781510882 0x1d740cb80290042 0x15c3e0839305aa 0x33fc00480f30582))) (q (q (w 0x130c6524057803a 0x336a2e9c4a90056 0x10fc4c4475d8c52 0x7941f5818103fa) (w 0x17cc29985f918a2 0x2622669c2290bda 0x17cc2998c5107d6 0x95c21f81810406)) (q (w 0x4ec1c8825799a6 0x56c2e9813f022a 0x262604a81510012 0x336e25386750c59) (w 0x118c09581531311 0x17b42fc853319b6 0x65c04a8c0102a2 0x33fc02b82db131e)))) (q (q (q (w 0x3cc00e80090016 0x95c0de8cd2803b 0x4fc09d815502a6 0x2541c881510256) (w 0xd6417140578012 0x54402e8d770452 0x12a402b8d3d0122 0x17e46c4829b0cea)) (q (w 0x15e00e89a70bda 0x118c25386750c61 0x15e00e89a700ae 0x264445283451115) (w 0xc4439c8a0a8277 0x226c45188150f9e 0x1d4a12bc345113a 0x263429285bb0ef2))) (q (q (w 0x22dc45a88bd1172 0x35ac12b88b30fa2 0x55c1aa82290396 0x240a8811506b2) (w 0x7409d829901b6 0x17e42f985ed0bee 0x2540488d3c8e73 0x19d424f87388ef3)) (q (w 0x1a6c32f4739895a 0x129c569845d1aa6 0x7940fe81810e72 0xb7c2fb85ed0be6) (w 0x4ec1ac822906aa 0x5440918d3d0722 0x4ac2e9801d0ef2 0x8a40aa805d02d2)))))) (q (q (q (q (q (w 0x15c0a8835902ae 0x15e00e87790276 0x1ce669d8345166d 0x75469e80f100ad) (w 0x1de439c823b0452 0x7409d82df05c2 0x111e2fb844680af 0x3ac00581510196)) (q (w 0x223c6b287ce9313 0x35943e84cd39136 0x334c1a288a9116a 0x34f627688169a77) (w 0x34f41a284ed1029 0xd144584d3b9a76 0x34ea6bec013166e 0x36c2328d3f02aa))) (q (q (w 0x26404685f70be6 0x15c075898900f6 0x31ca02bc01d0276 0x129c25584ad06f6) (w 0x4342768b5a9313 0x262422084651a7e 0x4ec0aa88151736 0xd144d8807b01d6)) (q (w 0x350404687cf1363 0x2e6e1a2820b0016 0x301412b85dd0d2d 0x55c1aa84ad0cea) (w 0x17cc0a884a902aa 0x350401280290bda 0x225c02b8b9b0ef2 0xb841a28b370476)))) (q (q (q (w 0x88c00e813b05be 0x2c0d1425780ae 0x12c13081ce8347 0x28fc2d08b090c46) (w 0x22f43a985bb146e 0x22e434c898d0a4a 0x118c26d84ad0cea 0x17b445b812b0952)) (q (w 0x20ec453820b02a2 0x7a43e883551112 0x22cc01480170012 0x350455784410336) (w 0x1ce411185f3116a 0xb8416f81570346 0x4ec1ac805702aa 0x35040128257003a))) (q (q (w 0xd6402b82e10446 0x15c113801d0276 0x1e241a3888880af 0x15e00e80570eb6) (w 0x10420cdcba70ebd 0x366444e41a39422 0x1f3c2fb85ed1132 0x1fcc450886b02ae)) (q (w 0x4ec1608345068e 0x294212bc057003a 0x1d940c2426181c6 0xf342074ba78d56) (w 0x36061e684109a77 0x17b44598d99116d 0x22ec3fa82c10bee 0x95c444875b00ae))))) (q (q (q (q (w 0x35dc6a04057803a 0x15c0ab87d09b37 0x15e00e813b04ae 0x25404680910029) (w 0xd040ab89c084af 0xbfa6cec839002a 0xd641718291052e 0x76c6cfcd771a82)) (q (w 0x3c4079814b1b3a 0x32e26cec25700ae 0x35326d0caaf0052 0x10946984d4d884a) (w 0x23346a688ce9b47 0x231440c88c11b4b 0x22741898ada9b4f 0x224c6a788a31136))) (q (q (w 0x369c1a0888f102a 0x7742f68d6b0bbe 0xa6c14b85f91ad2 0x44c092810302fe) (w 0x95c6ce81510242 0x353444e4d4f80ae 0x223c40a88931136 0x7742f68da70682)) (q (w 0x353c1718d770bf2 0x54408981250206 0x353e02b82571b3a 0x17b41e68da30fc9) (w 0x17cc3f185f90fae 0x353c0ab87db0f8e 0x54408981250206 0x353e02b82571b3a)))) (q (q (q (w 0x248c3f1823d0f65 0x20946a689269b47 0x8f43d988ed121e 0x17cc2fc8da302b6) (w 0x35dc11483590bda 0x65c15f829105fa 0x4940898d4f13f6 0x36740a881030242)) (q (w 0xc1a6a7c05704ae 0x9c415f8d9d8442 0x33e06784a69b47 0xf3428d8c2d0b49) (w 0x8941824c2d89da 0xd043e983551b4f 0x5440468da30f9e 0x15c6a7811d01d6))) (q (q (w 0x28dc51f8cf69a9f 0x16943cd862299ef 0x138c27083c10882 0x33dc3a9851d09ce) (w 0x2540a8479b8a4a 0x2af26d1c0f119ef 0x368c0b484651486 0x290e0ee81db024a)) (q (w 0x5a4075822502a1 0x36a602b81db1b46 0x25044028d991279 0xd0444d4dab9266) (w 0x13fc6694dad919a 0x36be40a88931146 0x36c625f863912e1 0x13ac6b287fb11ee))))))) (q (q (q (q (q (q (w 0x18e45234db38582 0x109c27f8a469b6b 0x36e607989fa9b6f 0x353a6ddc197057d) (w 0xb840064dbd99ba 0xeec6524dbf85be 0x2c82652c4a90056 0x135c2208b4b095a)) (q (w 0xf3420787250e8e 0x36fc6cc89189b83 0x243c3ff8911122a 0x2a446e04dc38582) (w 0x36fc6cc88f69b8b 0x23b43fd88ef11e6 0x36fc6d54dc78582 0x370c6e38dc51246))) (q (q (w 0x17e41118ca506f6 0x27416085f70bda 0x223a6d5c1dd03a6 0x2054449889b1ab6) (w 0x290c6d58d4e9b7f 0x4746de816900ae 0x36a4081814d0296 0x281a6d4c05703b6)) (q (w 0x8944cc815101d6 0x36a408981551b46 0x26d2503c05703b6 0x82c04a8d590682) (w 0x2444cc8d9e936b 0xb8a6cfc0090242 0x281c4da8d771ad2 0x44c0ad4da980ae)))) (q (q (q (w 0x36a407989fb1b46 0x281c6cf8d4f013a 0x65c1144da980ae 0x36ae07989fb012a) (w 0x2e8c41884eb1631 0x11f452981329b7b 0xab4343870701be 0x1bc44ec831502e2)) (q (w 0x282c0d8856b0d8e 0x2ce4501875f0eaa 0x16ec213851f09fe 0x224c48889151236) (w 0x213441087ff1226 0xb046de88d9121a 0x23a45d1881c88fb 0x7a41f6847c9b8b))) (q (q (w 0x36f44878dc306f2 0x130c33a8ce11b8a 0x1204173825904f6 0x35a41808441095a) (w 0x61c5578029195e 0x17b42f985f90a66 0x8a408181250bee 0x5c04a8da31aee)) (q (w 0x36ac1aa81551a9e 0x15c6cf8da906b2 0x534182447d940e 0xd546d5847d1b36) (w 0x281c6cf8da906b2 0xd5464f447d80ae 0x366e23e8057140e 0x36a603d89891409))))) (q (q (q (q (w 0x36a40058d85182d 0x281c6cf8d4f013a 0x15c08e81510132 0x353e6cd847d01d6) (w 0x353c6cdc0cd060d 0x15c503847d023a 0x297c1a18b5c88fb 0x21dc5988b18940f)) (q (w 0x23145d188189a9f 0x12b46a783431b3f 0x2abc01484410952 0x49408e811313f6) (w 0xc1c18081030242 0x25b40798057055e 0xc940ad4d4f88fa 0x36a64b682dd140e))) (q (q (w 0x220c25f8b310859 0x22143f8888710ee 0x1ab2216c3090582 0x26ac46888d309d6) (w 0x10b41a187f7118a 0xbb4160815b0652 0x214216cda90612 0x1204254802313f6)) (q (w 0xa4460b8add08e2 0xafc02b82f902a2 0x1ab623e896d01e6 0x3cc042808913f5) (w 0x27dc2138c569b53 0x18826d5c07b0fa6 0x109c28f8dbd9a86 0x221c44188730c72)))) (q (q (q (w 0x36ac1a188850f9a 0x25c01184a9095a 0xf0402d82dd13f6 0xc9419484e3140e) (w 0x1104356815b028e 0x36a4148825915ba 0x305c15f82f902a2 0x11f44b6805701e6)) (q (w 0x16c55d842c8d5b 0x1ab4255802313f6 0x2b7417c81511b52 0xafc1488057182e) (w 0x10b623e896d01e6 0x179c2dc8b1d119d 0xf345bc88cd0b6e 0x26e435784d50782))) (q (q (w 0x2e8c28d87530eb2 0x230446888cb09da 0x231c41f88c51032 0x20c20946ad8a62) (w 0x2de435184230d72 0x28444dc84d5079e 0x13b422a851b0ea6 0x220c43988131746)) (q (w 0x21e4438883310ee 0x2c741a186ac963b 0x2dd455f84ad06f6 0x5c4b684a70956) (w 0x2c762f388ce8d5b 0x14742928425119a 0x26e451e87530c46 0x232c27684d30e92)))))) (q (q (w 0x231440c88c111a2 0x1094597887e9b57 0x1d4c311851d0a4a 0x134c3a489b9147a) (w 0x220c439881309da 0x36ac1a1887d10ee 0x11c42408ccf180e 0x56c04e86ad0882)) (w 0x484092811313f6 0x305c56e89990206 0x353c15f825900ae 0x27623e896d01e6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,118209983750327),(27,954875282531164297),(38,124824321182498850242396171),(40,36574175471417386980286481),(43,14429929657),(60,995407679378817165),(78,968379485417455758),(81,1135039060446134318),(95,130869245464505973024653331),(103,532377692324340320016744497299),(109,8486470663288824971407),(140,846779545692643467),(157,12886425782),(162,981902926401323098),(174,80273610948643),(177,11289668611578937106450),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,194621209362531),(197,10846928735012546469894),(198,10847144912192706764806),(205,3936217655110472940055403155513522409217073162),(207,1035929631336022183),(208,69520355895311878990446726),(209,1860030631871332366),(210,1035927981531652230),(214,7302553858654636807934968194465862),(231,1338782648789837784812605715595270),(232,10994736881380318609451),(240,1053944579064430763),(241,1053937981860438154),(242,1053944578930204810),(243,8633945522390900760714),(247,116009685147786),(250,129359047465727611898249228),(278,1080959577744744497),(299,96217066496016),(304,25577393810342749760629556947743772732714110763015),(306,12470512453668838203410),(316,837769598330101906),(317,1089971177462849682),(318,1089973376486105234),(325,508963938403745840),(327,129359342613637189834522644),(332,8486470663288824971398),(338,92484965279565451658190866),(339,118207835914375),(341,120408201453623),(354,136343804387383),(355,623980117333645621125616820380),(370,136352328261814),(372,136351858475181),(389,1134992872366907451),(390,133602676686913),(421,1751935443311968302),(437,14794739153262386675778),(453,12027736550504451858438),(454,8966104026902922125513),(455,8523422700980582056135),(457,614076294787912180517957714055),(461,977398780709625990),(467,20771641895413477735266988153133924386),(469,127243279833567804797796360),(485,100061531529270),(490,12175328519691929477130),(491,8670987648569556943002),(493,75264598406563314047271062),(494,118209178165313),(504,1504253408134668358),(506,7261830577983853547571568783458310),(509,126941195970631135958482956),(510,941365585442832528),(512,76473745663674071132086487),(523,972895731106570443),(528,480499473734255572127530993747382554083357),(533,846779546028163211),(534,968379485686014118),(537,1085492868750647503),(538,1094493471136465043),(547,968389380350853254),(550,136351656386614),(555,916177787583101432530488442964),(556,12470512451469747757074),(557,194620672491619),(560,76473524235186243397812378),(574,14429921455),(575,113811131285550),(611,16644776150),(612,4605259070036403376382635194481843891018940450),(620,9335174031210683580598),(641,1026942225773822109),(643,1135041812513890484),(649,138553297944732),(650,3023201),(656,36574175471424535953604625),(659,194621209395299),(660,16242262243),(661,1117010361103884343),(663,15705358563),(664,16242229475),(665,1859759),(667,245127845437653925773738852358),(689,579421832443569236417880375322),(696,20106703344301110340738612848971055138),(701,13282196222757367775272),(702,414375151485403150),(710,9150666052579047956630),(711,1117024664621465768),(712,1080992019110232232),(713,1117020816129196200),(714,1117024664621220008),(724,12322888959833724805134),(742,544999333566283856),(744,120408201453633),(745,5050852365374812762992500056113287),(751,1135039063399415980),(752,1080994218401956012),(753,1135037413930401964),(754,1135039063399170220),(769,9150404751430072582169),(774,76473745654669618911232046),(781,13872496541112807530521),(801,864788446979661980),(804,13724918087124272185396),(805,13724936101522781667380),(813,9150688575525389566132),(814,1117027414004367540),(815,1135041812513849524),(816,1135043461982617780),(821,36574286205938771480215602),(841,1585380328196677720),(846,14351864145614343323654),(847,188572418900048),(848,14499438098204019736582),(849,14647012050793696149510),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(855,3481969),(856,28790456400),(857,3547451),(858,37782916774058281973399612),(859,14499591230488700059682),(862,3514641),(863,3547409),(864,14647165183078376472610),(865,3547417),(867,3547421),(868,14794739135668052885538),(869,1801475039213043758),(870,14499591248083033849922),(871,1058448728716075162),(872,128452353245149422426865676),(873,1860035030454681622),(874,3186983),(876,487301465229079083184048208329127470645254),(877,1508741613324009520),(879,623990091229925361947522252854),(880,3350827),(881,963865983741968409),(882,3547439),(884,3186995),(885,14757656497436332810258),(887,126034796753829742013726740),(888,3547447),(890,1418702609883955260),(891,14020088512500852293692),(892,3187043),(893,76171514204269013099806900),(894,80273610948675),(896,3547457),(897,3318099),(898,2028448957264014187361744988487686),(899,14942313105852063088706),(900,1035908187906162790),(901,1089951383434608754),(902,15052993570294320398402),(905,1080944184179867760),(906,702641815480746012),(907,2434149150677748508063339809095720),(908,1116972981198831736),(910,1053922586415644778),(911,136355885244595),(912,136355885326525),(913,2941263),(916,3481935),(917,2974031),(920,8412584596255769239727),(922,986391684702421039),(923,8634008574435555172495),(924,6863008549519725232274),(926,23019094104),(928,3514711),(930,184174372388944),(931,3416411),(934,3514715),(936,100949254004974105169363023),(941,12483674167),(942,41377150588619934404338074605753786547),(944,1562793056464879630),(947,106115221553213),(949,106115422896285),(950,3481959),(955,12765561280206010277917),(956,837769597994287247),(957,3416427),(959,32342381650910976496189482),(964,1121498574213201966),(967,1585329197416120399),(968,63143380714055553733164956448631521340),(969,968376186144219182),(971,3948017612972643180561),(972,1616856045618741330),(973,542264285094284802372586061866),(980,9003105606939157643476),(982,74961887286771397437276360),(983,824256598411174023),(985,8412526043962317013138),(986,132502828728366),(988,414379550068850710),(989,626472924403049014521387925550),(992,9150634525731381903510),(993,8486331036855090684078),(997,1053937981860438171),(1015,80273610948632),(1032,1035943925054292115),(1050,3394597274163891191830),(1052,819735405792378934),(1054,837749804301860922),(1056,968379483135492160),(1057,1053958323832209555),(1059,927821796849270862),(1061,963869287847886934),(1063,981864992377716826),(1065,125903880405126),(1067,11326598117525976858630),(1069,990912328303329419),(1071,284757342233196325944452268046),(1072,133605831188693),(1074,133605831123122),(1076,1135006073687965820),(1192,1094495120471548102),(1193,13429788191944845393964),(1194,864786795631353905),(1195,626472924476854018960980017339),(1196,196819561537603),(1197,196819561537571),(1198,3383655),(1199,136354877718617),(1200,1035894442332856409),(1201,136355548889177),(1202,3449209),(1203,396360752975888398),(1204,136354006204625),(1205,1058448728715903115),(1206,12886393006),(1207,1657386792527921231),(1208,544999332760977464),(1209,4464621029225822355481),(1210,544999332492476472),(1211,13872496542763753201752),(1212,1049444828667314345),(1213,299615645461891774238419107865),(1214,819750795531894807),(1215,1080990364070625361),(1216,1562805702123634726),(1217,69519986937908557633470598),(1218,117655865073750),(1219,309519165923762284772831928334),(1220,7933045790085528821774),(1221,1094478076094898346),(1222,193521630511121),(1223,12886425774),(1224,12483739713),(1225,12483674177),(1226,193528408776784),(1227,1094477525801844870),(1228,118209782169742),(1229,9298276039463032791218),(1230,118211527385238),(1231,284757342233196325944452268058),(1232,36574175493949131160223792),(1233,309521583996834513705014525977),(1234,7933045808233914359942),(1235,837771247731761298),(1236,139104596893867),(1237,851266649557827642),(1238,3121505),(1239,963850593868234838),(1240,532370438658602549057788690449),(1241,9297816617319285096494),(1242,864791195758510223),(1243,3514721),(1244,3383643),(1245,2892123),(1246,3121499),(1247,1134987379708313724),(1248,864771402066083904),(1249,2028448957264014187371642338213922),(1250,8080588240571584856128),(1251,105558351282222),(1252,8855486620552901755047),(1253,16980418780),(1254,3449175),(1255,3383639),(1256,2810191),(1257,1139536064883155144),(1258,1116992769119412278),(1259,2892119),(1260,3416445),(1261,9187573042176412975271),(1262,113811198787734),(1263,64684652643872754857623598),(1264,869290393178087470),(1265,14315123807345938333762),(1266,16980418748),(1267,9150553451042149302422),(1268,1139547611231617208),(1269,8523368657783107240086),(1270,869297544769192109),(1271,133606032556210),(1272,1139516821147631770),(1273,842270997189091467),(1274,120409073827982),(1275,864771402401169472),(1276,78624410157102),(1277,824241204979908742),(1278,102814740168794),(1279,96217603424395),(1280,102816082477195),(1281,508966138500808783),(1282,105565331251278),(1283,864790096179986600),(1284,127005270868014),(1285,37783101309053563637825553),(1286,1139547611231699122),(1287,9150283194377475915866),(1288,3383631),(1289,2892111),(1290,1589814654229069838),(1291,2842967),(1292,34760011924706101771681818),(1293,34155991790799201449361446),(1294,1139547611231748312),(1295,12322934004626561294410),(1296,990912328639307915),(1297,8929260079443331440723),(1298,9297942725251046023214),(1299,13208413754460270542886),(1300,6937411093080245723315374108360718),(1301,783706608773414958),(1302,16309330130),(1303,1035923583082487942),(1304,869297544702107818),(1305,16711983288),(1306,1117010367009726510),(1307,3383659),(1308,36574175475925936020848688),(1309,120406858686539),(1310,3449203),(1311,3383667),(1312,8634062630277010899082),(1313,986406528444915883),(1314,846779546565034131),(1315,4464634533977390506009),(1316,1544801199621603384),(1317,9187523501482879549624),(1318,102816753819802),(1319,73450877460088965743984778),(1320,3122240455364105195389349438561857214248787978),(1321,16616688715103144019930474951534026758),(1322,13872496542212319518776),(1323,1693419988129865753),(1324,102816283836477),(1325,3416435),(1326,1670901989993283640),(1327,864790096045736000),(1328,34760417784597621097512998),(1329,869297544769151147),(1330,3121521),(1331,1135028616293875868),(1332,5111763965556690314089785361506460),(1333,76171218835662161023672476),(1334,120960977617083),(1335,1711436585662636061),(1336,10335928343),(1337,1711436585663037469),(1338,1657386792259018769),(1339,13872496541113814548536),(1340,7505387898412236316570225952514146),(1341,1657386792259026961),(1342,2028466290842674116885172300431366),(1343,37783101309053563637989424),(1344,1117027414004408500),(1345,4665484109443757495728421985124487),(1346,3481963),(1347,139100838338669),(1348,1103514963975757970),(1349,869298094457880745),(1350,113812339654799),(1351,120409074057386),(1352,131955220422673),(1353,9298086821201158496334),(1354,113809252540462),(1355,1058466323049865370),(1356,8633918497494601515146),(1357,1139544860908855483),(1358,1657454966879428688),(1359,1080943079768596527),(1360,14020088508102268911676),(1361,869295345343209638),(1362,9298023766407791861824),(1363,9150449786876590481433),(1364,1094495120404332698),(1365,13577366650333239574576),(1366,3449191),(1367,118211594215559),(1368,1026942225639637192),(1369,936862535503896711),(1370,972895728220422279),(1371,118761685573767),(1372,120410617782426),(1373,986403780672577675),(1374,120410952851598),(1375,968389382498336903),(1376,1116998273120764077),(1377,1090000867967975594),(1378,9298280542513307254996),(1379,13872496542762007986201),(1380,113643639274792352479641625),(1381,6973661989615506342030),(1382,874060931337305936670510252112),(1383,120410617757883),(1384,864792845495984296),(1385,75264635363109006095352008),(1386,1035929630799093894),(1387,8486326530506415587462),(1388,103366643826845),(1389,309519165923766794971609792538),(1390,1094477526070509718),(1391,136905573728361),(1392,1094477526070542490),(1393,869297544030929050),(1394,139104060383445),(1395,1139547611231781084),(1396,9039899997201130422428),(1397,1094495120471548054),(1398,124806851911818),(1399,1094498968963555482),(1400,1121530462063894697),(1401,136905573990569),(1402,1094498968359362743),(1403,828762948898046099),(1404,84629271881429188815798289),(1405,2028466291749516060052333485178886),(1406,8634067138824709456076),(1407,981904030141407383),(1408,120409141239986),(1409,133605830336595),(1410,3394597270315533418510),(1411,4169378540207890579470),(1412,13356005721448725102666),(1413,950360688727310483),(1414,396364601333694486),(1415,133602608963667),(1416,76171477315282266889027794),(1417,134702725243050),(1418,1040449725517127830),(1419,1558314196654440474),(1420,414381199403401242),(1421,1099011914909311159),(1422,129205502083136),(1423,1589814654229102662),(1424,396360752975921222),(1425,102815746965565),(1426,1121529913046130869),(1427,1040450275608510671),(1428,8966176068551893532811),(1429,193522167414809),(1430,1035925232752582790),(1432,6973711528656282279982),(1433,102816485294234),(1434,25569230936),(1435,819754099772031030),(1436,508966137426739217),(1437,113809789468811),(1438,37783101309060160976257103),(1439,9187464938742254624814),(1440,62266099870727869073277062),(1441,1121530462130938039),(1442,986383986308726830),(1443,1040432681274491015),(1444,8966176068551625236614),(1445,118761685926023),(1446,1053937981860438159),(1447,117659421843502),(1448,1589839395187032124),(1449,1085473625686343849),(1450,23287529552),(1451,8486475169637500305608),(1452,193521630543951),(1453,414381199000731674),(1454,810743601982406702),(1455,1121523865061089449),(1456,1657386792527716400),(1457,1103484725191131290),(1458,623996742240588306150480822446),(1459,8486331036855090659496),(1460,134156727500883),(1461,8043618171440365387911),(1462,133603012305043),(1463,1139540462862344379),(1464,1540347081171599447),(1465,120960977158227),(1466,1040449725516931207),(1467,12322888955985366491143),(1468,2332724719933924086383570313297926),(1469,1508756458811572298),(1470,127005270818862),(1471,8929070911221921120426),(1472,3023195),(1473,309519165923766794971811274812),(1474,9187347845151943131182),(1475,1950094376806318128),(1476,824254399454986286),(1477,9335079442422892560538),(1478,1540278906819895321),(1479,1121502422705299632),(1480,1544798451580813394),(1481,8892114317697224335406),(1482,284758853980834210783664201807),(1483,8670753388812709716014),(1484,120960977551547),(1485,4361178633492342137213899265695803),(1486,20771479616325677961960456857401491490),(1487,1666430276203339874),(1488,13577366650333239771215),(1489,409875950105501722),(1490,3039579),(1491,282281160255261575416230772770),(1492,968389378673074311),(1493,104580053358429769665429575),(1494,12765628834750780817487),(1495,12766097217358431739983),(1496,827042477460455760500823244872),(1497,1139536064882999453),(1498,3948013107723815739462),(1499,14020088509751939129436),(1500,1022603762376592206078753235018),(1501,8929206035155875692742),(1502,1139544311555875029),(1503,1139544311555596466),(1504,8296332496021207130562548075782162),(1505,3813882065134267505692918882532686877061300258),(1506,1121529911972421813),(1507,24763891792),(1508,827043686533867342118183862342),(1509,193521630511183),(1510,136354006204621),(1511,136354006204615),(1512,614091709735945522443162370195),(1513,13318999609771288756258),(1514,16175120611),(1515,1974499),(1516,563013731270459452),(1517,114852565094406983399596124),(1518,76473192009122789901680778),(1519,1139516821147566234),(1520,76473524199153047258488986),(1521,164715609380841480036808396924593428250658),(1522,1040450275608019079),(1523,1089975025887764626),(1524,8929066404872709161106),(1525,1058449279075721355),(1526,828762947153215635),(1527,12618036865563303231567),(1528,12618036865563303206934),(1529,70729097265498520244568235),(1530,1121523863249158325),(1531,1058452027854921882),(1532,70730278001249820706291850),(1533,1094477526137757862),(1534,76471531802160004332847150),(1535,563009332418404381),(1536,8929061901822569136274),(1537,8929264565456209068167),(1538,1121521666105204940),(1540,76171514204260216671240372),(1541,1139547610493149365),(1542,76473708765686170228523181),(1543,1139547609687875765),(1544,626471715514145429128184512692),(1545,1139544862318100653),(1546,2028384577127457100133599765872650),(1547,842273746773524627),(1548,1135041812513849533),(1549,1121523315305275561),(1550,8929061902373466046630),(1551,1062978719843696715),(1552,414381199403335706),(1553,103367400792108542938767439),(1554,8966176069101918019757),(1555,932329795328557102),(1556,869297544769175725),(1557,563013731001794589),(1558,32342381646405727399788573),(1559,8412701700842472407194),(1560,1094478076094898330),(1561,1914087023150121030),(1562,73450729886136926427529384),(1563,133605831155925),(1564,1080992019110232241),(1565,136904768422005),(1566,76473745650164372365574357),(1567,9187564044322335940742),(1568,1139544861915447469),(1569,193521630543889),(1570,1139513521471725722),(1571,118210788769875),(1572,9334921799940642766894),(1573,995415378108162204),(1574,1026942225639629000),(1575,1094493471136735379),(1576,1121529913046393045),(1577,851282596369686674),(1578,1094477525197996179),(1579,396360752975921166),(1580,193522167373904),(1581,1089990971155439762),(1582,3039575),(1583,84628054112583101765001223),(1584,1080994218402029740),(1585,1589832797848731696),(1586,508963938403483665),(1587,12618090910408166268950),(1588,12618090910408166268998),(1589,8965964399367460831366),(1590,27808651550416138681237526),(1591,1139547609419415733),(1592,76471679362596847324823598),(1593,396360202615660558),(1594,1089988771796639923),(1595,1121523865061171369),(1596,13761568335255637671942),(1597,1139544858761240749),(1598,106115220611121),(1599,563009332955283485),(1600,1058449279075868826),(1601,13872514559911175979096),(1602,981904030141407378),(1603,396360202884530193),(1604,414381199403401290),(1605,27506309415048039130251290),(1606,1094478076094881962),(1607,842273196279382070),(1608,508955141706694670),(1609,31435318297265438485323793),(1610,1094478076094660755),(1611,12987377122683554234422),(1612,1121529913046163637),(1613,1116992769052033071),(1614,7121294495598012334134),(1615,103366643761299),(1616,117659959222411),(1617,127005807460406),(1618,532374065546827429634485895303),(1619,9335079442422691332250),(1620,1103514961828012178),(1621,1657454962584191024),(1622,1855613346188492848),(1623,972895730300936330),(1624,8412701704141543784598),(1625,9298023808193931870364),(1626,9298023808193931911324),(1627,6899906535768877908119),(1628,73148055835491134084399250),(1629,98416425255046),(1630,8966135548799832473746),(1631,101716705116304),(1632,1094498968963571890),(1633,1094498968963571893),(1634,73450582456316567458594962),(1635,74962256289185970887524398),(1636,73146911988719982226849931),(1637,36574175471424533738758161),(1638,968389382498336911),(1639,968391031765778567),(1640,73147133372170714242826386),(1641,579418204780531533815547871246),(1642,986403781007851663),(1643,73146875104243433853862034),(1644,599232499111764944048062873734),(1645,75264598406562216347639958),(1646,12886179857),(1647,9335151499467107565724),(1648,5132053817913626334644123978662043),(1649,6862837375892594237487),(1650,1094503367748239538),(1651,15369437304),(1652,1058470170803388525),(1653,1139540460714762419),(1654,1085473625619234989),(1655,128107534688406),(1656,8670992152169989972178),(1657,1121530462130905270),(1658,1103514964445528253),(1659,96217603424391),(1660,1135039063399170237),(1661,599232499111764944048062873743),(1662,76473708734147778764562586),(1663,837771247798788231),(1664,20106946762926914808466907235166257186),(1665,120410684416142),(1666,1139547611231699154),(1667,963870935705796694),(1668,599229175598864247485581377675),(1669,7896030706951422820438),(1670,120410080493661),(1671,626471413208890021335142990008),(1672,101167352037514),(1673,932340791921434762),(1674,5111736730875826035725387250909340),(1675,103366643572779),(1676,14020088509751939129404),(1677,85837127803408787347546131),(1678,13651113095330943262770),(1679,9335174031210079281335),(1680,13577312602188029493265),(1681,117659959410774),(1682,126456052432998),(1683,113261912899662),(1684,131953073193015),(1685,193522435817501),(1686,1504264403250921486),(1687,120409141239978),(1688,409871551522119706),(1689,8929034874177625145458),(1690,8412584591307564245127),(1691,68915892971992665942253714),(1692,1053946229137170570),(1693,12322906976431257542726),(1694,837755298839748666),(1695,119859251167322),(1696,55012618834602977764950150),(1697,3039585),(1698,4464630030378501595162),(1699,8634067138824709439663),(1700,4243165518152600313882),(1701,8412553066109837049914),(1702,4169446095851568209946),(1703,968379485417455783),(1704,103366643761291),(1705,1089992620019769490),(1706,76473487157030168680571050),(1707,9335169527061367193780),(1708,864787345521631296),(1709,3948013102772590428177),(1710,3948013102774603718673),(1711,64987511369134769202970767),(1712,864793943195304000),(1713,1040437078247301184),(1714,3948017612972642934798),(1715,8486466149785069477952),(1716,102816753819818),(1717,9335151508261589835914),(1718,9335106460720444039306),(1719,824250001677009043),(1720,63777736868691659132715155),(1721,3948013102772590354446),(1722,7453268316782458159133),(1723,833262149740863630),(1724,138548934844507),(1725,70729761208660938741301306),(1726,6863008549519725232275),(1727,41210936217155580590124869242357170202),(1728,12322906976431257542670),(1729,508966137426731025),(1730,35727262202822991638791025948517023878),(1731,614090803521155595299235495964),(1732,134156727500975),(1733,4464467888692858593294),(1734,74961444380235248769024026),(1735,396360202615906321),(1736,337596333627018744513660219551518860558362),(1737,136349911556124),(1738,136354072313945),(1739,74962366902116761713475643),(1740,4464621029224211488785),(1741,950362337122140307),(1742,6899884020519520125071),(1743,65893541421331520374177818),(1744,73148055835466941607329927),(1745,118209245298823),(1746,594281948101389583063862976538),(1747,846779546028163215),(1748,968374534997680271),(1750,128655746842730),(1751,5111746641952664552099922223480846),(1752,4612231017210392805401),(1753,5030547668919231202979990602915854),(1754,37783396492987539472703513),(1755,309521584107388850967010287633),(1756,968374534997622918),(1757,824256600088952967),(1758,1589834447854387250),(1759,579421832443605265208859377681),(1760,532355022087138615266971795482),(1762,65894057930165584241737754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872382,get4 s1872382 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872382 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x484027814902b5 0x120c254802313f6 0x36a40798481090e 0x35444fd404f88e2) (w 0x34bc02784ab0046 0x2b7460b842d013a 0x25b407980571a9e 0x8c4fd404f88fa)) (q (w 0x2abc15f409d80b2 0x266409082fd13f6 0x121e07984ab013a 0x6e46af81531b09) (w 0x9c460b80cf02a2 0x121c005800f023a 0x293450340cf81e6 0x6e44b682711ae2))) (q (q (w 0x33c079811d182e 0x15c23e896d009e 0x7ec2818148890f 0x281c0ad84c30302) (w 0x18e46de41fb85d6 0x235446985038a36 0x140c44246ad91a2 0x1ab41a18883110e)) (q (w 0x1dc0a484e70a12 0x56c25684cb06da 0x3640fd817905ba 0x10b423882590522) (w 0x842408add057e 0x36a404e89fb0952 0x1104079815100b2 0x11f44b6804f019e)))) (q (q (q (w 0x18ba03bc48700ae 0x5fc14d81e30b66 0x764297409d85d6 0x27416b83db140e) (w 0xa4254848108e2 0x27ec15f819d0372 0x1dc090812505fa 0x3cc02780cf090e)) (q (w 0x13e23e805712da 0xb6c59b83491709 0x5aa03bc2e105be 0xc04090814d194a) (w 0x67c0ec8bf7193e 0xd540ab82db0bde 0x3660408dae813b 0x338405183490f9e))) (q (q (w 0x17d42f485611b8a 0x11c40ba85d3033e 0xb6c081811d029a 0x1204256844102ae) (w 0x128424f809d0cea 0x15c23e804f00ee 0x35920fdc0570242 0x21cc409887f1aea)) (q (w 0x36bc1a487cd10ee 0x5a404b89a907d6 0x360a216c05900f6 0x210c21644878b76) (w 0x2740fd8151060a 0x15c250849f0cea 0x55c23e807705b6 0x54204ec04f06aa))))) (q (q (q (q (w 0x3c425481fb8046 0x7640eb884302d2 0x364447442d860a 0x21fa06cc3490f9e) (w 0x36443b88731b82 0x19cc3268615083e 0x158a281c2db0c5e 0x140c6a98b6f01b2)) (q (w 0x7f417e852f0bf6 0x40c03b82db03b2 0xd246df87ce81b3 0x1d7413d45038ac6) (w 0x36428185e70602 0xdec1c8839517ca 0x48408e84a902ea 0x27421681030296))) (q (q (w 0x60416f82db00ae 0x55c1ac847d00ee 0xc0a04ec04f06aa 0x119423180d984f6) (w 0xb6c02b809d024a 0x276027835505be 0x184602841707cd 0x139455c8d2f17ee)) (q (w 0x54220bc181024a 0x106e1ca841b1976 0x7ea216ccbb1681 0x106c21681fb81e2) (w 0x9ec0b6862c8837 0x129407580f10cea 0xc0c0eb841b0956 0xb7c16d8057060a)))) (q (q (q (w 0xd540ab847d00ee 0x262220dc09d009e 0xd243e7888f0102 0x179c2ec86970146) (w 0x19d46028abf0a06 0x48408e84a702ea 0x105c20d81030296 0x15c0ab8355013a)) (q (w 0x13c03b818105b6 0x276027815508fa 0xdb41b9847113cd 0x106e5bd8414882f) (w 0x1f8c4028d8b1281 0x23e2281c41b079a 0x1f5c47888f51b66 0xc12281cd790a06))) (q (q (w 0x3cc4fd812103ae 0xd5404e805705d2 0x293406c45d3809e 0x224a2ecc46301b3) (w 0x5a2356c8770692 0x1d762728d2f00c2 0x1ab416c82d50021 0x17624c4c84f121e)) (q (w 0x1d740b480591332 0x15c4fe89891a5e 0x11c22ecc04f08fa 0x132c02c84a715c2) (w 0x4841b883771332 0xb6416a89fb0022 0x35943da475d81e6 0x26263e6887f0146)))))) (q (q (q (q (q (w 0x11361a4844d1935 0x5546bc81571312 0x13343ae847d03be 0xd542e985d9013a) (w 0x4841828057009e 0x262602b804f06aa 0x279e51583491071 0x1a942e583170d19)) (q (w 0xa34068802f0d3a 0x3f407f8af914ae 0x1b0c4ec896514a2 0x146c3af87550eae) (w 0x204c4438885097e 0x20cc3f8886b0f9a 0x374226887910e2 0x35e44c4807b02a2))) (q (q (w 0x1040ab81550582 0x13343ae89e70242 0x2742e983550bb2 0x172e02b847d009e) (w 0x3440178c790c95 0x3fc52b8369051a 0x1b0c4b28a5101fa 0x12fc28d875f0eae)) (q (w 0x1f3440988851aea 0x21c441987f110d6 0x54406e844d10f2 0x36402c80610c2e) (w 0x4842e58685060a 0x13343ae89e70082 0x15c16085d30bb2 0x55c0aa809d08fa)))) (q (q (q (w 0x344a146c04f06aa 0xc14181827105d2 0x3ac0a8809b001e 0x15c146800f023a) (w 0xd540ab809d08fa 0x2eb4356428d809e 0x18bc220846304e6 0x21cc43f852f0c5a)) (q (w 0x220c2f485eb0bce 0x259433686370c72 0x146c3a987571372 0x221405184ff097e) (w 0xb043f88813110e 0x55404e847d00ae 0x16cc29745cb809e 0xc044cd819d0ba7))) (q (q (w 0x32e22ecc27315ba 0xc0c5578029024a 0x1d76078800b057e 0x1fec4b78b8109a5) (w 0x258625f89610ffe 0x24643f4842716b5 0x246a4b0c96111ee 0x2584276898989fe)) (q (w 0x25866bf8d9312c6 0x26266bc89891041 0x246447484bf1b1d 0x2022597c7ff0fb6) (w 0x199625f86650c42 0x199447b84270fd1 0x28f43a985530a3a 0x1d244dc82110eda))))) (q (q (q (q (w 0x134c281895f0e96 0x179c4c48b2f1632 0xbf410485b912c2 0x12a41bd81fb0206) (w 0xddc240800d17ca 0xd6420b847100ea 0xb64005800902ae 0x17643ae825905aa)) (q (w 0x5542e5844d01e2 0x13c1aa828d013a 0xf9a281c44100ae 0x145c00684e317ee) (w 0x12a4265836d06e2 0x140c092845d03f6 0xb6414680f10012 0x5542e5844d05aa))) (q (q (w 0x140e0278057013a 0x20bc4a08d5b0fd1 0x363c3f1466591ee 0x2a4c47a475d879a) (w 0x1994336875d12c3 0x23e421088f28ebb 0x211447588f511ee 0x219c2b8893a9527)) (q (w 0x15c629c86390c7a 0x25143f38d99126d 0x19bc33685711012 0x360c3f445718582) (w 0x2a4c1e18571128e 0x13543ae85e71b0e 0x8244dc89650b72 0x1d4c3ab836103d2)))) (q (q (q (w 0x1d428d8b19001a 0x40c597837708ea 0xdec26584171312 0x12b41d78d2f060a) (w 0x2d2c06784ab16ea 0x55c1ac82c10a06 0xb5416c800b0012 0x5542e5844d0bb2)) (q (w 0x13c1aa828d01e2 0x24fa03ac057013a 0x18e43f340cf8c72 0x49423842098fd6) (w 0x2afc04b8ccf1332 0x172c22685d900ea 0x13c1aa809d00ae 0x1d614680f10016))) (q (q (w 0x2a0426584890d31 0x2d2c2558add075e 0x7f45b74503955e 0xdc41808511001a) (w 0x11c4265827306da 0x1a622b8c00b0902 0x2b7415f8d530e3e 0x15c425481fb0052)) (q (w 0x2c16c82d50a06 0x33f40f1450381e2 0x11046c68103060a 0x101c24485108ae3) (w 0x15c434b86991696 0x12fc27689710c6e 0x11343f88813110a 0xb0428182e90d5a))))))) (q (q (q (q (q (q (w 0xd540aa809d08fa 0x1d41468009009e 0x1c7c6b5450380ae 0x7ec18184ab19fa) (w 0x1d428181251a5e 0xd54146800901e2 0x13e04e804f00ae 0x279a03ac60f0d2d)) (q (w 0x179c44e409d9b72 0x140e694889c851b 0x1a1a2b8c64d0d2d 0x1e8c38686490b82) (w 0xcc01886c90d56 0x3f407f80d301aa 0x1d7c3aa86c313b2 0x228c25a84ff0a36))) (q (q (w 0x1fcc40a87cf1136 0xb044468895106e 0x1d4c1c186d28b97 0x13fc28d887d10e6) (w 0x221c25a85e90bd6 0xd243f880a31026 0x7f45fb85710b96 0x25b4331807703d2)) (q (w 0x331a2e5c617060a 0x17bc22682c10bce 0x3642e582e903c6 0x348c1818305018a) (w 0x319a226cca101ba 0x220c25a85d98e7a 0x52c22646d38fe2 0x13c4b6815502ae)))) (q (q (q (w 0x21f41c187b4889b 0x126c0278d230bd2 0x1d4c4e7896d0146 0x1fc407384b50a36) (w 0x1cf60278d230692 0x16400584190859 0x13940a8830301b2 0x1b4c35681251a5e)) (q (w 0x1104073844d02ae 0x146c3a989cf171a 0x25b40278d23096a 0x25c220cc3490fe2) (w 0x1c0c44287a50c96 0x133409282650b96 0x1d4c4e78b8d02ae 0x3f406a80d301a2))) (q (q (w 0x12d428d875f0d86 0xb040278d2301ce 0x1fc44b681551026 0x185c39e86850692) (w 0x2e5c0f142658832 0x16454a82e910e6 0x5441828c950b96 0x126c226815702aa)) (q (w 0x12d428d8753139e 0xd243f880e712da 0x106620c804f1a46 0xac43985f5033d) (w 0x53426a89e714fa 0x10640818121023a 0x26e44198879089a 0x204c07e80d501a2))))) (q (q (q (q (w 0xbc019802d02aa 0xb043af86c301fe 0x126c1bd81570f9a 0x12d428d8753139e) (w 0xd243f880e712da 0x994356804f1a46 0x2f840668a88833f 0x138434c830304cb)) (q (w 0x13fc3568887024a 0x204c0cf84e709da 0x13c4b681550692 0x13841328698833f) (w 0x1ab445181250e6a 0x21ac27384ed09fe 0x35ac24386de84cb 0x18a4315889b0a06))) (q (q (w 0x226427285ef0bd2 0x31cc20883830782 0x25c010888f084e 0x21ac06c88390c2e) (w 0x1d4c50881570f9e 0x55440a82650a36 0x25b40cf87f3096a 0xc1402c807b0606)) (q (w 0x11340a8804f1a46 0x172e29288988833 0x2c0668cd50859 0xc0c4b681570832) (w 0x11340a8830500b2 0x192e2fa88988833 0x19bc5fb80771141 0x192c29285491136)))) (q (q (q (w 0x227c2278c690c46 0xb040058c95085a 0x1d4c51f89cf02ae 0x99428d875712ca) (w 0x1fcc25a8155102a 0xc0c12c896d033e 0x13c691830500b2 0x1064356844d02a2)) (q (w 0x17bc1c1889880ef 0x25c4478cd318e6 0x106435680771072 0x544182807b00b2) (w 0x1fcc25a81570f9e 0x67c0aa881504ca 0x13c4b68d23089a 0x104c1d2860a80ef))) (q (q (w 0x1aec35e8a110f2a 0x67e21480330152 0x1f3a132c0810f9d 0x2bea20cc7cd0692) (w 0x35a2226c3cf0786 0x101c2f045498432 0x1a6434b81dd0c97 0x1af613682fe8d77)) (q (w 0x31ca369c225060d 0xd0444c46df8706 0xd0459b47039196 0xd0440c473594be) (w 0x18dc5b4473d902a 0x20ac6ad88f28ebb 0x224c1a088c48f4b 0x23541a088a28f6b)))))) (q (q (q (q (q (w 0x1f3c1a087d293cf 0x1a5c32586989527 0x2ce2597c29b0c97 0x22c1144b41897e) (w 0x14425adc2410322 0x123c5d9840313a6 0x19f41dc89c896d3 0x27243404b758cf6)) (q (w 0x2dd432f848b06de 0x10f41b6843e96f7 0x10fe1b9843a887b 0x103a303c5690c0d) (w 0xa925c0c49713a2 0xd6a152c281016a 0x100c2884b85863e 0x1a5c5b4869a972f))) (q (q (w 0x18542f4859296d3 0x196419186968b27 0x2f861708b84975b 0x1382603c3cd09a9) (w 0x1e642a74c798236 0x2eec005839c8f33 0x30146424bbb88e2 0x7141dc8594990b)) (q (w 0x1ba435246778cee 0x326e273869a8dd3 0x329601980311385 0xcde19b817f0671) (w 0xae219cc2db1851 0x113c6364cd385b6 0x344e25c87f499ab 0x26dc64b4d299176)))) (q (q (q (w 0x196430588a30f2a 0x8ec44e8b370862 0x1f3c115823f048a 0x62c2a84c9782ae) (w 0x1e643ce83870eda 0x11042928d5d08ae 0x2d5c44d872f0daa 0x17cc1b589e3111e)) (q (w 0xde444f83ed0bf2 0x162c61e864d1132 0xcec0d385890b06 0x22544468897166e) (w 0x18dc40a834710d6 0x19f414e86810ace 0xd14176889100ae 0x350455b822886d7))) (q (q (w 0x5e40fc8b9b0ef2 0x159c64b835b06d6 0x224402b867d0d02 0x1f3c25a84bd0976) (w 0x222c256815502ae 0xbb41a3886b067e 0x12fc4504057868a 0x15e1a287f300ae)) (q (w 0x34421b5c2db0d01 0x12d4405438782ce 0x33413e44578966 0x1e6614a86290e5f) (w 0x13dc1888adb1199 0x23542f989c7119e 0x193408185ed118a 0x59c13e81510246))))) (q (q (q (q (w 0xcfc1a382ed1ab2 0x48c0b3479d852a 0x110431a4ab7823e 0x1fdc25a88c29737) (w 0x234a6a7c33f192f 0xaec3cc867d097e 0x353c079801d094e 0xcfc17684ad0fee)) (q (w 0x26144844d4f80ae 0x35c616d8d5f88ae 0x13b42188b550eed 0x61c6c84b55905e) (w 0x129c15e837b0882 0x19944c2801d0952 0x12b422b895f12c6 0x257e1e689428ccb))) (q (q (w 0x26e44ec84d50d16 0x26165ac87530eaa 0x35d63fd84b511cd 0x26143f287a51279) (w 0xc2419789891aea 0xa54253835b0f66 0x1e640c7821d0192 0x2d0c15e82bb0c6e)) (q (w 0x52c33282db1466 0x40c256815502ae 0x17dc2f685f30bf2 0x1e9614a82b88ccb) (w 0x353c02b82ed0cc9 0x129c3cc82ba8ccb 0x23ec16d8b43130b 0x52c25f84b51232)))) (q (q (q (w 0xbb425686650ffe 0x2422332cd4f00ae 0x65c15e847d05b6 0x52c08f812313f6) (w 0x361625f84b51af3 0x11f416d84570ff9 0x48c3f78197057a 0x19946c2814b023e)) (q (w 0xd6a22bcd4f00ae 0xec45ab4665843a 0x11940b34d85894a 0x368c25382bd0122) (w 0x76079801d1332 0x20226c3c4b51009 0x286c4034d8b896a 0x286e25a8d751006))) (q (q (w 0x2a446bac5bb17fd 0x1f64481890b120a 0x18c1e08a1b103e 0x59c008832f040a) (w 0x5441ad80e9053a 0x17b4113821d0446 0x6640cb85f90be6 0x55c0aa8187031e)) (q (w 0x28cc1b585671686 0x15c22b801d1abe 0x286e6a784ad05da 0x2ae4326864f0a2d) (w 0xa543cc827d09c2 0x286c15e82b901d2 0x746af8b4302aa 0x15c6a782ed08ae)))))))) (q (q (q (q (q (q (q (w 0x746af82db095a 0x353c02b82ed095a 0x11f46b8401d88ae 0x24406689fa88fb) (w 0x26646d184a70576 0x89c15e4a1b81e6 0x2b2c19d4d7182a2 0x34dc1ad4acb86ae)) (q (w 0xa5413e864d1596 0x17cc6724d8d856a 0x2dea672c64f08da 0x19926c7ca330bda) (w 0x33946c78665853a 0x28cc6c682b90332 0x3a40a782ed02aa 0x286c6af8b431ae2))) (q (q (w 0x7402b847d08ae 0x59a00ec4ad1a9e 0xd6c672c32f0022 0x63c00e8659043a) (w 0x3bc0a78d8d0572 0x5541768d7101d2 0x286c6af8b431466 0x15c6a7845708fa)) (q (w 0xcbc1ad401d895a 0x87415c44578476 0x353e03d822888fb 0x1e245a180f31309) (w 0x12fc25a888510ea 0x15c00e898f0fe2 0x761a382ed095a 0x113c6338c5d0c45)))) (q (q (q (w 0x48408e89fa80af 0x1a024c2c0f31332 0x54262ec4a50762 0x35c607482711b3a) (w 0x23ca6c8c3831619 0x23c447c87d71416 0x242c50589049b3b 0x5426d5c9030fb2)) (q (w 0x5426d7c167023a 0x4740b34db38242 0x36be6d98dae9b7b 0x223a6d9c1211b79) (w 0x260426b4dbd8682 0x19e24c0c3cd0a4a 0x15141bb8541098a 0x17e46de4dbf86e2))) (q (q (w 0x32ea6dec20b138e 0x3706181830503b6 0x370e44883411185 0x371627384e11311) (w 0x14e41ae837d0e2d 0x93c1248b368e2f 0x91c1268b369b8f 0x2bfe2508afe9b93)) (q (w 0x354a67ac48f19e9 0x15044e44d538196 0x341e0798d069393 0x25b23d9c0130f65) (w 0x3d46dd49b5936a 0x1ce66be87389b77 0x14da685c9991a15 0x5fc606453782ca))))) (q (q (q (q (w 0x31762618c5c981b 0x30f2588ca2d1621 0x2c6014c3d86ee 0x18362f6860c9807) (w 0x2e2a0e7c161039d 0x28cc5ba4b8b86ee 0x351e2f98d4696eb 0x2e7238bc3830e2d)) (q (w 0x14ec1d34b9d8a76 0x10be2178c92874f 0x1eea29dc00f1991 0x12f421747bb848a) (w 0x324e0fe85e0885f 0x17e444c8bf1111d 0x2042094bf18bee 0x215a664c383084e))) (q (q (w 0x39414181630092 0x187426984d10166 0x14942278c670c46 0x2ce1748c288093) (w 0x215e02f84dd07d1 0x18ba6a5c8b11a95 0x2ea26bec8650cc2 0x65c6004ba9803e)) (q (w 0x373600e851e9b97 0xe0c6e7c5f71131 0x34e669c82289ba3 0x2e8a6e9c7531b99) (w 0x17cc44d4dd5889e 0x37662fc888e9baf 0x376e03f83850825 0x2c346eec07b14e1)))) (q (q (q (w 0x373c4354ddf98e6 0x17dc4354dcf868e 0x373a6f0c345068e 0x21aa6e7cddf0706) (w 0x378e1a283470be6 0x4040d581b30aa5 0x1ac04f830f0d4a 0x13ec06a8133026a)) (q (w 0x378c44d83c513c6 0x31cc207807d0d3a 0x40c6f088990706 0x225441b888d003a) (w 0x55440a87f312ba 0x37343af86c70d86 0x4ec0ab87cf1bb6 0xd141768dd31422))) (q (q (w 0x55c3e7801d1b9e 0x1ae17683450276 0x1ac0708dd10935 0x273c1a3886b003a) (w 0x1ae1a287f31ba6 0x375a04fc44d09a9 0x20541a3886b1aba 0x4ec0ab87cf02aa)) (q (w 0xfd20d5c34505da 0x378444c85730a4a 0x1b5c0d58bc31792 0x3845e086a10e36) (w 0x31cc58683ab00fa 0xd941b3803306fa 0xd1c00e8ddb00d6 0x273c5088837111a)))))) (q (q (q (q (q (w 0x1f3c3f98dd312ba 0x37343ab834502ae 0x2272019c2ed0276 0x29bc451406b8bda) (w 0x26c43bc41ab8cb2 0x55c3e7834710d6 0xd9e1a282ed0276 0x13ec27e81f31385)) (q (w 0x41406881330262 0x19ec31b81aa8263 0x378444c85691142 0x227439c860b0ace) (w 0x8ac122823b047e 0x55440a834710d6 0x1d544ec87590d5e 0x2244027813b1b9a))) (q (q (w 0x4ce17683450066 0x5cc0f28aaf0451 0x187455e81230882 0x35742928d3f14f2) (w 0x1ce444f85f31136 0x228c22b864d0d22 0x19ec31b829d1856 0x742b385691142)) (q (w 0x28fc51b834710d6 0x20540ab87cf1ba6 0x4cc1ad830902aa 0xd9c176813b009e) (w 0x6ae1a280331122 0x18741bd814b188d 0x149469f854f14f2 0x227c2f9889b1aba)))) (q (q (q (w 0xd1c435864d0d22 0x374c51f8a3712ba 0x55440a81570f9e 0x2244027813306b6) (w 0x742e688a10066 0xeae1a282ed0276 0x226c6ae89d31a7d 0xeac57885f30d2a)) (q (w 0x225c00e85cd1142 0x55440a81570f9e 0x21ac22b87391132 0x4cc1ad832b068e) (w 0x4ec0198891009e 0x4da1d5c2ed068a 0xa04179826314a6 0x37444f8a510f36))) (q (q (w 0x18469f81511552 0x35742de804100ba 0x226c0e581e509ce 0x6ec2f982290d2a) (w 0x225441b888d003a 0x1b0c0aa88150fe6 0xc246e6875f0d8e 0x28440ab87cf16ee)) (q (w 0x115c39c85b91ba6 0xd6c195834710d6 0xcc448804f0266 0x4ce17683450276) (w 0x34fc44f8abd1989 0x55c3e78d5d0a4a 0xbb409d8155102a 0x15446eb8523068a))))) (q (q (q (q (w 0xb3435286d50316 0x4cc33d88a100a2 0xd1c43583ab0c6e 0x1fcc4ae8895106e) (w 0xcc4488367009e 0x8cc6e98a1116ee 0x1d643578d21046a 0x16e40ab87cf1b9a)) (q (w 0x4ec44c81ab1406 0xce00e834505da 0x228c27f8b3d1bad 0x7444c81ab0066) (w 0x55440a834710d6 0x37841a282ed0276 0xd141a3886b00d6 0x740868d488067))) (q (q (w 0x5440048b6a8267 0x98e174835a8357 0xd1c43580331bb1 0x55c3e74033868a) (w 0x223c2f6889d0852 0xd1c435813b0bf2 0xce019834505da 0xa060ab84310f9d)) (q (w 0x17ac3e6842710e5 0x26dc28d42f38bda 0xb54195835a86cf 0x23e421387ea8757) (w 0x1f1c213881c87eb 0x13f61888c7e89f7 0xbce1a3815705e5 0xd6a27ec01d09f9)))) (q (q (q (w 0x3a457b455385aa 0x1e6e2f6898e8ae7 0x149a179c2ed05e6 0x2f0461185550eca) (w 0x1d4c50889cf12ba 0x217a4d8c519106a 0x230452088c5079a 0x23340a8807b0132)) (q (w 0x2af655b815094df 0x244257bc2ed0f35 0x24cc3f088271aba 0x434276809e96d7) (w 0x1f345c98dde813f 0xd1c2f6887502ae 0x266457b82f3003a 0x17b44394b938066))) (q (q (w 0xa625c9c3471726 0x13c15d89fb019a 0x221c1578c709793 0x16644418bff0c6a) (w 0x15540c984410a4a 0xe0c5a28b21092e 0x179c43e887f0ac6 0x40c01985e917ae)) (q (w 0x2bdc0ab881310e6 0x147c3a9895d139e 0x61c1a382f3003a 0xb6416a8b5c988f) (w 0x3736064827c98e3 0x3845e084790e19 0x25d4337856f078a 0x22145908b0d092e))))))) (q (q (q (q (q (q (w 0x21fc16082db0706 0x179c62382bd10fa 0x28444e789650bd2 0x147c3f887530eae) (w 0xbcc019801d0296 0x21c443c883315ee 0x15be1a3887510e6 0x2f065a28463155d)) (q (w 0x242f784410531 0x4ac2b184ed1632 0xa4c13e8bc110ee 0xaec1ad82bd0192) (w 0x55c0a5856f009e 0xcc00e82ed1026 0x5541a3810315ee 0x15be57b8b930bda))) (q (q (w 0x2e4e13e800b145d 0x24ea2b7c5eb0add 0xaea5e0c8f90706 0x2aa413e4c478526) (w 0x26c43a800f00b6 0x8414988770706 0xaf415d8d7318e6 0x55c0a6814f0f9a)) (q (w 0x1ec00e82ed06b6 0x21fc2f4887d0ade 0x204c2f588730bce 0x17b40198af702aa) (w 0x2d145204dcf868e 0x308c005800f10ee 0x374316888319f6 0x125c24d86370882)))) (q (q (q (w 0x1c9c4b289cd0cda 0x21d444283830826 0x373c160804f05b6 0x179c2f5887d10e6) (w 0x1ec2f485ed17ae 0x741a382ed0ade 0xbce57b82f30066 0xaf22b7c39d0951)) (q (w 0x27645504af7803e 0x6645ba4cfb8eaa 0x37460a782bc9b9f 0x374e0748275057d) (w 0x37326ebc3831bbd 0x37360a882bb052a 0xcc16d82271ba1 0x11fe292847e9ba3))) (q (q (w 0x220c007861f085a 0x28fc31b864d04fa 0x6543a9887d16ea 0xcac4c6802104b2) (w 0x1f3415e82bb1892 0x55c0a6814f0146 0xd1c1768dd11102 0x374601982db003a)) (q (w 0x21dc099c4ed0265 0xd1c409888310ea 0x63c6728d8e9bc3 0x2a242708de10bee) (w 0x3bc079814b01d2 0xbb460e8dcd19ea 0x198c01982db19ce 0x1f92672c29d02aa))))) (q (q (q (q (w 0x363e28f86931522 0x126440f8c2b1215 0x11046c78753139e 0x37407982b50c6a) (w 0x246a6f0c033003a 0x24ec4a183f50ea2 0x26243458dab1b3a 0x1d544ec87531422)) (q (w 0x1e642238ab71b1e 0x65c6f081510576 0x17dc2f985f90a66 0x339432680a31596) (w 0xd1c1768637053a 0xc2401982db003a 0x2b2e0aa81571ba2 0x3cc60e8c370989))) (q (q (w 0x373c2c882bd02f6 0x19ec1dc85f70a66 0x16e457284c499cb 0x1abc15e860501e6) (w 0x10c462487590376 0x22043e680a3131a 0x19ec2b383b919ca 0xbb40ab8acb1686)) (q (w 0xcc16d801d068e 0x2b2e01982f3171e 0x19341e6899f11a1 0x4f455b8337118a) (w 0x89c0cb81510206 0x17cc46685f71196 0x32453788d0827b 0x35640488275066f)))) (q (q (q (w 0x1e6452f81f90452 0x4f415e82bf05ba 0xa742fb88cb0be6 0x1e640cb8446827b) (w 0x230c02782bb057a 0x263c019801d027a 0xd1c56589c705da 0x373c15e413d867e)) (q (w 0x2314227898094df 0x18bc0818ab711a2 0x89c0cb82af02a2 0x23342998033030e) (w 0x13c46183830be6 0xbb44c785f71196 0x2b9619f8347138e 0x24413a80cd066d))) (q (q (w 0xafc11483379ab2 0x230c52f81f915ca 0x29bc02782d705ba 0xcc179801d027a) (w 0x263c2fb88cb0be6 0x4f619f8acb05da 0xf3440c81151189 0x2a1417a85a30622)) (q (w 0x125c3a1873f0d66 0x235431685bb0882 0x3240e589a904fa 0xcdc0a882290206) (w 0x297c15f838304b2 0xb5c16e8ae51186 0xcc00e8a6f009e 0xd1c4e382f3119e)))))) (q (q (q (q (q (w 0x23342fb88cb0a66 0x2b2c176898f0be6 0x1bd417a4ae5867e 0x2ed62128bb48deb) (w 0xc4440c8115118a 0x15c446a85bb0dea 0x3240e581fd04fa 0xcdc0a882290206)) (q (w 0x9644618a5f0706 0xafc02782d705ba 0x233c019801d057a 0x232c1a389c705e6) (w 0x263c2f988cd0bee 0x4f419f8acb05da 0x206209ecae50c6e 0x3240b5879d0222))) (q (q (w 0xbb44c78033032e 0x2e6c46846f5867e 0x230c1c1899f1916 0xf3437a82bb009e) (w 0x5440818ab7118a 0x2b9409e8227032e 0xd1c4e38033003a 0x23342fb88cb0a66)) (q (w 0x2b2c176898f0be6 0x139c28d413d867e 0xcfc00e88c509c6 0x52c50f83c1079a) (w 0x1cfc4e787290ea6 0x3cc46183830936 0x232c466813d01ba 0x263c4e385f70be6)))) (q (q (q (w 0xd1c1768acb119e 0xbcc019833f003a 0x153c2928be2827b 0x139c24b873f0eda) (w 0x7427284e30882 0xe0c2b488bf107e 0x23141e085f71196 0x263c2f988cd079a)) (q (w 0xcfc1a389c705da 0x344467f83928deb 0x47c4e0819701de 0x231437a83938246) (w 0x271c4698033079a 0x263c2f988cd068e 0xe4a37ac33f05da 0xbb44c78033067e))) (q (q (w 0x1eac5088a1e8727 0x1104316863712ee 0x23144cf8c8b11a2 0x234c00e81030726) (w 0x17dc46583830a66 0xd1c4e382ed131e 0x287a3cec6f5067e 0x37424d873f0e52)) (q (w 0x17dc4658383003a 0xd1c4e382ed131e 0xcdc15f4acb867e 0x1e745658151044e) (w 0x17cc019801d0dea 0xbb44c785f71196 0x11046cf4337867e 0x111c08183930222))))) (q (q (q (q (w 0x89c0cb81511792 0x230c02780f3057a 0x742fb85f9066e 0xcfc176898f0066) (w 0xbcc19f88cf066f 0x3a40b44393827a 0x1b7e36f87e88deb 0x29dc3cec8f71212)) (q (w 0x746c7875712ca 0x2b9603d813d05e6 0x2e6e27189d31275 0x25d41e089110c72) (w 0x209c2188c910266 0x1f8449b88ef1202 0x74572891f1272 0xe4c0aa807b027a))) (q (q (w 0x375c4824ae5829a 0xcc00e814b01e6 0x47c5204be3884e 0xafc60080cd001e) (w 0x1f946ae891517c6 0xbb40aa81571056 0x17e447983930066 0x17cc49e85f7126a)) (q (w 0x11e424b4c8b85e6 0x19b448283830992 0x273c4b282c1009e 0x2f8c3a98757057a) (w 0x55c3f28d8f084e 0x21741c98033003a 0x23cc09e894711c2 0x2543894cff85e6)))) (q (q (q (w 0x322c30b8cfe9b3b 0x17dc1798935127a 0x126a645c5f90be6 0x29261c185691492) (w 0x341c42387190e12 0xcc00e80dd01de 0x1c64028801499ff 0x14638488470fde)) (q (w 0x19bc3d889b70d25 0xc40b84d9f8ad2 0xbd406a830f0202 0x1b0c35984c90d4e) (w 0x1d7c3a9807d01c2 0x10c46c7879d161a 0x1fa44a0882f0706 0x238c495880b1212))) (q (q (w 0xbcc00e8d9f10c6 0x36643eb4dab827a 0x4f46d588f70ff6 0xbd4188893a9b57) (w 0x1d7c31b86b31ad6 0x209c2188d8f12ea 0x7a46d589390fc2 0x8a408181cb03ca)) (q (w 0x14400b809502a2 0x741768c010c2e 0x17cc2fb813d05e6 0x55c0aa8c8b0bf2) (w 0xe4c1aa804f0582 0x14601982bf04b2 0xe40a883bf15c9 0x2c13a80c9073e))))))))) (q (q (q (q (q (q (q (w 0x10f464582bf00a2 0x163c16081570bf2 0x17dc179803305b2 0x4f41c9804f098e) (w 0x1440748cfe80a3 0x17dc09e80330582 0x34e2028cc8b0bf2 0x14415e835b029e)) (q (w 0x17cc1c9803305da 0xe0c2188dde80a3 0x212c48f87df11da 0x16fc3524ae58f66) (w 0xb3434e8a0319ff 0x242448181050ad2 0x235c47e87fd103e 0x745bb8d911092))) (q (q (w 0x173458184989b57 0x36ac47b88e70ad2 0x1acc50889cf05ea 0x363c548875f0ea6) (w 0x2c0e09e82f3003a 0x1f646d5c4251b21 0x2c0e00e8b030fae 0x138c22084e70f71)) (q (w 0x24045b58dd189ca 0x24226ebc01d11de 0x367e6cf84251b22 0x25946cf8a7711ed) (w 0x2c0a6c7cd8f0eae 0x9f41848ae5034e 0xae41ad82590526 0x3746eb8d8f0582)))) (q (q (q (w 0x75403081511332 0x24411481cb00ba 0x55c028800f0082 0x741768c8b02aa) (w 0xe4c09e82f30066 0x14cc2fc85f30bee 0x7562b9801280a3 0x15ce49d8569129d)) (q (w 0x2b9647985a91209 0x10c4581c5f90fad 0x322e1c98157084a 0x322c3f285f91521) (w 0x322e1c9815705e6 0x269448283831361 0x4345d184ed0882 0x65c0c3801d1aba))) (q (q (w 0x66449a88e110ba 0x1ec57249b18066 0x245408f81511792 0x3a42fc88f31362) (w 0x24d40cb800f0162 0x20ac01980510332 0x28440ab87e502aa 0xbcc1c9851f0ea6)) (q (w 0x5426c7cc8b003a 0x24126cfcab717c6 0x26c42208451134a 0x367c48a810d1746) (w 0x24d40cb801d11e6 0x17e43f280330332 0x20ac6c787130122 0xcc028819705e6))))) (q (q (q (q (w 0x322c1c9815702aa 0x3a40078bc888a3 0x47c6ef88ee9363 0x125c51387e11446) (w 0x147c3a9895d139e 0x367e31c8c2a9b1f 0x2e6c6f0c01d0622 0x54403d84110782)) (q (w 0x24dc0998911023e 0xcc074891f11de 0x7428f87531422 0x23e44e986949737) (w 0x16e40998de111d2 0x18dc30288ed11ea 0x2e6c4bb85690706 0x25943ac86af1b1e))) (q (q (w 0x2e6e00e851f0eae 0xe0c6118a0f1bbd 0x24e447b87e91296 0xe7c1df800f1736) (w 0xe4179858f087a 0x273c263818f02ae 0x65c4d8851f0ea6 0x6641c984510bf2)) (q (w 0x4f402881870066 0x1552507cc8b003a 0x23dc1c18497161e 0x3622587c01d1272) (w 0xb0458789750c6e 0x273c5078b6d04ea 0x17e428f875312ba 0x1440c380330332)))) (q (q (q (w 0x283e645801d027a 0x149420883c712a5 0x1aac483807d0f0e 0x7c41d38b6d0a6e) (w 0x182c30282c1059a 0x25cc1bf8b770aa2 0x186c4bb8569144e 0x240447389090fb2)) (q (w 0x212446b88fd0ffa 0x25743578965141e 0x1d4c3ac87571422 0x7405889b10a3e) (w 0x6640cb8187027a 0xe4c0ab803300a2 0xf1e2fc84511916 0x1a9c38683f90261))) (q (q (w 0x26bc48380410c76 0x2adc4cc47878a7a 0x2f24240809108e2 0x65c07982990952) (w 0x2ddc3c34a0f8332 0xb4c50788e706fe 0x1adc37386f30472 0x6bc14481710d56)) (q (w 0x1814337837b03e2 0x289c4ac895b0c16 0x28444ae86af12ca 0x1d643ab853d0d8e) (w 0x147c2e6875f0ea6 0xd1419f801d068e 0x15a40198197030e 0x2adc2f98b6a8473)))))) (q (q (q (q (q (w 0x240447780911332 0x1440cc81970e12 0xe4c0ab81550066 0x2d5448c42d38bf2) (w 0x26646bc83458882 0x1fa404880f30532 0xb4c11c87191212 0x1440cc8197027a)) (q (w 0xe4c0ab81550066 0xf1c2fc84511916 0x37455e89188473 0x252c0488d910266) (w 0x7449c871911ee 0x1b9e0198199032e 0x10435380e10931 0x23d442381710c32))) (q (q (w 0x7c40d782890ff6 0x256c1c183890a7a 0x182c302866f12b2 0x15a451389770aa2) (w 0x1abc3a9895d139e 0x14f63ab89650eb2 0x2adc0a88b71194d 0x4cc6f089111276)) (q (w 0x247c38489370122 0x147c3a989cf0a7a 0x6640cb8187003a 0x131c1df86e70066) (w 0x163c11c8495073e 0x65c01c813d0332 0x322c0198051031e 0x55c2fc843d08a2)))) (q (q (q (w 0x4ce1e3839305e6 0x1a544e988610f51 0x16e41d388ed11f2 0xe0c31b8523035e) (w 0x182c302866f0702 0x25dc4ac895b0aa2 0x6be24a8569144e 0x4c407080a501f5)) (q (w 0x7c40b886a701a2 0x182c302866f0512 0x1d7c36386c30b9a 0x259430d87590d5e) (w 0x8e600e851f0eae 0x27e276809f0eed 0xa2623089d310b5 0xc4461583a709f9))) (q (q (w 0x244455b82891276 0x247448f801d013e 0x10ba04fc85511ba 0x376c04f857506fa) (w 0x200c47787e10c36 0x1abc4b281af0e12 0x1d5c50889b912ba 0x7428f87530eb2)) (q (w 0xf1c2288c8b030e 0x10f426383bf0266 0xe409e82f30b1e 0xe7c0c7839302ae) (w 0x65c2fc8199092a 0x253a04fc03300a2 0x16640088bff08ae 0x155429382af04d6))))) (q (q (q (q (w 0x273c4ae8763161e 0x2c8407087530d4e 0xe0c6c8851f0032 0x202c47b879d0082) (w 0x238c49689390e32 0x7424a809f10c6 0x65c0c78187027a 0x55c01980510332)) (q (w 0xf1c2fc8c8b0726 0xd1204fc1330c2e 0x1fa4079829908c6 0x420d7c0331212) (w 0x115c48d434588ae 0x243c48985bb0022 0x40c2f98ba31afe 0x118c4cc844104d6))) (q (q (w 0x13c07982990576 0x63c09e82f3003a 0x5540288199032e 0x4cc2fc84510726) (w 0x10421cfc0910066 0x4c429380a10b32 0x7c435585370eca 0x289c2a8860b06fe)) (q (w 0x28444ae86af16ee 0x1d6416882cd0d8e 0x280c4b9875f0ea6 0x1ff447387d90a3e) (w 0xe7c42488d711fa 0x322c0c3801d0082 0x4cc0d785690c2e 0xe4c0aa81570bf2)))) (q (q (q (w 0xcc02881970332 0xf1c04f82d3027a 0x341c5e440a188a2 0xf1c04f80a1135e) (w 0xcc0288199032e 0x9ac1a2409f8bf2 0x26c4507883113f6 0x207c1d380f30576)) (q (w 0x289c1bd838306fe 0xb04168875312ba 0x25cc28f85cd1406 0x1fb4413881d0ad2) (w 0x2094417881b101e 0x322c22885f9013e 0xe4c09e801d02aa 0x6640cb818f030e))) (q (q (w 0xe4a028c03300a2 0xd1c02882f30146 0x186c5d3409f8d0a 0x1d5c51b89650b42) (w 0x29409c40a18ea6 0x42409b40a58202 0x3440b88a530d4e 0x1c32099c0a501a6)) (q (w 0x28435583c50c76 0x4cc177830f0b46 0x21c443c88331bb6 0x10c44ba81551026) (w 0x28443af86c70d86 0x15d430d8753146e 0x26343ab89650cde 0x7a409e88850fe2))))))) (q (q (q (q (q (q (w 0x2ce4027887518e2 0xcc0ab87cd003a 0xbcc02888810726 0x21cc27385b9068e) (w 0x18dc2fa86970d32 0x55c3e6843112ea 0x4f444282f31102 0x221c1aa887d003a)) (q (w 0xe4c1a38051013e 0xb406e80fe8143 0x31240ca81c9057a 0x1b0c43e80a106b6) (w 0x259433785670ebe 0x55c3e6898d0eae 0x221417988810fe2 0x27c443801d027a))) (q (q (w 0xd1c019839300a2 0x10c4663897316fa 0xe4c0ab87f10f9a 0x14444282f31102) (w 0x2aa04fc347027a 0x167c068860114a6 0xf04016852301f6 0x161427281c90aca)) (q (w 0xdf414484410472 0x21dc6ed849906f6 0x357443a80411bbe 0x3743c98b890296) (w 0x307415e887310fe 0x21ec0ca85f50bde 0x204c43888791066 0x31240d3832b02aa)))) (q (q (q (w 0x27c16682c106b6 0x1afc218813d110a 0x273c508875f0d86 0x1f344c68753146e) (w 0x22043f8801d02ae 0xbb4019839305e6 0x8e2050c051068e 0x2c3402083890702)) (q (w 0x20cc00e80dd1712 0x554409887110f2 0x55c3e684310fe2 0x22142b480330726) (w 0xbcc0288881027a 0x42417a4133868e 0xe241c0859b0472 0x61c12c8a270aa2))) (q (q (w 0x20cc09982bd0576 0x554409887110f2 0x27c160835b0612 0x1d4c4ae875f0d66) (w 0x4f444285690c0a 0x26343ac86af0862 0x1fc400e81570f9a 0xcc1c982f31102)) (q (w 0x220a099c051068e 0xdec29284ab1b2e 0xaf40c38a270aa2 0xb04099887501e6) (w 0x1d4c4ae8155013e 0x740ab87cd131a 0x22142b480330726 0xbcc0288881027a))))) (q (q (q (q (w 0x1f43534133868e 0x32440988b77026f 0xd941f983f910e6 0x4cc43f89530be2) (w 0x7c436081710f0a 0x21f42b486050c16 0x21c443c88330142 0x69c0aa88130d0a)) (q (w 0xb34160835b1892 0x10c409e8885013e 0x1d4c508875f0d8e 0x1f344c687590d5e) (w 0x22043f8801d02ae 0x1441a3839305e6 0xbcc1c980510146 0x17d42b14051868e))) (q (q (w 0x52c5a38b44813f 0x2ec422281848143 0x28427283c10b4a 0x110404f85f510e6) (w 0x16f438680d50dde 0x204c3f88b7d0b2e 0x5540ab870f0df2 0xa1435b86a50d56)) (q (w 0x7417881f305de 0x151c43888791066 0xcfc43782c10066 0x3544e1409f868e) (w 0x204c3f88135059a 0x21c443c883302aa 0x4c603f80a88143 0x1a742fa802f10e6)))) (q (q (q (w 0x41408482cd0d4a 0x55c40987f10f9a 0x21bc028822b02aa 0x21c443c8833067e) (w 0x16f42df80a1068e 0x1b1c35f833f10de 0x199c04f83470ebe 0x1abc30485770aea)) (q (w 0x28dc028822b0eb2 0x14643aa87531422 0x2861a38b7d003a 0x2e243f8804114a1) (w 0x6dc3e682bd01ba 0x21fc62485bd049a 0x21e441985ef0d2e 0x41640985b910e2))) (q (q (w 0xcc08283530d2d 0x18dc2dc875f0d86 0x259433683a7110e 0x1d6435786090eae) (w 0x144115801d0a32 0xcfc43788711066 0xcc434b4105868e 0x18dc1d38887020a)) (q (w 0x15dc2ba80a10cda 0x21c4419833f10de 0x16e43ab8965068e 0x14643ac86af0c12) (w 0x286028822b003a 0x97418780d3051d 0x4ce5e9857a820b 0xfe403380190e09)))))) (q (q (q (q (q (w 0x2ac05480d501a2 0x4cc0da810101fe 0x6407d4067820a 0x424350802f0152) (w 0xa1c31081350176 0x15ec099877304ba 0x7403381b3013e 0x21c443c88330456)) (q (w 0x204c44186370a8e 0x91c3e681e902aa 0x6543f8805116ba 0x302c33d864d183a) (w 0x17f405180330ace 0x21bc17688850f12 0x3732033c347067e 0x131405480f300f6))) (q (q (w 0x1f3403383a10752 0x30740ca8b5d048e 0x28c2458c0b0c9a 0x22143c4836b0cf6) (w 0x28fc35786090142 0x1b0c3638a11146e 0x1d643aa89b70d7e 0x7428c875f0ea6)) (q (w 0x21bc17680510456 0x159c0198347067e 0x1a5405140678bfa 0x16e41bd85650c4e) (w 0x1e4c43a8b39161a 0x307415e82b901ba 0x31c412a817b036e 0x27842fe822b003a)))) (q (q (q (w 0x144176833f10de 0x27e1a387cd0066 0x7fc1018c9b0145 0x19c2738157013e) (w 0xcfc437805113c2 0x19e2fe8567068e 0x307204fc5610c5d 0x19c50440a1836e)) (q (w 0x27843054067868e 0xcfc43780510456 0x27845e38067068e 0xcfc437801d1102) (w 0x4e2033c5e9068e 0x184c33d40ab94a6 0x220c6f08885020b 0x30ac31b8d1504d6))) (q (q (w 0x19c00e88870622 0x93c5ae81551026 0x144019824918e2 0xd1c19f886f05da) (w 0xaec07781a08213 0x19c3078697052a 0x924638824f16ba 0x21bc02883570066)) (q (w 0x4260848347067e 0xcc16082db198d 0x19c1a3833f10de 0x2c0778cd68267) (w 0x30740db8139945e 0x2214605867b0c9a 0x1abc30585670ad2 0x10c4099898d0eb2))))) (q (q (q (q (w 0x7405181570f9a 0xbb4028822b0066 0x19c43e833f10de 0x19e1a381091102) (w 0x426688819702cd 0x271a099c4ed1841 0x2c0a09ec33f068e 0x10c4212813d0486)) (q (w 0x4220d0c06700a2 0x15a44a541af83aa 0xb346cc41f3926e 0x4400987088473) (w 0x93611f823b1a6a 0x144115801d1471 0xb54126425d8342 0x1c62126c91f1196))) (q (q (w 0x24b400680110026 0x8ec16a82db050f 0x11dc343428f837a 0x13244ec849708f2) (w 0x16ec3c5878d139e 0xe0c46688d51556 0x271c2f986170ae2 0x27040cb80ef1802)) (q (w 0xcc00e834705da 0x22fc41f81a10456 0x19c028820303fe 0x17cc46642cd867e) (w 0xc4427b8aa105a7 0x4440918819118a 0x2b2a088c78d13b2 0x230c0a880630782)))) (q (q (q (w 0x271a177c33f009e 0x23542b888d11846 0xbbc0918111118a 0x741a3878b139e) (w 0xb34101820103fe 0x7dc6ac85f7049a 0xcc16b8a5f00ce 0x13c4618051037a)) (q (w 0x15c45524111867e 0x8742f98c01119a 0x80c0ff806705da 0x6f401982d714be) (w 0x6840888609067e 0xbba088c0510456 0x93416681110296 0x230c0338d590bee))) (w 0x297c10081f7009e 0xcfc0de803305ae 0x11180a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,729147),(25,1491003),(27,954875282531164297),(36,2268352339660451890939053325606752926706107784534572679193),(38,124824321182498850242396171),(39,1761465),(40,1441851),(43,34760233285634986286137366),(51,1425467),(53,100067303096374),(58,1139544862318100657),(59,6936818046562150498458),(60,995407679378817165),(78,968369587195297926),(79,1099011915244781735),(80,73146875104243433854083241),(81,1135039060446134318),(82,386607293668238145668766643469147292467217),(85,25942769225118331704216396750799578304220217090054),(89,9150454358104572559533),(95,130869245464505973024653331),(103,8929278042715825545322),(108,73146948904731627220058258),(109,8486470663288824971407),(130,1121530463808585905),(132,828762948495360138),(136,9187343341550436229179),(140,846779545692643467),(152,82209907568657337390530567),(153,409875949568630810),(155,1002755310541218761608228102150),(156,4908912632723615355678769680810151),(157,12886425782),(158,12885540923),(162,981902926401323098),(174,80273610948643),(177,11289668611578937106450),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,194621209362531),(197,10846928735012546469894),(198,10847144912192706764806),(205,3936217655110472940055403155513522409217073162),(207,34155069318466083049578510),(208,7583965243),(209,1860030631871332366),(210,1035927981531652230),(213,8043618171440029876359),(214,7302553858654636807934968194465862),(215,68915560944107938693578890),(231,163425616307353245215308726278),(232,10994736881380318609451),(234,8412544060559849750675),(240,1053944579064430763),(241,1053937981860438154),(242,1053944578930204810),(243,8633945522390900760714),(247,116009685147786),(249,9150675058121249792105),(250,129359047465727611898249228),(253,118210855911559),(260,9298248963432396005392),(278,1080959577744744497),(284,4464621029224010162193),(294,69520060747404500412448832),(299,96217066496016),(302,544997684298604600),(304,25577393810342749760629556947743772732714110763015),(305,9150454358654328373421),(306,6715263404610951700495),(316,837769598330101906),(317,1089971177462849682),(318,1089973376486105234),(320,869294791224598582),(323,1116991675178483832),(324,76473524235186243129000075),(325,508963938403745840),(326,129204830994486),(327,7121276479000144109688),(332,8486470663288824971398),(338,1378133375638200343),(339,118207835914375),(341,120408201453623),(354,136343804387383),(355,623980117333645621125616820380),(361,105564861186112),(370,136352328261814),(372,136351858475181),(389,1134992872366907451),(390,133602676686913),(411,136352327671867),(412,9187347846252058771629),(421,1751935443311968302),(435,28790456408),(437,1121523865061171383),(451,828762946549137542),(453,12027736550504451858438),(454,8966104026902922125513),(455,8523422700980582056135),(461,977398780709625990),(469,1139516820879220912),(485,100061531529270),(490,12175328519691929477130),(491,8670987648569556943002),(493,75264598406563314047271062),(494,118209178165313),(504,1504253408134668358),(506,1135020365459718225),(509,126941195970631135958482956),(510,941365585442832528),(512,76473745663674071132086487),(523,74962330022141614280065170),(524,100067236249616),(525,27808651527896491276943374),(528,480499473734255572127530993747382554083357),(533,846779546028163211),(534,62266284428242797739458694),(537,1085492868750647503),(538,1094493471136465043),(542,131955422773392),(543,959381633421082768),(547,968389380350853254),(550,2028466291749516073564784185065478),(555,1139516820946280621),(556,12470512451469747757074),(557,194620672491619),(574,828762948696940719),(575,7637735736079748456494),(579,4612194984015058821137),(611,16644776150),(620,9335174031210683580598),(637,927827294809628700),(641,131953610571888),(643,1135041812513890484),(649,138553297944732),(650,3023201),(656,36574175471424535953604625),(660,16242262243),(661,1117010361103884343),(663,15705358563),(664,16242229475),(665,1859759),(669,8929066404873044705419),(676,842274847292006575),(681,869298094457921712),(695,69521204589668203077222534),(696,1139547611231781052),(697,9298276032309361516649),(701,13282196222757367775272),(702,414375151485403150),(710,9150666052579047956630),(712,1080992019110232232),(713,74962293209714411527602344),(714,1117024664621220008),(724,12322888959833724805134),(741,8486321992267675230262),(742,544999333566283856),(744,120408201453633),(745,15436898475),(748,4243165518152600313878),(751,1135039063399415980),(752,1080994218401956012),(753,1135037413930401964),(754,1135039063399170220),(769,9150404751430072582169),(771,13577348635934797389872),(774,9335174030111037464622),(801,864788446979661980),(804,13724918087124272185396),(805,9335151511563211866284),(813,9150688575525389566132),(814,1117027414004367540),(815,1135041812513849524),(816,1135043461982617780),(818,9039773892012980691111),(821,36574286205938771480215602),(827,131957033476281),(841,1585380328196677720),(846,14351864145614343323654),(847,188572418900048),(848,14499438098204019736582),(849,14647012050793696149510),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,119858982666330),(855,3481969),(856,28790456400),(858,37782916774058281973399612),(859,14499591230488700059682),(861,626471413208682846405227020459),(862,6936818044362321772691),(863,3547409),(864,14647165183078376472610),(865,3547417),(867,3547421),(868,14794739135668052885538),(869,1801475039213043758),(870,14499591248083033849922),(871,1058448728716075162),(872,128452353245149422426865676),(873,842270998598467727),(874,3186983),(876,487301465229079083184048208329127470645254),(877,1508741613324009520),(879,614061785242737239836517326862),(880,3350827),(881,963865983741968409),(882,3547439),(884,11326751249810657181730),(885,14757656497436332810258),(887,126034796753829742013726740),(888,3547447),(890,824252750187544710),(891,14020088512500852293692),(892,3187043),(893,76171514204269013099806900),(894,80273610948675),(896,3547457),(897,126456723587174),(898,2028448957264014187361744988487686),(899,14942313105852063088706),(900,1035908187906162790),(901,1089951383434608754),(902,15052993570294320398402),(905,1080944184179867760),(906,702641815480746012),(907,297137346941367964621597106216),(908,1116972981198831736),(910,1053922586415644778),(911,136355885244595),(912,136355885326525),(913,2941263),(916,3481935),(917,2974031),(919,1089987120784113843),(920,8412584596255769239727),(922,864791196094267560),(923,8634008574435555172495),(924,837769598330044584),(926,105565331357724),(928,3514711),(930,184174372388944),(931,3416411),(934,3514715),(936,100949254004974105169363023),(941,12483674167),(942,133602609111123),(944,1562793056464879630),(947,106115221553213),(949,106115422896285),(950,3481959),(955,12765561280206010277917),(956,837769597994287247),(957,3416427),(959,32342381650910976496189482),(967,1585329197416120399),(968,63143380714055553733164956448631521340),(971,3948017612972643180561),(972,134704335896755),(973,16174809274),(978,1103483076057931942),(980,9003105606939157643476),(982,74961887286771397437276360),(983,824256598411174023),(985,1026919683100868776),(986,119859653820506),(988,414379550068850710),(989,76473745654669069155442734),(992,9150634525731381903510),(993,8486331036855090684078),(997,1053937981860438171),(1015,80273610948632),(1032,1035943925054292115),(1050,3394597274163891191830),(1052,819735405792378934),(1054,837749804301860922),(1056,968379483135492160),(1057,1053958323832209555),(1059,927821796849270862),(1061,963869287847886934),(1063,981864992377716826),(1065,125903880405126),(1067,1053963822531436699),(1071,284757342233196325944452268046),(1072,133605831188693),(1074,133605831123122),(1076,1135006073687965820),(1192,1094495120471548102),(1193,13429788191944845393964),(1194,864786795631353905),(1195,626472924476854018960980017339),(1198,3383655),(1199,9298212923638247186507),(1200,9298248997517256466510),(1201,136355548889177),(1202,3449209),(1203,396360752975888398),(1204,136354006204625),(1205,1058448728715903115),(1206,12886393006),(1207,1657386792527921231),(1208,544999332760977464),(1209,4464621029225822355481),(1210,544999332492476472),(1211,13872496542763753201752),(1212,1049444828667314345),(1213,299615645461891774238419107865),(1214,819750795531894807),(1215,1080990364070625361),(1216,2332742054721546701969483549163546),(1217,69519986937908557633470598),(1218,968376736503939206),(1219,309519165923762284772831928334),(1220,138553096110173),(1221,1094478076094898346),(1222,193521630511121),(1223,12886425774),(1224,12483739713),(1225,12483674177),(1226,193528408776784),(1227,1094477525801844870),(1228,118209782169742),(1229,9298276039463032791218),(1230,118211527385238),(1231,284757342233196325944452268058),(1232,36574175493949131160223792),(1233,309521583996834513705014525977),(1234,7933045808233914359942),(1235,837771247731761298),(1236,139104596893867),(1237,851266649557827642),(1238,3121505),(1239,963850593868234838),(1241,9297816617319285096494),(1242,105565331275919),(1243,3514721),(1244,3383643),(1245,2892123),(1246,3121499),(1247,1134987379708313724),(1248,864771402066083904),(1249,2028448957264014187371642338213922),(1250,8080588240571584856128),(1251,105558351282222),(1252,1080992019110232231),(1253,16980418780),(1254,3449175),(1255,3383639),(1256,2810191),(1258,1116992769119412278),(1259,2892119),(1260,3416445),(1261,9187573042176412975271),(1262,113811198787734),(1263,64684652643872754857623598),(1265,14315123807345938333762),(1266,16980418748),(1267,138551351492732),(1268,1139547611231617208),(1269,8523368657783107240086),(1270,869297544769192109),(1271,133606032556210),(1272,1139516821147631770),(1273,842270997189091467),(1274,120409073827982),(1275,864771402401169472),(1276,78624410157102),(1277,824241204979908742),(1278,102814740168794),(1279,96217603424395),(1280,102816082477195),(1281,508966138500808783),(1282,105565331251278),(1283,864790096179986600),(1285,37783101309053563637825553),(1286,1139547611231699122),(1288,3383631),(1289,2892111),(1290,1589814654229069838),(1291,2842967),(1292,34760011924706101771681818),(1293,7969961814929763066010),(1294,1139547611231748312),(1295,12322934004626561294410),(1296,990912328639307915),(1297,8929260079443331440723),(1298,9297942725251046023214),(1299,13208413754460270542886),(1300,6937411093080245723315374108360718),(1301,783706608773414958),(1302,16309330130),(1303,1035923583082487942),(1304,869297544702107818),(1305,16711983288),(1306,1117010367009726510),(1307,3383659),(1309,120406858686539),(1310,3449203),(1311,3383667),(1312,8634062630277010899082),(1313,986406528444915883),(1314,846779546565034131),(1315,4464634533977390506009),(1316,299615645461891783585207615510),(1317,9187523501482879549624),(1318,102816753819802),(1319,73450877460088965743984778),(1320,3122240455364105195389349438561857214248787978),(1321,16616688715103144019930474951534026758),(1322,13872496542212319518776),(1323,1693419988129865753),(1324,102816283836477),(1325,3416435),(1326,1670901989993283640),(1327,864790096045736000),(1328,34760417784597621097512998),(1329,869297544769151147),(1330,3121521),(1331,1135028616293875868),(1332,5111763965556690314089785361506460),(1333,76171218835662161023672476),(1334,120960977617083),(1335,75264635363083714307678358),(1336,10335928343),(1337,1711436585663037469),(1338,1657386792259018769),(1339,13872496541113814548536),(1340,7505387898412236316570225952514146),(1341,1657386792259026961),(1342,2028466290842674116885172300431366),(1343,37783101309053563637989424),(1344,1117027414004408500),(1345,4665484109443757495728421985124487),(1346,3481963),(1347,139100838338669),(1348,1103514963975757970),(1349,869298094457880745),(1350,113812339654799),(1351,120409074057386),(1352,131955220422673),(1353,105565331259408),(1354,113809252540462),(1355,1058466323049865370),(1356,8633918497494601515146),(1357,1139544860908855483),(1358,1657454966879428688),(1359,1080943079768596527),(1360,14020088508102268911676),(1361,869295345343209638),(1363,9150449786876590481433),(1364,1094495120404332698),(1365,13577366650333239574576),(1366,3449191),(1367,118211594215559),(1368,1026942225639637192),(1369,936862535503896711),(1370,972895728220422279),(1371,120407731691654),(1372,120410617782426),(1373,986403780672577675),(1375,968389382498336903),(1376,1116998273120764077),(1377,1090000867967975594),(1378,9298280542513307254996),(1379,13872496542762007986201),(1380,113643639274792352479641625),(1381,7084229829976446812219),(1382,874060931337305936670510252112),(1383,120410617757883),(1384,864792845495984296),(1385,75264635363109006095352008),(1386,1035929630799093894),(1387,8486326530506415587462),(1388,103366643826845),(1389,309519165923766794971609792538),(1390,1094477526070509718),(1391,136905573728361),(1392,1094477526070542490),(1393,869297544030929050),(1394,827016489687945168033587789838),(1395,1139547611231781084),(1396,9039899997201130422428),(1397,1094495120471548054),(1398,124806851911818),(1399,1094498968963555482),(1400,1121530462063894697),(1401,136905573990569),(1402,1094498968359362743),(1403,828762947891355783),(1404,84629271881429188815798289),(1405,2028466291749516060052333485178886),(1406,8634067138824709456076),(1407,119861331779735),(1408,120409141239986),(1410,3394597270315533418510),(1411,4169378540207890579470),(1412,13356005721448725102666),(1413,950360688727310483),(1414,396364601333694486),(1416,9298276039463033012434),(1417,134702725243050),(1418,1040449725517127830),(1419,1558314196654440474),(1420,414381199403401242),(1421,1099011914909311159),(1422,129205502083136),(1423,1589814654229102662),(1424,396360752975921222),(1425,102815746965565),(1426,1121529913046130869),(1427,1040450275608510671),(1428,8966176068551893532811),(1429,193522167414809),(1430,1035925232752582790),(1431,76473413581726355199271084),(1432,6973711528656282279982),(1433,102816485294234),(1434,25569230936),(1435,819754099772031030),(1436,508966137426739217),(1437,113809789468811),(1438,37783101309060160976257103),(1439,9187464938742254624814),(1440,4464621031972453687313),(1441,1121530462130938039),(1444,8966176068551625236614),(1445,118761685926023),(1446,1053937981860438159),(1447,117659421843502),(1448,1589839395187032124),(1449,1085473625686343849),(1450,614065412020241121369246883857),(1451,8486475169637500305608),(1452,193521630543951),(1453,788223404620783751),(1454,810743601982406702),(1455,1121523865061089449),(1456,1657386792527716400),(1457,1103484725191131290),(1458,623996742240588306150480822446),(1459,8486331036855090659496),(1460,9335115476167445512380),(1461,579425459663668866681252995131),(1462,133603012305043),(1463,1139540462862344379),(1465,120960977158227),(1466,9187577558973266985127),(1467,12322888955985366491143),(1468,2332724719933924086383570313297926),(1469,5111783787408652626005323712725159),(1470,127005270818862),(1471,8929070911221921120426),(1472,26599578134329822517215302),(1473,309519165923766794971811274812),(1474,1139516821147680944),(1475,1950094376806318128),(1476,824254399454986286),(1477,1139531116543705242),(1478,1540278906819895321),(1479,1121502422705299632),(1480,1544798451580813394),(1481,599232499111751435999570624679),(1482,284758853980834210783664201807),(1483,995415378645098652),(1484,120960977551547),(1486,2535581007851665260734022372622370),(1487,1666430276203339874),(1488,13577366650333239771215),(1489,409875950105501722),(1490,3039579),(1492,118211594018951),(1493,104580053358429769665429575),(1494,1139547610761617589),(1495,12766097217358431739983),(1496,827042477460455760500823244872),(1497,1139536064882999453),(1498,4169446095852172599366),(1499,14020088509751939129436),(1500,1022603762376592206078753235018),(1501,4908912642396202648349303235002568),(1502,1139544311555875029),(1503,1139544311555596466),(1504,9298194954321929101383),(1505,3813882065134267505692918882532686877061300258),(1506,1121529911972421813),(1509,193521630511183),(1510,136354006204621),(1511,136354006204615),(1512,614091709735945522443162370195),(1514,16175120611),(1515,1974499),(1516,563013731270459452),(1517,114852565094406983399596124),(1518,76473192009122789901680778),(1519,1139516821147566234),(1520,9335174003719671251113),(1521,72541120598047799183368209),(1522,1040450275608019079),(1523,1089975025887764626),(1524,8929066404872709161106),(1525,1058449279075721355),(1526,828762947153215635),(1527,12618036865563303231567),(1528,103369872980071943854538774),(1529,70729097265498520244568235),(1530,1121523863249158325),(1531,1058452027854921882),(1532,70730278001249820706291850),(1533,1094477526137757862),(1534,76471531802160004332847150),(1536,8929061901822569136274),(1537,1089998115900416135),(1538,1121521666105204940),(1539,12765628834750780792858),(1540,76171514204260216671240372),(1541,1139547610493149365),(1542,9335169527061300076717),(1543,1139547609687875765),(1544,626471715514145429128184512692),(1545,1139544862318100653),(1546,2028384577127457100133599765872650),(1547,842273746773524627),(1548,1135041812513849533),(1549,1121523315305275561),(1550,8929061902373466046630),(1551,1062978719843696715),(1553,103367400792108542938767439),(1554,8966176069101918019757),(1555,932329795328557102),(1556,869297544769175725),(1557,563013731001794589),(1558,32342381646405727399788573),(1559,8412701700842472407194),(1560,1094478076094898330),(1561,1914087023150121030),(1562,73450729886136926427529384),(1563,133605831155925),(1564,1080992019110232241),(1565,136904768422005),(1566,9335174029561080512725),(1567,9187564044322335940742),(1568,1139544861915447469),(1569,193521630543889),(1570,1139513521471725722),(1571,851281496925184150),(1573,995415378108162204),(1574,1026942225639629000),(1575,1094493471136735379),(1576,1121529913046393045),(1577,851282596369686674),(1578,1094477525197996179),(1579,396360752975921166),(1580,193522167373904),(1581,1089990971155439762),(1582,1121514518809747640),(1583,84628054112583101765001223),(1584,1080994218402029740),(1585,1589832797848731696),(1586,508963938403483665),(1587,12618090910408166268950),(1588,12618090910408166268998),(1589,8965964399367460831366),(1590,27808651550416138681237526),(1591,1139547609419415733),(1592,7121276478999942758446),(1593,396360202615660558),(1594,1089988771796639923),(1595,1121523865061171369),(1596,990912328639144093),(1597,1139544858761240749),(1598,106115220611121),(1599,563009332955283485),(1600,1058449279075868826),(1601,13872514559911175979096),(1602,75264044968212307621019794),(1603,396360202884530193),(1604,414381199403401290),(1606,1094478076094881962),(1607,842273196279382070),(1608,508955141706694670),(1609,1080994218401956011),(1610,1094478076094660755),(1611,117660629803072),(1612,1121529913046163637),(1613,139104060145757),(1614,7121294495598012334134),(1615,103366643761299),(1616,117659959222411),(1617,127005807460406),(1618,16617053857904990317674203731435069449),(1620,1103514961828012178),(1621,1657454962584191024),(1622,1855613346188492848),(1623,972895730300936330),(1624,8412701704141543784598),(1625,9298023808193931870364),(1626,9298023808193931911324),(1627,6899906535768877908119),(1628,73148055835491134084399250),(1629,98416425255046),(1630,8966135548799832473746),(1631,101716705116304),(1632,1094498968963571890),(1633,1094498968963571893),(1634,73450582456316567458594962),(1635,74962256289185970887524398),(1636,12322888959833657434129),(1637,36574175471424533738758161),(1638,968389382498336911),(1639,968391031765778567),(1640,73147133372170714242826386),(1641,1121502422369714342),(1642,34760011924705551143452694),(1644,599232499111764944048062873734),(1645,75264598406562216347639958),(1646,12886179857),(1647,9335151499467107565724),(1648,5132053817913626334644123978662043),(1649,6862837375892594237487),(1650,616567892894530408046076027055),(1651,15369437304),(1652,1058470170803388525),(1653,1139540460714762419),(1654,1085473625619234989),(1655,128107534688406),(1656,8670992152169989972178),(1657,1121530462130905270),(1658,134706416558269),(1659,96217603424391),(1660,1135039063399170237),(1661,13023964328121953124412),(1662,76473708734147778764562586),(1663,960675626661731354803788120098),(1664,20106946762926914808466907235166257186),(1665,120410684416142),(1666,1139547611231699154),(1667,100615448510550),(1668,599229175598864247485581377675),(1669,824243403734728790),(1670,120410080493661),(1671,626471413208890021335142990008),(1672,101167352037514),(1673,837736057117794362),(1674,5111736730875826035725387250909340),(1675,103366643572779),(1676,14020088509751939129404),(1677,85837127803408787347546131),(1678,13651113095330943262770),(1679,9335174031210079281335),(1680,13577312602188029493265),(1681,117659959410774),(1682,126456052432998),(1683,113261912899662),(1684,1116994968142667834),(1685,193522435817501),(1686,1504264403250921486),(1687,120409141239978),(1688,409871551522119706),(1689,8929034874177625145458),(1690,8412584591307564245127),(1691,68915892971992665942253714),(1692,579413066993516285054074077322),(1693,12322906976431257542726),(1694,837755298839748666),(1695,119859251167322),(1696,55012618834602977764950150),(1697,3039585),(1698,4464630030378501595162),(1699,990912328639283375),(1700,4243165518152600313882),(1701,837768498281513018),(1702,4169446095851568209946),(1703,792729753094504463),(1704,103366643761291),(1705,133055739748507),(1706,76473487157030168680571050),(1707,9335169527061367193780),(1708,864787345521631296),(1709,3948013102772590428177),(1711,16644751449),(1712,864793943195304000),(1713,1040437078247301184),(1714,3948017612972642934798),(1715,8486466149785069477952),(1716,102816753819818),(1717,9335151508261589835914),(1718,9335106460720444039306),(1719,824250001677009043),(1720,6899906538517656977555),(1721,3948013102772590354446),(1722,4612194984014522048541),(1723,833262149740863630),(1725,70729761208660938741301306),(1726,9298276039463032750258),(1728,12322906976431257542670),(1729,508966137426731025),(1730,8597218685024632193230),(1731,128649974718551),(1732,134156727500975),(1733,133048558100567),(1734,22747351382618586696157676637295688999513015599246),(1736,3800425643785501401110),(1737,136349911556124),(1738,136354072313945),(1740,4464621029224211488785),(1741,950362337122140307),(1742,8855225365589321138288),(1743,4612231017210124402717),(1744,73148055835466941607329927),(1745,118209245298823),(1746,594281948101389583063862976538),(1747,846779546028163215),(1748,968374534997680271),(1749,4169428079804328566806),(1750,128655746842730),(1751,842264949606695046),(1752,4612231017210392805401),(1753,102815545647238),(1754,37783396492987539472703513),(1755,309521584107388850967010287633),(1756,968374534997622918),(1757,968374537145409671),(1758,105565331513422),(1759,16711983318),(1760,6936818041062713122950),(1761,117660630564950),(1762,1135022565288525917),(1763,8892199938323725557814),(1764,7121262966551994310710),(1765,73146875099735434166681735),(1766,74055635513298410416554126),(1767,75264635363083714307678375),(1768,8080583716077814079510),(1769,133602945056915),(1770,4243161012903637917722),(1771,318542515083822965667217632730373320826902),(1772,100067302817846),(1773,12322816898391328563207),(1774,10334953487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872382 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c10e8d6f02a1 0xcc028806701d2 0xcfc14788d30222 0x44603380510066) (w 0x29ba10fc0e917d9 0x2aac06e88d50c9a 0x27343c588d10936 0x2e043938a11089e)) (q (w 0xcfc00e83830ea2 0x19c028822b0066 0xa3e1e681a10bfa 0x65c14c87991b9d) (w 0xbb407982bb057a 0xb362fe80670066 0xb4a177c6af1955 0x103416688c3051e))) (q (q (w 0x23140338547027a 0x17dc465413d867e 0x4f6033833f027a 0x86c55b80e902a1) (w 0x42210dcd1102ce 0x1e210dc21b0016 0x138c10080ad0812 0x86456583c100c6)) (q (w 0x2664461815100a2 0x19c04880330246 0x234c09e821b067e 0x19c0288033067e) (w 0x16ec59c40798222 0x743f0893b1266 0x2d0a056c0510456 0x87415c8d8d19ca)))) (q (q (q (w 0x54400785fd05da 0x48c67381550066 0x14403c80670122 0x17e447b413d8222) (w 0x24242fb89391b22 0x26640a880dd027a 0xcc00e80910246 0x6ba09ec1a100ce)) (q (w 0x52c15e4201925a 0x80451981ae8437 0x444019813d035f 0x19c03c823f0476) (w 0x6bc019413d80a2 0x1e411f823b0222 0x11f20d7c05100ce 0x182c2b3867b052a))) (q (q (w 0x7428f87590d5e 0x4401981a10456 0x44411f81af1466 0x1e402880670476) (w 0x23dc0d987168403 0x1abc2fc8a510c16 0x1d7c3ac83f30d86 0x2c3459c810d1a62)) (q (w 0x2d544178443131a 0x2464405890902aa 0x218c471892b0fd2 0x7406e80f30402) (w 0x90c0d0822b0066 0x4f4033805100f2 0x24220d9c1af0082 0x2d54220844f134a))))) (q (q (q (q (w 0x1fa415e800902aa 0x252c09e89190486 0x8ec496801104d6 0x19c03c823f035e) (w 0xcc0d982bb00a2 0xa54008413d8222 0xaec09e8a331b9e 0x8fc0d781b3057a)) (q (w 0xcc08880790476 0x1e62fe806700a2 0x144019821d0579 0x1441ac811180ce) (w 0xafc0cc88ca827b 0xbac12e82910ad2 0x4f408882c1037a 0x19c0288033067e))) (q (q (w 0xcda088c0790cc6 0x14209ec0790cc6 0x242a0d7c067043a 0xa2a0d9c9070c72) (w 0x684028822b003a 0x2dac1ec8d0e803b 0x5540a58dd7015a 0xae40088731052a)) (q (w 0x934384891f11de 0xcfc2fb85f30bf2 0x3bc07480dd0bfa 0x90c019811101e6) (w 0x19c09e823f0476 0x742b481af00a2 0xf342d2401d80f2 0x2b602782ba80f3)))) (q (q (q (w 0x23cc2fb8be31269 0x233c12187e50bf2 0x17b400e8051067e 0xd6415e411180ce) (w 0x17b410e88cf0222 0x19c0288033067e 0x12fc4b8401d803a 0x14624284a68067)) (q (w 0xc0201ec3bd0079 0x92419c4067855e 0x4f606183028223 0x28c40d0c7cb0605) (w 0x2dba0d7c31902fe 0x93c54542018b9e 0x976139899a849b 0xa3e6be81950a5d))) (q (q (w 0xb362ed865b1825 0xbc625f84ff12e1 0xbce1bd85670ac9 0x2fea17ac31702e1) (w 0x24c2187cc35036e 0xc4649689290c72 0x1c644df86391a65 0xc4400680110026)) (q (w 0xcde64f87188623 0x5b2033c0670451 0x14fc00680110026 0xd1613387b2867f) (w 0x441a3c01302cd 0xd9611d8c2886a7 0x23d21c0c4850cbd 0x25121c9c7e70852)))))) (q (q (q (q (q (w 0xd6a1cfc9490c72 0x85618c8a31042a 0x22820f6c1ed1829 0x8fc1ad43a18c72) (w 0x118c31643a785c2 0xf1e2318b4a877b 0x2aea1f9ccfb16b1 0x299455543f987c2)) (q (w 0x1abc555442f9542 0xc1419283448887 0x108428d4445860e 0x118608b82fe88a3) (w 0x9cc5fd80250575 0x64c1a282ba88ef 0x14545554025804a 0x1326218847d8a3a))) (q (q (w 0x1a7227ec17f165d 0x354c34c452788aa 0xebc55845378e3e 0x303229ec4a70956) (w 0x14fe18d81d91316 0x11b22b1c4b918cd 0x318432e458589b6 0x25d22c7c64b1aae)) (q (w 0x19f22ccc4bf0862 0x2bda2cdc6570912 0xed434046198042 0x99c32f43b7876e) (w 0x9c4180461b84e6 0x163c1018d568ccf 0x1b9e07682ba8d67 0xd12379c1990571)))) (q (q (q (w 0x1c3e15d82bd032a 0x1a2a398c2f706b5 0x1bda3aec4d30eba 0xdaa3b2c51b135a) (w 0x1e262c487878df6 0x1a023c6c3831785 0x160c3c9c67b0a0e 0xb7419f479d85c2)) (q (w 0x12145a5480b85ae 0x78a32fc5070cbe 0x7f42fb88498b56 0x218e191830290b7) (w 0x2aa2471cb631635 0x19f247ec05d00c2 0x3bc3f7491d85c6 0x4c3f7492b81d2))) (q (q (w 0x200400688010022 0x256642186309003 0x4c008800d0e39 0x74c64f49239246) (w 0x4c006816892b7 0xb6419f8d7c9337 0x3442349a585b6 0x26b647680130022)) (q (w 0x26c604083cd1609 0x13124e9c01d10d9 0xae46e349e181e6 0x4400681670692) (w 0x1eec32c87b30026 0x9243098ce70cf6 0x1eee3318b5306b6 0xc7c504c01d1a95))))) (q (q (q (q (w 0x283e3dd832b065e 0x3ac0e48dcd0349 0x26c00584c50076 0x17b41db83790872) (w 0x195c2f486150866 0x19ec340868f0c9a 0x5f418f800b001e 0x283c12787bb0b12)) (q (w 0x10ce326867a834b 0x1f4445484ed1361 0x10e645a8817115a 0x24031814f0531) (w 0x3c40fd84aa9363 0x30bc23889b102e6 0xd2444441fb82fa 0x5346e689b1803a))) (q (q (w 0x131420281fb0296 0x1a040f089d30876 0x18542f683b707fa 0x19ec34786570bd2) (w 0x179c197831f0bd6 0x10cc0d2824f0f76 0x6960ab8a0f0b12 0x176c0fdc5ed16b9)) (q (w 0xff60d282e105be 0xff2202c31f0601 0xb7c2ed8b370692 0xff60d282e105b6) (w 0xb8416d8349166d 0x1a5a21dc1a505be 0x10ec0fd47bb863e 0x7ee0d282e105be)))) (q (q (q (w 0x39c25a869f18cd 0x1a7e0aa85108877 0x195c2018077167e 0x1a5c34d89d30c2a) (w 0x69416d85ed0c1a 0xff40fd832f0492 0x100c32b869e8c1b 0xcbc34b86730c2a)) (q (w 0xff40fd8249034a 0x3640668a408d3f 0x34bc09281d70606 0xb6c2f385eb0d3e) (w 0x7ec1978571034a 0x20447a469f87fa 0x69416d89b0941f 0xcbc34d869f0c1a))) (q (q (w 0x213a0d2c3fd03f6 0x223a0fdc71509da 0x521fec89b1b02 0x34384460d8022) (w 0x1a7e48f80110026 0x10e2518c0131a65 0x10e63e888a9084e 0x254251cc4631961)) (q (w 0x25421d8c3b10772 0x36121d6c3ad076a 0x1564062816b07be 0x21841e389510c62) (w 0xec41bc8c4d091e 0x138455c8a391552 0x9bc5df43b188c6 0x29960748108876b))))))) (q (q (q (q (q (q (w 0x2a2e2a285410cf1 0x10441c183cd1265 0x25544674aa58826 0x6f41294955953e) (w 0xc6c0eb898a84a7 0x2ac61398630953f 0x3444084821f1ae1 0x2ade0bf8ac0843f)) (q (w 0x2aee11e82411095 0x58a55ec4410c39 0xd1415c41638dd2 0x9d458586348dd3) (w 0x2b2e6a1861e9583 0xe2e35487110715 0xc7455084ff103d 0x8846d74af78612))) (q (q (w 0x2c162bf867a9607 0x11b2587c10302a1 0x1d72597c63510ca 0x24123aec9d90e8e) (w 0xb7c33e4b378bda 0x744554b3f8ca2 0x1dde2768776968b 0x25ca5a3c64d0d31)) (q (w 0x8c42174b53884a 0x2d8e275868a96ab 0x9e25b5c52d09b1 0x2044734b71819a) (w 0x17bc29485649737 0x2dd414a8b7a974f 0xa6c14b86969787 0x2f262928622978f)))) (q (q (q (w 0x27a421983b91871 0x2d1c1dc8bb297a7 0x19f25f1c9e90866 0x302c32c85910772) (w 0x2ffe1358bbe97db 0xae2605c6590c95 0x3072606c293052e 0x32d41824c13831e)) (q (w 0x30be22786209843 0x23da08cc1db0231 0x146c28e84b3084e 0xc1c0fc833c9873) (w 0x11045584c498606 0xd741b0849c98c3 0x329e21889489917 0x1a02655c3131039))) (q (q (w 0x335e1bc8cb18b16 0xdf425884231619 0x12c62f688ce8847 0x30e428d84b30fd1) (w 0x20bc27d8c589873 0x253c1fa8c5899cb 0x30e661c8ce509fe 0x2a443eb84250fc9)) (q (w 0x30a40fb8ae29523 0x13fc2108c4298b3 0x51c09f830299cb 0x343e247861a99f7) (w 0x23a2699c4b50fed 0x146c28f84eb084e 0x12241dc84c49a87 0x17626aec67d0cf6))))) (q (q (q (q (w 0x180c3f94d6f89d6 0x2a9c3fb4603858a 0xd0c3f842c5858a 0x444cd4aa78fee) (w 0x35e62a186969337 0x92e12582510f65 0xc026bfca2d1251 0x24a451841a18342)) (q (w 0x8be1178b609463 0x2d8646080810fa5 0xdd41bb85111395 0x363e1a189c09b1b) (w 0xd0c4694d979456 0x373624a84b3146a 0x21cc4418c2310f9 0x14545ac4dd790ee))) (q (q (w 0x14544b7422f845e 0x318c5ac4ddf96b2 0x13ac48a4de1884a 0x13ac3ed4de39292) (w 0x28446644de58fd6 0x37a60ca8c1c9bcf 0x1a0252cc25914b1 0xd145b34deb8afe)) (q (w 0x441a288629bdb 0x34009860c9bdf 0x37c614a87b28c1b 0x19f26f9c0090739) (w 0x1b140874df58c36 0x1b1605d810f8d46 0x134a6fbccc91271 0x1e325bcc4d516f2)))) (q (q (q (w 0x15523c6ca11139e 0x9bc1814df98706 0x23dc2598c829bf7 0x16ec4794c8391ea) (w 0x4c38a4dfd91e2 0x352a6ffc011001a 0x1c4a199c3350666 0xcd6008800d0026)) (q (w 0x38064a184eb1225 0x2982701c3ff0d35 0x2062530c3830a4a 0x30f466b4e059356) (w 0x1946328867a987b 0x2062703c6270cf5 0x26f43434e0989da 0x382e288869a937b))) (q (q (w 0x704706c1f71335 0x163c12787b29c1f 0xb32708c31f13ca 0x2043f04e13865e) (w 0x24cc66487e28fc3 0x22cc66487d09c2b 0xcbc195833e9c2f 0x5fc195864a9c33)) (q (w 0x387614e862e9c37 0x387e0bd817f04a9 0x1f5a671cce3116d 0x182a710c8f30462) (w 0x2043ec47178e2e 0x38961f081729c47 0xcd2713c24906b5 0x12fc47b4335924e)))))) (q (q (q (q (q (w 0x12fc45d4e298ff6 0x1fa425f87c49c57 0x146c28e8e29084e 0x38be16b8c6e9c5b) (w 0xd14718c99b0809 0x1f7c3064e3393ca 0x203425f894e8c1b 0x38ae71587f49c6b)) (q (w 0x38de40e84ff11f1 0x147c28d84eb07e9 0x38b42758e349c73 0x203425a890a9c77) (w 0x38e671d8e389c7b 0x6dc0e08bfb0f0d 0x258a71dc2d902f6 0x146c28e8e29084a))) (q (q (w 0x251c505894092c7 0x29fc4a04e298fd2 0x12d44014e3f928e 0x23a404087da9c83) (w 0x391608983049c87 0x20744748dd511e9 0x108448b4e4791ce 0x208448d884d122a)) (q (w 0x23ba46cc8d91232 0x23dc3eb88f31b32 0x37dc4844e498ff6 0x37f43464df78fd2) (w 0x1d443f04e4b91f2 0x1a2a3f0ce15154a 0x393648589090366 0x2f5c5b38b250f65)))) (q (q (q (w 0x339c3d94b258bd2 0x380424389149c9f 0x121e34284eb1bca 0x1312728c7b31419) (w 0x10cc4f48c370b16 0x131470c8c369ca7 0x27a46ae83b9168e 0x384a72ac64d0866)) (q (w 0xc6c6124e1382fe 0x24546b789449caf 0x2e2c63a4e599292 0x46c2848c790606) (w 0x12ac01482989717 0x158431a4c75857a 0x381a72eccd31cb7 0x156c4a84e078aae))) (q (q (w 0x128c2b24e5f86d6 0xef472f8671056a 0x381e2318e5d1c0e 0xfaa72dce5b0571) (w 0xaf42058a2f0012 0x128464286110a26 0x19ec1968205040e 0x9243cc835b1686)) (q (w 0x28cc2f48b2516ce 0xdaa592c46705b6 0xaec6698aff0aba 0x157415e4c8585b6) (w 0x1e645a1867b0942 0xb6c59285fb190a 0x246c6ca8d42964b 0x2d0e7168e391bca))))) (q (q (q (q (w 0x321616a87b31349 0x31d40dd87990cf5 0x329a6a1c2bb057a 0x147c28d8de5090e) (w 0x5ec1478aa2890f 0x269616a89a4851f 0x974653c5610a5d 0x9cc15d8add05b6)) (q (w 0x38e600e88ba9c5b 0x2044600802919b1 0x12b425384a91803 0x37a60bd8de899b3) (w 0xb6c51981111bd9 0xa42658cae9bdb 0x28bc1b883770012 0xaf413383451096))) (q (q (w 0x39766f68b6719da 0x1e1a0d7c267035d 0x17bc16d81af0aba 0x2f9433b85649cbf) (w 0xabc0eb89fb072e 0x19de181830504e2 0x16441b783b91811 0xb6c5b382670f0e)) (q (w 0xc444bb891e97cb 0x99c19a8287068a 0x1f9410489769813 0x1e224bfc7e912fe) (w 0x68a3c4c2d902f6 0x389a0d1c753084e 0x26745b44e27865e 0x26762ed82490c2a)))) (q (q (q (w 0x2da63d9800d15ad 0x2ffc5b4832f1339 0x17a40d287c117ae 0x4400683468f83) (w 0x18b47038afe868f 0x15742ab8e55057a 0x193421989e90b06 0x157c5de84ca8abb)) (q (w 0x267625384ab075e 0x18b263dcc7b0c95 0x381e32689e915fe 0x12aa620c32f1881) (w 0x2dd25e7c4a7179e 0xfa45594e618c9a 0x32bc265896906da 0x1f421cac009072a))) (q (q (w 0x22ec45988b71b32 0x175c32d8c4087d3 0x6ec09c465b865e 0xdac33e8659183a) (w 0x25a669e88ac8273 0x14654080510cb9 0x204416c847702d1 0x16cc5ff8af51336)) (q (w 0x1744f285fb1cae 0xc7c4c582730606 0x14429e86988cbb 0xaf40db834497ff) (w 0xc7c4f28b850576 0x395e16c8b689b33 0x972731c7891bd9 0xe6a732cc250a5e)))))))) (q (q (q (q (q (q (q (w 0x952251c0270946 0x15fc1b54e678406 0x387c14e8b8e8aff 0x28cc5bd8c1c9cd3) (w 0x29d62b48a749cd7 0x2e4e5b38b931839 0x1f8c3f285bb0c0d 0xe7c68e46078fd6)) (q (w 0x33a736c945127a 0x18e468c40cf8b76 0x24d449d89371266 0x39be1188c649a33) (w 0x6bc72d801103dd 0xaec2f78ce713da 0x7be5fd819504e6 0x2fec0d785611af9))) (q (q (w 0x37fa72dc5ef04e6 0x12cc6154825904a 0x24dc41389010c72 0x299c2724dff9276) (w 0x379c3a94a6789c6 0x30e63f58c3911f2 0x347448f4de79276 0x31d42318b249a3b)) (q (w 0x4ac6854b2581e6 0x118c51780090c32 0x12540798c75057a 0x5e45344d0b96da) (w 0xe0c25a8c7294d3 0x2c9445488ab0102 0x22cc2f3820b0bd6 0x29a400e87d1003a)))) (q (q (q (w 0x82c0aa8d1504d6 0x284470b88aa964b 0x17ac3a98d0b1152 0x13fc59288bb1656) (w 0x743fa88bd102e 0x55468a826b14d2 0xe1a534c20b0bd2 0x13fc27d4b2587be)) (q (w 0xa5408243f587ea 0x29ac5c9829306b6 0x41610581551a2a 0x13fc31c8acb1655) (w 0x205c45c88bb0a4a 0x1fd445e88b51166 0x345412c8105003a 0x179c534820b02aa))) (q (q (w 0x16ec5a041058bd2 0x201c25a890489f7 0x29ae550891494d3 0x1322565cd871205) (w 0x205c45b823109fe 0x7445e87d1116a 0x4142f781550993 0x22ac70b88a89683)) (q (w 0x3cc6a18d0a9b0f 0x1fd425a88aa9a87 0x39c4509898c9ce3 0x22dc45588a91c2e) (w 0x2d046a1801d0fa2 0x17c40aa820b020a 0x342c16382bc9a87 0xb1e68a826b01e6))))) (q (q (q (q (w 0x1d64394801d1b0d 0xb1c6af8d0b8a3e 0x2d042f88a911a86 0xb1e0aa820b020a) (w 0x2d063f684b5103d 0x22dc45d823109f5 0x13ee3fa87d1116a 0x4140aa82c70991)) (q (w 0x132627d88bc858f 0x19ea27dc4b50ffd 0x33923c3c7871cd2 0x22bc41d88bb1c56) (w 0x159c3c3801d114e 0x310c3ac86af0c16 0x22dc27f84310462 0x22f43e888171172))) (q (q (w 0x20aa68ac20b003a 0x25226a1c7c71cde 0x345270bc7eb1cde 0x41608282c702aa) (w 0xb1e4a485731c2d 0x3442082c1570209 0x1fd268ac387033a 0x39ce00e83e987d2)) (q (w 0xb6c2f7801d0991 0x361a264ce73020a 0x1d4c6c3ca110bd6 0x22f440b84ff0a36) (w 0xb6c6af85e9003a 0x414027810502aa 0x48c5168a389ce7 0x39cc2644a2d88c6)))) (q (q (q (w 0x41608282db0582 0xf1c5e78cf1186d 0x25cc41344c988c6 0x33c63f6882b105e) (w 0x26a739c0970bf5 0x5d46424e758016 0x412429c85305b2 0x18e4178410582ae)) (q (w 0x22f445c88bb102e 0x1852642c01d0fea 0x13141b683b70bc6 0x334c187858913b6) (w 0x3cc16d8ded0222 0x2f5c7168d7d10ca 0x9cc2f485e7035e 0x21962f48e62861f))) (q (q (w 0x1c2c68385d9109d 0x23da731c0e901ba 0x1f9a73bc7e90102 0x2e6c3ec4a0f941e) (w 0x283e7218a0f0bb2 0x200414383110065 0x1c646d889be9737 0x388a6d8c70b0fde)) (q (w 0x28444e784110932 0x110428f83c10ea6 0x371471b83f509c6 0xe0c6ff4e2389ce) (w 0x7242b38c831bee 0xd5c1a282b50076 0xc1c1b783770612 0x2ae403085171a5e)))))) (q (q (q (q (q (w 0x2f0422084e509c2 0x284407787b90936 0x1d5c4b28753139e 0x52c0828e230a36) (w 0xee6af815501ba 0x212c726824f0ecd 0x146c3aa89d90076 0x179c0d783871c46)) (q (w 0x357c2f481550bd6 0x3bc06e8ced10ca 0x414187814b01d2 0x124474403b8416) (w 0x23c447a87fb108a 0x126c6458a230706 0x35cc4734c8b8f72 0x1f6440f890311f6))) (q (q (w 0x26e44e78a0f1916 0x390e28d8753147e 0xf242bc3ff10ad 0x3cc056403d838e) (w 0x71e6de896c815b 0xec24aac20b12a9 0xca419943b18a82 0x1b2e00e86ca8667)) (q (w 0x13f21a5c01d0695 0x69470944fd852e 0x196e0bf865a9b7b 0x1e7209ec0c50279) (w 0x99c471479d82f6 0x1e260d2878891c7 0xb32623c297188d 0x58460a42cd82fe)))) (q (q (q (w 0x7b60b081ec982b 0x25626b8c11d1ae1 0xca45c5495984ee 0x35ee00e8d7a9717) (w 0x2f0a5bdca3316f5 0x243446c4bc39466 0x12600e804891b3 0x390a10ac2d50429)) (q (w 0x179c01d85eb1312 0x5542f482ed0542 0xc3c4328d5f02ae 0xee06e820b020a) (w 0x1c5438c8d9f137d 0xac41814e138e16 0x4140a5803b06aa 0x19a42a5891e8077))) (q (q (w 0xc444cd861f0426 0x99c0e58a31050e 0xc14115824f04b2 0x1b94676835b0606) (w 0x25943a98a3f0ebe 0x1a346f3454b8eae 0x37dc47b491f9c9a 0x320e64188f89bcf)) (q (w 0x146a6fbc4270821 0x16a21fac51f07ea 0x6cc1048c83084e 0x16c68446698cd2) (w 0x320c30c816a9907 0x179c5a6830704e2 0x82c187812502a2 0x390e0828ced0076))))) (q (q (q (q (w 0x107c48b87e111e9 0x159c30a868b0c72 0x37fc33485b91872 0x1d4c5088de7123e) (w 0x2764726875712ca 0x19a64c4851b0eaa 0x19a404b80931c25 0x179c5a6830704e2)) (q (w 0x1ec2a5830906ae 0xec0ab85e902a2 0x390c4c4851b19da 0xc3c4328d5f02aa) (w 0x34722a5c20b020a 0x1ecc4918a310622 0xd6c180824f04b2 0xbe415d466999da))) (q (q (w 0x179c0d781e30cd2 0x1d4c51f854b0242 0x33b472189890a36 0x21946af81550bd2) (w 0xec1058105061e 0x10fe1b7843e8a97 0x2a94334ccc91221 0x10fc2378a4112c2)) (q (w 0x8242b38615083e 0x379c336866f0366 0x1d4c3ab8a1112ca 0x17ac5a683f503fa) (w 0x1ec13880590bce 0x17a40a88303060a 0x21946af815702aa 0xec1058105061e)))) (q (q (q (w 0x152c1aa83590582 0x2046b286688077 0x25c40d982091c2a 0x17ac4c48e471bce) (w 0x146c3a98a110bce 0xec08181251312 0x5542f4854b0582 0xc3c4328d5f02ae)) (q (w 0x185201dc20b020a 0x138c28b84070806 0x10fc30a454b88ba 0x152c20b84710bc6) (w 0x35ec4c2817300b6 0x31d40c9824f0376 0x9c467682bd1cba 0x17a42f580ad009e))) (q (q (w 0x3cc0ab815510ca 0x179c105830f092a 0x17ea01dc1050076 0xe1c5948061083a) (w 0x193c26283af076e 0x198c4ed81ef16ea 0xc6c1838bfb08ee 0x35f20f7c2730606)) (q (w 0xc640f78e5b0ba6 0x53c0a58303060e 0x7be13982bb16da 0x3094181814b1c59) (w 0x9cc0f789a506aa 0x1e7472f86e883df 0xebe6848386861f 0x31943eb443f9c4a))))))) (q (q (q (q (q (q (w 0xf0420888f31c42 0x283c63f85b90b6e 0x1d4c5088d431c2e 0x152e54889890a3a) (w 0x152c25687911c79 0x262428e875513b2 0x36fc2f88a91087e 0x2c941d745d38a62)) (q (w 0x2a8473787e2875f 0x19a672c89048c9f 0x121c3aa89d90c9e 0x30bc3ed464f9c2e) (w 0x26dc62187e70fb2 0x1a2c3db87bf147e 0x38f45348ad30c6e 0xebc4c4864f095a))) (q (q (w 0x3a412c85d30bf6 0xc2417b80dd01de 0x162c5c782bd0572 0xc3c5f28e3b0376) (w 0x36fc3c3856718b2 0xec0f7815702aa 0x29ca187c20b020a 0x21a418888250b76)) (q (w 0x1f8a2e9c923066a 0x83c3f587e514fe 0xc2472584110102 0x34241e08061060a) (w 0x7bc5488e23070e 0x284410581050076 0xfd43aa89d90ea6 0x5540ab830f1abe)))) (q (q (q (w 0x1ba607480ef01ba 0x159c0e087670c9d 0x283c514837b0aca 0x14a406e86e91312) (w 0x1d4c4e78a111522 0x1d544ec85d3032a 0x55c6af85f507ea 0xc3c2f78c59035e)) (q (w 0x554105810503de 0x174c0be870f0076 0x6bc1fa875513b2 0x5542f785f518b2) (w 0x41401d81ef02ae 0x193e1878d5f0416 0x77c21f89891cc5 0x5541ad830504aa))) (q (q (w 0x3bc5fb81ef02ae 0x15a4572476781d2 0x10fc4c4854b141e 0x77c6ff83071812) (w 0x3a43b383091c26 0x7bc29880dd01de 0xec5488bf70416 0x28446f3875712ca)) (q (w 0x5546af83f50ea6 0x193c0ab81050be2 0x16e448f454b861e 0xd6c4c48ac30612) (w 0x6dc21f81df00b6 0x9c460486190136 0x152c15d8151057a 0x1d543ab89d912ca))))) (q (q (q (q (w 0x55c0aa85f107ea 0x193c1878d5f03de 0x4145fb820b0076 0x10fe07786f487eb) (w 0x1a2c34680cf073d 0x39b449a40cf9c52 0x10c471f454b928e 0x10c44bf46f58fd2)) (q (w 0x182c2b489328ecf 0x1bd637a87671556 0x8ac12c854b8a96 0x33c184835b0606) (w 0x28fc35789d912ca 0x1d4c3ac87550eae 0x33e1638989090e 0xfd406783af0dd1))) (q (q (w 0x7bc1878d5f0c9e 0xec0aa81570416 0xebe07480ef020a 0x17ec138809302d5) (w 0x2fe2374c2bb0c32 0x2904237848306e6 0xc1c0b580970f0f 0x26a0f3cc8303ce)) (q (w 0x79c005800f0e6e 0xfd406783af02a2 0xec0f7815702aa 0xc3c6af820b020a) (w 0x25942a540cf8c9e 0x1d643ab8a3f0d5e 0x8ac28d82c70ea6 0xbe45e1835b1abe)))) (q (q (q (w 0x55c15d82bd04b2 0x4944c4814b03de 0x82c01d8155020a 0x4740908d15019e) (w 0x13520f3c105019e 0x6dc4dc8e67183e 0xd6c6af875311b2 0xbe417e8bc31686)) (q (w 0x40c15d82bd0be2 0x79c2f785311312 0x554067814b024a 0x41401d81ef02ae) (w 0x12449e40cf8416 0x79e42e8905126a 0x1fa44a382311c7d 0x15942b3866f1c2e))) (q (q (w 0x8c4b28a910bf6 0x121c6d88757012e 0xc3e10585291312 0x1594237836f0b29) (w 0x25c01185fb1482 0x2d3402c830f02ea 0x9c415782b102a2 0x55c0aa8303060a)) (q (w 0x357c1aa82d90582 0xec0f7852905b6 0xc3e067820b020a 0x1f743f487c90841) (w 0x1bd41188cf10fce 0x25943ac86af0ece 0x201a1d7c2c70eae 0x357c1d7894503ce)))))) (q (q (q (q (q (w 0x1d4c51f89b9139e 0x250c672893e83cf 0x250441488591242 0x391c60387e3127a) (w 0x2c641b081e70bea 0x121c3a988d91372 0xa8408181251312 0x55c0aa830f1abe)) (q (w 0x82c082803b03de 0x79e06782db0582 0x214446d8ce50fbd 0xcd451888250a6a) (w 0xc0c5fb8345050e 0x8242908a22861f 0x379c4ba81b3073e 0x284458c85f11522))) (q (q (w 0x262428d875311b2 0xb1c1878103024a 0x55c0aa81e70bde 0xd5416a82d90582) (w 0x7bc06782db1abe 0x33e10581050076 0x1ba20f3c0111a29 0x55457185d3032a)) (q (w 0x99c3aa89d9057a 0x9c430c816700b2 0x266407982bd0576 0x258c6868b4283df) (w 0x59c049805b03de 0xaf40ab89990c32 0x7be07982bb04e2 0x5340928da11309)))) (q (q (q (w 0x138c20b42c781e6 0x2fdc56185e5080e 0x59c02c805b03de 0x9c416389990c32) (w 0x7be07982bd0576 0x99c0f78e5f16f5 0x7be07982bb057a 0x9c433b8e7313f5)) (q (w 0xc141818b4d00b2 0x7ba187c99901e6 0xec082820b009e 0x8c65c403b819e) (w 0x47442941ef9752 0x2a7c7328303033a 0xaec4d282db0636 0x3cc01d827315ba))) (q (q (w 0x355a01dc105019e 0x7dc1338e110b56 0xec18f8bdf0606 0x78c7088300819f) (w 0xc7c0d78d570406 0x41429f8d98820b 0x82c067814b0242 0x382a067c03b170a)) (q (w 0x77c0308c9309ca 0x195c262836d1a22 0x70433d86811512 0x31644cd8271036e) (w 0xc7c4f28bdf0606 0x4160d28b8502aa 0x34545618ab30bf5 0x14441ff840302d6))))) (q (q (q (q (w 0x80c0fb869b0b36 0x4746cc82bd0576 0x4140a581250242 0x2e1406781a51c3e) (w 0x55401d831f0416 0x7f44cd40cf82ae 0x26bc6a4870a820b 0x48408189fd03f6)) (q (w 0x1f6c6a287e883f7 0x20aa1d7c7e70fb2 0x251448a89051baa 0x1f1c27683ae87eb) (w 0x176c1fa8d830fb6 0x34bc18283450206 0x357c2dc81050602 0xb6416a82db1aae))) (q (q (w 0x27940aa8157019e 0x38c2067c03b063e 0x387c35943af8f66 0x1a5c14a8b6687eb) (w 0x93c504860f0416 0x82c1fa8e270bd2 0x33c01d835b02ae 0x22dc59c87d0882f)) (q (w 0x95470f80a08843 0xd6c20b865b0bce 0x55c067803b0416 0x9562b48c648143) (w 0x22ec3e884178462 0x121e00e88b71166 0x13562438de91411 0x273c4dc8a3f0091)))) (q (q (q (w 0x22b44b48b2b0ea6 0x22e441d88bb0fea 0x22d445588a71166 0x22a2024cd5f003a) (w 0x1d4c28f84270bd6 0x742f487d11b0e 0xcac19784d50a6b 0x33c0ab8d5f0142)) (q (w 0x17bc24340a18076 0x15dc68044d58bce 0x16640f485bd0aea 0x352c1188d8318ca) (w 0x22bc45d87d10fea 0x22dc45388b91076 0x28222a5c01d116a 0xb541aa854b059a))) (q (q (w 0x135405082c105b2 0x357c0ab80cf0076 0x22b40a58a788143 0x187412c844f0576) (w 0x1d4c51b8a3f0c3e 0x1f44459898d0a4a 0x22d445588b71172 0x12b45c78691003a)) (q (w 0x2dd409c81b70c6e 0xb6c0bd8de9183a 0x79a2a5c1a502ae 0x167410941d583aa) (w 0x17d445480810822 0x1d7c3a986e51422 0x1f44210898d0862 0x55c00e88b5116e))))))))) (q (q (q (q (q (q (q (q (w 0x8ac60e8187034a 0x2e4c0ea832f06b6 0x28cc10580cf0a96 0x75601d80a105b6) (w 0x33c0ea801d1ce1 0xcac70f855283ab 0x2a442568d0a83cf 0x7542f785f10272)) (q (w 0x33c105815703ce 0xec05081a505b6 0x2cbc2d98ca68143 0x52c092811d057e) (w 0xc7c139898b0606 0x4e66af8486819f 0xec05080cf02ae 0x20451d841083ab))) (q (q (w 0x1f4421c88a90932 0x273c508801d1156 0x3740a5851f0ea6 0x6542fa82bd1522) (w 0x33c0ab815503aa 0xcbe0508d5f0076 0xefa2a5c157090d 0x159c209803906f6)) (q (w 0x20400481230512 0x10e44548d151cde 0x2db445887d1116e 0x147c3a98a11087a) (w 0x7542fa801d1522 0x33c0ab8155065e 0x357c263803b0142 0x360c5438ac68073)))) (q (q (q (w 0x1f443fa88bb116e 0x25946af801d1156 0x17d4548851f0eae 0xe416083550272) (w 0xec05080cf02ae 0x55c29a40399abe 0x357c01d80a1019e 0x55c6af84d50072)) (q (w 0xe601d80a1019e 0x394c57385a70a5d 0x15743268e551aba 0xec050803905b6) (w 0x2860fb81e28073 0x101c1878d530a79 0x355c294869906b6 0x79c079805107ea))) (q (q (w 0x17ea09cc31f13ca 0x4744fd819d072a 0xc0c02e8d6d024a 0x4e41398add1316) (w 0x4e60ab80f3063e 0x82c01d80390a96 0x33458a842c83ab 0xa2613e800f0192)) (q (w 0x3cc0ea8c03015a 0xe409c815703ce 0x258a187c20b0076 0x365427687771376) (w 0x300c14489ea865f 0x12b425484a71802 0x55c0f380f3061e 0x82c01d80390272))))) (q (q (q (q (w 0xc3e00e84388513 0x7544ce85f508c6 0x4e40ab815501e6 0xec01c82890416) (w 0xa2600e8e2a83ab 0xec105813903aa 0x395c6cc41d58072 0xc7c4f2853f072b)) (q (w 0x55c0f384d5077f 0x7542f7820b01e6 0xefc66c803b0072 0x55c0f381d50bde) (w 0x82c01d803901e6 0x118c26482988873 0x36c0d582988993 0x364c1978e2a8357))) (q (q (w 0x13240d58441090e 0x17c42f783bf0872 0xec10581e703aa 0x55c0aa803901e6) (w 0xc7c4f283948357 0x5e43e082cc83ab 0x27940d785e903aa 0x31d20eac5e7063e)) (q (w 0x2da2197c2bb0e5e 0xcbc16c83551af2 0x183c675405180a2 0xb5419585530576) (w 0x7542f58dbd00a2 0x118c144830e80a3 0x1445de85eb179e 0x179c0ab81550a5e)))) (q (q (q (w 0xe407981ab03aa 0x6ac2f4820b0076 0x9c41638c5880a3 0x3cc15e82bb1b32) (w 0x2664666842c8357 0x2c00780c9019a 0xb6c15d81ab04fa 0x55c0d281e701e6)) (q (w 0x9f42ae8e6084fb 0x14416d81a5057a 0xe4079803b0416 0x1465c884968073) (w 0xc1213ec00f1905 0x80c2d58d990296 0xc7c6ab8b8507ea 0x2e120f3c15703ce))) (q (q (w 0x4140fe8e1105b2 0x355c4f28bdf0606 0x149402b4289863e 0x2b0c2f883e4861f) (w 0xe5669488aa8657 0xefe45684f7102d 0xa1a1facac3127d 0x244221cc31b0632)) (q (w 0x121e24d8c670706 0x28a264c09f1819 0x53c11444d5847e 0x307415c82bd05ee) (w 0xd6c0bd80a3031e 0x135616c803909aa 0x28fc4ec8c8b1c99 0x1d4c3aa89cf1372)))))) (q (q (q (q (q (w 0x55419d453592c6 0x14fe15a82fe8677 0x14fa2a5c21b0609 0x152c0cb8daf0296) (w 0x1c7403d8d648a7f 0x95c04a884f108e 0x864333853f0122 0xa8402483590bf2)) (q (w 0x14fe0aa898902aa 0xbfc2a5c27102d5 0x19c048814d012a 0xb045cd455d83a6) (w 0x16542ae80488b2b 0xa8429f855306b6 0x262401c80a309aa 0x16ec45b404982aa))) (q (q (w 0x108621088b5117a 0x148449d8639126d 0x14864b88209073e 0xc4419a85991001) (w 0x15cc31c81f28a7f 0x1d5c4ba89650cde 0x378c2cac98d0862 0x27d2290c5211bca)) (q (w 0x34bc0ed8217087e 0x357c115801d0842 0x28c1ad80490486 0x1f7c4cd42178072) (w 0x157469784218a7e 0x108229fc2c1190a 0xfa408d830503a6 0xfa6160853f003a)))) (q (q (q (w 0x21a440082f11049 0x22c0ba44218622 0x74c4ad8067010e 0xb541608c850842) (w 0xd6416a83e902b2 0x38e40e98d2e810f 0x85c16a8087050e 0xe405184d50092)) (q (w 0x12601c80a30bee 0x22dc45982550fa1 0x344c4554087803a 0x122045c01d010e) (w 0x12601c80a30be6 0x21a20acc0070dd5 0xc6c41283111856 0x85e6af83090632))) (q (q (w 0x20ec3e88ce5102d 0x22e445b88af114e 0x357c10b801d117a 0x20bc2dd8c7e842f) (w 0x85c4a789471282 0xc240aa81571abe 0x135401c80a30be6 0xc6c5ae40498092)) (q (w 0xbc210bc9d30632 0x20cc31c86a505a2 0xc5418b888310f2 0x18e4615834b04ab) (w 0x220c44387f11026 0x22141a682a10bda 0x1246af81550bda 0x17b44e940498072))))) (q (q (q (q (w 0x221c6cf8812850f 0x8545fd42d19106 0x28c299825d1afa 0x17e445442f184e6) (w 0x16ec1f4ca030623 0x7445a88b7117a 0x22dc45983950ad2 0x274c2f9801d1176)) (q (w 0x17dc024803905e2 0x12401c82f113a6 0x17b41478b6685e3 0x179c297827304ba) (w 0xbc401c8287051f 0x12617885e90092 0x2612178c0390145 0xaf408481970122))) (q (q (w 0x3cc056804f04e2 0x12617880490843 0x12e0d4804b1829 0xfa20d4c03913a5) (w 0x22d42dd85691c56 0x1240d4801d117a 0xfa400e88b287d3 0x7445b43e98092)) (q (w 0x38e402483e909ab 0x17cc4e943e98092 0x157622f8b568a7f 0xfa402485f30351) (w 0x12fc21885cc8093 0x1fd43e886390ad2 0x304a1f4c8b91166 0x8ec1ad459b82f6)))) (q (q (q (w 0xe4443432d865a 0x1242fb82f08ba7 0x176e16c8de88093 0x22122f2c46309bd) (w 0x954615460f8072 0x1fc41a58639097e 0xa8401c88131106 0x183c0aa85d3069a)) (q (w 0x12414781a884ab 0x17b402485e904aa 0xb642cd40498092 0x167c02585a084ab) (w 0x1eac4ae8a370aa2 0x19ac33789a10c7a 0x10143f882590972 0x30a42dc81050582))) (q (q (w 0x1acc292817903d2 0x6bc43f858f1aae 0x21e418f89e505da 0x221444085691106) (w 0x196c63881e68097 0x12401c88750096 0x2ffa025c03910fa 0x41420282b10a6e)) (q (w 0x1acc0bc8c290bba 0x6bc144858f1aae 0x6aa0f3c31f13ca 0x6ae024804b06b2) (w 0x2e142a982d91c65 0x12c0f3865b0356 0x33a025c049063e 0x12c32e85f10272))))))) (q (q (q (q (q (q (w 0x179c0d7404b8092 0xc7c12682cd1c66 0x3bc0ea80ce8357 0x18d402e881102d2) (w 0x9cc4c5852f0606 0xc7c02581ab0bce 0x534033404b8092 0xb646ab8289020a)) (q (w 0xc7c4f28b850aa6 0x8540a582b6819f 0x8fc359834510c6 0x279406783590476) (w 0x17cc0258049063e 0x2a8c71940cf8096 0x14bc5df822303a6 0x33c2f982731316))) (q (q (w 0x12418f804b0bda 0x150c3d9862e8097 0x33e6208697067e 0x22ea0d5c04b0351) (w 0x1a92045c01d0116 0x1f4411982350472 0x22bc41d88b30fea 0xd2c04588bb116e)) (q (w 0xd341508157003a 0x22e0d5820b0096 0x21e1158243010d 0x7564b984250621) (w 0x22cc6a584570582 0x21c1d587f51176 0x954024801d1176 0x12c26a81ab0096)))) (q (q (q (w 0x22b42738bae810f 0x26e41de86950c5a 0x17342dc87530c6e 0x15a42128a030a3e) (w 0x22ec45988b51152 0x21c2fc852f003a 0x12c04581ab0be6 0x21e02584d50092)) (q (w 0x21c25f801d0fe9 0x12e0258e390096 0x6aa043c10d1a99 0x2c82025c04b0bda) (w 0x1aac386837b078a 0x15d431e863b0aca 0x25d415785670aee 0xb0420284251406))) (q (q (w 0x21fc51a88731106 0x21e441988711102 0x2e140f481fd110a 0x1acc2c780390b72) (w 0xc7c29481e71aae 0x1242fa85ef035e 0x25c4442408b8096 0xb0409c80391abe)) (q (w 0x2dbc4f6863709ce 0x17442d81e31ad6 0x22c139898b0606 0x12402585ef063e) (w 0x17a402585f70352 0x9c437340498096 0x22e27f84508097 0x181a086c1d31335))))) (q (q (q (q (w 0x319209cc56914f6 0x25243f58e350ae6 0x22f41f488b68357 0x9d437341e79176) (w 0x313c13a8bd08473 0x54c610424d88ce 0xb3c3f742898242 0x105c3e9428f9382)) (q (w 0xb361a188cb119e 0xb3443782cf198d 0x22c40c42cd954e 0x20fc46788d511a2) (w 0xb4216cc8bf118e 0x54c16c8343144a 0x1246af82d1859a 0xf7c09184e28623))) (q (q (w 0x23144d187fe8697 0x6ac2758e011222 0x8a42fc822b0a6a 0xc1415a83090be6) (w 0x357c02482a1060e 0x37433480dd05da 0x76c048812102a2 0x357c0248521051e)) (q (w 0x4e468c41ab8622 0x1d5411586af13b2 0xad434982290eb2 0x5441ef83e10612) (w 0x2446848d2f060e 0x5209cc12503b6 0x12409c828f0b2a 0x560d583111abe)))) (q (q (q (w 0x34244ba83df1521 0xe7c4038713059e 0x6ac0928015119e 0x202200acd5f0092) (w 0xb3c1a7880d0dee 0x6cc63381f28273 0x259409c866d0cde 0x1d5c46c89cf13b2)) (q (w 0x262428d87530eaa 0x54406e815305b2 0x44c0fd41399abe 0x4e406e86688357) (w 0x4e66af81ab02a2 0xc1c15a82890451 0x6ce046815103b6 0x23409c81250212))) (q (q (w 0x7ce1888049002a 0x9c40748d71056d 0x6cc0b982ea83f7 0x23409c8125149a) (w 0x12418881f3002a 0x8242ca839e802b 0x27740468a9112ea 0x3a408e82c102a2)) (q (w 0xc446af801503f6 0x22c0a98816802b 0x229c41d88b903ce 0x7445e88b7115e) (w 0xcf200ac0151abe 0xc0c0eb852f11c6 0x4840a98ae11652 0x2b5456e408b84e6)))))) (q (q (q (q (q (w 0x22c6cb8b6d01d2 0x546af8049059a 0x2fec1118b128117 0x14cc6c4825d1afa) (w 0x238c6be413984e6 0x6ce1398b290a5e 0x79e139898315b9 0x5600a81390115)) (q (w 0x22cc3fa82cf03a9 0x263c45288b70117 0x17ea0eac049003a 0x7520f9c3e107be) (w 0x12fc1684015802a 0x542108049154e 0x9c40768ad68413 0x4e40798ad681db))) (q (q (w 0x75400a820904e6 0x7ec5008712802b 0x233c1a188808273 0x216446f8b9c83ab) (w 0x5b412e83868413 0x13ac59a8b6284bb 0xb460a98e088513 0x37407988c30bb2)) (q (w 0x9c44c18c1685b3 0x5440428d970623 0x36ac4e28d08869f 0xb644618d8f118a) (w 0xd3c06e80f301d2 0x2344465886f059a 0x1fda16cc0491ac2 0x12416c834f897e)))) (q (q (q (w 0x4845b9887685b3 0x3745c485630932 0x174408e81aa873f 0x261443a839f02a2) (w 0x21cc595808f09ce 0x1ec421289cf136e 0xb3433789730f56 0x220c0248aa7059e)) (q (w 0xb641a1887d0ad2 0xb3625f8aa68357 0x138a0d5c0490356 0x18458d8b2f0d22) (w 0x2ca418183070a5e 0x3a46cb812105b3 0x6ac13981e7015a 0x37ba0d5c0150092))) (q (q (w 0x17621cfc305064e 0x36ac34f43c589da 0x17e455d8241135a 0xc9c15a815b0452) (w 0x370418383290646 0x2804090809101ba 0x211a1f4c42103b6 0x1c244b984250bf2)) (q (w 0x56a147c7ef051e 0x5441948417811a 0x3a4228c11d0606 0xa3e1f4828f04e2) (w 0xa3c1f4c4211abd 0x6ae00a80490356 0x22944c7801d0115 0x22e024801d0356))))) (q (q (q (q (w 0xad40ad82410451 0x3704183839f0652 0x1c4c0ed81210122 0x11420d5c92701d2) (w 0x6ac500871304e2 0x233c45b83431102 0x54024801d0116 0x22e13982d8802b)) (q (w 0x6ae6b0808502a1 0xa3e1cf81d71bdd 0x56a045c00f0115 0x5440428059188a) (w 0x5a21cfc12105b3 0x1146182830304e2 0x135608e81130e29 0x1486090811d0e25))) (q (q (w 0x14d608f8d0713f5 0x18c229bc5f91181 0x5a4183455388be 0x5dc175457382d6) (w 0x11422bbc38702e6 0x284c2d445958652 0x234c1a188848b9b 0x174e00a85d18092)) (q (w 0x357c2fc8dab11ed 0x1084500890901ba 0x174c00a8939128e 0x1ec04686de8bbb) (w 0x27740a88d5f11ee 0x1c6421080e91212 0x174c00a89390bba 0x181e04889988ba7)))) (q (q (q (w 0x174e00a85d31c71 0x38e2307c08b0365 0x1c622eec0150bba 0x174c00a85dd023a) (w 0x1c6200ac0151c72 0x375a2e9c11d0242 0x1f4c04989f71992 0x5445008a11139e)) (q (w 0x146c06e87530356 0x232c00784ed078a 0x2e022eec8c511a2 0x23046b38427079a) (w 0x1f4c461844f0bd6 0x20642f388cd02a6 0x231446184b30bba 0x275c6eb45dd91a2))) (q (q (w 0xd0c51a88750a36 0xd0c409463d8bd6 0xd0c43b464f89da 0x183c31e864f0cb7) (w 0xf34643463d8bda 0x21d443987cd0706 0xd0c43e8a3510fe 0x124e24981488c9f)) (q (w 0x193a32ec5eb0029 0x18f40a9865d0bda 0x54024860f0bba 0x196a31ec0150bce) (w 0x1242ee863d0bda 0x15ba2eec60f002a 0x15be238836f0902 0x3cc04981e701b6)))))))) (q (q (q (q (q (q (w 0x177400789990c0e 0x365c07483108bbb 0x3b42bb460f8092 0x193e2278bc88c7b) (w 0x5422eec5dd0c1d 0x17b42ee4417882e 0x15bc14c45dd802a 0x230466487d28adf)) (q (w 0x196e4fb89988c1f 0x17b402485dd131d 0x1244c745dd802a 0x199e2f680148cbb) (w 0x1144030800f1a11 0xe0c4e246699a5e 0x110442180511382 0x20642738c7909c6))) (q (q (w 0x19a41848c2b17b2 0x230c46888cd0a4a 0x10ae215845080a3 0x1ac2028c5ed00a1) (w 0x138c213879f09ce 0x96402d87d30c3e 0x2664079865b0356 0x124076863d015a)) (q (w 0x233429280510bda 0x12446888cb002a 0x19ae1f08d0880a3 0x177400a85e700a1) (w 0xd3c02488d10c72 0x2972028c04911aa 0x1104553861d059e 0x2f6440984e718f2)))) (q (q (q (w 0x21f429286391856 0xd0c441887f110e 0x19de0a3815a869f 0x19a418485ed069d) (w 0x1442ee80150092 0x19ae007866a8d27 0x1a4e00a85e70d25 0x18f41a780591645)) (q (w 0x177402484211332 0x542f3869300a2 0x12fc0248aa680a3 0x14602883e900a2) (w 0x2a1452d850114f1 0x2bc39f873b006e 0x56c24d841f04a2 0x230406e8d671b22))) (q (q (w 0xf7c1ec805502a2 0x14940078d091906 0x2e2c46188d11196 0x2f7413889c0806f) (w 0xdc07982d8869f 0x2324466834f051e 0xb436180fe806f 0xb3c12880af0e86)) (q (w 0x2a9c0ad849b083e 0x21cc06e83831b22 0x320c1ef805502a2 0xd0c43a800f1a12) (w 0x2f741388d96805b 0xa3c5c5802c84a3 0xb62016c34310f6 0x21f4128802d07ba))))) (q (q (q (q (w 0x1442f380370686 0xb3402480150bba 0xb600a85ed0092 0x263a01bc0cd1615) (w 0x542f68049005a 0x1460d9825c805b 0x263a0d9cd671181 0x11a402882518cce)) (q (w 0x1774016804909c2 0x11a43908ab084bb 0x197413980510606 0x199c2ee802d04ba) (w 0x2f7447e808a80a3 0x263c1398ae10bce 0x17740168051002a 0xb600a85ed0092))) (q (q (w 0x4742bb40518242 0xb6016804900a2 0x942028c1230a69 0x142016c049005a) (w 0x32c31a4051892a 0x149403c42518192 0x234446288cd1182 0x17b401685d084bb)) (q (w 0x1644cc42cd802a 0x36a1a7c6691a5e 0xbe41ad40db88ca 0x333c2388abe87d3) (w 0x2c0f7441f8016 0x11a60ed830683df 0x154a280cc5d06f1 0x119c31a45358ca6)))) (q (q (q (w 0x17c4297427584ea 0x17466bb82ea8aa7 0x177600781291a11 0x27ea26fc3d909bd) (w 0x544271846500b6 0x18f607980510532 0x75c19e8ae90991 0x9cc5278ae10606)) (q (w 0x132609285ef0bee 0x27ca26fc4df15f9 0x19764c282730242 0x266a1efc3df0bb9) (w 0x35438646678492 0x16ec10446938202 0x600082608413 0x10d2130ca43060d))) (q (q (w 0x32840a8443581d6 0x10be11b842e8d33 0x254234fc3131541 0x34c07e438f871e) (w 0x3fc0698ca48d63 0x2b4431746df81fa 0x28ca373c67d15e6 0x1ba60c1817d05c6)) (q (w 0x18ca375c5f50aa5 0x12a2319c483091e 0xc4c217455b8ab6 0x1bd60ef8168885f) (w 0x246a162c2c51115 0x1cbe4a188f9180e 0x134c39bca6b1225 0x1d9e4ec87470e5e)))))) (q (q (q (q (q (w 0x1dde011801f0951 0x3cc4cc84a9073a 0x1e460788cba873b 0x1e761b6836f0a1d) (w 0x2040d1c1a30a39 0x16245af47b1884e 0x9e623382788f83 0x301a3edc5f713a5)) (q (w 0xe723eec5bb137a 0x2a2c56947df827e 0x19e42ac862c8fc3 0x26dc5ac4559894a) (w 0x200609f89988fd3 0x204647484251229 0x12a2412c3cd1611 0xe74079812b1be6))) (q (q (w 0xe761b68c4a8257 0xb8a2adc0f30ab5 0x269c29a8cdf052e 0x2bcc33c89e90ab6) (w 0x18ba171c4350c9a 0xb8c297812b134e 0x4ae4f4864d086a 0x14bc6c482790c59)) (q (w 0x25e430a42798bee 0x381c53742e38b26 0x9e42fb82db0a5e 0x9e632681a51c36) (w 0x10d658d827316c9 0x79a29accab11f1 0x37b22adcadd156a 0x10ba1b5c36b0b12)))) (q (q (q (w 0x19744fd442f8852 0x37f4343459381e6 0x9bc0e987b28cbb 0x51c67d8305105f) (w 0x464635484f827e 0x10c03f86c490a3 0x26e420884d1180e 0x109c28e87531422)) (q (w 0x20bc18146c5879a 0x1e5c3e9482f860a 0x2a62429c8c1119a 0x3d456e485b932e) (w 0x45c0b4485d833a 0x21964c58c3100ba 0x17b44c7843512d9 0x10d62f4852f10c2))) (q (q (w 0xf6a46dc5ed12d9 0x236c3ef827301e6 0x14bc21a879b0f3a 0xf6a21ac5130bd2) (w 0x55421a43db95fe 0x109449e44358a26 0x1fa63f487808fbf 0x265c08b81690601)) (q (w 0x209208bc11910a2 0xf343ef41198fd2 0xae23efc4150826 0x1fa6139880b032a) (w 0x22dc4e985bb045d 0x22a445a88bd114a 0x25b442e8864845f 0x21460a384e7045e))))) (q (q (q (q (w 0xf6e13983db15e9 0x144c00e85f710a1 0x21462898155086a 0x2e8246dc0a10609) (w 0x15a4268874b0d5e 0x22dc45d88b3079a 0x139c45488b5117a 0xa9e08982a6923f)) (q (w 0x45a4a3c1131b45 0x247c4adc947028e 0x144c21a8b110882 0x21442978861003a) (w 0x247e21a88510bf6 0x24442b48d951679 0x246c48989151232 0x10d4273891f11d2))) (q (q (w 0x1b1412b491f90a2 0x20ec09684e71002 0x8bc4c88275114e 0x22a445a84e7114a) (w 0x5a2117c52f02aa 0x18a43f0425783b6 0x256c117480196ae 0x144c21a8851003a)) (q (w 0x8be21a88510bf6 0x5044adc257060d 0x21961398dbb10ca 0x213e18e83a7109d) (w 0x213c3da827510c9 0x8bc456890f0a26 0x2144297891f003a 0x8be21a88510bf6)))) (q (q (w 0x213e4c784358be6 0x274c427803b1361 0x12245ab4435886a 0x1ddc15348518906) (w 0xc842d98d7c854f 0x2d22190c303060e 0xc8431585b7054e 0x214408984cb16ae)) (w 0x2144287840707fe 0x17bc3ce84350a26 0x2a7845e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1117024664419754118),(14,59),(18,68915671629080378624761991),(22,1117019163707097209),(25,544999332760715289),(27,116010826260627),(28,12953509935),(29,138551418609711),(30,15637487750),(36,16644579511),(37,968376736571383955),(38,124824321182498850242396171),(39,1761465),(40,986406528176316550),(43,34760233285634986286137366),(51,465521978879489530049099808910),(53,100067303096374),(58,1139544862318100657),(59,6936818046562150498458),(60,13355924648408021327914),(67,4169446095851568455709),(69,626471110608410154864590667915),(78,968369587195297926),(79,1099011915244781735),(80,1053939631262097546),(81,1135039060446134318),(82,386607293668238145668766643469147292467217),(85,25942769225118331704216396750799578304220217090054),(86,14429905074),(89,9150454358104572559533),(95,130869245464505973024653331),(103,626471413319574983329378107560),(108,73146948904731627220058258),(109,69521315270132641979064463),(118,69521167570066619963170950),(130,1067478468093370536),(132,828762948495360138),(134,8412557569709665771688),(135,163425615864559321056148537350),(136,9187564022332975931565),(139,8965964399368870273158),(140,37783101309056862441398351),(149,2821383229231624077735099068644155898308542620),(152,82209907568657337390530567),(153,409875949568630810),(155,1002755310541218761608228102150),(156,594267742928275589939755794544),(157,12886425782),(158,103366643605651),(162,981902926401323098),(172,1338782651207984607975840436797446),(174,80273610948643),(177,2028384577732141402395546015252498),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,194621209362531),(197,10846928735012546469894),(198,10847144912192706764806),(205,3936217655110472940055403155513522409217073162),(207,34155069318466083049578510),(208,8633923006042299809964),(209,3394561240968422629390),(210,139104932995265),(212,106115355828398),(213,58035339099405435786018880),(214,7302553858654636807934968194465862),(215,8633945524040772264110),(217,8486466157489234174016),(227,12886392910),(231,163425616307353245215308726278),(232,10994736881380318609451),(234,131954281660528),(240,1053944579064430763),(241,1053937981860438154),(242,1053944578930204810),(243,73450729886136376067539078),(246,247606446115881703097323814922),(247,8929206034601757237383),(249,8855473103705027756171),(250,129359047465727611898249228),(253,842274297670394003),(256,9335137998014611202235),(260,579393721486876025016562384936),(266,7121285486199667286183),(267,869298643609649198),(269,101167352037531),(271,842274297670393994),(278,1080959577744744497),(279,76171292807305284319633614),(284,1094492919300546707),(293,8892357563211104788625),(294,1117026312680562835),(296,133605830647955),(297,8855301948225745174700),(298,8929093428670369226921),(299,842269349062525062),(302,7342831510231122973240983493804074),(304,8080642281020952273050),(305,9150454358654328373421),(306,6715263404610951700495),(314,1094498968694874259),(316,5132066197314314336353701993070767),(317,1089971177462849682),(318,73148092724462484783751307),(320,869294791224598582),(323,16174759982),(324,563013731203350588),(325,508963938403745840),(326,129204830994486),(327,76472970648196653763477643),(332,8486470663288824971398),(338,1378133375638200343),(339,76171477315278418061484238),(341,120408201453623),(354,1116998272918487097),(355,73147945028910507017592978),(358,136354878382214),(360,864770849290018880),(361,105564861186112),(364,9334917295240161443979),(369,614091105973980459235259416752),(370,136352328261814),(372,136351858475181),(375,1914160141344309296),(376,1135039060446208174),(377,1040455769877454919),(378,1000293334364073782189368819741),(389,1134992872366907451),(390,133602676686913),(391,284758551601751309691830812694),(392,69520134534379144305860742),(405,73148720008353628869181578),(406,869295894897729693),(407,4908912641489139218137072927146134),(409,1139514620849135674),(410,1080962878159519856),(411,74960337634145321691955320),(412,9187347846252058771629),(413,9298028311794029068460),(415,124806650757288),(418,8412557571359201657000),(419,1026919682631073959),(421,120960977592459),(423,599229174639565999459250823302),(425,8412526040113757872262),(434,869297544769167533),(435,28790456408),(437,616566985831226315848868618414),(448,1135041812513841332),(451,828762946549137542),(453,2069018727022511956627962493747206),(454,8966104026902922125513),(455,601708682971479263127449272524),(457,8929151952371149840465),(458,1117010367815032890),(461,977398780709625990),(462,121510666248348),(463,1139516271391588491),(464,9150404784419448447030),(467,1121502422705234089),(469,1139516820879220912),(470,1094495120404390089),(471,76472970675220451356410024),(472,1094502817254269082),(474,1139544311555645621),(475,136903225057464),(478,1099011914909573335),(479,8043618171438351753274),(482,4243161012903637917718),(483,1094495120471548039),(485,100061531529270),(490,12175328519691929477130),(491,8670987648569556943002),(493,75264598406563866084860087),(494,118209178165313),(495,8929210537655454359691),(500,7121285486749288890523),(504,1504253408134668358),(505,4612194984015327518780),(506,8929287092249566265450),(508,1058466323049701515),(509,126941195970631135958482956),(510,827014676003959742973000204302),(512,76473745663674071132086487),(514,1139516821147631786),(523,864787346192810134),(524,100067236249616),(525,27808651527896491276943374),(527,8929206034605582499975),(528,118210050842799),(529,47834058006550),(533,6936818045462168944774),(534,62266284428242797739458694),(535,309519165923766788373600247825),(537,1139547611231748280),(540,9150454359204419666040),(541,34760011924705551545983001),(542,131955422773392),(543,100616790794378),(545,15680295474736128458800),(546,68915671624569631903293594),(547,968389380350853254),(550,2028466291749516073564784185065478),(552,6936818045460759527558),(555,1139516820946280621),(556,12470512451469747757074),(557,194620672491619),(560,6936818042713054355603),(564,842270998598467723),(571,1094477526137757831),(574,4612194984015327526960),(575,7637735736079748456494),(579,846820508149126327687409426454),(585,74054823978158554413744268),(593,119310837670039),(600,105564861235264),(611,16644776150),(612,5111768928802934171667606820806812),(618,842258351731556380),(620,9335174031210683580598),(623,8634067138824709456011),(637,119852807954519),(638,1139542662825058485),(640,75264044954698759892730040),(641,131953610571888),(643,1135041812513890484),(649,138553297944732),(650,3023201),(656,1080966725309087856),(659,963152110539021030930667094022),(660,16242262243),(661,1117010361103884343),(663,15705358563),(664,16242229475),(665,1859759),(666,9298086840439994327101),(667,105564860956736),(669,8929066404873044705419),(670,8412710711340798935190),(671,15772106798),(676,842274847292006575),(677,842273747645841542),(681,15436898511),(684,75264635376620353927962834),(685,601708380297284471357550477462),(686,73450730016758360065032392),(689,103367622207080622914215958),(695,599232500292500697545736077446),(696,1139547611231781052),(697,842257802512646278),(699,9150449852303505703046),(701,13282196222757367775272),(702,414375151485403150),(703,9187564043225643098295),(706,8154424767462272884882),(710,9150666052579047956630),(711,626472622208523650349258932396),(712,1080992019110232232),(713,8966085996559346057350),(714,76471457997153916479946886),(716,4464634545520651739153),(717,8929061902373466005673),(724,12322888959833724805134),(741,8486321992267675230262),(742,13023865234634687766542),(744,74960485199096212155089038),(745,1116995522328051832),(748,4243165518152600313878),(749,8929264569304701395113),(750,8929210537655118815371),(751,1135039063399415980),(752,1080994218401956012),(753,1135037413930401964),(754,1094495670428688586),(769,136351656190009),(771,968374536943911051),(774,810742502202146832),(775,827006213006542476316609347631),(780,101167351849095),(781,9298262511619103187123),(793,1094498969097773234),(798,69521352181640139468365958),(801,864788446979661980),(804,13724918087124272185396),(805,9335151511563211866284),(807,111829881547431942942285874),(808,1121529913448792245),(813,64986847178254026610950208),(814,940906974040069923420387377230),(815,9298262528113656627335),(816,1135043461982617780),(818,9039773892012980691111),(819,72846193216372715340259496),(820,599229175598801197092744413318),(821,73148683042805687247913099),(827,121508921319568),(841,555387347823282905212107462991795080863752),(844,963870386151342219),(846,14351864145614343323654),(847,114852565058373786924490781),(848,14499438098204019736582),(849,14647012050793696149510),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,119858982666330),(855,3481969),(856,84628054252211733247762454),(857,626472622208523650349258932401),(858,37782916774058281973399612),(859,14499591230488700059682),(861,626471413208682846405227020459),(862,6936818044362321772691),(863,3547409),(864,14647165183078376472610),(865,3547417),(866,2170445636063934524398860685770769),(867,3547421),(868,14794739135668052885538),(869,219906620964910),(870,14499591248083033849922),(871,1058448728716075162),(872,128452353245149422426865676),(873,842270998598467727),(874,3186983),(876,487301465229079083184048208329127470645254),(877,1508741613324009520),(879,25577393810344079191474197003519500690074068238353),(880,3350827),(881,963865983741968409),(882,3547439),(883,75264635376617605148704950),(884,136904567161014),(885,1859791),(887,126034796753829742013726740),(888,3547447),(889,1040432681274720431),(890,1058448728246075526),(891,14020088512500852293692),(892,3187043),(893,76171514204269013099806900),(894,80273610948675),(896,3547457),(897,126456723587174),(898,2028448957264014187361744988487686),(899,14942313105852063088706),(900,1035908187906162790),(901,1089951383434608754),(902,15052993570294320398402),(903,69823878640316744065187990),(905,1080944184179867760),(906,702641815480746012),(907,500915584819685904126049440104501821702184),(908,1116972981198831736),(910,1053922586415644778),(911,136355885244595),(912,136355885326525),(913,2941263),(916,3481935),(917,2974031),(919,856730678146176996341057290266),(920,7121285486749288890539),(922,864791196094267560),(923,940906974040123966614305194044),(924,837769598330044584),(926,105565331357724),(928,3514711),(930,184174372388944),(931,3416411),(934,3514715),(936,100949254004974105169363023),(941,12483674167),(942,1032515441575152628765896966170),(944,1562793056464879630),(946,4612231017210393067580),(947,69291121041790809157195973726378098714),(949,106115422896285),(950,3481959),(956,837769597994287247),(957,3416427),(959,32342381650910976496189482),(963,599233709255209296722970951818),(964,9187568552321285021865),(966,562165413741641321675455296180960576946210),(967,1585329197416120399),(968,118209513709706),(969,9298280542513306992820),(971,3948017612972643180561),(972,134704335896755),(973,16174809274),(974,138553297944777),(978,1103483076057931942),(980,9003105606939157643476),(982,74961887286771397437276360),(983,824256598411174023),(984,414374601393823761),(985,1026919683100868776),(986,119859653820506),(988,414379550068850710),(989,1139544861982597307),(992,1121528812863414441),(993,8486331036855090684078),(997,1053937981860438171),(1005,15503671342),(1006,309520072839559989372977274906),(1007,100954161428869262558674958),(1008,9187577558973267247304),(1012,616567590331079147607972741289),(1015,80273610948632),(1024,5050921702712394282423854258782387),(1029,1121521114201645228),(1032,1080983771161509969),(1042,109412398870107956041179215),(1047,73450656103665879947215002),(1050,3394597274163891191830),(1052,819735405792378934),(1054,837749804301860922),(1056,968379483135492160),(1057,1053958323832209555),(1059,927821796849270862),(1060,1067448780742549642),(1061,963869287847886934),(1063,623995230197816030781236576442),(1064,8486497687635838484680),(1065,579418205149466415289738985519),(1067,128657693171867),(1069,73450877460084016599351430),(1070,8966158069546815512711),(1071,284757342233196325944452268046),(1072,133605831188693),(1073,1139513522210095258),(1076,1135006073687965820),(1132,58657297095320941465881648524662882392),(1133,70729097265497970287263882),(1137,8966135536155247419546),(1150,1094495120404078731),(1166,75264635255001721230229672),(1169,1053941280395296874),(1173,100615448510488),(1187,968376735967191175),(1192,1094495120471548102),(1193,13429788191944845393964),(1194,1080969473349263407),(1195,626472924476854018960980017339),(1196,9003105611335123452051),(1197,6899884020518647644294),(1198,3383655),(1199,9298212923638247186507),(1201,1585403424384073820),(1202,3449209),(1203,396360752975888398),(1204,981886983817895994),(1205,1058448728715903115),(1206,12886393006),(1207,1657386792527921231),(1208,544999332760977464),(1209,4464621029225822355481),(1210,544999332492476472),(1211,13872496542763753201752),(1213,299615645461891774238419107865),(1214,819750795531894807),(1216,2332742054721546701969483549163546),(1218,968376736503939206),(1219,309519165923762284772831928334),(1220,138553096110173),(1221,1094478076094898346),(1222,193521630511121),(1223,12886425774),(1225,12483674177),(1226,193528408776784),(1227,1094477525801844870),(1228,118209782169742),(1229,1026919682631098536),(1231,284757342233196325944452268058),(1236,139104596893867),(1237,851266649557827642),(1238,927840490828922958),(1239,963850593868234838),(1240,12483739695),(1241,9297816617319285096494),(1242,105565331275919),(1243,3514721),(1244,3383643),(1247,1134987379708313724),(1248,864771402066083904),(1249,2028448957264014187371642338213922),(1251,105558351282222),(1252,1080992019110232231),(1253,16980418780),(1254,3449175),(1255,3383639),(1256,2810191),(1257,12483674158),(1258,1116992769119412278),(1259,2892119),(1260,3416445),(1262,113811198787734),(1263,64684652643872754857623598),(1264,977397680795213975),(1265,14315123807345938333762),(1266,16980418748),(1267,138551351492732),(1268,1139547611231617208),(1271,133606032556210),(1272,1139516821147631770),(1274,120409073827982),(1275,864771402401169472),(1276,78624410157102),(1278,102814740168794),(1279,96217603424395),(1280,102816082477195),(1281,508966138500808783),(1282,105565331251278),(1283,864790096179986600),(1285,37783101309053563637825553),(1286,1139547611231699122),(1288,3383631),(1290,1589814654229069838),(1291,2842967),(1292,34760011924706101771681818),(1293,7969961814929763066010),(1294,1139547611231748312),(1295,12322934004626561294410),(1296,990912328639307915),(1298,9297942725251046023214),(1299,13208413754460270542886),(1301,783706608773414958),(1302,1094495120403906699),(1303,1035923583082487942),(1304,1089970077414260850),(1305,16711983288),(1306,1117010367009726510),(1307,3383659),(1308,8966144560948835467414),(1310,3449203),(1311,3383667),(1312,8634062630277010899082),(1313,986406528444915883),(1314,846779546565034131),(1315,4464634533977390506009),(1316,299615645461891783585207615510),(1317,9187523501482879549624),(1318,102816753819802),(1320,3122240455364105195389349438561857214248787978),(1321,16616688715103144019930474951534026758),(1322,13872496542212319518776),(1323,1693419988129865753),(1324,102814672461875),(1327,864790096045736000),(1328,284758551601733291994249576486),(1329,869297544769151147),(1330,828762948495401098),(1331,9298145413631751454874),(1332,131955757547609),(1334,120960977617083),(1335,75264635363083714307678358),(1336,10335928343),(1338,13577348635934461386769),(1339,13872496541113814548536),(1342,2028466290842674116885172300431366),(1344,1117027414004408500),(1345,4665484109443757495728421985124487),(1346,3481963),(1348,1103514963975757970),(1349,16711983320),(1350,113812339654799),(1351,120409074057386),(1352,131955220938833),(1353,105565331259408),(1354,113809252540462),(1355,1058466323049865370),(1356,8633918497494601515146),(1357,1139544860908855483),(1358,1657454966879428688),(1362,827014676888993628745944915982),(1363,12886327320),(1364,1094495120404332698),(1365,13577366650333239574576),(1366,3449191),(1367,118211594215559),(1368,1099011913835569335),(1371,136352328261805),(1372,120410617782426),(1374,1666447868389384290),(1375,968389382498336903),(1376,1094498966614499475),(1377,1090000867967975594),(1378,9298280542513307254996),(1379,13872496542762007986201),(1380,113643639274792352479641625),(1381,128657222615129),(1382,874060931337305936670510252112),(1383,120410617757883),(1387,8486326530506415587462),(1388,103366643826845),(1389,309519165923766794971609792538),(1390,1094477526070509718),(1391,136905573728361),(1392,1094477526070542490),(1393,869297544030929050),(1395,1139547611231781084),(1396,9039899997201130422428),(1397,1094495120471548054),(1398,124806851911818),(1399,1094498968963555482),(1400,1121530462063894697),(1401,136905573990569),(1402,1094498968359362743),(1403,7707845546062093411765189583134806),(1404,84629271881429188815798289),(1405,2028466291749516060052333485178886),(1406,8634067138824709456076),(1407,119861331779735),(1408,120409141239986),(1409,6899870507521614725254),(1410,1121530463808970936),(1411,4169378540207890579470),(1412,13356005721448725102666),(1414,396364601333694486),(1415,10067492891),(1416,9298276039463033012434),(1417,134702725243050),(1419,1558314196654440474),(1420,414381199403401242),(1421,1099011914909311159),(1422,129205502083136),(1423,1589814654229102662),(1424,396360752975921222),(1427,1040450275608510671),(1428,8966176068551893532811),(1430,1035925232752582790),(1431,8966135553199758000274),(1432,6973711528656282279982),(1433,102816485294234),(1435,117659489140822),(1436,508966137426739217),(1437,113809789468811),(1439,1121529912375124149),(1440,117658213883932),(1441,12987642871351694966928),(1442,14362820694),(1443,1139547611231649980),(1445,118761685926023),(1446,1053937981860438159),(1447,117659421843502),(1448,1589839395187032124),(1449,4464621029225755246617),(1450,309519165923766788923020664849),(1451,8486475169637500305608),(1452,193521630543951),(1453,788223404620783751),(1454,810743601982406702),(1455,1121523865061089449),(1456,7600923328665922953231),(1457,1711436585662898236),(1461,9335174031210683621558),(1462,133603012305043),(1463,1139540462862344379),(1464,950361788171845811),(1466,9187577558973266985127),(1467,12322888955985366491143),(1468,57491443542417847953778846112267059206),(1469,623997044361407791257462669479),(1470,127005270818862),(1471,8929070911221921120426),(1472,26599578134329822517215302),(1473,309519165923766794971811274812),(1474,1139516821147680944),(1475,1950094376806318128),(1476,824254399454986286),(1478,1540278906819895321),(1479,1121502422705299632),(1482,284758853980834210783664201807),(1483,995415378645098652),(1484,120960977551547),(1486,2535581007851665260734022372622370),(1487,1666430276203339874),(1488,13577366650333239771215),(1489,409875950105501722),(1490,3039579),(1491,1089998668676251814),(1493,104580053358429769665429575),(1494,1139547610761617589),(1496,827042477460455760500823244872),(1497,1139536064882999453),(1498,4169446095852172599366),(1499,14020088509751939129436),(1500,1022603762376592206078753235018),(1501,4908912642396202648349303235002568),(1502,1139544311555875029),(1504,9298194954321929101383),(1505,623997044361407791257462661287),(1506,1121529911972421813),(1507,139104060121269),(1509,193521630511183),(1510,136354006204621),(1511,1117010919316668566),(1513,76473745663680668939780273),(1514,16175120611),(1515,1974499),(1517,114852565094406983399596124),(1519,1139516821147566234),(1520,9335174003719671251113),(1521,76473745663674069051441309),(1523,1089975025887764626),(1524,8929066404872709161106),(1525,1058449279075721355),(1526,626472924366146514227314466984),(1527,12618036865563303231567),(1528,103369872980071943854538774),(1529,70729097265498520244568235),(1530,1121523863249158325),(1533,1094477526137757862),(1534,76471531802160004332847150),(1538,1121521666105204940),(1539,12765628834750780792858),(1541,76473745650166568704188588),(1542,103916131229862),(1543,1139547609687875765),(1544,626471715514145429128184512692),(1547,842273746773524627),(1548,1135041812513849533),(1549,1121523315305275561),(1550,8929061902373466046630),(1553,103367400792108542938767439),(1554,8966176069101918019757),(1555,932329795328557102),(1558,32342381646405727399788573),(1560,1094478076094898330),(1561,1914087023150121030),(1562,73450729886136926427529384),(1563,133605831155925),(1565,136904768422005),(1566,5132066196407472442726687203328169),(1567,9187564044322335940742),(1568,1139544861915488429),(1569,193521630543889),(1571,103916131229846),(1572,76169411027718040785748122),(1574,1026942225639629000),(1575,1094493471136735379),(1576,1121529913046393045),(1577,851282596369686674),(1578,1094477525197996179),(1579,396360752975921166),(1580,869297544769151130),(1581,1089990971155439762),(1582,1121514518809747640),(1583,84628054112583101765001223),(1584,1099011912292032595),(1585,1589832797848731696),(1586,508963938403483665),(1587,12618090910408166268950),(1588,12618090910408166268998),(1590,27808651550416138681237526),(1591,1139547609419415733),(1593,396360202615660558),(1594,69521167673662056447795350),(1595,1121523865061171369),(1597,9335151511563211866289),(1598,106115220611121),(1599,563009332955283485),(1600,1058449279075868826),(1601,599229175598796675348692066443),(1604,414381199403401290),(1606,1094478076094881962),(1607,842273196279382070),(1608,508955141706694670),(1609,1080994218401956011),(1610,1094478076094660755),(1611,117660629803072),(1612,1121529913046163637),(1613,139104060145757),(1614,7121294495598012334134),(1615,103366643761299),(1616,117659959222411),(1617,127005807460406),(1620,1103514961828012178),(1622,1855613346188492848),(1623,972895730300936330),(1624,1121515067961442473),(1625,9298023808193931870364),(1626,9298023808193931911324),(1627,6899906535768877908119),(1630,8966135548799832473746),(1631,101716705116304),(1632,1094498968963571890),(1633,1094498968963571893),(1634,73450582456316567458594962),(1635,74962256289185970887524398),(1637,36574175471424533738758161),(1640,73147133372170714242826386),(1641,1121502422369714342),(1642,34760011924705551143452694),(1643,75264044959202359117283497),(1645,75264598406562216347639958),(1646,12886179857),(1647,9335151499467107565724),(1648,5132053817913626334644123978662043),(1649,8855274904080005603375),(1651,15369437304),(1652,1058470170803388525),(1654,1085473625619234989),(1655,128107534688406),(1657,1121530462130905270),(1658,134706416558269),(1659,96217603424391),(1660,1135039063399170237),(1662,76473708734147778764562586),(1663,960675626661731354803788120098),(1665,120410684416142),(1666,1139547611231699154),(1667,100615448510550),(1671,9298262516566905512115),(1672,101167352037514),(1674,1040432681274458250),(1675,103366643572779),(1677,85837127803408787347546131),(1679,9335174031210079281335),(1680,13577312602188029493265),(1681,117659959410774),(1682,126456052432998),(1683,113261912899662),(1685,193522435817501),(1686,1504264403250921486),(1687,120409141239978),(1688,409871551522119706),(1689,105559089668160),(1690,8412584591307564245127),(1691,68915892971992665942253714),(1692,579413066993516285054074077322),(1693,12322906976431257542726),(1694,837755298839748666),(1695,119859251167322),(1696,55012618834602977764950150),(1699,990912328639283375),(1703,792729753094504463),(1704,103366643761291),(1706,76473487157030168680571050),(1707,9335169527061367193780),(1708,864787345521631296),(1709,3948013102772590428177),(1710,1121530462466654392),(1711,16644751449),(1712,864793943195304000),(1713,1040437078247301184),(1714,3948017612972642934798),(1715,8486466149785069477952),(1716,102816753819818),(1718,9335106460720444039306),(1719,4612203982418220867606),(1721,3948013102772590354446),(1722,4612194984014522048541),(1723,833262149740863630),(1726,9298276039463032750258),(1727,15369650290),(1728,12322906976431257542670),(1729,508966137426731025),(1730,8597218685024632193230),(1732,134156727500975),(1733,133048558100567),(1734,139103590629532),(1736,3800425643785501401110),(1739,864786795765776518),(1740,76471679376112044857458838),(1741,950362337122140307),(1742,8855225365589321138288),(1745,118209245298823),(1746,594281948101389583063862976538),(1747,846779546028163215),(1748,968374534997680271),(1749,4169428079804328566806),(1750,128655746842730),(1753,102815545647238),(1754,37783396492987539472703513),(1755,309521584107388850967010287633),(1756,968374534997622918),(1757,968374537145409671),(1758,1139543762806513837),(1759,16711983318),(1760,6936818041062713122950),(1761,117660630564950),(1762,1135022565288525917),(1763,8892199938323725557814),(1764,7121262966551994310710),(1765,73146875099735434166681735),(1766,1116998272381821015),(1767,75264635363083714307678375),(1768,8080583716077814079510),(1769,133602945056915),(1770,4243161012903637917722),(1771,6937183316949163745137512682283054),(1772,100067302817846),(1773,12322816898391328563207),(1774,10334953487),(1775,508966138500841551),(1776,508963938672173104),(1781,1121528813870317752),(1782,616566985831122729758635704488),(1784,1103507265045233832),(1786,623997043402050974995499638963),(1787,1504245711217238030),(1788,13208332681419566997542),(1789,1094478076094881946),(1793,1139540461855793340),(1794,7084400972808057208860),(1795,76473745663672971553079447),(1798,1026919682966642856),(1799,1049464069583937707),(1804,1139535513248047272),(1805,9335151511563211907253),(1806,1094498966950027442),(1807,1080963428250927248),(1811,1139543209829400749),(1813,136351924822074),(1815,1139547609419407541),(1819,1135020366264770638),(1822,138552827412569),(1824,126450683027543),(1826,103366643761309),(1828,74962256289203563073749048),(1829,940910601039015841510602686524),(1831,6789212565475876470904),(1832,626472924476817994559859818664),(1833,76473745663672971284644009),(1840,76473745663680668939780263),(1843,8855504605810728960144),(1844,616568195125877223662843969680),(1845,5111783787408652625982233968566452),(1848,117660227149882),(1850,7600842265527267221642),(1851,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872382 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac2190c4cb0ab5 0x1f8221ac483091e 0x25b2312cb570c4a 0x55411787778be6) (w 0x2bcc48e48658a26 0x2476241848f178a 0x16da48fc5f3131d 0x189462780f50dea)) (q (w 0x50457040f58ab6 0x3d41ed85b31316 0xffc203879d0a26 0x10d428785e70be6) (w 0x8bc15385ef10ca 0x14fa0a0c84f01eb 0x21940a080f50076 0x17dc3ad403b845e))) (q (q (w 0x38ac3c740f59112 0x1d6c3a985ed116e 0x1eb422084d11372 0xf3427380f510a2) (w 0x222445488ad116a 0x4ec0aa839d003a 0xec13c875a81eb 0x74444813b01ea)) (q (w 0x37840ab8ce281eb 0x179c45b8569116e 0x22a427385f313a6 0x742f788b31176) (w 0x4d20a0c13b01ea 0x1a74360810b01a6 0x254c0c487830f0a 0x3784501855103e2)))) (q (q (q (w 0x69c17084330ace 0x3864363895d1a36 0xfb43af87530612 0x301428c8cdf0fea) (w 0x205c3f084ad0912 0x22c434284e7073a 0x229c45788ad1076 0x109445985230c9a)) (q (w 0x33a0c4c1a5116e 0xcc45788be305be 0x2dac09d81891766 0x165c0a0864d09b2) (w 0x22c4454888901ea 0x2ee2067c03b003a 0xf345ac87530996 0x22741a088ce81eb))) (q (q (w 0x17b442881c701ea 0x36b43da896d0bee 0x4ee3bb84e7073a 0xca44b68947022d) (w 0x45e067803b0276 0xc7c3258c7b0165 0x93c12483ae8167 0x1444201840705c6)) (q (w 0x14bc42885fb076a 0x4ee01d831f13ca 0x169c20286270f75 0x332c3eb41418b66) (w 0x223c47788f30ff6 0x2a4450a418991ee 0x1f3a0f8c15712c6 0x39dc3e28a91148e))))) (q (q (q (q (w 0xdec0c481f10102 0x2d5c67e814b0952 0x179c18f84cb02ae 0x7c62a688988313) (w 0x2e12117c24f0ccd 0x18a402784050432 0x2ef41ce84cb16ae 0x17dc2f685330166)) (q (w 0x9e601d8117019e 0x226c153c34910fd 0x2cc281865301ea 0x349c1ce813b0bd2) (w 0xec27382790d5a 0x221207ac0cf022e 0x21ac66387f10596 0x337c1ce86370312))) (q (q (w 0x179c0a08bbd02ae 0x139c07a85ef0be6 0x33c01d8117063e 0x2f4a07ac11702aa) (w 0x2bfc20b4117837a 0x2ef43168ce10fc2 0x33c2f685f70a5e 0xec07a839d0c9a)) (q (w 0x5cc044815a8277 0xc9c0a882d90f66 0x33843738cdf15fe 0x21445068c990c5a) (w 0xe7432685e917ae 0xec07a80cf0dd2 0x626244891c8283 0x21413cc08902e5)))) (q (q (q (w 0x10cc12981c3015e 0x9e2129c557067e 0x1ecc57f815105b2 0x94c506862d19c2) (w 0xc8c374815b19e6 0x17ec3268cdf064e 0x193409d89590282 0x62428884090806)) (q (w 0x4ee01d80f5019e 0x4ea0a0c33f1ca1 0x120c2ac413b8eee 0x30141ce8cdf0fc2) (w 0xc7c3dd89e5080e 0x1934067813b034a 0x1b9a09dc03b01ea 0x301433c85810a5e))) (q (q (w 0x626326832913ca 0x175c2d68d69067d 0x2f8c578818909b2 0x27945d9864d0a1a) (w 0x4fc5ef41898652 0x2bc40c482df020a 0x255c4f28bb317c6 0x4ec286850b0652)) (q (w 0xec06780f50c9a 0xd0c3ed88b2819f 0x10943fa82cf12e6 0x229445d879b116e) (w 0x134207ac01d1152 0x11da082c3cd0ec2 0x1742bb81e3156e 0x2c6c3908c311316)))))) (q (q (q (q (q (w 0x4ee2f68bd704ea 0x176618805d1315 0x33c07a885d0b25 0x1c8402e85768313) (w 0x14bc2fd8b1b1b76 0x3d409d82730312 0x4ee067824d019e 0x30920c4c0f30641)) (q (w 0x17cc0c4424d864e 0x4ec21a839d0bde 0x30c209dc0cf01ea 0x3d409d83290226) (w 0x33c024803b019e 0x22942fb899281eb 0x12b4095413b803a 0x14bc31684411912))) (q (q (w 0x1934273839d0276 0x22a445688b5079a 0x4ae00e803b01ea 0x33bc29782b11419) (w 0x30144f486790b02 0x33c095850d1766 0x22c401d80f50c9a 0xcfa095c91f003a)) (q (w 0x17419183270fd2 0x119c68f885d02da 0xaea09dc64d1562 0x93440589e915fe) (w 0x9cc558813b0a5e 0x14ba09dc64d1a3e 0x17dc70381898be6 0x69401c89d314de)))) (q (q (q (w 0x193409d812b05b6 0xee01d80cf01ea 0xec5ab88511775 0x3d62c48c76819f) (w 0x5ec2c482e10df6 0xfc015412b834a 0x4ee220849c807f 0x94e1e68aa51205)) (q (w 0x9d648885a911f5 0x2dfa13cc3cd1135 0xb665c2831f05be 0xb6416f81d31095) (w 0xb864858b8517c2 0xb6416f89e50219 0x4365c2831f17c2 0x1c3200fc01f03dd))) (q (q (w 0x19f216cc4bb097a 0x1592171c2d70f4a 0xc862c18c1b0736 0x76c0948cb70451) (w 0xe6e67785908663 0x11821edc2370fcd 0x46c222440384e2 0x10d6090896a8813)) (q (w 0x230a230c42512cd 0x142e06e80f3078a 0x972286ca8d02a1 0x234c3bd81cb168e) (w 0x44c2598725060a 0x20645c087510652 0x13ac276842711aa 0xf34206801d114a))))) (q (q (q (q (w 0x139c1c184cd0b2e 0x143c16887d28a1f 0x2734699849685a3 0xf3416884d10e92) (w 0x3cc64b42d18706 0x233c6d588ca892f 0x179c2f788c10a1f 0x3cc46184970be2)) (q (w 0x2554656449781ba 0x2b0c2138a11119e 0x21bc3e9860f0bce 0x232c04989f700b6) (w 0x17bc0a88a010356 0x77c0078009092e 0x34cc63941ab9652 0x27dc0448d670fa6))) (q (q (w 0x1ec24a827102d6 0x155e3d78ad68a7f 0x54429f830703ba 0x6ae24b81ab0bde) (w 0x37542208ab111a1 0x281c25a829b1632 0xaec15f81b90fee 0x76417e80ad1186)) (q (w 0x13b4081849703ba 0x49446281131032 0x23443ae87548537 0xc9c6ea851b11aa) (w 0x65c3fb8a07096a 0xafc1848d690372 0x156627683010576 0x23442adcd331ba9)))) (q (q (q (w 0x40c24b855904e6 0x231408988191ac2 0xb1a14dc29b024a 0x13c688855988ee) (w 0x48408e829b1186 0x17dc4b6429b9ac2 0x39c14d888a8aef 0x11341e68423119a)) (q (w 0x231425a8b190266 0x229441f88c7024a 0x1fdc00b8103003a 0x160652682ea8847) (w 0x165e09380c71481 0x169e3118ba509ad 0x234a2d9c44f05a1 0x9c40b3460f805a))) (q (q (w 0x189615e82bb032e 0x18d2201c3250805 0xb4416946678a66 0x8a2168c8c1089e) (w 0x17e41684679996a 0x17dc462896d1196 0x165a373c8d112da 0x1b9c18381dd0bf2)) (q (w 0x31408e800f0cce 0x2294074896d018e 0x143c0e34667803a 0x12d44b685f70bda) (w 0x138a287c7f701ba 0x22c597833d028e 0x22e61882730a5e 0x12542d985dd1189))))))) (q (q (q (q (q (q (w 0x233433380ef1382 0x74452850f092e 0x1c5c24e46e791a2 0x69c27884f50ac6) (w 0xa3c40c89cd0f16 0x23544d587271422 0x10a44c381050822 0x113c2f488cf12aa)) (q (w 0x1f4c46288cb079a 0x214641886f0dce 0x1ec048805b13ee 0x270406e84951192) (w 0x125c46687f70cce 0x358457088d1060a 0x74452850f01de 0x234c25c850a820b))) (q (q (w 0x23443fb85f50642 0xc1c15a84970a52 0x125457085dd118a 0x270403181431032) (w 0x358418281050cce 0x74452850f01de 0x13d625a80568287 0x23140a188cb0a4a)) (q (w 0x270406e84950bba 0x125c46687f70cce 0xc1c12c8ae111a2 0x229428780ef1ac2) (w 0x13d44624143803a 0x270406e849507be 0x2b8446887f70cce 0x3bc6b0830704b2)))) (q (q (q (w 0x142e287801d114a 0x2bcc5448cf515f9 0x21ba37ac495095a 0x155446782110bda) (w 0x1ca43b68a1f082a 0xf6437a849b0e7e 0x23040d985b3118a 0x270406e84950a16)) (q (w 0x50c1e083050cce 0x2b8446888cb0a4a 0x125c46680ef1ac2 0x183c00e88a50a1e) (w 0xa2a108c50f01de 0x10941078b2105e6 0x234c25c820f9922 0x233c46082f38642))) (q (q (w 0x17dc2f485f510de 0x12540a183c10422 0x125c57085290fee 0x3bc6b08307056a) (w 0x50e00e88a50a1e 0x17a446784b5041d 0x125c57085290fee 0xa3c65a822910de)) (q (w 0x18c1e082b5088a 0x23240a18345040a 0x35840828305060e 0x3bc4e0801d114a) (w 0x83e46086670a1e 0x12d469589d70935 0x37424a820f0366 0xa3c40c88d50fee))))) (q (q (q (q (w 0x35844648143088a 0x3bc4e0801d114a 0x1ad20d9c6670a1e 0x23142dd844f09d6) (w 0x6cc2f583df119e 0x235410280630782 0x4140a1828f068a 0xc1c18288d10612)) (q (w 0x358424a88c915c2 0x233433380ef1382 0x74452850f092e 0x14bc471808a820b) (w 0x188c52c868c8287 0x1df451b8a3d0f6e 0x22942dd85a109d6 0x18dc57941b3803a))) (q (q (w 0x319c30e88d3095a 0x3744e68a3d0ac6 0x6cc46a828f0fee 0x14942ee88c5089e) (w 0x17d40a188d11196 0x233c24a806103ae 0x233408281cb0bd6 0x232433389c1092e)) (q (w 0x229428780ef1ac2 0xa0c0b1420f803a 0x58e00e86230c3a 0x12bc25b83890e09) (w 0x1e7c3a08c67093a 0x13d2108c44f02c6 0xf2426982110172 0x22fc41f88c70efe)))) (q (q (q (w 0x1043fb82a101ba 0x6cc46a828f034e 0x23242ee88c5089e 0x1df42d085bf0e92) (w 0x50c4688525041e 0x35844e0806103ae 0x232c24a866701de 0x233c08281cb0bea)) (q (w 0x143c24b88cd0bd6 0x270a05cc01d114a 0x2fc633825f096e 0x1e7c06884f10e82) (w 0x26ac30e88190f42 0x84434a869b0c6e 0x16942de84e7099e 0x16842dc85bf0172))) (q (q (w 0xa3c0d3820f0efa 0x231422781b311aa 0x50c46885dd0a4a 0x17ac2fa88cf1196) (w 0x22fc41f88c71192 0x1fdc15080dd092a 0x72c0208497119a 0x270408281d700c2)) (q (w 0x143c0778d610cce 0xbca05cc01d114a 0x76c43787f7032a 0x177446283cd0a52) (w 0x229424b88cd092a 0x232c2f488cf003a 0x41403086170dce 0x199c28780ef1382)))))) (q (q (q (q (q (w 0x2e0a05fc0b91182 0x235418184eb0612 0x233c05f828f068a 0x2314465844f0bd2) (w 0x232430b85dd0dce 0x18424b88cd092a 0x199c4e0810503ae 0x229428780ef1ac2)) (q (w 0x2fe05c88c1003a 0x2b1c24c863718c1 0x25944e688d30972 0x2fec3be82c11016) (w 0x2cbc291856100f2 0x23343fb80dd099a 0x9cc05c88c10396 0x75c05f88d10286))) (q (q (w 0x35844e0810500c2 0x199c287849701de 0x2e600e88a5092a 0xa3c3f48dcd1ba1) (w 0x51c57484c90c5e 0x50c05c88c509c6 0x2fc46882731862 0x4140ed806103ae)) (q (w 0x3bc24b8d611382 0x232406e86670a1e 0x2e624a801d114a 0x65462381f9140d) (w 0x2b745708c310332 0x4162f78786817f 0x305c4fb8c83081a 0x1c3c5268a5f032a)))) (q (q (q (w 0x54405f84951192 0x7445280b9024a 0x2c04b81048367 0x5aa082c1250012) (w 0x7e418382711906 0x6cc082820f8cd2 0x4940a88495017e 0x41605c801d114a)) (q (w 0xc1a0d9c125041d 0x1e1c0ec820f8a7e 0x6cc004800b012e 0x49405c8151092a) (w 0x846082801d114a 0x2e40a88105041d 0x7445281250012 0x97e17b82be841f))) (q (q (w 0x2e40a88021041e 0x83e00e88a5024a 0x24107853f0605 0x229409280b902a2) (w 0x2702107c105003a 0xb7415d42f39906 0x311c52f860f0713 0x83c33482f304e2)) (q (w 0x2e40a884950422 0x41400e88a5024a 0x2b841108556841f 0x414107827315ba) (w 0x74452812502a2 0x1b4c4b641058172 0x22940928151020a 0x2902107c0b9003a))))) (q (q (q (q (w 0x83c06682118be6 0x27740a88091136a 0x49405c810512da 0x68a082c01d114a) (w 0x41446241a3884e 0x28443a98994820b 0x83e21384950822 0xf3446684291639)) (q (w 0x274461142f3820a 0x17bc46544458b52 0x4143fb84b9088a 0xbcc08283cd119a) (w 0x3843fb420f841e 0x20fc46384e914fa 0xa9431042f3820a 0x1a9c52a863b0dda))) (q (q (w 0xdf41e7801d14fa 0x273c51f896518d2 0x322428d87530eae 0x3754276810701ca) (w 0x1fdc2598819078a 0x22fc41f88c702a6 0x232a152c105089e 0xb46206810505a2)) (q (w 0xb42222cd6102a1 0x83c5b0886f0bee 0x83e20682a50fa6 0x44c40c84b31745) (w 0x229404b81510206 0xa9608280b9003a 0x305c15d81950b01 0x183c0a889f704e2)))) (q (q (q (w 0x17e44b682a51ac2 0x2294331820f1182 0x41422780b9003a 0x3941e9810e841f) (w 0x23342ec8c891632 0x100c46a81d909d6 0x281c25a812d0b2a 0xe2416b87f702b6)) (q (w 0x23c05882710576 0x5444fb80970126 0x7445288bf107e 0x25b4082844f0172) (w 0x156c40c408f881a 0x2294049c1030226 0x2c62152c105003a 0xbcc201c0e1021e))) (q (q (w 0x273c2088c67079e 0x31cc3a9837d1422 0x109c25a812d0a3e 0x2243e987f702b6) (w 0x7445f883f002e 0xbce03d8105089e 0x13ac1c284030bb1 0xe7c25a88d518e6)) (q (w 0x1f4c04d87f70082 0x22fc41f812d02a6 0x414227801d114a 0x2e40a8807b1182) (w 0xf342f788cc8083 0x13b43fb84b51912 0xbcc02081051032 0x17d446082a502a2)))))))) (q (q (q (q (q (q (q (w 0x106082844f0172 0x23042d981ab1199 0x41400e88a5011e 0x24c02088cb12da) (w 0x106082801d114a 0x82c2fb82d1138d 0x10610788d30082 0x2fa047c1950641)) (q (w 0x2b7413985571ac6 0x24e00e88a512da 0x358c14d852f165d 0x2b740498151023a) (w 0x2e424a896d04e6 0x744528105099a 0x6ae05c81508137 0x44c40c84ed0845))) (q (q (w 0x7445281050356 0x1d440c280788357 0x1a9c5088a370ec6 0x356c03f80430ea6) (w 0x743628d650a3a 0x13b47024185884e 0x1112107c01d09d6 0x2e400e88a50356)) (q (w 0x233410781848357 0x315464a86cf0396 0x1f4c058811d04ee 0x20fc0d5808d1ab2) (w 0x41400e88a5117e 0x26e02088d10136 0x358c2a940b1838e 0x2c41398add165e)))) (q (q (q (w 0x4142668495023a 0x26c460801d114a 0x2c605c804111a2 0x2c44ee809302a1) (w 0x104468809b1182 0xf3420d40418172 0x10742f888568127 0x2c62ac82bc8137)) (q (w 0x47402785f912da 0x2c205cc8c101e2 0x230a058c0f1023a 0x41623480411082) (w 0x32cc65a81791a81 0x234c1628972830b 0x10942fb88cb0fee 0x71c4b685ed119e))) (q (q (w 0x6ae02088c301e6 0xa6e703840113d1 0x282c27084eb1189 0x370418484ad0942) (w 0x52c079896d01e2 0x7445280411186 0xa946588800854b 0x51c19287d30e6a)) (q (w 0xa6c46a818502a6 0x17cc46788cd0356 0x17dc2f685f90a66 0x23246e0853b0526) (w 0x53c0a580f1009e 0x74452879103b6 0x10446180f312da 0x233c29281188357))))) (q (q (q (q (w 0x17b446588cd038e 0x13ac4b685f70be6 0x17dc06d8be68233 0x290c697815113ba) (w 0x229408c88c5024a 0x23444b681ab003a 0x36e46a80411186 0x23142f985ed1b49)) (q (w 0x54440c8103024a 0x17e44da89471182 0x280406d8277132e 0x229402088c312da) (w 0x138a06dc1ab003a 0x16c02c8d2f0cee 0x10842068619085a 0xb1c32d81511b52))) (q (q (w 0x12c13981ab057a 0x230c00e88a5009e 0x214a08cc0db0082 0x23142b784eb0bde) (w 0x18646d4840d0232 0xaf416381510cb6 0x1084025827310de 0x230c02788d501b6)) (q (w 0x6ac00e88a50082 0x10341cf842c81b7 0x54432d86191b52 0x12c13982bd058e) (w 0x104461804f0842 0x36c0d5801d114a 0x17cc1e688cc81b7 0x3341e084e5118a)))) (q (q (q (w 0x5444da896d140a 0x97208cc0db0356 0x23142f9820f1a2e 0x139c3928a6d0ef6) (w 0x232c08c81a30822 0x3343e984270bee 0x26d4502808d04ee 0x25b40a889dd00f6)) (q (w 0x7445281ab01b6 0x34c421284b08233 0x36c0d5c96d079a 0x231408988190206) (w 0x744528119024a 0x2e406d896d05a6 0x10446181191ac2 0x25b205cc01d114a))) (q (q (w 0x230c05c80ad0a6e 0x83c18140db8082 0x36c45f883f0d8a 0x2b44b686cf119a) (w 0x54c3e9812d0172 0x7445280411186 0x2346b987d28233 0x1b3c46680db00f6)) (q (w 0x98446281191032 0x230c05c80ad12da 0x46600e88a50082 0x229408c810502a1) (w 0x2e4056896d003a 0x6aa082c0411186 0x40c06d80b9015a 0x44c40c80411186)))))) (q (q (q (q (q (w 0x22940828125118a 0x2b44b682d3003a 0x10602088c30172 0x24e205cc44f09ad) (w 0x340c23740db8706 0x4661ff83e4820b 0xc120d5cd6916fd 0x115426b41c7864e)) (q (w 0x78c03085dc841f 0xa96194815a84bb 0x102a162c6030589 0x2c3a029c05300c2) (w 0xb4642f899f00f6 0xb4e32b8bbb08d5 0xa3a0f0c25d03c1 0x113c269425d8242))) (q (q (w 0xe16227849c85e7 0x1d7211bc2370c11 0x94c20843e589ee 0x5840b285a484a7) (w 0x100e18e83048803 0x2fd220ec4eb0a35 0x2d3434c4423852e 0x12b4566444583c6)) (q (w 0x12be16f8650892f 0x9ea258c5f71a45 0xc7c58044b3819a 0x13fc276890b11f6) (w 0x242429580328993 0x18dc14a86590992 0x1ff40aa881f0c96 0x132628a8c428067)))) (q (q (q (w 0x242c27f84cf9556 0x277c11d884b0066 0x17f4176822b047e 0x55440f89030416) (w 0xce0ab87d90862 0xb7c42581d30355 0x27645ed8909074e 0x185c27f8c430eaa)) (q (w 0x13a65a28d2306b6 0x2cc278c6370b31 0x13a448582e11212 0x240c2fe835b0582) (w 0x1f643fe8155103e 0x348c30b803302ae 0x310a170cb451122 0x2bdc27f87bf136e))) (q (q (w 0x23ea274c31f1216 0x40c09288e71ab6 0x24241d3882f0bf2 0x13a41ad82c112e6) (w 0x207c3fe87d90862 0x2244019815502ae 0x12c4480890311fe 0xce5a28d23120e)) (q (w 0xca218c5f31a45 0x266a019c43105c2 0x192c14a858f074e 0x13a43ec42e183a6) (w 0xcc18e881f02ae 0xce2188903168a 0x370a18ec17f1815 0x37aa019cb370066))))) (q (q (q (q (w 0x1f2a218cb050a0e 0x2f1c6b48a4d0b9e 0x18d412885848963 0x32c23644e98606) (w 0x2242236c48309b6 0x38740d044838692 0x9bc0bf85e717ae 0x120c019887489b7)) (q (w 0x228453b88988067 0x1194231827a8907 0x147c4eb8c6689eb 0x1d143a84507896a) (w 0x143e70f835a8a17 0x145618a83170d49 0x10aa00ac5f70029 0xcd2295c1970a42))) (q (q (w 0x63c2958323064e 0xcd414b81388a57 0x148209cc197031e 0x113c0494537832e) (w 0x23cc48a838309ee 0x2774482807b0366 0x17cc49e842102a2 0x20ac29b8ae1128a)) (q (w 0x65c09c81f9064a 0x14ac4a48199126a 0x24c0cb842a8127 0x3672049c1970a42) (w 0x7e41148139982e 0x2804049833503fe 0x4e46bb41b3852e 0xb4209cca010126)))) (q (q (q (w 0x97c09c42d1879a 0x24c15e80930366 0xf3429285a68273 0x23cc49a8103127a) (w 0x17e42fb81510be6 0x9641388713012a 0x34bc48a844f1402 0x251421089050272)) (q (w 0x24c15f809315ba 0xbf467b87128273 0x4e415f8a0104e2 0x280431240938126) (w 0x6ce27e858e8273 0x3bc389852108d1 0x24c158809301d2 0x24c077801484bf))) (q (q (w 0x97c532809289fb 0x2dec14e8dce8a57 0xad40c782ff051e 0x13f412f8093124e) (w 0x17dc004852115c2 0x2452147c52b03b6 0x2a2467a805709be 0x704340867b095a)) (q (w 0x149418281ff066a 0x964133893d0bf2 0xa3c15c85f30452 0x2b842fb8945126a) (w 0x3cc2908091120a 0x13f412f809301ba 0x14ac0ed800f0012 0x24e39084e080af))))))) (q (q (q (q (q (q (w 0xd7c1b1859f11bd 0xa3e1dc859084bf 0x3c09388431481 0xd8e1948e44824f) (w 0x354227ec32915b1 0x122466f452b83be 0x14fe69688f88a6f 0x16441b783b91be9)) (q (w 0x156613382730f26 0x239a2adc7891bd9 0x23d447888ef0c9e 0x343c6ae456391d2) (w 0x11bc240867c8b03 0x1cc411445858702 0xe0c1c245919a6e 0x1656077854a870b))) (q (q (w 0x124e68784930c35 0x13142c0848d0291 0x484079832500e2 0x16243d985870b2a) (w 0xac451982730f26 0x10dc1f1414984ce 0x56c031824b015e 0xdcc24484e1029e)) (q (w 0xf413885850242 0x3cc00485ed0ab6 0x1ecc2ca81d70bce 0x10c451987930b12) (w 0x52413982b104ce 0x21f418788768293 0xc3e441887510fe 0xc121f1c3430081)))) (q (q (q (w 0x4842628149040a 0x16540eb80f30b0e 0x28cc3c985890f66 0x52613982b104ce) (w 0x81655383e30dc5 0x10c42f6855b02b5 0x10c6158827304ce 0x1c619280710925)) (q (w 0x2140378611015d 0x1ecc004803d0496 0x19f4038843104ce 0x1e4c2c487b30292) (w 0xac4519826704e6 0xc3a01ec5950242 0x179c536806f87c6 0x2ba42f584a3174e))) (q (q (w 0x3cc06e830506c6 0x1ba038c4ad034a 0xbdc0ef85e90cd2 0x19ec2568a8900e2) (w 0x6940bc85890f82 0x3cc090803d04ba 0x9cc12c8a330bda 0xad415880dd04e2)) (q (w 0xf8a01ec5950012 0x17e4187806f8072 0x3cc12c827301ba 0x1c40378b4e80e3) (w 0x1c62fa85f901e6 0xac41338c590f65 0x17ea0a4c5950242 0x99c138814f0b22))))) (q (q (q (q (w 0x23c01e82b50562 0x14a42ca80090292 0x141a047c0f304e6 0x21d44408877084a) (w 0xf8c43987f11106 0x1c404780f301ba 0x56a0a4c273007a 0x704120879306c6)) (q (w 0x10ac0ffc1ff0f66 0x5240ed80910452 0xac41338273011e 0x16540908009056a) (w 0x131433f407180e2 0xdc42a283770a82 0x1c607982b100e2 0x52646883431105))) (q (q (w 0x21d41028b310bb1 0x14ac44188770483 0xbc2187c0410686 0x77c2f9830f17be) (w 0xf406e827300e2 0x1c62ca812101e6 0x19ac1588a33011d 0x9cc07983df0242)) (q (w 0x29b2047c59500e2 0xc8412e85850b02 0x99c1388a3303e6 0xf400482b50562) (w 0x1774090866b0a52 0x1c413980f307be 0x7fc19841f38b2a 0x320c0478a3303e6)))) (q (q (q (w 0x484038866905ee 0x99c138827301e6 0x1c62ca80090562 0x1562047c48508e1) (w 0x2442fb82290382 0xac413382730f26 0x16540ed803d056a 0x316c047867c807b)) (q (w 0xb742c4879283e7 0xaf43878bc283ff 0x9cc3d982dd03fe 0x22aa0ffc07104ce) (w 0x7445b88a91b56 0x6dc08b8c1c861f 0xcc621484128643 0xdc60dc8a4d1335))) (q (q (w 0xdde1d183a50c09 0xe8e25a80e70935 0x10c647c8e3708f9 0x8ec1ab89ad063a) (w 0x23c4479822b047e 0x11b4299862c886f 0x13c5a3864d105e 0x2e1418f810d17c2)) (q (w 0x12161a080410542 0x11e4474843b0c91 0xcc0e98b8d1a5e 0xb7c02787a3135a) (w 0xc541ad83a70d92 0x2764725865d0612 0x8cc3a98755139e 0x38dc218851d046a)))))) (q (q (q (q (q (w 0x23c421b848511f2 0x7445488ed11d6 0x55440e87d7108a 0x55c54888f30ff6) (w 0xd0402086630542 0x17dc72444318be6 0x55c21888f70596 0x17b41a080410ff6)) (q (w 0x9bc5ae44318bf2 0x9241ab824f0342 0x9be2f585028493 0xd2421bc5eb0145) (w 0xd2443983410082 0x1a047078b7e890b 0x13c1ad89e918de 0x12d425f8d23110a))) (q (q (w 0xc7c3f8887b095a 0x682246c01d10da 0x7dc2928a3f173e 0x18dc5bf887d0ea6) (w 0x31ec18e85f5131a 0xc7c43f81a51102 0x124e441801d10da 0xc7c5bf822f0d65)) (q (w 0x8bc2f58e1e845f 0x55c3e6887b0926 0xc7c027835b091a 0x2212117c01d10da) (w 0x21f45e98c650ad2 0x8bc12485f51102 0x1f34027835b0456 0x74436831f02ae)))) (q (q (q (w 0x13c463d422f891a 0x21b418f82491102 0xf4c0cd4249803a 0x13b4099851b0792) (w 0x1dc081812510ee 0x20cc1658249170a 0x1f343f8887910e2 0x21fc0aa881302ae)) (q (w 0x123400e886d063e 0xa841a483410082 0x14bc2208d048337 0x2d1c27385f50f72) (w 0x21b418f819b110a 0xcc073848d003a 0xd0402085f1045e 0x66e1a482a10fe2))) (q (q (w 0x34bc0f0807714c5 0x220c1e286ad0556 0x8bc01980e70336 0x17c4242831f091a) (w 0x21cc3f881551026 0xd24020843110da 0x66e00e82a10682 0x49434d8b970135)) (q (w 0x5441018b2d0052 0x195c54a8d99057a 0x17c463d827100e2 0xb6c0d28b8f0f86) (w 0x12418f81550bea 0x204a04dc01d10da 0x21b408181131baa 0xac4613422f803a))))) (q (q (q (q (w 0x21da124c30304e2 0x21d41248125045e 0x74436804f040a 0x21d4102822e8493) (w 0x21dc6cb80b1045f 0x21b40928121023a 0xa86439809b003a 0x3bc03885f50599)) (q (w 0xc0c1388a9502a2 0x7443682490542 0x926439809b1106 0x90612080dd0a19) (w 0x12c0f7839f02d5 0xf7402780ad1332 0x10444184cd0482 0x7443683290136))) (q (q (w 0xe7c04b816a83df 0x13c05689990096 0x1432120c04107ba 0x21b412083df1712) (w 0x7bc43b809b003a 0x7be00e886d0652 0xbe443b80ad045d 0x26c12481ef024a)) (q (w 0x220c439801d10da 0x1842fa808a8137 0x5440748b891652 0x2b44318ae103f2) (w 0x21b4618831f04e6 0x2fc188408b803a 0x25c4fc8a951712 0x21cc618831f0116)))) (q (q (q (w 0x22e04d801d10da 0x2b7405fc19d0aa5 0x4745978b891456 0x2b404581250242) (w 0x74436809b04e6 0x2fc597408b90e6 0x26e1398add015a 0x14942a881b102c5)) (q (w 0x346c1a885f110fe 0x1045038a2503d2 0x2b2444282db05ae 0xb040dc81870fe2) (w 0x21ac41982bb057e 0x204c44384f710f2 0x11fc31140bf889e 0x259451e80bf04b2))) (q (q (w 0x1d2438086c70eda 0x113c269874f0e96 0x221c27b841f10ea 0x204c04d887d1106) (w 0x4845c48a2b0226 0x40c092811d10ee 0x17d400e886d10d6 0x21dc1028d6e8137)) (q (w 0x74436861707be 0x3cc43a80dd110e 0x50a05fc86b1712 0x2ca40fc80610bea) (w 0x2fc4418ae11862 0x21b407480f31712 0x305a05fc86b003a 0xe24442802d032a))))))))) (q (q (q (q (q (q (q (q (w 0x311c18381f90026 0x25c54a845104e2 0x21b405f8b3b02a2 0x10dc435887b003a) (w 0x21ac439808b0136 0x11f445140138336 0x34bc5ef82811312 0x8ac6e380a1113a)) (q (w 0x22e44d815506b6 0x16ec6218281092d 0x228c6e2889d1416 0xc2464e831f0256) (w 0x9dc13680cd0116 0x55c3e7801d1112 0x25e44d800f02aa 0x2a6204dc28116a9))) (q (q (w 0x7444483e3012e 0xd5403b4097801e 0x1dc2f8809680ef 0x25e1f1801d1112) (w 0xd6c04580a10d79 0x22e007801d1112 0x13fc3b28c55113d 0xc7c18d88a303c6)) (q (w 0x12fc2f8808b0612 0x1fcc00780971142 0x223c03b8155102a 0x1bc0cd801d1112) (w 0x1f3a045c01307c6 0x205427f81570136 0xc7c451826f02aa 0x17c444d83e30612)))) (q (q (q (w 0x29d204bc01d1112 0xa6c3ac88a10d5e 0x9ec44c852f1886 0xc0c2fa889d1c3e) (w 0xd2c449409b8bd6 0x26a05fc4e709da 0x222403b87cf112e 0x133a04dc3e3003a)) (q (w 0x9bc0ab87cf0502 0xd6c115809b1146 0x55c2f8889b012e 0x2fc59d80f700ee) (w 0xf8c0aa88151072 0x223c045801d1112 0x22e0cd801300de 0x17c404b88db06b5))) (q (q (w 0x222403b808b0012 0x66c1f1888f003a 0x2242045c01300de 0x11042b58abf15f6) (w 0x26e435784d30c16 0x1d4c3ac83d30792 0xa041188c431a62 0x17ac2fa889d1132)) (q (w 0x20dc44a85f11136 0x13b400b81570f9e 0x224c1f18155102a 0x40c64781250296) (w 0x1bc444888f0116 0x1be0cd801d0026 0x22e037819b1bb1 0x211a04bc5f900dd))))) (q (q (q (q (w 0x26e04a8227182e 0xd442698c9b0a69 0x104380874d0406 0x1e843cf822b135a) (w 0x158c0338d771a6a 0xbf413382f9089e 0x2b7415f88f504b2 0x44c4748847032e)) (q (w 0x5440818125023a 0x17dc31282c10136 0x108447388ed0be6 0x22c037801d1152) (w 0x22a40378a01012e 0x52033c01d012e 0x4842f6830700e2 0x211c00e88a903b6))) (q (q (w 0x22c03380ef01d2 0xd12033c09700de 0xaf415d8365031e 0x22e3268c7a80df) (w 0x272204bc6591c35 0x2cfc2578cd30772 0x17bc3e1409b84d6 0xeac13382d5035e)) (q (w 0x65c10a8352817f 0x1bc03882b9031e 0x1be16d8a3306ca 0x334c07bc0710579) (w 0xcfc4f7414385b6 0x2b840fc837102c7 0x66e14b81b904e6 0x6be4c5813d02d1)))) (q (q (q (w 0xaec15f819b1861 0x494130419b84e6 0x7be0bf8d5483d3 0x54207bc0f70571) (w 0x89e04a821581de 0xb7407b422f824a 0x5420c9c1930483 0x58c4cd413d827a)) (q (w 0x92609084d482c7 0x274a130c5ed09b5 0x376c033426d97fa 0x3b600580ec84df) (w 0x19a0d7c05d035d 0x106c03342819ab6 0xaae63980668543 0x137a16ac00b0621))) (q (q (w 0x49433543119442 0xd2e00785968637 0x11aa0d1c1a300cd 0x17b400a4105820a) (w 0x67e0cf8066802b 0x19a1a9cd6500cd 0x292403343559b22 0xe7e6d580668713)) (q (w 0x21421b5c57f06d5 0x5fc25843b986de 0xf266168066878b 0xd3a1e9c98100cd) (w 0x18cc274434f8242 0x6001800087bf 0xb82001c67105a5 0x128c5af42d383ba)))))) (q (q (q (q (q (w 0x17d416e82bd0aca 0xb2170c583032a 0x1dc4b6402d8cc6 0xb5e16b8bec80ef) (w 0xb1a13ec12904f9 0x1400042c7823a 0xe32680028003 0x8a2002c5830a5d)) (q (w 0x18c220dc0950322 0xc7c1818a9b08da 0x4a60948468883f 0x10c627f84bf0ec9) (w 0x150c494803b0d29 0x94c13a44378a8a 0xc7c4f283ae84a7 0x12416d832084eb))) (q (q (w 0x10cc2ed432182f6 0xebe02482db0b06 0x339c72783470571 0xae602482db0cc6) (w 0xaf2190c3af0641 0x394c12a44518536 0x12416d83af0a5e 0x14bc12a818f08a2)) (q (w 0x115c2f982b9075e 0x12416d866319ce 0x5ec2fb82d6875f 0x110c45a42d78092) (w 0x2e3c18c82b88887 0xae219cc0490672 0x6a216bc45705ae 0xebc02482db170a)))) (q (q (q (w 0x12416d83ab170a 0x12416d82d68757 0x6a60d483ab0642 0x6dc3318ce704b9) (w 0x1241d582db01ee 0xe451542d78352 0x383464f819d05ae 0x198c673821d017e)) (q (w 0x12416d80f7036e 0xb5e0d4831f0756 0x2b0c29584dd0231 0x80c5b782d70bf6) (w 0x383415c8bdf1316 0xc7c0db821d017e 0x10341d581a901ee 0xb6c3318ce700ce))) (q (q (w 0x46617880bf8092 0xa3c33d41a98be6 0x39ac12a829505c6 0x4642fb80bf05b6) (w 0x956024814319a6 0x6a469a8d39171d 0xb6c3318ce70c32 0x17dc12a809b0286)) (q (w 0x3141c380490232 0x12416d8cd3057a 0x1d4c50882528287 0x2b020d4cb59084a) (w 0x35d2129c04905b6 0x1c7441e8715084a 0xd9412989bf0e26 0x19c04d82b9065a))))) (q (q (q (q (w 0x63c05f804905b6 0x17dc2978143032e 0x19945ba409b8232 0x4642fb809b16f6) (w 0x12416d80bf0286 0x2dd204dc1190be6 0xaec15e82990f32 0xb6c033840d01e6)) (q (w 0x50e04d80090092 0x39c445a850b1165 0x742f988ad1156 0x262401c8a910146) (w 0x103405f814302aa 0x39c4187425380ce 0x27fc06e801d1166 0x103405f80390146))) (q (q (w 0x50c04d812300ce 0xd5c19c414384a6 0x76c01e818f05fe 0xb6c07b80bf1402) (w 0xf604d81210092 0x39a45bd8b290bf5 0x3dc5ba8121007a 0xb6c033840d0286)) (q (w 0x55c04d80bf0092 0xf42fb8118807b 0x178c3e18614807b 0xb6c1b683b70bd2) (w 0x26e024803d034a 0x2782037c06f0091 0x30fc33d809b0916 0x7fc15d806f06d6)))) (q (q (q (w 0x3dc08880250bce 0x69416d866319ce 0xa1a024c03d0092 0xe601e80490072) (w 0xf63fa82cf1175 0x12623382770c69 0x14fc037c95f1235 0x1a7204dc8f91292)) (q (w 0x81c3d940bf8036 0x4465068b4715ce 0x46634d8a9d06b5 0x50e5a3820715cd) (w 0x7fe03c872b0829 0x2464129c2cb16a5 0x205c18988bc84ab 0xa1417a42878616))) (q (q (w 0x104c3918a26850b 0x22640738802851f 0x1f4214acbef0932 0x275c5f742b982a6) (w 0x11dc0f342d79796 0xf041e683f483cf 0xb8e3268af285b7 0x10a411b42f18282)) (q (w 0xbd6554803a846f 0x41c0f5820d039d 0x168c555801b0216 0x28dc3578d3b180e) (w 0x1d4c3ac8a111372 0x1f9454885bb16b2 0xf3427f840d0faa 0x73c5088d80839f))))))) (q (q (q (q (q (q (w 0x2a445ac80870ea6 0x21e27f840d0fca 0x21c01c85ed0831 0x2c242918af4810f) (w 0x11042278a370fce 0x1f9434f8b830f6e 0x1f3421087d90bda 0x741f18a930fa2)) (q (w 0x1f4c18984f7079a 0xfdc2cf41cf810e 0xa5c0a041eb87de 0x2d1c4f482e31516) (w 0x22d429288b28283 0xa5e2e5889a841b 0xb8e65982070b6d 0x37ea0a0c1430281))) (q (q (w 0xc6464641438632 0x1ecc08b8be085ff 0x45e326841f05fe 0x10c22784550715) (w 0x103c60384d10036 0xf3450889b91b02 0xc2e20680668087 0xa0c05ac0b502b1)) (q (w 0xc860058dca861f 0x2cbc06580c70335 0x2a5a065c27315ea 0x2ec2063c0c70186) (w 0x1aa4388873308b2 0xce658b84d10176 0xdae07480ef0e29 0xc121c3c63716c5)))) (q (q (q (w 0x138465e83bd0e42 0x1c84318438b88c6 0x13042ae43ab98a6 0x1bdc442436f86de) (w 0x4846068c48875f 0x2b740778b89035e 0xede4c7827307c6 0x72c14e8c610efd)) (q (w 0x1740908ae11892 0x17603383cd04e6 0x174515811d10b5 0x14b443f83b7033a) (w 0x204c4c7888309ee 0xf8c34285230bee 0x2b4065405d8aee 0xf8c4c7888304e6))) (q (q (w 0x15dc02e85f7076f 0x2e0c440405d899a 0x113c2f785e910fe 0x289440984f710ea) (w 0x1a1402e85f70082 0xd4a02ec06707c6 0x2df41f1881309ee 0x261403d8da90f9a)) (q (w 0x3cc02582bd033a 0x17dc4c7805d009e 0x226a02ec57707c6 0x2a4c2f984eb0d8a) (w 0xd4e41b888d02a6 0xd04033801d12da 0xfbe02e812d0082 0x38407283cf021d))))) (q (q (q (q (w 0x113c2ec8c891632 0x1e04102836681cb 0x2b40e5852300f2 0x185c1868ae1076e) (w 0x44c0208067099a 0xd9e1f1887f131e 0x21d422782051911 0xfd603383cd07c6)) (q (w 0x54c03d81a30f99 0xd9c44183f51332 0x19c2f7887f079a 0x17dc4c7811307c6) (w 0x220c10280e486cf 0x4b4033801d0336 0x44c3f8883310e2 0xfd61f18875131e))) (q (q (w 0x13ac1f7836700b9 0xd9e2f988b480bb 0x54c3e884eb0d8a 0x229c41d812d00ce) (w 0x173428e43ef803a 0xfde03384eb084e 0x27fc18380710599 0xb36089800903b6)) (q (w 0x1f54072c4b501c9 0xfdc3f387c50f92 0xfde2758067003a 0x13ac1fb81a9166d) (w 0x1ec0a98421025a 0x44c0cd85f302a2 0x19c266805d07de 0xf342758cd482a7)))) (q (q (q (w 0x32c1c1871d0e16 0x3bc5768d070be6 0x19c0a980dd01d2 0x1741f782cd0842) (w 0x3943854153899a 0x57437e80cb09d6 0x3bc576892b1a0e 0x19c00e84cd01d2)) (q (w 0xfde58183068353 0xd04033801d06a5 0x24da1a9c12d0082 0x6a427580e50336) (w 0x23744808067003a 0x54c401805d10aa 0x44c1a98421059a 0x54e02e812d07de))) (q (q (w 0x6a61508ddd18d9 0x13dc5c185ed00ad 0xa8603380410626 0x1dec55688250359) (w 0x1c1c39287270eea 0x1ec25b84b9082a 0x13cc292815105a2 0xe0c22781a909de)) (q (w 0x36ca0d6c067079a 0x3352166c2bf032e 0x113c15043538706 0x17cc065871d0e16) (w 0x10842668aed1a0e 0x19e2150c0ef01d2 0x4842158307056a 0xfbe077809103b6)))))) (q (q (q (q (q (w 0x1a141f782a106d5 0x1d3426842a182a6 0x193c22783cd0f3e 0x1c244d7870b0e3a) (w 0x5421b5c25904e2 0x312452682b70442 0x66c2f9836b060e 0xb3215bc42100ce)) (q (w 0x36cc56e85f306d6 0x54c02e8067056e 0x13dc15086850842 0x1bfc2278766856f) (w 0x2b6c1a88903127e 0x17b415e80570582 0xb3417e82290456 0x19c20684cd0206))) (q (q (w 0x10418984f70842 0x2542f9819715ba 0x54434282a1056e 0xade15082b7012a) (w 0x206c41181ad0fd9 0x66c41685f31052 0xdae4138421103e 0x188c02286410169)) (q (w 0x105403c849d0c3a 0x1ca454289cd147a 0x149426b874b0e92 0x20b4414844f079a) (w 0x5c0cb8add0be6 0xe0c1b581030492 0x209c407881b103e 0x10841508a01056e)))) (q (q (q (w 0x1041a08067003a 0x19a05ac15300ba 0x1ac020831307e6 0x1cf427b85f31136) (w 0x54c0208341016a 0x17b41f988b680d7 0x133400e83bf00ce 0x54c342806b050e)) (q (w 0x191c0b840b58082 0x54e2b5856d0e1a 0x1ac00e80b506cd 0x4d407c849c80d7) (w 0x1d3c3a486c7139a 0x2d62278a1909a6 0x11042278c7510e9 0x21fa07cc067081a))) (q (q (w 0x21d419e8a610a56 0x28bc515856f02f2 0x186412c8267030e 0x3e415d82bd05aa) (w 0x19c20684cd02a2 0x263c1f1887d12da 0x33a434640f98c2e 0x1cec43f89d903be)) (q (w 0x6a424e83c1079a 0x2e2443a8383089e 0x25b403380dd07ba 0x104512898f10fa) (w 0xf8c40984f70d0a 0x17430b853100d6 0x164171852a826b 0x8b436d8330850f))))) (q (q (q (q (w 0x2243e685e71102 0xf0443f82871456 0xe0c22781a9035a 0x155c160804f10ea) (w 0xb540a880f900f6 0x19c30b8531026a 0x263c02e887d12da 0x1a14512887110f2)) (q (w 0x204c02087f109ee 0x10fa07cc06b07c6 0x2b840cd852f03be 0xf8c4b68883076e) (w 0x133407c8135931e 0x37e207cc06b00ba 0xf940c388750ed2 0xc3456e8523015a))) (q (q (w 0x19c2668883076e 0x2894409805d10fa 0x4845c481030082 0x25b4342898f01f2) (w 0x2d20d4c3e300d6 0x2c205ac0670706 0x6a405a8875009e 0x40c08e81211456)) (q (w 0x289427b87f101f2 0x25b402086851026 0x263c02e83e310fa 0x7c4cc40b180d6) (w 0x21d407980ed0ade 0xf8c4b68067081a 0x7e09a8617131e 0x10d41848071075d)))) (q (q (q (w 0xf344ec887f17d6 0x2e2424e83530e76 0x21f41c1896d01ba 0x7c227806707c6) (w 0x263c0588113026a 0x13ac266805d00d6 0x7c24a84eb07ea 0x25b44c780b10226)) (q (w 0x176266805d00d6 0x1ea2035c9b113a5 0x18dc31f889f0a5a 0x29f423a80d50dde) (w 0x226457d8ba3020e 0xe0c25a826f06fa 0x20dc44a8755092a 0xf3c1e188150fe6))) (q (q (w 0x2041fe84130f62 0x14743a98a110692 0x103426681551312 0x19c0ab8419084e) (w 0x2c602e80390d0a 0x16e4032840b1809 0x29d46c180a71142 0x227421e84ad0462)) (q (w 0x17bc2f384a91132 0x19c0408427081a 0xe40198349112e 0x29c0328062816b) (w 0x227404e823103be 0x52c0a780eb01e2 0x2c401980b50bce 0xf041fe841306f6)))))))) (q (q (q (q (w 0x10341a487b10102 0x28443af86bf0a26 0x14743ac86af0ea6 0x19c0ab8419084e) (w 0x1a1426681551312 0x18e02e803900d6 0x294452985c10da1 0xb2c336864515f2)) (q (w 0xb24142868a80cb 0xfb43868a5108f2 0x12b40328885180a 0x1aa40a884a501ba) (w 0xdec1bf84410d4e 0x40c085810700f6 0x301c6c08d3b09a2 0x28c2f3887f079a))) (q (q (w 0x1d7c361875916ee 0x27643a989b91422 0x21c443c887b0eaa 0x21ac3f888131066) (w 0x14743ab896500c6 0x19c0ab8419084e 0xe426681551312 0x140a032c68500ba)) (q (w 0x10c1d28ba10bd2 0x34ec085807f0672 0x21fc1e68c071b02 0x1abc3a989b91422) (w 0x204c41988710eb2 0x55c20c84270a3a 0x13340aa898900ce 0xcc032887d0d0a)))) (q (q (w 0x17bc031805d0072 0x18c019806510fa 0x2df2032c05d0072 0x2bec03686d10b82) (w 0x21f42268d310216 0xe8c5c6838306fa 0x1fc4409806504de 0x18c43588791066)) (q (w 0x1d4c3ac8a11139e 0x262420c84270a3a 0x1a14266815502ae 0x18e02e803900ce) (w 0x19625a80e70f71 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,5132066197918740406717715165331656),(2,1121524965713928361),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,11677581358),(10,136351724200070),(14,59),(15,8486484164189954981974),(18,68915671629080378624761991),(22,126456119214201),(25,14362787926),(27,116010826260627),(28,1581239),(29,1094496220117393614),(30,1116994966531817529),(31,495235863741076722881387413639),(32,1572928),(33,562165579976300144974562315531499812175906),(36,1094498968694907027),(37,968376736571383955),(38,124824321182498850242396171),(39,1761465),(40,986406528176316550),(41,8707854109071897878667),(43,1080966727188471920),(46,12885925979),(49,11677966427),(50,414378999977271321),(51,78),(53,12483739822),(55,9298212975317508284491),(56,1121499123834839191),(58,1139544862318100657),(59,842274847359090842),(60,13355924648408021327914),(67,477888381105830866381948821520),(69,76473745663680669208248497),(71,1103514964244193426),(73,9150688562879261024410),(75,9335174029561348759733),(77,827020117424760862824603811854),(79,1099011915244781735),(80,1053939631262097546),(81,1135039060446134318),(82,386607293668238145668766643469147292467217),(85,25942769225118331704216396750799578304220217090054),(86,14429905074),(89,626472622282310626644432740534),(92,12765664862997775466522),(95,117570655692437422308712458),(99,1058466322848080019),(101,8966135553199758074039),(103,69521389070625237620080840),(108,73146948904731627220058258),(109,9150620954450769600583),(114,19109518646423085828069890964473479193),(122,1121528812863496361),(123,1121499123901980838),(130,1089988771796639886),(132,828762948495360138),(134,626472924439766858985140256943),(135,163425615864559321056148537350),(136,626472924476817994562544238760),(139,344407132474578344959339436282059079123114),(140,911200341589567198147782778960),(147,8634062628076712738963),(148,986391134678147211),(149,1121529364297031849),(152,82209907568657337390530567),(153,409875949568630810),(154,8486484164189954982002),(155,1002755310541218761608228102150),(156,842274297670394006),(157,1540347076876484630),(158,846779544618819726),(160,1139547611231650008),(161,1094480824873951386),(162,981902926401323098),(164,133053793288306),(169,4549901937576752113299368082287969705744760866),(172,1338782651207984607975840436797446),(174,80273610948643),(177,8965928365623847772328),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,41874576557865098696580131602163679366),(196,15436898479),(197,10846928735012546469894),(198,10847144912192706764806),(201,1121499123834757255),(205,1094477526070411414),(207,4169292949821113638926),(208,8633923006042299809964),(209,50582501072910),(210,139104932995265),(213,8929070911222122463402),(215,8965964399369407094918),(217,626472622208523650349258973356),(227,1139513521673158810),(231,43525941674080270886871056),(232,10994736881380318609451),(234,131954281660528),(240,73148646149317538956542123),(241,1053937981860438154),(242,1053944578930204810),(243,73450729886136926427529366),(244,986406528444940463),(245,1630361895557537869),(246,247606446115881703097323814922),(247,9335142475223409205418),(248,8486321986767700803623),(249,9187568539678109270162),(250,129359047465727611898249228),(253,842274297670394003),(255,264948790447315183715521740814),(256,9335137998014611202235),(258,117660630499417),(260,579393721486876025016562384936),(262,8634112156672665083962),(263,12765664862996902658067),(264,8080619773467974385802),(266,100615649869959),(267,869298643609649198),(269,101167352037531),(271,842274297670393994),(275,100617059254407),(278,1080959577744744497),(279,986391135013691527),(283,13577312604387052888081),(284,1094492919300546707),(288,1121499123834757286),(292,102814740168732),(293,8892357563211104788625),(294,9335147005211651268781),(296,133605830647955),(297,4464621029225755238425),(298,614084150112145694543290228761),(299,842269349062525062),(302,9335079424828693086347),(303,199027308986435),(304,133606837543093),(305,9150454358654328373421),(306,6715263404610951700495),(310,9334903783343110029358),(314,9334921798841533825192),(316,8633895931661332865078),(317,1089971177462849682),(318,8929210537654111821963),(320,481935189854076945),(324,563013731203350588),(325,508963938403745840),(326,129204830994486),(327,299615645461855750389538013198),(330,103371643899028217363316815),(331,8634112154473641828406),(332,8486470663288824971398),(333,626472924476817994562208727191),(338,1139516271526109328),(339,128654538260535),(341,48383209381902),(348,102265117949968),(354,136352328237113),(355,8929192508411927126171),(358,6899906540167461298326),(360,371416772350995155627658633295),(361,42041744304102182934816051328898687147),(362,8486344547653704138899),(363,4169428079804328591439),(364,15052993573043099418649),(365,73148719715562470901407819),(368,1121523315976364201),(370,136352328261814),(372,136351858475181),(375,1914160141344309296),(376,76473745663674070930456748),(377,12765664863547799822362),(378,8966113033551817031834),(383,1094480824873951402),(389,207),(390,133602676686913),(391,2373205349243847972272472986828806),(392,1053963273782313099),(397,8929282597998741119115),(398,9335174029561348718773),(400,8929061901823173116039),(405,73148720008353628869181578),(406,869295894897729693),(407,4908912641489139218137072927146134),(409,1139514620849135674),(410,1080962878159519856),(411,74960337634145321691955320),(413,9298028311794029068460),(415,124806650757288),(418,8412557571359201657000),(419,1026919682631073959),(421,8634062628076712550547),(423,73148092607368896418242694),(426,463919145969909782),(433,139100771664029),(434,869297544769167533),(439,9187573049875075080398),(440,68915671633577930871070874),(443,1657386792527667271),(448,1135041812513841332),(450,103367400792108542871592982),(451,1711502556964544572),(452,36574175471422336863240214),(453,5030639288877096410457339300364434),(454,8966104026902922125513),(455,601708682971479263127449272524),(457,8929151952371149840465),(458,1117010367815032890),(461,8855486620552029077654),(462,121510666248348),(463,508963388647989270),(464,9150404784419448447030),(467,1121502422705234089),(469,614091709883496945490031198354),(470,1094495120404390089),(472,1094502817254269082),(474,1139544311555645621),(476,1035949424760234190),(478,1099011914909573335),(479,8043618171438351753274),(482,9335137971623983227054),(483,1094495120471548039),(484,3948044634571011342365),(485,100061531529270),(489,284758551601751306392154980378),(490,12175328519691929477130),(491,8670987648569556943002),(493,8928872712701510950961),(495,73450582465323217091780786),(497,1572911),(500,7121285486749288890523),(504,1504253408134668358),(507,56523849896095908864639110),(508,1058466323049701515),(509,126941195970631135958482956),(510,827014676003959742973000204302),(512,199018785882147),(513,869297543829495962),(514,1139516821147631786),(516,68916852234211894783967389),(523,864787346192810134),(524,100067236249616),(525,792729753094529159),(526,193522435842136),(528,118210050842799),(529,136904768463029),(533,6936818045462168944774),(534,62266284428242797739458694),(535,309519165923766788373600247825),(536,4612231017208245100569),(537,1139547611231748280),(538,129205167079563),(539,9335083945472898482290),(540,9150454359204419666040),(541,34760011924705551545983001),(542,131955422773392),(543,100616790794378),(545,1052319762415772496972126568496),(546,70730056473670155645575322),(547,968389380350853254),(555,1139516820946280621),(557,194620672491619),(560,508955141706661902),(564,842270998598467723),(566,121510397894811),(571,1094477526137757831),(577,931005871429744064899861381174),(579,846820508149126327687409426454),(599,1121529913448865973),(601,1089987120515678387),(611,16644776150),(612,202867479379985),(620,9335174031210683580598),(634,8080642294215360282803),(637,119852807954519),(638,139100771729565),(640,75264044954698759892730040),(641,131953610571888),(643,4243161012353412309014),(645,264950301641537241042660229199),(647,72542670466868099532832912),(649,138553297944732),(650,117270416639030957860732957),(656,1080966725309087856),(659,963152110539021030930667094022),(660,16242262243),(661,129205234262155),(663,15705358563),(664,16242229475),(665,1859759),(667,76473561097148644541825180),(669,8929066404873044705419),(670,8412710711340798935190),(676,842274847292006575),(677,842273747645841542),(695,599232500292500697545736077446),(696,1139547611231781052),(697,842257802512646278),(701,13282196222757367775272),(702,414375151485403150),(710,9150666052579047956630),(711,626472622208523650349258932396),(713,8966085996559346057350),(717,8929061902373466005673),(724,12322888959833724805134),(744,74960485199096212155089038),(745,1116995522328051832),(750,8929210537655118815371),(751,1135039063399415980),(752,1080994218401956012),(754,1094495670428688586),(771,968374536943911051),(774,810742502202146832),(780,101167351849095),(798,69521352181640139468365958),(801,864788446979661980),(804,13724918087124272185396),(805,9335151511563211866284),(807,111829881547431942942285874),(815,9298262528113656627335),(816,1135043461982617780),(827,121508921319568),(841,555387347823282905212107462991795080863752),(846,14351864145614343323654),(847,114852565058373786924490781),(848,14499438098204019736582),(849,14647012050793696149510),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,119858982666330),(855,3481969),(856,84628054252211733247762454),(857,626472622208523650349258932401),(859,14499591230488700059682),(861,626471413208682846405227020459),(863,3547409),(864,14647165183078376472610),(865,3547417),(866,2170445636063934524398860685770769),(867,3547421),(869,219906620964910),(870,14499591248083033849922),(871,1058448728716075162),(874,3186983),(876,487301465229079083184048208329127470645254),(879,25577393810344079191474197003519500690074068238353),(880,3350827),(882,3547439),(884,136904567161014),(885,1859791),(888,3547447),(889,1040432681274720431),(892,3187043),(896,3547457),(897,126456723587174),(898,2028448957264014187361744988487686),(900,1035908187906162790),(901,1089951383434608754),(902,15052993570294320398402),(903,69823878640316744065187990),(908,1116972981198831736),(910,1053922586415644778),(911,136355885244595),(912,136355885326525),(916,3481935),(919,856730678146176996341057290266),(922,864791196094267560),(923,940906974040123966614305194044),(924,837769598330044584),(928,3514711),(931,3416411),(949,106115422896285),(950,3481959),(956,837769597994287247),(963,599233709255209296722970951818),(966,562165413741641321675455296180960576946210),(968,118209513709706),(971,3948017612972643180561),(973,16174809274),(986,119859653820506),(989,1139544861982597307),(1006,309520072839559989372977274906),(1007,100954161428869262558674958),(1015,80273610948632),(1029,1121521114201645228),(1032,1080983771161509969),(1050,3394597274163891191830),(1052,819735405792378934),(1054,837749804301860922),(1059,927821796849270862),(1060,1067448780742549642),(1072,133605831188693),(1073,1139513522210095258),(1076,1135006073687965820),(1132,58657297095320941465881648524662882392),(1150,1094495120404078731),(1169,1053941280395296874),(1173,100615448510488),(1187,968376735967191175),(1192,1094495120471548102),(1197,6899884020518647644294),(1198,3383655),(1201,1585403424384073820),(1202,3449209),(1204,981886983817895994),(1206,12886393006),(1207,1657386792527921231),(1208,544999332760977464),(1210,544999332492476472),(1211,13872496542763753201752),(1213,299615645461891774238419107865),(1214,819750795531894807),(1220,138553096110173),(1225,12483674177),(1227,1094477525801844870),(1228,118209782169742),(1229,1026919682631098536),(1236,139104596893867),(1239,963850593868234838),(1241,9297816617319285096494),(1242,105565331275919),(1243,3514721),(1244,3383643),(1247,1134987379708313724),(1253,16980418780),(1254,3449175),(1255,3383639),(1258,1116992769119412278),(1259,2892119),(1260,3416445),(1265,14315123807345938333762),(1266,16980418748),(1267,138551351492732),(1268,1139547611231617208),(1272,1139516821147631770),(1274,120409073827982),(1278,102814740168794),(1279,96217603424395),(1280,102816082477195),(1281,508966138500808783),(1283,864790096179986600),(1285,37783101309053563637825553),(1286,1139547611231699122),(1288,3383631),(1291,2842967),(1293,7969961814929763066010),(1294,1139547611231748312),(1301,783706608773414958),(1302,1094495120403906699),(1303,1035923583082487942),(1304,1089970077414260850),(1305,16711983288),(1306,1117010367009726510),(1307,3383659),(1308,8966144560948835467414),(1310,3449203),(1311,3383667),(1312,8634062630277010899082),(1313,986406528444915883),(1314,846779546565034131),(1317,9187523501482879549624),(1318,102816753819802),(1320,3122240455364105195389349438561857214248787978),(1321,16616688715103144019930474951534026758),(1323,1693419988129865753),(1328,284758551601733291994249576486),(1331,9298145413631751454874),(1332,131955757547609),(1334,120960977617083),(1336,10335928343),(1339,13872496541113814548536),(1344,1117027414004408500),(1345,4665484109443757495728421985124487),(1346,3481963),(1351,120409074057386),(1352,131955220938833),(1353,105565331259408),(1355,1058466323049865370),(1357,1139544860908855483),(1363,12886327320),(1364,1094495120404332698),(1365,13577366650333239574576),(1367,118211594215559),(1368,1099011913835569335),(1371,136352328261805),(1372,120410617782426),(1374,1666447868389384290),(1375,968389382498336903),(1377,1090000867967975594),(1378,9298280542513307254996),(1380,113643639274792352479641625),(1381,128657222615129),(1382,874060931337305936670510252112),(1383,120410617757883),(1387,8486326530506415587462),(1390,1094477526070509718),(1391,136905573728361),(1392,1094477526070542490),(1393,869297544030929050),(1396,9039899997201130422428),(1397,1094495120471548054),(1398,124806851911818),(1399,1094498968963555482),(1401,136905573990569),(1408,120409141239986),(1411,4169378540207890579470),(1412,13356005721448725102666),(1414,396364601333694486),(1416,9298276039463033012434),(1417,134702725243050),(1420,414381199403401242),(1421,1099011914909311159),(1423,1589814654229102662),(1424,396360752975921222),(1427,1040450275608510671),(1428,8966176068551893532811),(1433,102816485294234),(1436,508966137426739217),(1440,117658213883932),(1441,12987642871351694966928),(1442,14362820694),(1443,1139547611231649980),(1445,118761685926023),(1446,1053937981860438159),(1448,1589839395187032124),(1449,4464621029225755246617),(1452,193521630543951),(1453,788223404620783751),(1454,810743601982406702),(1461,9335174031210683621558),(1462,133603012305043),(1463,1139540462862344379),(1464,950361788171845811),(1467,12322888955985366491143),(1468,57491443542417847953778846112267059206),(1471,8929070911221921120426),(1472,26599578134329822517215302),(1474,1139516821147680944),(1475,1950094376806318128),(1476,824254399454986286),(1482,284758853980834210783664201807),(1484,120960977551547),(1486,2535581007851665260734022372622370),(1488,13577366650333239771215),(1489,409875950105501722),(1491,1089998668676251814),(1493,104580053358429769665429575),(1494,1139547610761617589),(1498,4169446095852172599366),(1499,14020088509751939129436),(1504,9298194954321929101383),(1509,193521630511183),(1510,136354006204621),(1511,1117010919316668566),(1513,76473745663680668939780273),(1514,16175120611),(1515,1974499),(1519,1139516821147566234),(1520,9335174003719671251113),(1523,1089975025887764626),(1524,8929066404872709161106),(1527,12618036865563303231567),(1528,103369872980071943854538774),(1529,70729097265498520244568235),(1533,1094477526137757862),(1538,1121521666105204940),(1539,12765628834750780792858),(1543,1139547609687875765),(1544,626471715514145429128184512692),(1547,842273746773524627),(1548,1135041812513849533),(1553,103367400792108542938767439),(1560,1094478076094898330),(1561,1914087023150121030),(1562,73450729886136926427529384),(1563,133605831155925),(1565,136904768422005),(1566,5132066196407472442726687203328169),(1568,1139544861915488429),(1569,193521630543889),(1572,76169411027718040785748122),(1574,1026942225639629000),(1576,1121529913046393045),(1578,1094477525197996179),(1579,396360752975921166),(1580,869297544769151130),(1581,1089990971155439762),(1582,1121514518809747640),(1583,84628054112583101765001223),(1585,1589832797848731696),(1586,508963938403483665),(1588,12618090910408166268998),(1591,1139547609419415733),(1598,106115220611121),(1599,563009332955283485),(1600,1058449279075868826),(1604,414381199403401290),(1609,1080994218401956011),(1610,1094478076094660755),(1612,1121529913046163637),(1613,139104060145757),(1614,7121294495598012334134),(1615,103366643761299),(1616,117659959222411),(1617,127005807460406),(1620,1103514961828012178),(1623,972895730300936330),(1627,6899906535768877908119),(1631,101716705116304),(1632,1094498968963571890),(1633,1094498968963571893),(1634,73450582456316567458594962),(1640,73147133372170714242826386),(1643,75264044959202359117283497),(1645,75264598406562216347639958),(1646,12886179857),(1647,9335151499467107565724),(1648,5132053817913626334644123978662043),(1654,1085473625619234989),(1657,1121530462130905270),(1658,134706416558269),(1660,1135039063399170237),(1663,960675626661731354803788120098),(1665,120410684416142),(1666,1139547611231699154),(1667,100615448510550),(1674,1040432681274458250),(1677,85837127803408787347546131),(1680,13577312602188029493265),(1682,126456052432998),(1685,193522435817501),(1687,120409141239978),(1688,409871551522119706),(1690,8412584591307564245127),(1691,68915892971992665942253714),(1693,12322906976431257542726),(1694,837755298839748666),(1695,119859251167322),(1699,990912328639283375),(1703,792729753094504463),(1707,9335169527061367193780),(1711,16644751449),(1718,9335106460720444039306),(1723,833262149740863630),(1726,9298276039463032750258),(1727,15369650290),(1728,12322906976431257542670),(1729,508966137426731025),(1730,8597218685024632193230),(1732,134156727500975),(1733,133048558100567),(1734,139103590629532),(1739,864786795765776518),(1741,950362337122140307),(1745,118209245298823),(1747,846779546028163215),(1748,968374534997680271),(1750,128655746842730),(1754,37783396492987539472703513),(1755,309521584107388850967010287633),(1756,968374534997622918),(1757,968374537145409671),(1758,1139543762806513837),(1759,16711983318),(1764,7121262966551994310710),(1768,8080583716077814079510),(1769,133602945056915),(1770,4243161012903637917722),(1771,6937183316949163745137512682283054),(1775,508966138500841551),(1776,508963938672173104),(1784,1103507265045233832),(1787,1504245711217238030),(1793,1139540461855793340),(1805,9335151511563211907253),(1807,1080963428250927248),(1811,1139543209829400749),(1813,136351924822074),(1815,1139547609419407541),(1822,138552827412569),(1824,126450683027543),(1828,74962256289203563073749048),(1833,76473745663672971284644009),(1840,76473745663680668939780263),(1843,8855504605810728960144),(1848,117660227149882),(1850,7600842265527267221642)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1872382 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22da036c5f300c5 0x17dc459409d8bda 0x22dc212850b014f 0xcc2758e710bda) (w 0x22d401c8063009e 0x174033801d00da 0xc245a88c428163 0xefc0ab835b039e)) (q (w 0x1334196823b102e 0x2c402e806300ce 0x7403688b50b76 0x1ce419d83a6816b) (w 0x108c1ad40ed8072 0x2aac26481ce81f3 0x109407c822b0486 0x205c03688b500ce))) (q (q (w 0x2c405a80ed02aa 0x7402e868500c6 0x742668155077e 0x18c00e809d00ba) (w 0x5541df8dde8163 0x159c2f688b70b76 0x17403384cd0162 0x7403688b500c6)) (q (w 0x205c7158c7e8163 0x741ad81550612 0x22d42dd80b100ba 0x310a05ac01d00da) (w 0x1e544db8155077e 0x90c3e884291556 0x17426680b50456 0x7403688b500c6)))) (q (q (q (w 0x74031809d00ce 0x22dc1c480a6816b 0xe543fa80e70bda 0x2d4160804f0066) (w 0x7444480b11176 0x2c6031805d0072 0xb2401885790d25 0x1b7437086c105b2)) (q (w 0x35438240b58a72 0x3fc080807d01be 0x401885790152 0x37c09b40ed8a72) (w 0x19c10486df033e 0x17240b885c70002 0x42c03e804c81f3 0x37c3538a53079e))) (q (q (w 0x5c407c80d501fa 0x1d4c29c800101da 0x9fc05a81d10d7e 0x201411f823b1246) (w 0x216446f88290fc6 0x1b0c2e3806d1136 0x18242e48de10ebe 0x2aac00e80630416)) (q (w 0x262428e87590d5e 0x2a4411584cd02aa 0x19c20681570bfa 0x13602e86850072) (w 0x116c224856b0411 0x19ec31b861f0c42 0x250437c84af127e 0xa8c16482cb0d4a))))) (q (q (q (q (w 0x37842b3853906b2 0x18242e48753147e 0x9fc40288591136 0x1d643578aab1246) (w 0x13340aa89890a3a 0x55c2fe8a910456 0x1a1401c8067081a 0x17411f806d0476)) (q (w 0x1a044a040b580c6 0x13425684bf01f3 0x1abc5558805016a 0x378428e85670eb2) (w 0x2624036822b06b2 0x17f454884cd02aa 0x1a14033840d02ae 0x13c07c404d80ba))) (q (q (w 0x2d62568acb097e 0x43c0d8831503d9 0x1a3400d80450176 0x100412f85a30c12) (w 0x34ec6c08c0709a2 0x26e451b86af13b2 0x1d4c3ac87551422 0x1b4031820b003a)) (q (w 0x2a4426681551312 0x1a1420681570bfa 0x19c1e6853900ba 0x43e5ac80f98b76) (w 0x1a140aa898900ce 0x2d209bc05d099a 0x1b40338567021e 0x17434281551312)))) (q (q (q (w 0x16ec6ef40b5899a 0x19c26681551312 0x19f2087c05d0d0a 0x8244ec8315070e) (w 0x8d402787551282 0x12fc25d84bd1bbe 0x1f8c5658c431bc2 0x1b4033810f1052)) (q (w 0x1a140aa898902ae 0x2d425684cd00ba 0x147407c810e816b 0x5544c4806d100a) (w 0x55c2fe8a91099a 0x1743428067081a 0x1a740718c5e81f3 0x2ec08580be81c7))) (q (q (w 0x34c45908b071912 0x1fc29340bb80ce 0xe942ba87df0c92 0x14e42fe84790e1a) (w 0x4bc07140bf8f4e 0xf3c05f8ba3020e 0x1a9435580bb0786 0x1a1c18b83150362)) (q (w 0x17f45488c7f1672 0x3e405a8067081a 0x237c42c889b0a72 0x1d4c508875f0d86) (w 0x20a4621875513b2 0x1b409b81570fc6 0x1a1401c81551312 0x4c205dc4cd00ba)))))) (q (q (q (q (q (w 0xea42bd402f805e 0xa2408081530c8a 0x1a9428a82c301a6 0x1a7435386a90ee6) (w 0x2e7205fc5390d42 0xc5407d844b0752 0x346c06880df09a6 0x226c07c80b5020e)) (q (w 0x1b1c36188df10b2 0x310c3a989b90ebe 0x4dc0ab87e31052 0xe40aa898900da) (w 0x2ec266805d0d0a 0xf3c0858d3081c7 0x38c05f40fb80ce 0x237c42c889b016a))) (q (q (w 0xbc2e385c90d86 0x1d7c35f80bb0c02 0x1f8c26689891886 0x4dc41480fb01f2) (w 0x17f4548806d02aa 0x1a14033840d02ae 0x3b205fc05d0072 0x171c30080bf0592)) (q (w 0x1d7c35f86c30176 0x237c41487e31886 0x1b409b889b10b2 0x2a4426681551312) (w 0x19c20681570bfa 0x2d402e86850072 0x34c05240bb81f2 0x37c34e86a50a2a)))) (q (q (q (w 0x24ca000c00114a2 0x346c34e8b770bee 0xb0c352835b0612 0x1b1c50880010582) (w 0x17242e382350d86 0x3ec6f0875f0ea6 0x20a43f18c431406 0x226c42c88df1242)) (q (w 0x3e405a80bb021e 0x10342fe8a91009a 0x55c036806300ce 0x1a1401c81551312) (w 0x24f2000c4cd00ba 0x17b4031404d8bda 0x29c416186b0814b 0x145463f85c30d4a))) (q (q (w 0x41c34e80a5124a 0x301c03d801b0206 0x3ec0268d3b1b02 0x2624036806300ce) (w 0x4266868502aa 0x26e4508875f0d86 0x2d602e841d0ea6 0x1b403380870fc5)) (q (w 0x2272043c05d02ae 0x109c00080b5014a 0x17401c8067010e 0xf345d58d3a814b) (w 0x12d4019804d016b 0x26e45088067095a 0x2ee01c851d0ea6 0x19c0438427014a))))) (q (q (q (q (w 0x13340aa89890002 0x1a1402e806300da 0x59403c8858814b 0x34ec46f40bf82c2) (w 0x2fc05280df86ba 0x14743a98a11146e 0x1b40338087084e 0x17434281551312)) (q (w 0x1b1441440a5899a 0x2fe407881b0f8e 0x1b2c53882c901fd 0x6c0818107000e) (w 0x34ec6c08c0700f6 0xd34026816f00ce 0x2fc07d80310416 0x1d7c361801d02ae))) (q (q (w 0x14743a989b91422 0x5544c48067084e 0x1d4c50880df099a 0x294213851d0176) (w 0x19c00e80bf010e 0x26240ab806d00c6 0x133402e868502aa 0x17b440340078002)) (q (w 0x1e0008063000e 0x3f2026cc630a39 0x10aa02ec6df08f6 0x1cb438083510612) (w 0x24dc48382c10b52 0x227c2fb842103f6 0x1c2c1c9811d0682 0x254048808d11ea)))) (q (q (q (w 0x18e468807b0132 0xd0444f82150855 0x12e41c4406d91a2 0xf6c0314087859e) (w 0x227c21f8151011a 0x23440a483410252 0x245c00e88b9060e 0x282a031c94d0002)) (q (w 0x13fc49f89071b16 0x28c3f386cf1486 0x227c416834902ae 0x245c03180390ed6) (w 0xc1c2fe894d0002 0x7445c83030612 0x63c21f82be80c7 0xd04441889f03b6))) (q (q (w 0xc7c4cd88d107c6 0xc1c0fc806310c6 0x7445c89290606 0x10ac04a806c80c7) (w 0xf8c1a08883113e 0x1b600e88b911a2 0x227c16983491105 0x24a417b806d0072)) (q (w 0x18c00e88b90bfa 0x254048870a80db 0x252c04388088133 0x54407b80dd014b) (w 0x17dc49b80991aee 0x1084138818f120e 0x28c41a08883113e 0xa4c19388d107c6))))))) (q (q (q (q (q (q (w 0x22e4036830517be 0x24da036c063003a 0x17dc06e8071014a 0x9c4483809902a2) (w 0xd04441889f0842 0x7445c88d107c6 0x290c3c340a580c6 0x14ec52080cd17d2)) (q (w 0x227c1a488830be6 0x448b80a50072 0x1034031806d129a 0x600e88b900ce) (w 0xb6c11582ef0eb1 0x13b4698835b1886 0x2a4441687e7122e 0x6ac0aa8157024a))) (q (q (w 0x17f4033840d0072 0x22e417c82fd0206 0x32031c001003a 0x8a435981930c86) (w 0x1c0cb894d0be6 0x245c385809904ce 0x44c0908883113e 0x23441f18341024a)) (q (w 0x32417e82f900c6 0x17f400e88b91252 0x3bc16640638002 0x474441889f0e16) (w 0x23441f183410242 0x18c000801d1172 0x25340ee840480db 0x245c1408007127e)))) (q (q (q (w 0x220c092882d0fce 0x227c1a4815502ae 0x40c031806d0072 0x600e88b90002) (w 0xd24031c5ed1105 0x44a28039113e 0x1b41f1806280db 0xd52000c001128a)) (q (w 0x139c2be406381ce 0x1b627284e10782 0xd142c7818f0481 0x26632583011626) (w 0x2960cb81990059 0x21ba05dc29105d5 0x1ffa064c0390bee 0xea06fc80d000e))) (q (q (w 0x38e2fc8533077a 0x2076cb1f0a31 0xbcc3ff40f99982 0x310c3a981251372) (w 0x40608187c50002 0xe62085c14d1b4d 0x2dbc01585e106da 0xbf412883df02e6)) (q (w 0x5441da8275063e 0x25d406d8b0c821f 0x2a44724810f01ba 0x8a40ed81571abe) (w 0x19340dc81c30216 0xcc32582750c6e 0xc7c2f9835b0582 0x14cc1da85ed0bf2))))) (q (q (q (q (w 0x341206dc0390bee 0x2a6a085cb4708da 0xba2087c46d0c52 0x36c0e98ae30216) (w 0xc7c1ad80390a66 0xbfc32a86ba81b7 0x91411f823b04ea 0x192a06dc31f01b6)) (q (w 0x42e122831f0be6 0x42c094c2191625 0x6ca085c23f04ea 0x4340d581dd0bda) (w 0x36c085835b0072 0x74c0f7410b863e 0x36e01c80db0216 0x2c0ab830b0859))) (q (q (w 0xd6c0eb89f101b2 0xe40f7831f03ee 0x1e5c43540d981b6 0x226c3e7888f1126) (w 0x1ab421d81008217 0xcc08580010a06 0x36c0ab81251522 0x36427381d91b7a)) (q (w 0xe40f781fd16de 0x193413140d98616 0xc7c01c89a903ee 0x2d1c73382628203) (w 0x5e418f803916de 0x42c14082a6821b 0x1064356840d017e 0x14441ff85b700ce)))) (q (q (q (w 0x4fc32986271a5e 0x80c086869709ce 0xe45c28e27048e 0x2b8c08180db05da) (w 0xc7c06c81010602 0x157c2b0803e817f 0x5340a5839d02da 0x5e40ab8d2f0242)) (q (w 0x14bc571813f193e 0x2d1c3268d051882 0xc0408780bf05ce 0x5e406c810115c6) (w 0xfe18f803902fe 0x2dac26c85ad022d 0xe432685710c96 0x69401f831f13ca))) (q (q (w 0x124406080d6817f 0x35e16f829e8183 0x6f40e084890d05 0x35c13a8cdf17c2) (w 0x5541818b010182 0x2b3c29b40c1863e 0x6f40e085af0d06 0x9d45bf84b317c2)) (q (w 0x192c3dd81550072 0x399a06bc1a5063e 0x5ec1488b8502ae 0x6943dd80c101ae) (w 0x35e54b842c8183 0x78c06b839d1495 0x12cc17e800b001e 0x5a206bc48f1952)))))) (q (q (q (q (q (w 0xe742f785f11506 0x10d408e814d0296 0x35c18181a11602 0x7040db81bf02ae) (w 0x9d45bf8be1037a 0xe40aa80c10cb2 0x2fc01f80db063e 0xfc2d581a08183)) (q (w 0x303c5bf8b6f01b6 0xc7c05f80390182 0x32a4007884881af 0x2dbc6078b7f01ae) (w 0xe405f80c11536 0x2fe01f80db063e 0x2dbc60885ab1625 0xd52060c0391536))) (q (q (w 0xaac213808112fa 0x34940ab83830832 0x357c06bc03900ce 0x36c01980bf01b3) (w 0xe465181018072 0x1c7c5678892821b 0x17a40d0864b07fa 0x1d4c508840d0bde)) (q (w 0x28446fb83c10a3e 0xc7c213851f0ea6 0xcc4ea8101007e 0xe44358081017e) (w 0xe43e7810d01b6 0x17a4080410d82ae 0x34bc2f78444821f 0x11145ef4117824a)))) (q (q (q (w 0x4be01f80db0072 0x1ab4409828110fd 0x4bc08184190692 0xc7c08b81550bde) (w 0x40401c803f01b6 0x37c201fc157021a 0x3c05040db8a8a 0x40631a8000801f)) (q (w 0x355a086cdbd0341 0x2fcc20241178c2e 0x22e0458000825f 0x4c65198c051879) (w 0x99209bcc0518dd 0x4fe01c888f1b92 0x24e1de84f50125 0x3284003838b1231))) (q (q (w 0xd04020831f129e 0x22841828c551402 0x10e20a4c53315c2 0x52e4968d350836) (w 0x52c450834111a5 0x2ccc1828149132e 0x2f9a0a4cae1060e 0xc140058149044e)) (q (w 0x24620a6c3370297 0xc7c4a780070422 0x22840a683410082 0x17e438c8271019a) (w 0x5429d414d8296 0xc1c0a4814d0296 0x2360468150802b 0x520a5c0950ba5))))) (q (q (q (q (w 0x2a3a0a5c14b044a 0x1e1a066ca41019a 0x2c445e414d84fa 0x53e00e8d3f0163) (w 0x3e5bf800f04f5 0x4da09fc349027d 0x25c5d6803f0baa 0x209bc2df0306)) (q (w 0x9ac000415388c6 0x59632a800082c3 0x20b7c62f0001 0x18c400041718c5a) (w 0x6664cb80008327 0x20d0c6170a51 0x185c13d41a98c56 0x6b630b84708357))) (q (q (w 0x20d8c64d0001 0x185c23741b388be 0x6f630b8472836f 0x20dfc6290001) (w 0x9dc00041c184e6 0x73e55480008387 0x2a020e8c6170a61 0x185c56241dd8c2e)) (q (w 0x7be577800083db 0x20fbcb110001 0x2ca400041fd861a 0x82656e80008407) (w 0x2108cb6d0001 0x3144000421590c2 0x8ee4a88000846b 0x2120cc350001)))) (q (q (q (w 0xe340004243986e 0x91e6628000848b 0x212fccc30001 0x185c66842639932) (w 0x99e30b853a84cb 0x3062135cce10001 0x185c67a426f8c2e 0x9de66d800084e7)) (q (w 0x213dcc950001 0x3624000427f941a 0xa166be80008503 0x2143c3c70001) (w 0x11dc0004289877a 0xa7e58d80008527 0x2150cbfb0001 0x185c32f42a78ae2))) (q (q (w 0xade30b86b28557 0x216ccab10001 0x23f400042db8866 0xb8e1d8800085bf) (w 0x2173c3ad0001 0xed400042e99472 0xbb630b8ac285d7 0x2177c9e90001)) (q (w 0x2dac00042f397a6 0xc3630b8dd68617 0x2362189c61716fd 0x185c19743158c2e) (w 0x27e04f8000862f 0x2195c6170655 0x3984000432d9ca6 0xcc65168000865f)))))))) (q (q (q (q (q (q (q (w 0x9f219bc6170b35 0x185c163427d8c2e 0x8e611c8000858f 0xd3a19cc6170add) (w 0x185c2ee433b8c2e 0x9461288000867b 0x201dc03b0001 0x934000434d8bca)) (q (w 0xd3e2c98000849b 0xc6a1a8c38f0001 0x185c095431b8c2e 0xd4e30b8ba68257) (w 0x7821b3cae10001 0x185c3c341e18c2e 0xdf6682800086d7 0x21c3ca1d0001))) (q (q (w 0x185c082429b8536 0xe0630b8380820b 0x21c6cc310001 0x185c169426184c2) (w 0x7ce30b81f285a7 0x20b1c1630001 0x6bc000419b8336 0xe3e30b8be8835f)) (q (w 0x23a1c9c61718b5 0xbc4000408f8c2e 0xbd617a800085e3 0x2088c1110001) (w 0x79c00040498092 0x50e0a1800083cf 0x217fc2ff0001 0x185c19043998756)))) (q (q (q (w 0x5060a080008643 0x12ca1d1caeb0001 0xdbc00043ab8c2e 0x32e065800086df) (w 0x21c5c38b0001 0x185c04c43ad9ba6 0x38e07180008133 0x432060c6170181)) (q (w 0x24c000410d8c2e 0x60a480008127 0x3a0a4c6170299 0x2624505400f8c2e) (w 0x248c306833510d2 0xd6c1b28b850612 0x251c0ab82ff009e 0xc020a6cda3024a))) (q (q (w 0x10dc0df8347064e 0x17e429982eb04d6 0x1ed20d9c1b30446 0x5340d989891632) (w 0x17cc2f68103128e 0x88c10e8191032e 0x2abc1c98441095a 0x32bc6d181250016)) (q (w 0x279a014c0090052 0x2620a6c7b5000e 0x301466b409993ca 0x8d4131840b001a) (w 0x7cc51980730bbe 0x17b4299800b06ca 0x17cc00485f907d6 0x251c289815b009e))))) (q (q (q (q (w 0x17b421e8da3024a 0x74c11440738bf2 0x27941d38d3504ea 0x56c09bc31f026e) (w 0xa42f68095128e 0x4a41ad407380e6 0x130433a82ab04de 0x2542f68029026e)) (q (w 0xd641cd867a8253 0x4de2fb85ed047e 0x8a417d804f06b5 0xa40788129026e) (w 0xfa2094cda3012a 0x35fc08082771a6a 0x2d2c0ad812904c6 0x3c44a38da300e6))) (q (q (w 0xeec01540738a66 0xae5e784cb093e 0x3b418a800700dd 0x26241bd80671686) (w 0x120412180b30956 0x2a44256802b0916 0x95448a402b8072 0x134c44987ff1222)) (q (w 0x3b64b187531372 0x2e1404781651a69 0x3b44c480b31396 0x11040058067009e) (w 0x12a41c880cf094e 0x1cc2fb80390056 0x17b42f985f90052 0x3c44a381030a66)))) (q (q (q (w 0x56c6d18125012a 0xbf42e8402b928e 0x1ce15e8dbb0522 0x8f406d864b0299) (w 0xbe417e822916b6 0x534191873481db 0x8a41808b5b047a 0xbac0478bce8203)) (q (w 0x53439a864b1ada 0x722094c00b0012 0x74c17d8129006a 0xb9407681010432) (w 0x17b4299858d00e6 0x368c09285f30bee 0x3c401581570052 0xc2534073812a))) (q (q (w 0x19d45a540038ce2 0x9fc001808f0392 0xd41c8800b0c96 0xc74047800d0956) (w 0xbec0a6864b04fe 0x14cc005821903a6 0x17e42fb85f30bda 0xe6c211800c8007)) (q (w 0x8a41808b5b047a 0x17b46d181250006 0x55c37480290bee 0x3c40158073012a) (w 0x342a4867a8007 0x2d6c11e839b01b6 0x1ba400182fd0452 0xa42fb85ed1b46)))))) (q (q (q (q (q (w 0x254078802b02ae 0x102001c42100e6 0xb4c0cc400d8682 0xc7c4f289f103b6) (w 0xa62f6800317be 0xae13d82570609 0xd644980071145 0xd406f82cb0559)) (q (w 0x61c5a1875f0de2 0x244500822901ba 0xbdc0cc8093002a 0x17dc297828504b2) (w 0x50c01583570bf2 0xa42f980390006 0x99c066407382ae 0x17cc01c8a4304ca))) (q (q (w 0x52c6da809a811f 0x1c4df409380f6 0x54413380eb028a 0x2d0c3a98a110126) (w 0x23c4c4803501be 0xe400185f91522 0x55401485ed0be6 0x2aaa039c07302ae)) (q (w 0x1c48a873718fa 0xb241618cfe8127 0xfb44f18a5106ee 0x12b460284490d3a) (w 0x34ec268810714e2 0x1ec03f807d016a 0x239448d806f0e5e 0x1fac4a488310136)))) (q (q (q (w 0x19c0498867125e 0x13c51980df006a 0x26e4508875f0d86 0x27643ac86af0ea6) (w 0x17cc01c851d0eaa 0x2a440aa808f1312 0x17b4014807302ae 0x244c003894280df)) (q (w 0x17cc047806f01db 0xb0c055406f8052 0xfb44f18a5101aa 0xc242568c050d3a) (w 0x41c0d3837f14e2 0x1fc03e80b51a76 0x21a449d89b30056 0x26c472891b0e5e))) (q (q (w 0x219c49787eb1062 0x1abc4ec80ed0126 0x1b0c3638a111372 0x1d7c3a987590eaa) (w 0x262401a80df0a3a 0x55401c80030416 0x17b401481571522 0x17dc29780490286)) (q (w 0x28cc033806f0be6 0xa6039804f06ca 0x54c3c883d90a01 0xa40f482e9039e) (w 0x17dc1b7804f1466 0xc1a014c06f00e6 0x1a040df858b02c6 0xde46028c5d19e6))))) (q (q (q (q (w 0x17e4014402b9466 0xe40b483128053 0x1c4df8177063e 0x474001812113fa) (w 0x13dc3ee40498052 0x10140b789bf0c6e 0x17b4290825702d6 0x1c742fc88470092)) (q (w 0x48412489fd02da 0x17cc0148103023a 0xd3c39a40298006 0x5d40b981770052) (w 0x12608e81210006 0x17e419c80f30e69 0x5d40248173024a 0x47409081770052))) (q (q (w 0x2902024c5f70006 0x1242b9406f82a6 0x366c22340738006 0x1cc0758151044a) (w 0x20e2039c0490006 0x1a44071407d9b72 0x54c5368147030a 0x99c04880290006)) (q (w 0x76c18283070c0e 0x532001c04900e6 0x1cc30380030052 0x2d4c44e407f8092) (w 0x19c1a087030fe6 0xa6c00082c50082 0x10dc29980111aee 0x99c01485f90bee)))) (q (q (q (w 0x2442f680031666 0x1fc19386071402 0x12403981db060a 0x368c4ff81668003) (w 0x221c00388768007 0x7405888ac8093 0x1cfc2ff8c3280e7 0xf345f783831702)) (q (w 0x1094590407f972a 0x22d45da88b6811f 0x145a049c01d00ce 0x387a04dc489179a) (w 0x1b427a871f00ea 0x27c43e784270102 0x25b418f8b8502ae 0x4027812510d6))) (q (q (w 0x1224265839d00ce 0x7c4109409b8136 0xa2c20981cb0bde 0xc4c44e8a910216) (w 0x6940ab822b027e 0x21ac4b68b85063e 0x14145d68001009e 0x103444b8c05080e)) (q (w 0x1b9400e888900ce 0x146c3a98a110ebe 0x1342055c4ad09ce 0x224c22785f304f2) (w 0x2fc2058c4e700ce 0x2c4092841701ba 0x2ac019803f12da 0x146c3a989cf1372))))))) (q (q (q (q (q (q (w 0x7444484ad09ce 0x4141128a8e8157 0x2c653684810756 0x226c44c829700fd) (w 0x17b42f9889d0bee 0x224c2278067095a 0xcc01f896d0162 0x1f3a03fc01d1112)) (q (w 0x55c2dc889d1b06 0x21ac4b68b6f034a 0x2ac607807f0002 0x1fe00e8889095a) (w 0x8c4690854d0425 0x179c2f7889d1132 0x284435784270826 0x72c03d8b4d0dca))) (q (q (w 0x1d7c3a987590f9e 0x34ac0ab826502a2 0x25b462c84650942 0x40278ab910d6) (w 0x19c2568897180a 0x2ae00e8889024a 0x6dc082833d1ce9 0x68c03683c10902)) (q (w 0x1f3c213808109fe 0x1034435896d02ae 0x74444812500ce 0x2d611280cc8163) (w 0x29041b58481020a 0x2c4071c5f304ce 0xd445181250156 0x74444881500fe)))) (q (q (q (w 0x38a03fc067081a 0x387c0ee40ab824a 0xff454d8b850402 0xf045cc8893006a) (w 0x147c3a98a110822 0x55c3e784270102 0x12b4435896d009e 0x19c206801d1112)) (q (w 0x1fc263809b0002 0x56203fc01d1112 0x159c337409b8506 0x41c10740b192ca) (w 0xa6014803e81c7 0xe62075c01d1166 0x64c3dd8697018a 0x25dc50186370b72))) (q (q (w 0x120c44782c50ad2 0x22742f785f11132 0x14140a9853d0bce 0x146c3ab8965112e) (w 0x2fba076c8a109ce 0x273c212878d08f2 0x94406282e88203 0x282062c24701f2)) (q (w 0x2e141828d3705be 0x7dc4b882c1058a 0x12b460288a10e42 0x70c144863704be) (w 0x7bc44b80c501f2 0x13842738ab90a5e 0x92c05740a182a6 0x1094213889d0f9e))))) (q (q (q (q (w 0x2c7c28e40af912e 0x223c02d8055015e 0x91441c837b0766 0xb9c05082870476) (w 0x2ae41bc84e70782 0x54c0f784e1039e 0x31407c81c304be 0x29b202ac8970a5e)) (q (w 0x28644b80c502a6 0xd4441c83f900a9 0x54c55c8c05050e 0x225c06280f90386) (w 0x225c09280c4815f 0x15940768054820b 0xa1c5578027095a 0x7dc44b82e905c6))) (q (q (w 0x9e0a98215015e 0x9c41c82df0715 0x31407c81c3015e 0x2840828215112e) (w 0x2c84212828c804f 0xdec1cb888f0a5e 0x9c0a984ab157e 0xa1c256834d0782)) (q (w 0x47c41c405581e2 0xd34270805f00aa 0x74444405582a6 0x313417a812500bf) (w 0x21aa050c89700aa 0x2f7c2fb888b0686 0x14bc092806f05be 0x9c096851701da)))) (q (q (q (w 0xdb426184ad0912 0xf8a050c0550142 0x17cc2da886b0806 0x73c1e08b091136) (w 0x2054284811b1146 0x28dc01385230142 0x12b44478bcb0ea6 0x2f5c44e805f00aa)) (q (w 0x17e01386eb004e 0x31c050c1231071 0x54c593852f152e 0x17c1d18287004e) (w 0xbd406180a0815f 0x2bc2af852f0b62 0x17c143823b0746 0x25b2013c02700aa))) (q (q (w 0x55426380558002 0x17e03f801d1112 0x32042f68c931935 0x25b4089836301ca) (w 0x301405f80330fe6 0xd4444832900be 0x223441b801d00ce 0x224c03f812d112e)) (q (w 0x1fc0aa805480bf 0x25b202ac01d1112 0x103402a81550156 0x17c00e80671112) (w 0x5544b6405580fe 0x4262405f80fe 0xdcc1b6801d1112 0x1a2202ac05f00aa)))))) (q (q (q (q (q (w 0x2e842dd85671876 0x1d544ec87590d5e 0x2861a4803480bf 0x544634812510ed) (w 0x1d4c03d80dd139e 0x10945e58461161a 0x12e41bd80ab8026 0x6540e2888506a6)) (q (w 0x17a4440887505ba 0x2be01f8aa712da 0x47415f819d1b2d 0xd1412e8a4d1712) (w 0x25b443d80af16ba 0x2c41a940af807e 0x2ac5e5837b0eae 0x2ae16784b90026))) (q (q (w 0x9740ca80f7110a 0x2bc3878b89154e 0x21ec43a85e91102 0x2be01f896d10de) (w 0x2e438e83cd108d 0x2c6081811d13fa 0x2802057c5f7015d 0x2ac55340bf9942)) (q (w 0x17a41708881110a 0xd1401c80c9032a 0x7840938a8f071e 0x103443a887b0342) (w 0x17dc02481250026 0x147a009c5ef015e 0x743e88067084e 0x47c091883c8157)))) (q (q (q (w 0x30e25a82d6815f 0x24c46c683330d2d 0x15140be890f000e 0x24b2063c01d0a86) (w 0x31c117802d1b7e 0x17dc00e88b10842 0x60c0be8735140e 0x9d439c40c78302)) (q (w 0x60c0c080c70072 0xf9c53340c982fa 0x17cc0008125017e 0x103443d890f02aa) (w 0xdd40338349000e 0x21a40638039112e 0x60c0c0817d0192 0x60c0c087388193))) (q (q (w 0x31c01c80c902fa 0x326566851c818f 0x4201dc1ad0075 0x31c6024011818e) (w 0x96063802481cb 0x266a076c0c70e1d 0x31c20440f1818e 0x416063825c81f3)) (q (w 0xdc2083c0c7068d 0x31c178410b818e 0x44606381108237 0x1fe2062c0c70189) (w 0x13fc03240c7896a 0x235c47287f91036 0xd84000802902aa 0x49e1a48870823f))))) (q (q (q (q (w 0x32094c01d114d 0x47e0948127023e 0x2382093c0f30661 0x235c063808f0bda) (w 0xd0c45388710842 0xd7c1ae801d00ce 0x47c4468039117e 0x15e02b88b6818f)) (q (w 0xf5c1828cf90b6d 0x47e0ef83e10bce 0x4a622e83b909c1 0x22da044c08902a1) (w 0x1fd445d88b304a6 0x4b600e80671112 0x16196800505b5 0x7401c805703a9))) (q (q (w 0x286050804880af 0x43c050812500ed 0xe42f6806b009e 0x1fc41a487f2821f) (w 0x12d42f480d6826f 0xe42f681370066 0x36dc31c8260827f 0x204c443888516ba)) (q (w 0x2af4036414390d6 0x9c45183a1052e 0x109c0a183490102 0x1ac092813700ce) (w 0x5162f485e70142 0x32740f6861306b5 0x52e01c802700aa 0x2c0430980db0cf5)))) (q (q (q (w 0x52c1a4821706b6 0x28fc2f48129028a 0x554206851f0ea6 0x19c0ab8419084e) (w 0x1ac092810f19da 0x4fc01c85ed0142 0x36c10b8b00828b 0x33b40a5867d0692)) (q (w 0x4a40a284ad021e 0x103409f806b024a 0x17b405085e900ce 0xd2445041298072) (w 0x19c0948143027f 0x33b40ab841902aa 0x51425f806b021e 0x4a62f68039026e))) (q (q (w 0x98403a80db0219 0xc7c5c282750bce 0x1ac0878ced0252 0x221203ac0390bda) (w 0x36e40988870862 0x228445184311029 0x55409580db0692 0xd6c1848b85026e)) (q (w 0x1ac0878075049e 0xca06dc0390bda 0x5ec330828901b2 0x49406d81ef0bd2) (w 0x93c5c280a117ae 0x17b4087806b00ea 0xf6401540d98072 0x35c01981cf00de))))))))) (q (q (q (q (q (q (q (q (w 0x7bc06c80f5095a 0x179c5eb85e901b6 0x5ec6768067081a 0x2e14050812506b6) (w 0x43c0358075049e 0x2282015c0390bda 0x159c18486830862 0xe041d5804d1602)) (q (w 0x228c40a806d09fe 0xd24040823100aa 0x140c051812500ce 0x2a440aa813700d6) (w 0x10640158067081a 0x4f2026c03902ae 0x13d40d5806d00f6 0x13c026831f13e2))) (q (q (w 0x55c548806b024a 0xe40158067081a 0x1be18c850e80ab 0x1ac027815700aa) (w 0x402ac02b0072 0x1a3c56f896e80eb 0x7340fa40d78b72 0x17452882330b7e)) (q (w 0xa8c154825b14a6 0x18dc30e861f017a 0x46418480d70d2a 0x1abc1f6850516ee) (w 0x3943618a11147e 0x1d7c3a98759136e 0x20ec44484ad1796 0x3ac0aa8817115e)))) (q (q (q (w 0x1f4403388b7084a 0x83445a87f502ae 0x17cc04b8739034e 0x17dc00e802b025a) (w 0x13c02a84570072 0x79202ec0c700ea 0x11943bc822900a6 0x1a3c34881bb1b0a)) (q (w 0x1a04098823f074e 0x25c39c805d15e6 0x55c21e812d0be6 0x19c20684570bee) (w 0x13c01c80550056 0x11746a3405380ea 0x2aa02ec26f06e6 0x12b445a805f02ae))) (q (q (w 0x22dc033867d0be6 0x17e027802b003a 0x2ae01c802b0259 0x2ac02f827300b9) (w 0x7402988bd0bee 0x176184805500ea 0x2d642f984430eb1 0x8ac548881709fe)) (q (w 0x1741ad815702aa 0xac45b8067081a 0x7402988bd009e 0x10a029c05500ea) (w 0x24c33788b5074a 0x38ac16582530bde 0x20ec44488bb025a 0x1fd420681571522))))) (q (q (q (q (w 0x2d643ab89650ea6 0x19c69f81551a7a 0xe4029802b116e 0x3aa021c0c7003a) (w 0xfb42fb89e306fe 0x112434e84a501ca 0x1344071837b0882 0x36041e68d3b0036)) (q (w 0x26e402185f3116a 0x3ec5ac87531422 0x205c0ab8a911a7a 0x22bc0a78d3f02aa) (w 0x7403588b71076 0xac01c8067081a 0x4ba00dc0c700a6 0x40278b85001e))) (q (q (w 0xc7c0158039012e 0x2c216400f8036 0x2de408189f10356 0x14e42b583491066) (w 0x26e46f0802f00fe 0x196411580cf0d7e 0x10641ce875f0ea6 0x14ac5ac8cdf170a)) (q (w 0xee4027815702aa 0x4dc3568d2509ce 0x3c2f985ef0182 0x6c029840d063e) (w 0x2e03384250072 0x6a007c0010141 0x2c28140438002 0x6c007802b0086)))) (q (q (q (w 0xc4a005c03900a6 0x387c08b82b70b56 0xac0278157170a 0x6c007800b063e) (w 0x6c000803900a6 0x2a4425a80628017 0x17dc0ab80eb0fea 0xcc0158067081a)) (q (w 0x7401f888900d6 0x29a007c00b0072 0x22dc0358e71073e 0xcc3fa80e70056) (w 0xe400e88890016 0x10e2fb806a8037 0xdac06682251a05 0x494033840d1482))) (q (q (w 0x2c01c801b017e 0x1bc02640538be6 0xac092805300ee 0xe400d8157001e) (w 0xd542fb89108037 0x37c07384b50a0e 0x2a4400d80a1006a 0x2c019800f02ae)) (q (w 0xac01c8067081a 0x39c25a88348017 0x3e01a80df1312 0x110409280bf1481) (w 0x1c27f80651222 0x2f0444c88271006 0x554033840d0706 0xe400080330052)))))) (q (q (q (q (q (w 0x275c14a401b8bee 0x32201ac0670a3e 0x38f456584ff0b76 0x12b46af8a691682) (w 0x2fc5208441006a 0x55400d800f024a 0x19c2068a910052 0x401981570056)) (q (w 0x3e2f985f70072 0x319200dc13f1109 0xbcc00d8569097e 0xfc0278b850456) (w 0x4dc01585030016 0x3c69281570832 0x110406140298072 0x204013806d0066))) (q (q (w 0x28409280a30692 0x140c0058d250052 0x10345488419026e 0xe40ab802b00ce) (w 0x6341094029801e 0x226c3b8859d0daa 0xbc01885ef0af6 0xa2c0cf8c570152)) (q (w 0x21ac04082311b06 0x151c20c81370a06 0x1d7c35f86e50052 0x19c2068a910a3e) (w 0xe400781570056 0x13c045835a805f 0xac01f831f0616 0xc601480390016)))) (q (q (q (w 0xbc01384b50065 0xc405080a30692 0x4dc005802b0cc6 0xfa017c00f0072) (w 0x2aac44988a3004e 0x8c42f7889b07fa 0x140c00583490102 0x1d4c50880290832)) (q (w 0x12fc28f87590d5e 0x2a4409b802f0036 0x55c0158067081a 0x2ca013c039001e) (w 0x18dc05180390bde 0x2594013886b14ae 0x6c25f851f0eae 0x55c5488029005e))) (q (q (w 0x19c206800f026e 0x10c007c02b0072 0x39c41aa401b8072 0x1fd407381571522) (w 0x103429780c50066 0x2224005802b00ce 0xe40a7801b1166 0x1ac2f9801d001e)) (q (w 0x2dc200dc039001e 0x14cc14081711c36 0x17dc09681b10be6 0x6c005806b0056) (w 0xafa005c039001e 0x2c55b400f8176 0x9e005879a8037 0x146c21382b912d1))))) (q (q (q (q (w 0x308c4e787530a3e 0x744598067099a 0x45466e80828053 0x11c35181510d72) (w 0x114c03d80dd0032 0xb5c230839f011e 0xa4456802700ae 0x22241f180670706)) (q (w 0x22cc41d800b001a 0xa014c0c7003a 0xaf403e83390246 0x13c190831704d2) (w 0x19c20680f3015a 0x264c006801d1112 0xa2001c00b0082 0x740018b451ce2))) (q (q (w 0x11841158d4e8007 0x39c402b8de10706 0x17b44d484e7168a 0x6c40a08567009e) (w 0xe1c1778e2f0236 0x2224020899300ce 0xa6005800d003a 0x13e438d8bb707a9)) (q (w 0x1e344ec86a906d2 0x11c05b80190202 0x23c1aa87530eaa 0x109423082d71796) (w 0x39c406380670706 0x7445e883b168a 0x286a015c073099a 0x2224027828700a2)))) (q (q (q (w 0x1044c9800d003a 0xac04e402f8016 0xa4039802f0063 0x2c00e80411326) (w 0x10401889928053 0xdf2017c00b003a 0x15c16b84410a66 0x19c5a2802f004e)) (q (w 0x3444480411326 0xc01484ad0016 0xaf2014c01d1166 0x222401480f3009e) (w 0xa6005800d003a 0x6a401d811100e5 0x1f414c8161024e 0x2b4027823906de))) (q (q (w 0xc033840d01e6 0x2c006801d1112 0x1cc05781508063 0x2440cb85ed065e) (w 0x222400182110212 0x1044c9800d003a 0x2f5419740358016 0xd415a802f04fe)) (q (w 0x65c01880031166 0x7444480411326 0x9fa01ac00b001a 0xd4157802f0312) (w 0x264c01481970062 0x222400188b30082 0xe00e800b001a 0x222402080a51325))))))) (q (q (q (q (q (q (w 0xc45d800b001a 0x3bc0164029803a 0xbc00782bc805f 0x222400188bb0052) (w 0x17dc005800d003a 0xe00580411326 0x2d141ca838900ad 0x37407985ed007a)) (q (w 0x2224001818f057a 0x2c0208993001a 0x19a007c01d1176 0x743fa88bb16a6) (w 0x1044c985f71166 0x3444482dd0582 0x15c00e80030016 0x2c006801d1112))) (q (q (w 0x3e013800f0053 0x3cc2f980050055 0x22cc0078337057a 0x1044c98003031e) (w 0x3400e888900ae 0x17dc01380290016 0xe00580411326 0x75c0b1829d013d)) (q (w 0x7041508367032a 0xdc68a8121071a 0x28d463f40058006 0x221c40980710b76) (w 0x31242fb887f13ea 0xc9418d805b0612 0xcf419d817f064e 0x4840028013037a)))) (q (q (q (w 0xf8c01b8d150012 0x2b22002c0030016 0x2a9c4428965059e 0x27d434f80710f7a) (w 0x9f443f84e71026 0x221c18d831101f2 0x34540eb81050092 0x5e4002804104e2)) (q (w 0xf8c43a80030026 0x2a3c024400f8016 0xaec5c481d7020a 0xf8c0098179001e) (w 0x3e2fb80030016 0xa7465b81d7020d 0x65451581af0242 0x84414982bb0de6))) (q (q (w 0x3c16c81c10542 0xc00583e3000a 0x3e2f48056800b 0x10bc0074005800a) (w 0x204c27382ed10fe 0x3e45cc87cd040e 0x221c02d8da90676 0x67408289990092)) (q (w 0x34540bc81d7058e 0x12c07682bd03fa 0x1407980ad0002 0x2c02083e300ce) (w 0x19dc19d40058006 0x846d48a2b0c7a 0x79c1638999003e 0x3cc000804b057a))))) (q (q (q (q (w 0xf8c033840d092a 0x3e00280030016 0x7e001827d13e9 0x1a3c33d828f1109) (w 0x16c3e682ed0852 0xf8c033807b010a 0xc005852b03be 0x21fc2f3805702a2)) (q (w 0x7c43b844f14c2 0x21f400788750706 0xc090806707c6 0x1456b82590016) (w 0x7c02440218012 0x3c00583e30042 0x21dc0f08a8e803f 0x15543b78741070a))) (q (q (w 0xad421a887f0a4a 0x5e40dd801f01ba 0xe0c0018009145e 0xf8c43e800f10ea) (w 0x61c03380050016 0x7e4fa80028013 0x175c1958e0305d9 0x113c530887f03b2)) (q (w 0x7c0248877064e 0xaec30c802504b2 0x61c0048b891b2e 0x3c43a800300ce) (w 0x1400583e310fa 0xaf401788848013 0xf8c001800901ee 0x2ba2004c0050016)))) (q (q (q (w 0x18414f84e3028e 0x80c09a83670a5e 0x28ac0d781790242 0xf8c14981e70482) (w 0x2400280030016 0x2407482d48013 0x4e4004c0050006 0x87c004400f8006)) (q (w 0xc23480218006 0x9600782b50012 0x7ec01281210211 0x86c012c0030012) (w 0x76c0168014804f 0x9407b80270042 0x3bc00480050006 0x285c0584005801e))) (q (q (w 0x27f42f980cb070a 0x103406e80ef15da 0x484002804f00ce 0x26a004c003024a) (w 0x187400c804501c2 0x105403c849d0c9e 0x1ca454289cd147a 0xf34292874b0e92)) (q (w 0x1fbc38e80b1089e 0x103400e89fd02ba 0xc08e8121001a 0x31c03383830016) (w 0x1874022830e801f 0x149403c864f082a 0x2c006801d079a 0x31c22780670706)))))) (q (q (q (q (q (w 0x140278aca802b 0x2a1451e80148033 0x57c3a587490e52 0xe0c1e683d30172) (w 0x375200ac44f00ce 0x40c00a88290032 0x17cc00780170226 0x13b441440158006)) (q (w 0x1d1c26b84d3079a 0x113c00a83850e76 0xc2f981130206 0x17141fd401580ce) (w 0x1a41e883f103d6 0x1b5c35086cd0d6e 0x35406883a90316 0x15542a781b501a6))) (q (q (w 0x1db454280ff01fa 0x1cfc4e686c30e52 0xf8c00684870e86 0x19c1c185470016) (w 0x13ea00cc0c70a4a 0x1b6200ec003024a 0x2c843a983d112ba 0xf8c00680670a3e)) (q (w 0x149442680170016 0x2042010c0c71226 0x84033840d0bda 0x244c00e801901c2) (w 0x213448688210ffe 0x17cc0078017002a 0x44c09280050582 0x3e03383830006)))) (q (q (q (w 0x2400781c10599 0x12e44bd40098006 0x202c1e2888500ae 0x6e4297824d067e) (w 0x10410480cb030e 0x19c1c18547009e 0xf8c0248005154e 0x812007c0030016)) (q (w 0x560058005009e 0x204c00780179baa 0xf8c0048b8910ee 0x44c09281210206) (w 0x204a004c00b0006 0x40c1f18877002e 0x2c0018113024a 0x209c1e68132801f))) (q (q (w 0x17cc2fb89331222 0x44c092810300ce 0x17dc72040178006 0x3e004800f002e) (w 0x824166819d10f9 0x704065816d15da 0x13c1f18009001e 0x4740928121000a)) (q (w 0x32fa004c00b0006 0xbe41148099047a 0x242c2f682cd05fa 0x65c00385f30412) (w 0x26bc68388fb012a 0x474089800910ea 0xc1f18121024a 0x1e002800b009e))))) (q (q (q (q (w 0x1c0a84009844e 0x3a4158895a801f 0x240038003001e 0x1402783e310ea) (w 0x305c4d7400f8016 0x2400780911a0e 0x13c00183e310ea 0xc1a00bc00b000a)) (q (w 0x3c048854b000e 0xf8c43a80090006 0x660058005009e 0x3c00c8221002d) (w 0x1402783e310ea 0xeb40b4400f8016 0x5e00181db0012 0x6603383cd03fd))) (q (q (w 0x1c0028a4d0005 0xb740438718803b 0x374074892b0e12 0x3c42f6815100ae) (w 0x5c1128013003a 0xf8c00481d303b6 0x1402780030082 0x5e00780070016)) (q (w 0x76003802f02a1 0x148c27e83c91025 0x13c065804910ee 0xf8c21a887f000a) (w 0x4c6e880030016 0xb7444284b9003a 0xac40eb80610022 0x54452680dd1712)))) (q (q (q (w 0x1c027800307c6 0x1455381cb001e 0x29da008c0170016 0x179c4e780570f56) (w 0xb04033840d061a 0xf8c43e800f000a 0x1184033401d8016 0x842f380568043)) (q (w 0xf8c43e83830043 0x96033800f0016 0x64522814910ed 0x21fc0f1852503f2) (w 0x72c002804f081a 0x1645c4819b00f6 0x5c00583e30022 0x3c1c180070006))) (q (q (w 0xb74442401980ce 0x7640128a070972 0x3c001887d0032 0x4403d8005154e) (w 0x6600b800b07c6 0x8c4d4867306a5 0x7640a481690092 0x10340098c170036)) (q (w 0x66c002804f00ce 0xf8c00880591712 0x1c00180170016 0x4452680188023) (w 0x4600380050006 0x744fa807b0041 0x281c16e88850972 0x21f41c18aa706ce)))))))) (q (q (q (w 0x19c007800b07c6 0x4418382b1149a 0x5e0028003000e 0x224396822d170d) (w 0xf0403d854b082a 0xbb40a88049023e 0x5c10385e7064e 0xc1c18282b10612)) (q (w 0x74400282c10082 0x1c001801106ce 0x2c1f1887d0706 0xb4200bc067001e) (w 0x10340a48877002a 0x14027800300ce 0xf8c43f800f000e 0xc1b381510016))) (q (q (w 0xc0088c17000e 0x2c1f1801710fa 0x561838002801f 0x71c02485ef0291) (w 0xac4007801302a2 0x19c206801504e2 0xd9c005804f07c6 0xc00280070022)) (w 0xac4500854a801f 0xc0088005060e 0x3e0078009000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,14429937839),(1,186),(2,1507511),(3,1499291),(4,12282355847),(5,193),(6,1572919),(7,1499302),(10,11946770586),(15,14698070158),(25,14362787926),(32,1572928),(36,138553096257582),(51,78),(67,36574175471421785630777366),(70,96217603424401),(71,508955141706694726),(90,4746626127258277456415639538360458),(133,6899915544067912818842),(157,1540347076876484630),(283,13577312604387052888081),(310,9334903783343110029358),(338,1139516271526109328),(339,1139547610761625714),(421,8634062628076712550547),(437,579422134970316159343226077299),(463,508963388647989270),(485,100061531529270),(497,1572911),(507,56523849896095908864639110),(724,12322888959833724805134),(897,126456723587174),(1206,12886393006),(1242,105565331275919),(1255,3383639),(1274,120409073827982),(1280,102816082477195),(1288,3383631),(1353,105565331259408),(1383,120410617757883),(1408,120409141239986),(1616,117659959222411),(1750,128655746842730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1872382 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0xacc157800907ed 0x1c0018005001e 0xf8c13683028013 0x6e400380030016) (w 0x24002800f055e 0x2c040fc810a8023 0x2400a80110092 0x14003800f055e)) (q (w 0x16001800b07c6 0x23406e84b5073d 0x227409280010066 0xc2fb87030bda) (w 0x14005896d001a 0x2b3c06e813a800f 0x103c03d83c1003e 0x1e2c50889cf0b52))) (q (q (w 0x22740208429046e 0x17dc38183830bda 0x25b40008033001a 0x19c00280030016) (w 0x1400387f28013 0x26d2003c00b001a 0x103450089f5016a 0xc2f9812500ce)) (q (w 0x3e005800512da 0xdac45082a5054d 0x3741a58ca1010e 0x16ec45187f3001e) (w 0x1c54980090b72 0x36b444e85f70e06 0x103409285f30bda 0xcc006804100ce)))) (q (q (w 0xc005896d0002 0xe0c0474007800a 0x22742fb83cd0e06 0x19c2f985ed1b5a) (w 0x224c4b680010066 0x340028003000e 0xf2c01940078016 0x34002896d0002)) (w 0x380030016 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h76 h79 h80 h95 h97 h111 h112 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872382 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3933 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1114 82),(R u98 Z1937 98),Z2872⟩,⟨⟨Z310,Z4030,Z310,Z310⟩,(R u18 Z1290 18),(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z591 u16 16),Z4118,(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z1495 u95 95) u125 125),Z2361,Z3619⟩,⟨(R u82 Z912 82),Z1754,Z2681,Z3808⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1167,Z2014,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z356,Z4048,Z356,Z356⟩,Z1341,Z2200,Z3319⟩,⟨⟨(R u79 Z658 79),Z4143,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1532,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3675⟩,⟨Z966,Z1799,(R (R Z2722 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨Z194,Z3988,Z194,Z194⟩,Z1214,Z2064,Z2972⟩,⟨⟨(R u65 Z437 65),Z4067,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1394,Z2252,Z3410⟩,⟨⟨Z707,Z4160,Z707,Z707⟩,(R u63 (R u31 Z1560 31) 63),(R u98 (R u82 Z2583 82) 98),Z3722⟩,⟨(R u82 Z1009 82),Z1852,Z2761,Z3879⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1251,Z2096,Z3017⟩,⟨⟨Z516,Z4095,Z516,Z516⟩,Z1438,(R (R Z2325 u111 111) u125 125),Z3525⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R u119 Z2633 119),Z3765⟩,⟨Z1071,Z1898,Z2802,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3937 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1126,(R u98 Z1949 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u79 Z331 79),Z4034,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1303 18),(R u98 Z2154 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z626,Z4122,Z626,Z626⟩,Z1500,Z2365,Z3637⟩,⟨Z937,Z1766,Z2691,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3956,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1176 u95 95),Z2021,Z2948⟩,⟨⟨(R Z378 u16 16),Z4053,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u31 Z1353 31),(R (R Z2221 u111 111) u123 123),Z3327⟩,⟨⟨Z664,Z4148,Z664,Z664⟩,Z1536,Z2512,Z3684⟩,⟨(R u18 Z971 18),(R u34 Z1815 34),(R u119 Z2729 119),Z3854⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3995,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1223,Z2070,Z2989⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1402,(R (R Z2274 u76 76) u112 112),Z3488⟩,⟨⟨Z722,Z4164,Z722,Z722⟩,(R u63 (R u31 Z1571 31) 63),Z2597,Z3737⟩,⟨Z1021,Z1860,Z2768,Z3898⟩⟩,⟨⟨⟨Z255,Z4016,Z255,Z255⟩,Z1264,Z2109,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u79 Z550 79),Z4104,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1445 u76 76),(R u48 Z2330 48),Z3553⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1723 34),Z2652,Z3786⟩,⟨Z1076,(R Z1903 u97 97),(R u127 (R u119 Z2837 119) 127),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3942,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u31 Z1146 31),(R (R Z1982 u47 47) u55 55),(R u119 Z2891 119)⟩,⟨⟨(R u79 Z340 79),Z4039,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1316 82),(R u98 Z2161 98),Z3222⟩,⟨⟨(R u79 Z646 79),Z4127,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1510,(R Z2377 u112 112),Z3651⟩,⟨Z949,Z1781,Z2696,Z3829⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,Z1192,(R u48 Z2031 48),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z406,Z4058,Z406,Z406⟩,Z1370,(R u48 Z2228 48),Z3337⟩,⟨⟨(R Z692 u16 16),Z4152,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1542,(R Z2538 u97 97),Z3704⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),(R u119 Z2738 119),Z3863⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4002,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1227,Z2077,Z2995⟩,⟨⟨Z460,Z4076,Z460,Z460⟩,Z1414,(R (R Z2297 u47 47) u61 61),Z3495⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z1632 u16 16) u64 64),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨Z1045,Z1868,Z2782,Z3902⟩⟩,⟨⟨⟨Z281,Z4020,Z281,Z281⟩,Z1273,(R Z2115 u97 97),Z3111⟩,⟨⟨(R u79 Z556 79),Z4109,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u31 Z1450 31),Z2336,Z3579⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z2656,Z3793⟩,⟨(R u18 Z1089 18),(R u34 Z1910 34),(R u127 (R u119 Z2846 119) 127),(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u119 Z1159 119),(R u119 Z2000 119),Z2920⟩,⟨⟨(R u79 Z346 79),Z4044,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1328 82),(R (R Z2193 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z652,Z4131,Z652,Z652⟩,Z1527,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3668⟩,⟨Z961,(R Z1793 u97 97),Z2706,Z3835⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3984,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1203,Z2053,Z2966⟩,⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1389 u95 95) u123 123),Z2233,Z3385⟩,⟨⟨(R Z697 u16 16),Z4156,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1550,(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4007,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,Z2088,Z3004⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4083,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1425,Z2307,Z3505⟩,⟨(R u80 Z817 80),(R u80 Z1649 80),Z2623,Z3761⟩,⟨Z1058,Z1887,Z2789,Z3907⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4026,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1282,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z569,Z4113,Z569,Z569⟩,Z1479,(R u48 Z2341 48),Z3606⟩,⟨(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2666,Z3801⟩,⟨(R u82 Z1107 82),(R u34 Z1924 34),(R u127 (R u119 Z2852 119) 127),(R Z3926 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3934 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1115 82),(R u98 Z1942 98),Z2878⟩,⟨⟨(R Z321 u15 15),Z4031,(R Z321 u15 15),(R Z321 u15 15)⟩,(R u18 Z1297 18),(R u98 Z2148 98),(R Z3123 u128 128)⟩,⟨⟨Z618,Z4119,Z618,Z618⟩,(R (R Z1496 u95 95) u125 125),Z2362,Z3620⟩,⟨(R u82 Z914 82),Z1763,Z2682,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3953,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u119 Z1168 119),(R u48 Z2016 48),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z359,Z4049,Z359,Z359⟩,(R u31 Z1342 31),Z2205,Z3321⟩,⟨⟨(R u79 Z659 79),Z4144,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1533,Z2488,Z3680⟩,⟨Z967,(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3991,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1216,Z2065,Z2977⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1397,Z2257,Z3439⟩,⟨⟨(R u80 Z711 80),Z4161,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u63 (R u31 Z1562 31) 63),(R u98 (R u82 Z2586 82) 98),Z3724⟩,⟨(R u82 Z1010 82),Z1854,Z2762,Z3881⟩⟩,⟨⟨⟨Z244,Z4013,Z244,Z244⟩,Z1254,Z2102,Z3071⟩,⟨⟨Z520,Z4099,Z520,Z520⟩,(R Z1441 u76 76),(R (R Z2326 u111 111) u125 125),Z3533⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R u119 Z2639 119),Z3773⟩,⟨Z1072,(R Z1899 u97 97),Z2804,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3938 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z1955,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z332,Z4035,Z332,Z332⟩,(R u18 Z1306 18),(R u98 Z2157 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z627,Z4123,Z627,Z627⟩,Z1503,Z2374,Z3639⟩,⟨Z938,Z1770,Z2693,Z3826⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,Z1182,(R u48 Z2025 48),Z2958⟩,⟨⟨(R Z379 u16 16),Z4054,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u31 Z1358 31),(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨⟨Z669,Z4149,Z669,Z669⟩,Z1539,Z2513,Z3686⟩,⟨(R u18 Z972 18),Z1824,(R u119 Z2730 119),Z3858⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3996,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1224,Z2071,Z2990⟩,⟨⟨(R u65 Z450 65),Z4073,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1404,(R (R Z2275 u76 76) u112 112),Z3489⟩,⟨⟨(R u80 (R u79 Z751 79) 80),Z4165,(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,(R u31 (R Z1574 u15 15) 31),Z2598,Z3738⟩,⟨Z1023,Z1862,Z2773,Z3899⟩⟩,⟨⟨⟨Z261,Z4017,Z261,Z261⟩,Z1265,(R Z2111 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4106,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1446 u76 76),(R u48 Z2332 48),Z3559⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),Z2653,Z3787⟩,⟨(R u18 Z1077 18),(R Z1904 u97 97),(R u127 (R u119 Z2840 119) 127),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1152 u55 55),(R (R Z1983 u47 47) u55 55),(R u119 Z2892 119)⟩,⟨⟨(R u79 Z341 79),Z4040,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1319 82),(R u98 Z2163 98),Z3223⟩,⟨⟨(R u79 Z647 79),Z4128,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1516,(R Z2378 u112 112),Z3654⟩,⟨Z951,Z1789,Z2697,Z3830⟩⟩,⟨⟨⟨Z159,Z3981,Z159,Z159⟩,Z1198,Z2040,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1375,(R u48 Z2229 48),Z3339⟩,⟨⟨(R Z693 u16 16),Z4153,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1545,(R Z2539 u97 97),Z3706⟩,⟨(R u18 Z985 18),(R u98 Z1829 98),(R u119 Z2739 119),Z3866⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4004,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1230,Z2080,Z2997⟩,⟨⟨Z471,Z4077,Z471,Z471⟩,Z1415,(R (R Z2299 u47 47) u61 61),Z3496⟩,⟨(R u80 (R u79 Z805 79) 80),Z1643,(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨Z1051,Z1872,Z2783,Z3903⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4022,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1274,(R Z2116 u97 97),Z3112⟩,⟨⟨(R u79 Z557 79),Z4110,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u31 Z1459 31),Z2337,Z3582⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),Z2657,Z3794⟩,⟨(R u18 Z1094 18),(R u34 Z1911 34),(R u127 (R u119 Z2847 119) 127),(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3947,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,(R u119 Z2003 119),Z2922⟩,⟨⟨Z349,Z4045,Z349,Z349⟩,(R u82 Z1329 82),(R (R Z2195 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z654,Z4132,Z654,Z654⟩,Z1528,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3670⟩,⟨Z962,(R Z1794 u97 97),Z2707,Z3837⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3985,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1210,(R Z2059 u112 112),Z2968⟩,⟨⟨(R u1 Z424 1),Z4063,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2236 48),Z3392⟩,⟨⟨(R u80 Z699 80),Z4157,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1551,(R u34 (R u18 Z2560 18) 34),Z3718⟩,⟨(R u82 Z1000 82),(R u98 Z1840 98),Z2755,Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1239,Z2089,Z3013⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4088,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,Z1427,Z2309,Z3517⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R Z1654 u95 95) u128 128),(R u119 Z2626 119),Z3762⟩,⟨Z1063,Z1888,Z2794,Z3908⟩⟩,⟨⟨⟨Z300,Z4027,Z300,Z300⟩,Z1285,(R u34 Z2126 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z587 u16 16),Z4114,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1481,(R u48 Z2342 48),Z3610⟩,⟨(R u82 Z907 82),Z1746,Z2671,Z3803⟩,⟨(R u82 Z1108 82),Z1929,(R u119 Z2855 119),(R Z3928 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3935 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1119 82),(R u98 Z1944 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u79 Z328 79),Z4032,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1299 18),(R u98 Z2151 98),Z3177⟩,⟨⟨Z624,Z4120,Z624,Z624⟩,(R (R Z1497 u95 95) u125 125),Z2363,Z3632⟩,⟨(R u82 (R Z916 u66 66) 82),Z1764,Z2683,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3954,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1171 119),(R u48 Z2019 48),Z2946⟩,⟨⟨Z365,Z4050,Z365,Z365⟩,Z1344,(R (R Z2217 u111 111) u123 123),Z3323⟩,⟨⟨(R u79 Z660 79),Z4145,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1534,Z2499,Z3682⟩,⟨Z969,(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3993,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1217,Z2067,Z2978⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1400,(R (R Z2271 u76 76) u112 112),Z3445⟩,⟨⟨(R u80 Z712 80),Z4162,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u63 (R u31 Z1566 31) 63),(R u98 (R u82 Z2587 82) 98),Z3733⟩,⟨(R u82 Z1011 82),Z1855,Z2763,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z247,Z4014,Z247,Z247⟩,Z1256,Z2103,Z3085⟩,⟨⟨Z521,Z4101,Z521,Z521⟩,(R Z1443 u76 76),(R (R Z2328 u111 111) u125 125),Z3543⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),(R Z2644 u123 123),Z3774⟩,⟨Z1074,(R Z1900 u97 97),Z2805,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3939 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1132,Z1958,(R u119 Z2886 119)⟩,⟨⟨(R u79 Z334 79),Z4036,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1308 18),(R u98 Z2158 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z628,Z4125,Z628,Z628⟩,Z1504,Z2375,Z3641⟩,⟨Z941,Z1777,Z2694,Z3827⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,Z1190,(R u48 Z2028 48),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u80 Z393 80),Z4055,(R u80 Z393 80),(R u80 Z393 80)⟩,(R Z1365 u59 59),Z2223,Z3333⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1540,Z2525,Z3688⟩,⟨(R u18 Z974 18),(R u98 Z1826 98),Z2733,Z3860⟩⟩,⟨⟨⟨Z218,Z3997,Z218,Z218⟩,Z1225,Z2074,Z2992⟩,⟨⟨(R u65 Z452 65),Z4074,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1410,Z2276,Z3491⟩,⟨⟨(R u80 (R u79 Z752 79) 80),Z4166,(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,Z1606,Z2604,Z3739⟩,⟨Z1033,Z1866,Z2778,Z3900⟩⟩,⟨⟨⟨Z262,Z4018,Z262,Z262⟩,Z1267,(R Z2112 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z554,Z4107,Z554,Z554⟩,Z1447,(R u48 Z2333 48),Z3560⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),Z2654,Z3789⟩,⟨(R u18 Z1081 18),Z1905,(R u127 (R u119 Z2841 119) 127),(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3944,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1156,(R (R Z1984 u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨(R u79 Z343 79),Z4042,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1323 82),Z2170,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4129,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1519,(R Z2379 u112 112),Z3656⟩,⟨Z952,Z1790,Z2699,Z3831⟩⟩,⟨⟨⟨Z173,Z3982,Z173,Z173⟩,Z1201,Z2043,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4060,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1381,(R u48 Z2230 48),Z3341⟩,⟨⟨(R Z694 u16 16),Z4154,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1546,Z2541,Z3708⟩,⟨(R u18 Z986 18),(R u98 Z1836 98),Z2745,Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4005,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1231,Z2083,Z2998⟩,⟨⟨Z472,Z4078,Z472,Z472⟩,Z1421,(R (R Z2300 u47 47) u61 61),Z3498⟩,⟨(R u80 (R u79 Z806 79) 80),(R u80 Z1644 80),(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨Z1052,Z1877,Z2787,Z3904⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4023,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1277,Z2117,Z3113⟩,⟨⟨Z558,Z4111,Z558,Z558⟩,(R Z1472 u61 61),Z2338,Z3589⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),Z2664,Z3799⟩,⟨Z1100,(R u34 Z1916 34),(R u127 (R u119 Z2849 119) 127),(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u119 Z1162 119),(R Z2006 u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,(R u82 Z1332 82),(R (R Z2196 u47 47) u59 59),Z3317⟩,⟨⟨(R u79 Z656 79),Z4141,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1529,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3672⟩,⟨Z963,(R Z1795 u97 97),Z2710,Z3839⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3986,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1211,(R Z2061 u112 112),Z2969⟩,⟨⟨(R u1 Z426 1),Z4064,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2241 48),Z3397⟩,⟨⟨(R u80 Z700 80),Z4158,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1552,(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨(R u82 Z1007 82),(R u98 Z1841 98),Z2756,Z3876⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4009,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,Z2091,Z3015⟩,⟨⟨Z512,Z4091,Z512,Z512⟩,Z1429,Z2311,Z3521⟩,⟨Z830,(R u34 (R u1 Z1663 1) 34),(R u119 Z2627 119),Z3763⟩,⟨Z1064,Z1892,Z2799,Z3910⟩⟩,⟨⟨⟨Z304,Z4028,Z304,Z304⟩,Z1286,(R u34 Z2137 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4116,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1490,(R u48 Z2344 48),Z3613⟩,⟨(R u82 Z909 82),Z1751,Z2673,Z3805⟩,⟨(R u82 Z1109 82),(R u98 Z1932 98),Z2859,(R Z3929 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3936 u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R u98 Z1948 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z329,Z4033,Z329,Z329⟩,(R u18 Z1302 18),(R u98 Z2152 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z625,Z4121,Z625,Z625⟩,(R (R Z1499 u95 95) u125 125),Z2364,Z3633⟩,⟨Z917,Z1765,Z2690,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3955,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1174 119),(R u48 Z2020 48),Z2947⟩,⟨⟨(R Z377 u16 16),Z4051,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u31 Z1346 31),(R (R Z2219 u111 111) u123 123),Z3325⟩,⟨⟨Z663,Z4146,Z663,Z663⟩,Z1535,Z2511,Z3683⟩,⟨Z970,(R u34 Z1803 34),(R u119 Z2727 119),Z3849⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3994,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1222,Z2068,Z2984⟩,⟨⟨(R u65 Z447 65),Z4071,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1401,(R (R Z2272 u76 76) u112 112),Z3458⟩,⟨⟨(R u80 Z713 80),Z4163,(R u80 Z713 80),(R u80 Z713 80)⟩,(R u63 (R u31 Z1568 31) 63),Z2594,Z3735⟩,⟨(R u82 Z1012 82),Z1856,Z2767,Z3896⟩⟩,⟨⟨⟨Z249,Z4015,Z249,Z249⟩,Z1262,Z2106,Z3086⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,(R Z1444 u76 76),Z2329,Z3546⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1720 34),Z2647,Z3784⟩,⟨Z1075,(R Z1901 u97 97),(R u127 (R u119 Z2834 119) 127),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3941,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u31 Z1137 31),(R (R Z1979 u47 47) u55 55),(R u119 Z2889 119)⟩,⟨⟨(R u79 Z335 79),Z4038,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1311,(R u98 Z2160 98),Z3221⟩,⟨⟨(R Z639 u15 15),Z4126,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1506,(R Z2376 u112 112),Z3644⟩,⟨Z948,Z1780,Z2695,Z3828⟩⟩,⟨⟨⟨Z146,Z3959,Z146,Z146⟩,Z1191,(R u48 Z2029 48),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z402,Z4057,Z402,Z402⟩,Z1369,Z2227,Z3335⟩,⟨⟨Z677,Z4151,Z677,Z677⟩,Z1541,(R Z2537 u97 97),Z3703⟩,⟨(R u18 Z981 18),(R u98 Z1827 98),Z2736,Z3861⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1226,Z2076,Z2994⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,Z1413,Z2285,Z3493⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4167,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,(R u31 Z1607 31),(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨Z1044,Z1867,Z2781,Z3901⟩⟩,⟨⟨⟨Z276,Z4019,Z276,Z276⟩,Z1268,(R Z2114 u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u79 Z555 79),Z4108,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u31 Z1449 31),Z2335,Z3569⟩,⟨(R u18 Z885 18),(R u98 Z1736 98),Z2655,Z3791⟩,⟨(R u18 Z1087 18),(R u34 Z1906 34),(R u127 (R u119 Z2843 119) 127),(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,Z1158,(R u119 Z1996 119),Z2912⟩,⟨⟨(R u79 Z344 79),Z4043,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1325 82),(R (R Z2191 u47 47) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z650,Z4130,Z650,Z650⟩,Z1520,(R Z2381 u112 112),Z3661⟩,⟨Z960,Z1792,Z2700,Z3833⟩⟩,⟨⟨⟨Z186,Z3983,Z186,Z186⟩,Z1202,Z2047,Z2965⟩,⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1388 u95 95),Z2232,Z3361⟩,⟨⟨(R Z695 u16 16),Z4155,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1549,(R u34 (R u18 Z2551 18) 34),Z3710⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),(R Z2751 u125 125),Z3873⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4006,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1234,Z2086,Z3003⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4081,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1424,(R (R Z2302 u47 47) u61 61),Z3500⟩,⟨(R u80 (R u79 Z811 79) 80),(R u80 Z1646 80),(R u119 Z2621 119),Z3760⟩,⟨Z1057,Z1886,Z2788,Z3906⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4024,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1280,(R u34 Z2122 34),Z3117⟩,⟨⟨(R Z562 u76 76),Z4112,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1478,Z2339,Z3596⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z2665,Z3800⟩,⟨(R u82 Z1103 82),(R u34 Z1917 34),(R u127 (R u119 Z2850 119) 127),(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3950,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u119 Z1165 119),Z2011,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z354,Z4047,Z354,Z354⟩,Z1337,Z2198,Z3318⟩,⟨⟨(R u79 Z657 79),Z4142,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1530,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3674⟩,⟨Z965,(R Z1798 u97 97),(R (R Z2721 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3987,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1213,(R Z2062 u112 112),Z2971⟩,⟨⟨Z429,Z4065,Z429,Z429⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2242 48),Z3399⟩,⟨⟨(R u80 Z701 80),Z4159,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u63 (R u31 Z1557 31) 63),(R u98 (R u82 Z2577 82) 98),Z3721⟩,⟨(R u82 Z1008 82),Z1850,Z2757,Z3878⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4010,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1245,Z2093,Z3016⟩,⟨⟨Z515,Z4093,Z515,Z515⟩,Z1433,(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),(R u119 Z2632 119),Z3764⟩,⟨Z1069,Z1893,Z2801,Z3911⟩⟩,⟨⟨⟨Z307,Z4029,Z307,Z307⟩,Z1288,Z2140,(R Z3121 u123 123)⟩,⟨⟨(R Z590 u16 16),Z4117,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1494 u95 95),(R u48 Z2345 48),Z3615⟩,⟨(R u82 Z910 82),Z1752,Z2678,Z3806⟩,⟨(R u82 Z1113 82),(R u98 Z1936 98),Z2871,(R Z3930 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
