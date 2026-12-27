import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2253949 : Store4 := (node (node (node (node (node (lf 155659) (lf 100617260679318) (lf 127558852821190) (lf 548880)) (node (lf 10403111059) (lf 14564335817) (lf 1990771) (lf 113261375242286)) (node (lf 1876137) (lf 131955422757064) (lf 3416479) (lf 16241279072)) (node (lf 96218744414351) (lf 136354006204616) (lf 3375457) (lf 96218744414351))) (node (node (lf 13356032135) (lf 172627352502314) (lf 136904835915977) (lf 14362001432)) (node (lf 30238247673863) (lf 120410282221707) (lf 2007157) (lf 12214640694)) (node (lf 127005875364007) (lf 1089990970819895442) (lf 3359023) (lf 133056611369066)) (node (lf 11879702697) (lf 6241869853) (lf 3391851) (lf 11879702697))) (node (node (lf 15944059559947) (lf 581699) (lf 15906726059) (lf 14630469660)) (node (lf 10330573028832560971784) (lf 15906513101) (lf 13872528070709319761976) (lf 16643981379)) (node (lf 7181017131) (lf 9003002018649834406036) (lf 3473723) (lf 7181017131)) (node (lf 133602945179827) (lf 53332555800657) (lf 3539315) (lf 133602945179827))) (node (node (lf 113811198697607) (lf 118211393167559) (lf 1080994217999302828) (lf 786467)) (node (lf 1269911) (lf 114363102445710) (lf 1711438234930479164) (lf 131955757547606)) (node (lf 11879686315) (lf 118761685926038) (lf 3440975) (lf 11879686315)) (node (lf 12685058197) (lf 860261) (lf 3473789) (lf 12685058197)))) (node (node (node (lf 1335431) (lf 66524279136281) (lf 127008761233574) (lf 786448)) (node (lf 14161240211) (lf 1663051) (lf 1666395641519685682) (lf 11677769774)) (node (lf 1026919682631073954) (lf 63228026183699) (lf 3547567) (lf 15705350250)) (node (lf 96768768655502) (lf 12765570287955625000986) (lf 3490145) (lf 96768768655502))) (node (node (lf 11275411590) (lf 1548349) (lf 8855486620552901755048) (lf 15435874328)) (node (lf 14429642899) (lf 1053955576194228362) (lf 8121131093) (lf 131953610063926)) (node (lf 8486285992611741450374) (lf 6241820755) (lf 3506479) (lf 136355683172466)) (node (lf 16174686377) (lf 6241820701) (lf 3309933) (lf 16174686377))) (node (node (lf 13691617421) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 15435874332)) (node (lf 1946378251) (lf 1695823) (lf 136904835801273) (lf 13825253454)) (node (lf 96218878664843) (lf 52232775720983) (lf 3547567) (lf 96218878664843)) (node (lf 1482805) (lf 12987084341976450662480) (lf 3408249) (lf 1482805))) (node (node (lf 26939175854089) (lf 118211393151111) (lf 13577380161132188991536) (lf 15435874339)) (node (lf 319523) (lf 62128917192783) (lf 25636634718) (lf 14630559834)) (node (lf 15906250925) (lf 66526963769431) (lf 3162451) (lf 15906250925)) (node (lf 1499191) (lf 1908965) (lf 3383707) (lf 1499191)))) (node (node (node (lf 89070240874630) (lf 136901614297269) (lf 62129454243881) (lf 16107044880)) (node (lf 15944596496403) (lf 50033081278475) (lf 16443662515) (lf 131953073193006)) (node (lf 56628540153895) (lf 133605092925651) (lf 3490073) (lf 16242221170)) (node (lf 62125695688749) (lf 14698569931) (lf 3342691) (lf 62125695688749))) (node (node (lf 10403029131) (lf 499757) (lf 59930565173323) (lf 16643981336)) (node (lf 14429905047) (lf 6241755211) (lf 136905641320629) (lf 14362001475)) (node (lf 11879653543) (lf 7852499029) (lf 3408183) (lf 11879653543)) (node (lf 63225610018867) (lf 6510338139) (lf 3457393) (lf 63225610018867))) (node (node (lf 43431850270727) (lf 1745101) (lf 7315742765) (lf 16643981340)) (node (lf 14698111123) (lf 12322848423588720590862) (lf 136904768684216) (lf 131955220676686)) (node (lf 1053937981860438178) (lf 12617996333166656897046) (lf 3342661) (lf 1053937981860438178)) (node (lf 7852204085) (lf 106993846205060452603936802) (lf 3506553) (lf 7852204085))) (node (node (lf 1204243) (lf 1035941177416278150) (lf 132507057660081) (lf 16107044899)) (node (lf 1400995) (lf 62127843418129) (lf 8658034801) (lf 131956025983066)) (node (lf 8707709976289488486540) (lf 66526963769417) (lf 3490135) (lf 8707709976289488486540)) (node (lf 1396146124410372118) (lf 57731273482279) (lf 3506559) (lf 1396146124410372118)))) (node (node (node (lf 11208351879) (lf 16711622837) (lf 66528037642281) (lf 1335320)) (node (lf 14228299922) (lf 120410416455883) (lf 16309313715) (lf 113261912113206)) (node (lf 100617059377319) (lf 133605092909203) (lf 3227941) (lf 131956831289446)) (node (lf 62125695672337) (lf 990912328639266970) (lf 3457383) (lf 62125695672337))) (node (node (lf 11476885643) (lf 1548473) (lf 1630362445917470762) (lf 12214255644)) (node (lf 31337759301641) (lf 7315628109) (lf 2039929) (lf 15435874371)) (node (lf 15637815465) (lf 14832836821) (lf 3522871) (lf 15637815465)) (node (lf 63225610002451) (lf 6376087631) (lf 3359091) (lf 63225610002451))) (node (node (lf 13892706443) (lf 56630151028807) (lf 132507057873101) (lf 13825761358)) (node (lf 51129237069837) (lf 113813078204559) (lf 16242262234) (lf 14362083414)) (node (lf 7315234859) (lf 119311441748119) (lf 3244363) (lf 7315234859)) (node (lf 12685058227) (lf 1089997568963535010) (lf 3375485) (lf 12685058227))) (node (node (lf 10134659219) (lf 99135754527527676485877768) (lf 1085497268139327664) (lf 16643981347)) (node (lf 1417379) (lf 62128917192721) (lf 3187075) (lf 1876064)) (node (lf 1360113478899384334) (lf 136903762043081) (lf 3473755) (lf 1360113478899384334)) (node (lf 100617327796375) (lf 1612345298024710182) (lf 286736) (lf 100617327796375))))) (node (node (node (node (lf 9518817198302440800262) (lf 1515577) (lf 127558852821158) (lf 13825064976)) (node (lf 12013723795) (lf 15638077641) (lf 64329148424243) (lf 117659421818926)) (node (lf 1482925) (lf 1728595) (lf 3449251) (lf 16643981408)) (node (lf 792729753094504590) (lf 1794139) (lf 3408225) (lf 792729753094504590))) (node (node (lf 13745036271623) (lf 172627352502298) (lf 136904835915945) (lf 14630469656)) (node (lf 47830433718279) (lf 129207314800843) (lf 8121131123) (lf 15369420854)) (node (lf 127005338427527) (lf 1089990970954113170) (lf 3408175) (lf 136355146301546)) (node (lf 132503030849705) (lf 6510321749) (lf 3441003) (lf 132503030849705))) (node (node (lf 24740957921293) (lf 614467) (lf 130307900137643) (lf 786460)) (node (lf 1269787) (lf 14027432077) (lf 136905641238745) (lf 117661569302606)) (node (lf 3154468875) (lf 1761367) (lf 3506491) (lf 3154468875)) (node (lf 133602945163411) (lf 106390194929471084095537232) (lf 3309941) (lf 133602945163411))) (node (node (lf 13892968591) (lf 127007486189767) (lf 1974385) (lf 1335392)) (node (lf 1269903) (lf 113813011087502) (lf 1711438234930348092) (lf 133055269191766)) (node (lf 12684992683) (lf 118761685827734) (lf 3457359) (lf 12684992683)) (node (lf 16443220149) (lf 893029) (lf 3506557) (lf 16443220149)))) (node (node (node (lf 1204363) (lf 66524279119897) (lf 1908841) (lf 827408)) (node (lf 14161436819) (lf 50033081294923) (lf 1666395090623021106) (lf 15369355310)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 3383707) (lf 16107044965)) (node (lf 96218677297294) (lf 12765570287955624935450) (lf 3514795) (lf 96218677297294))) (node (node (lf 1138699) (lf 4094074909) (lf 9150634525732254580904) (lf 15704342552)) (node (lf 118209782145171) (lf 1053962173263995018) (lf 8121131061) (lf 133053121708086)) (node (lf 8486322021408760414342) (lf 7852433491) (lf 3522863) (lf 8486322021408760414342)) (node (lf 1080961229026328744) (lf 14832845012) (lf 3375473) (lf 1080961229026328744))) (node (node (lf 1171471) (lf 1679561) (lf 1941613) (lf 15704342556)) (node (lf 6107144219) (lf 12322848423588720623686) (lf 136905574121688) (lf 15369617486)) (node (lf 129204361732267) (lf 52232641470535) (lf 3178821) (lf 129204361732267)) (node (lf 3825639475) (lf 12987084341976316444752) (lf 3424633) (lf 3825639475))) (node (node (lf 44533509398543) (lf 127007486173319) (lf 13577380161132188794928) (lf 15436374118)) (node (lf 417827) (lf 53331750412305) (lf 1056889) (lf 15369715802)) (node (lf 12684992653) (lf 53332287348761) (lf 3359063) (lf 12684992653)) (node (lf 1396146674501828646) (lf 1941733) (lf 3408255) (lf 1396146674501828646)))) (node (node (node (lf 4764852231) (lf 12416639145) (lf 66527500755017) (lf 16241278992)) (node (lf 29139004497941) (lf 58829174300683) (lf 134706483716307) (lf 133052584837166)) (node (lf 30239724199943) (lf 118211795902611) (lf 3522841) (lf 16643981413)) (node (lf 26941189333009) (lf 120410684874907) (lf 3359079) (lf 26941189333009))) (node (node (lf 10403045515) (lf 499741) (lf 59930565173291) (lf 286748)) (node (lf 118209782145159) (lf 7315497035) (lf 136905641074869) (lf 14630469699)) (node (lf 12416524455) (lf 7852433429) (lf 3424567) (lf 12416524455)) (node (lf 7717953587) (lf 6510338135) (lf 3482023) (lf 7717953587))) (node (node (lf 43433863553039) (lf 1876181) (lf 7584194637) (lf 11678277678)) (node (lf 14698111115) (lf 12322848423038629232654) (lf 1990891) (lf 133054732320846)) (node (lf 1053936882281627786) (lf 12617996333166656798742) (lf 3211591) (lf 1053936882281627786)) (node (lf 7852236853) (lf 106994141352965631956762658) (lf 3539321) (lf 7852236853))) (node (node (lf 5570224147) (lf 1035945575462789254) (lf 132506789224625) (lf 16107462768)) (node (lf 1466531) (lf 62128917192777) (lf 8658034785) (lf 133055537627226)) (node (lf 1433647) (lf 53332287234073) (lf 3539287) (lf 1433647)) (node (lf 101717107957927) (lf 1612345848116297798) (lf 3539327) (lf 101717107957927)))) (node (node (node (lf 13355835527) (lf 16711622825) (lf 136905372803303) (lf 11677319192)) (node (lf 14228553877) (lf 129206509478091) (lf 16309182643) (lf 117659958689846)) (node (lf 127005338443943) (lf 1089990970954121427) (lf 3309861) (lf 133056342933606)) (node (lf 62125695639569) (lf 1810525) (lf 3506535) (lf 62125695639569))) (node (node (lf 13624369291) (lf 1548465) (lf 1630362445917274154) (lf 548892)) (node (lf 48932092846103) (lf 14027432139) (lf 13872528070710125199448) (lf 15704342595)) (node (lf 15637881001) (lf 16443449557) (lf 3359035) (lf 15637881001)) (node (lf 7717937171) (lf 6376054863) (lf 3391859) (lf 7717937171))) (node (node (lf 113811198697611) (lf 56630687948871) (lf 132507057873069) (lf 14362632278)) (node (lf 51131384569883) (lf 114363102478534) (lf 8657936445) (lf 14362124374)) (node (lf 4094042157) (lf 119311441649815) (lf 3342667) (lf 4094042157)) (node (lf 16443154611) (lf 1089999767986790562) (lf 3391869) (lf 16443154611))) (node (node (lf 10403094675) (lf 14027399367) (lf 132506990543024) (lf 16644333688)) (node (lf 1482915) (lf 132505178595533) (lf 3293443) (lf 15435874400)) (node (lf 1360112928808026126) (lf 119311374647496) (lf 3490139) (lf 1360112928808026126)) (node (lf 101167352135846) (lf 128108608643239) (lf 1335312) (lf 101167352135846))))) (node (node (node (node (lf 1138823) (lf 31339772813337) (lf 1044962122311188646) (lf 14362001424)) (node (lf 14161207443) (lf 15638143177) (lf 1666395641519816786) (lf 119858445107246)) (node (lf 1876141) (lf 63228026200147) (lf 3482023) (lf 15436914790)) (node (lf 96768768688294) (lf 52232909840411) (lf 3440993) (lf 96768768688294))) (node (node (lf 22541666230281) (lf 172627352436762) (lf 136905372803273) (lf 786456)) (node (lf 47832447000599) (lf 120410416439435) (lf 7852679253) (lf 126456051843126)) (node (lf 127005875298439) (lf 1744981) (lf 3440943) (lf 133057014022256)) (node (lf 16174686383) (lf 6510321741) (lf 3457387) (lf 16174686383))) (node (node (lf 42333143965709) (lf 680003) (lf 15772442795) (lf 827420)) (node (lf 1946378259) (lf 15906611405) (lf 136905641238713) (lf 119860592590926)) (node (lf 7181033515) (lf 52232775721043) (lf 3522875) (lf 7181033515)) (node (lf 819754100241744018) (lf 12987084341976450695256) (lf 3252619) (lf 819754100241744018))) (node (node (lf 927837190347636870) (lf 127008023060679) (lf 62129722695761) (lf 1876003)) (node (lf 1237135) (lf 1712209) (lf 1711438234393477180) (lf 136353804124246)) (node (lf 15906218155) (lf 118211594469526) (lf 3490127) (lf 15906218155)) (node (lf 16443154581) (lf 958565) (lf 3539325) (lf 16443154581)))) (node (node (node (lf 1335435) (lf 66524279021593) (lf 66528037642343) (lf 15435874320)) (node (lf 7748434236364146507923) (lf 58829979623499) (lf 16443662563) (lf 126455514972206)) (node (lf 30239724216359) (lf 102158438002440724053245970) (lf 3490065) (lf 16108003440)) (node (lf 1450033) (lf 12765570287405265141786) (lf 3539297) (lf 1450033))) (node (node (lf 5033385995) (lf 499765) (lf 9150666052578913616040) (lf 16107044888)) (node (lf 12282159239) (lf 1679437) (lf 112434528969722038816768052) (lf 136351656640566)) (node (lf 8486322024707295297670) (lf 5704933397) (lf 3162419) (lf 8486322024707295297670)) (node (lf 1466419) (lf 14832845004) (lf 3408241) (lf 1466419))) (node (node (lf 25839664226315) (lf 1745097) (lf 7584194667) (lf 16107044892)) (node (lf 6107127827) (lf 12322785372643846045710) (lf 136905574121656) (lf 126457662455886)) (node (lf 129204361715851) (lf 52232641470487) (lf 3195205) (lf 129204361715851)) (node (lf 4094074931) (lf 1859683) (lf 3449251) (lf 4094074931))) (node (node (lf 10035389073414974177288) (lf 127008023044231) (lf 13577380161131920359472) (lf 15704342563)) (node (lf 811043) (lf 62127843434513) (lf 1056881) (lf 126458467762266)) (node (lf 15906349229) (lf 66526426882073) (lf 3408215) (lf 15906349229)) (node (lf 1396146674501828630) (lf 2007269) (lf 3441023) (lf 1396146674501828630)))) (node (node (node (lf 2617434119) (lf 16711622839) (lf 66527500754985) (lf 16643981328)) (node (lf 46731190542357) (lf 99739700883462732043010058) (lf 134706483585203) (lf 136351119769646)) (node (lf 56628540203047) (lf 133605361377491) (lf 3490077) (lf 16644874360)) (node (lf 62125695688745) (lf 14698569883) (lf 3408231) (lf 62125695688745))) (node (node (lf 11476787339) (lf 4094009373) (lf 59930564976683) (lf 1335324)) (node (lf 963870385950048390) (lf 6241787981) (lf 1117027414004498612) (lf 786499)) (node (lf 15637749927) (lf 14564368595) (lf 3473719) (lf 15637749927)) (node (lf 3691405331) (lf 6510338127) (lf 3506545) (lf 3691405331))) (node (node (lf 43433863536651) (lf 125358554317000) (lf 7584194605) (lf 12214255651)) (node (lf 119857170497674) (lf 114912858300615) (lf 1990875) (lf 136353267253326)) (node (lf 1053937981793255562) (lf 12617996332616565440534) (lf 3539273) (lf 1053937981793255562)) (node (lf 7852171285) (lf 133606435250403) (lf 3187075) (lf 7852171285))) (node (node (lf 3422773267) (lf 5973352521) (lf 132506990739664) (lf 16241279011)) (node (lf 1859747) (lf 53331750363153) (lf 8657969249) (lf 136354072559706)) (node (lf 1360113478899417126) (lf 66526963769369) (lf 3359067) (lf 1360113478899417126)) (node (lf 101717107957911) (lf 1612345848116297766) (lf 196624) (lf 101717107957911)))) (node (node (node (lf 11208417415) (lf 1116994424628740264) (lf 132506789404873) (lf 12214255640)) (node (lf 1237015) (lf 113813212455051) (lf 133605898215603) (lf 119858981978166)) (node (lf 127005875314855) (lf 981902380739747986) (lf 3326245) (lf 136354877866086)) (node (lf 11879702701) (lf 6510321755) (lf 3539303) (lf 11879702701))) (node (node (lf 13624500363) (lf 1515697) (lf 1630361895557480490) (lf 13825064988)) (node (lf 10330573028832560988180) (lf 15906480331) (lf 13872528070710125199416) (lf 16107044931)) (node (lf 1400875) (lf 14564368533) (lf 3391803) (lf 1400875)) (node (lf 92487031301390908245950482) (lf 12913153249393756520526) (lf 3424627) (lf 92487031301390908245950482))) (node (node (lf 11745222791) (lf 56630151012359) (lf 132507057627309) (lf 14630469667)) (node (lf 10478164998020038606868) (lf 936862535504150670) (lf 7852630077) (lf 126458199326806)) (node (lf 7315234829) (lf 118211661586583) (lf 3359055) (lf 7315234829)) (node (lf 12685090997) (lf 1876069) (lf 3416479) (lf 12685090997))) (node (node (lf 12013707411) (lf 14564270279) (lf 132506722107568) (lf 100067235512366)) (node (lf 1417385) (lf 132505178595529) (lf 3326211) (lf 15704342624)) (node (lf 97318524510375) (lf 136354006221012) (lf 3318163) (lf 97318524510375)) (node (lf 101167352135830) (lf 128108608413863) (lf 11677319184) (lf 101167352135830))))) (node (node (node (node (lf 1204359) (lf 31339772715033) (lf 127558852591782) (lf 14630469648)) (node (lf 12013756563) (lf 8560262142083443769480) (lf 1666395641519816754) (lf 11677728814)) (node (lf 1876149) (lf 63228026216531) (lf 3514795) (lf 15704342629)) (node (lf 96768768688270) (lf 12765570287955625001034) (lf 3473761) (lf 96768768688270))) (node (node (lf 40133852274697) (lf 172626681348122) (lf 136905372803241) (lf 1875992)) (node (lf 12282159251) (lf 129206509461643) (lf 7852679221) (lf 128655075131446)) (node (lf 6715398561535624495238) (lf 5973385299) (lf 3457327) (lf 136355548954736)) (node (lf 16174686381) (lf 6510321693) (lf 3539307) (lf 16174686381))) (node (node (lf 11543879818) (lf 811075) (lf 15772246187) (lf 1875996)) (node (lf 50029725442067) (lf 8707854109071898132620) (lf 136905641107641) (lf 13825212494)) (node (lf 7181000715) (lf 48934106587207) (lf 3350935) (lf 7181000715)) (node (lf 1089970077883973778) (lf 12987084341976450695248) (lf 3375481) (lf 1089970077883973778))) (node (node (lf 44531361898509) (lf 127008023109831) (lf 13577380161132188991568) (lf 1876131)) (node (lf 10335993998) (lf 53331750412361) (lf 1056863) (lf 14630518874)) (node (lf 12685025453) (lf 1777753) (lf 3539279) (lf 12685025453)) (node (lf 9002857885867424759956) (lf 1876195) (lf 3359103) (lf 9002857885867424759956)))) (node (node (node (lf 1335443) (lf 12416639157) (lf 62129454243913) (lf 15704342544)) (node (lf 1220629) (lf 58829979639883) (lf 16443662547) (lf 128654538260526)) (node (lf 56628003282983) (lf 120410953392339) (lf 3522833) (lf 16241279077)) (node (lf 26941189365777) (lf 14832853195) (lf 3309923) (lf 26941189365777))) (node (node (lf 9597722763) (lf 4094009373) (lf 1925227) (lf 16241279000)) (node (lf 14429642887) (lf 5436448843) (lf 136905641320661) (lf 13825065027)) (node (lf 7046897705) (lf 7852466261) (lf 3359031) (lf 7046897705)) (node (lf 3691421747) (lf 14832795852) (lf 3441009) (lf 3691421747))) (node (node (lf 25839664226311) (lf 1876169) (lf 7315742797) (lf 16241279004)) (node (lf 6107127819) (lf 12322848423588720623630) (lf 136905573990584) (lf 128656685744206)) (node (lf 783720904639398026) (lf 12617996333166656897094) (lf 3293509) (lf 783720904639398026)) (node (lf 7852171315) (lf 63229100089443) (lf 3473785) (lf 7852171315))) (node (node (lf 10035389090457605750792) (lf 963883583378350214) (lf 132507057856689) (lf 15704809578)) (node (lf 1368227) (lf 53331750395921) (lf 1056865) (lf 128657491050586)) (node (lf 15906218125) (lf 53332287332377) (lf 3424599) (lf 15906218125)) (node (lf 1396146674501730326) (lf 1892455) (lf 3473791) (lf 1396146674501730326)))) (node (node (node (lf 10134610055) (lf 136901614297257) (lf 66528037642313) (lf 229400)) (node (lf 12080816274) (lf 99740291179273090748661770) (lf 16309313747) (lf 12214362166)) (node (lf 56628003266567) (lf 120410953375891) (lf 3178789) (lf 128658296356966)) (node (lf 62125695688721) (lf 14698504347) (lf 3424615) (lf 62125695688721))) (node (node (lf 13624270987) (lf 12685050028) (lf 1630362445917470794) (lf 11677319196)) (node (lf 31337759301653) (lf 5436448781) (lf 1103514964915290292) (lf 1876035)) (node (lf 12416589993) (lf 16443416787) (lf 3506487) (lf 12416589993)) (node (lf 7717969971) (lf 6376087639) (lf 3539313) (lf 7717969971))) (node (node (lf 11745222795) (lf 1630279) (lf 110016382146554406048989228) (lf 12215148598)) (node (lf 51129237069845) (lf 114912858267791) (lf 1925339) (lf 119861129461846)) (node (lf 1417261) (lf 119311441748167) (lf 3162443) (lf 1417261)) (node (lf 12416622771) (lf 1053968771944571042) (lf 3219847) (lf 12416622771))) (node (node (lf 5570453523) (lf 7047094345) (lf 132506990739632) (lf 16241680498)) (node (lf 10773348927599370633250) (lf 62127843385361) (lf 3162371) (lf 827488)) (node (lf 1360113478899417102) (lf 136903762043093) (lf 3391835) (lf 1360113478899417102)) (node (lf 101717107859607) (lf 1612345848116068390) (lf 229392) (lf 101717107859607)))) (node (node (node (lf 13355901063) (lf 4093992987) (lf 132506789404841) (lf 13825064984)) (node (lf 30238247673875) (lf 129207314784459) (lf 1099011914909499570) (lf 12214599734)) (node (lf 100617059360903) (lf 1089988771796639890) (lf 3375405) (lf 131957099724906)) (node (lf 132503030849709) (lf 53332555816989) (lf 3359083) (lf 132503030849709))) (node (node (lf 7453250302387237781643) (lf 12617973936) (lf 15906726115) (lf 14362001436)) (node (lf 10330573028832560988168) (lf 14832771277) (lf 13872528070710125068344) (lf 16241279043)) (node (lf 3154485291) (lf 16443482325) (lf 3440955) (lf 3154485291)) (node (lf 100617462112403) (lf 53332690051161) (lf 3473779) (lf 100617462112403))) (node (node (lf 13892706439) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 14631067738)) (node (lf 10478164998020038606860) (lf 114363102478478) (lf 1711438234930479196) (lf 128657222615126)) (node (lf 90673421238059478307651596) (lf 118761685926086) (lf 3408207) (lf 90673421238059478307651596)) (node (lf 16443187381) (lf 827491) (lf 3441021) (lf 16443187381))) (node (node (lf 14161191059) (lf 15638012103) (lf 1085497268139327664) (lf 11677491246)) (node (lf 1482921) (lf 114912791199944) (lf 3350935) (lf 16107044960)) (node (lf 97318524477583) (lf 136354006221000) (lf 3342687) (lf 97318524477583)) (node (lf 101167352037526) (lf 127008828350631) (lf 12214255632) (lf 101167352037526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cae30481970d0d 0x1cb6120824707e5 0x1cbe07480ed07e9 0xb7a398c28104a9) (w 0xd7a399c2e304f6 0x164a39ac3f304ae 0x173429247378bd2 0x1c0a39dc5970e73)) (q (w 0x18a239ec6fb081a 0xdd4316473f86ea 0x1bea3a0c7270dfe 0x172a39fc71d0e7e) (w 0x17342d747438b9a 0xa041c045af8b96 0x1d1e1ea84008e8b 0x1612290c5e90a41))) (q (q (w 0x12ea2e5c5cb0b9a 0x179c2744749881a 0x17a42e3474b8a16 0x1d3e2f485e68e9b) (w 0xf243a8c4e90b02 0x1d562f4853a8ea7 0xbe430647578b02 0x14142cc47598e32)) (q (w 0x171a3aec3f90eb7 0x1d7e274874f8e9e 0x1d3429747618e92 0x1d8e1ba86208e9b) (w 0xb823b2c1350859 0xaec3984767802e 0x16aa3b5c2e10ed3 0x179e2f3876d8bd2)))) (q (q (q (w 0x14323b7c29d04a9 0x4540ba450d8b16 0x148629085aa8ee3 0x19323b9c36d0c49) (w 0x13a23bac6f1073e 0xbe41e445f18be2 0x1de603181888eef 0x1dee1d883b30dad)) (q (w 0x1dec36c83b70dcd 0x1dae3b582e28ef7 0x1bb23bec14502ed 0x14b23bfc6d704ce) (w 0x3dc0de85170baa 0x14b605880e6837b 0x1e0613f83fd0855 0x1e0e17d829d05b5))) (q (q (w 0x13ac255822d09c1 0x11f416084768f0b 0x65420c84688f0f 0x9ec14083628f13) (w 0x164e3b685928f17 0x9ec13882fb04a9 0x1e360eb81c48edb 0x1da23c7c41b08ed)) (q (w 0x17742c14791866a 0x196c00847938bb6 0x1e5628585d88cb7 0x158a3cbc58b0b11) (w 0x162c2b245638b66 0x1e6628185328acb 0x16042bac5e90ae9 0x141e28385428f37))))) (q (q (q (q (w 0x15ea3cec5dd0a79 0x197c00845078a0e 0x1e7e2ba85d88cbf 0x1542331c6630021) (w 0x1e8628e824909fe 0x13a23d1c26705b5 0x16436245ed8bda 0x141429347a58cbe)) (q (w 0x198c02c86c68f4f 0xed41dd86d88f53 0x1b1c03186868f57 0x1ebe10181ee8f5b) (w 0xecc36180630d05 0xa9401f47b18f5a 0x1a1a3d9c6c70cc6 0x423dac6830766))) (q (q (w 0xec437546678cce 0x17a429747b78df2 0x1eee3a681ee8f73 0x15aa2b7c5cd0add) (w 0x14242db456b8bd2 0x195c00847bd88da 0x149c2d985ee8caf 0x1424295452789d2)) (q (w 0x15ae2b585808f7f 0x4223e0c5dd0bb5 0x67408447c3826a 0x1f1e03181868f8b) (w 0x14723e4c54b0491 0x1f1227fc0f709fe 0x12c43e1451d8342 0x3bc26784d107da)))) (q (q (q (w 0x1f161ae82e28f87 0x1f2e33183b10cbd 0x1f3607780f30401 0x8fa3e7c06301cd) (w 0x1e7429847d1834a 0x1f560f882230fa7 0x187a3ebc7930795 0x4840c447d9876a)) (q (w 0x17a42ae47db834a 0x15de2ee85768abb 0x165c1fb456d8ada 0x106c36e47dd8a06) (w 0x13ac38147df8dc2 0x1ce429947e189de 0x1f8e10184ce8e73 0x423f2c1210315))) (q (q (w 0x1f3400846538ca6 0x196632c80108f9b 0x11e23f3c3cf0df9 0x4a223cc2fb08ba) (w 0xa0c215412981de 0x71a3f4c47b08ee 0x13323f5c1db0922 0x11f23f6c3e907da)) (q (w 0xc023f7c281050a 0xb8417182810576 0x16c628285b08fe3 0x1fce32183a10dcd) (w 0xa1e17e841d050d 0x1fd612682510601 0x167a3fbc4a3097d 0x9ac170459f8bd2)))))) (q (q (q (q (q (w 0x8cc0a2822484d7 0x1fee06186430ff3 0x87607e81030439 0x14fc2dec5cd0b79) (w 0x1ffe15d82aa8ffb 0x11da2f4c5e90b71 0xb0422f48018896 0x40409d847d08ee)) (q (w 0x201628485c09007 0x14c2403c5e90b55 0x16e2404c5bb0bba 0x8cc24384e30f2a) (w 0x13023cac4e7036e 0x11ec38f480b8b8e 0x203e1f5845e901b 0x17223abc7570795))) (q (q (w 0x1ee42ec48118f82 0x5ec39c81ea9027 0x1b1c1dc86e6902b 0x20662ea84f6902f) (w 0x206e07b80030a2e 0x16ea40ec375097d 0x20240f6481f8bba 0xd240f64821890e)) (q (w 0x14042e38531097e 0x139c2dc85bb0a16 0x7b43a684be8693 0xd24244834d068a) (w 0x63423d434589ce 0x16e60a2817a8693 0x7c2411c2090c49 0x1652404c4871012)))) (q (q (q (w 0x1c0a412c5bb0bba 0x13dc00148239046 0x9ec13944f789f2 0x209e1ba83ca89f3) (w 0x16b2414c79d0b29 0x20b6272882b8f82 0x1222417c4a109c1 0x1f4c0f848318946)) (q (w 0x1302419c1b70442 0xb7a3a6c1ef0e9a 0x54a27cc2e309f2 0x1774291483582c2) (w 0x8fa41cc53d106f 0x20f60d4883b846e 0x1a5241fc0fd01fe 0xed43694841828a))) (q (q (w 0xed434c48438e02 0xed436a48458d3e 0xed436248478e06 0x95240bc8170762) (w 0x6dc113484985fa 0x213608a817a9097 0x138a284c5090a89 0x8cc27145458946)) (q (w 0x2072427c4e7074e 0x274073481d8412 0x3d41f383d890a3 0x214e3aa85d887b3) (w 0x190c11984e30446 0x30c27381b70fe6 0x215e22584e090ab 0x11dc23d828305fd))))) (q (q (q (q (w 0xd16251834490b3 0x216e36383b30d85 0x21763d5877b0546 0xf2c2e5c5cb0981) (w 0x202e206880a90bf 0x218617c819708d9 0x1034260486389ce 0x219e0db848a90cb)) (q (w 0x216a403c8070915 0x20dc2dd485b8f56 0x20de3e982208b77 0x61a2d9c5b30b49) (w 0x61a434c16302ce 0x20a4425486b8262 0xf3c08a814507f2 0x21be0db822290db))) (q (q (w 0x1682438c1450875 0x21ce29885a18bba 0x21d633183b50cb1 0x88243bc213047d) (w 0x107423a48798a12 0x1486290817690f7 0x17c3d483b10f49 0x7aa3d2c8170592)) (q (w 0xec4376487d822a 0xec4377487f8df6 0xed436648818dfa 0x8243ec46cd8df6) (w 0x15a23ecc8471046 0x220e2a585698baa 0x217a442c2490616 0xfca42fc2f9081a)))) (q (q (q (w 0x17542ab48878816 0x17c03186528aaf 0x11f420584c08bab 0x219627388649113) (w 0x1392445c10b03dd 0x6b40fe488d889a 0x17c00e80e6911f 0x224e13e82709123)) (q (w 0x11aa44ac36506c2 0x17342cb4897889a 0x173639d83f88b2f 0x2266094813303f9) (w 0x12f244dc26705c5 0x841b247bb8f76 0xce412a489d803a 0xafc3c58361113f))) (q (q (w 0x228e03182de9143 0xf3c29c88050915 0x98416d480583e2 0x229e06880e6914b) (w 0x11a23c8c79106c5 0x10ce0ba83f50866 0x5d2454c26906c9 0x952455c1ef0e72)) (q (w 0x112c1a448ad84fa 0x13440ef84b6915f 0xfc421c48b18996 0x148c2d2846902ea) (w 0x142c28085050b56 0x89429d853d0a82 0x5142738233089a 0x140625184bc87e3))))))) (q (q (q (q (q (q (w 0xd7a29dc7c50731 0x128426545a585aa 0x176423484df0816 0x10ca3e2c4e70b56) (w 0x14142d585250b32 0x14cc29a850b0a06 0x82420681ef0a5e 0x10a2219c11509ce)) (q (w 0x140e26584cf0276 0x139c236859307ed 0x142e0cb84328a0b 0xb8a297c14d0315) (w 0x1ef4295453380c6 0x164e09981288a57 0x422ccc8990401 0x20642a546198c32))) (q (q (w 0x8c2a5c2490006 0x2fc04a8091004e 0xfb44584023817a 0x102c26647bd8996) (w 0x3da44cc2031033 0x32c31f47a18f42 0xe8427248b38dae 0xf5a45ac4e7089a)) (q (w 0xed437e43d787ce 0xed434348b78d9e 0x21405a48b98d02 0x22f613e826e9177) (w 0xeae1d582510759 0xf621d6c58b0b69 0x83c28e45b587fe 0x23060df81fc917f)))) (q (q (q (w 0x12fa28ec51d117e 0x128c3a7c4e90e9e 0x230e3a883c4917f 0xe1c462c5770bd5) (w 0x13bc1ce88c789d2 0xa442a548c98762 0x9ec203428b8516 0xb1422f42918506)) (q (w 0x152e0d4847688bf 0x11f2465c44d086d 0x102c23e48cd8836 0x11d40b4845e919f) (w 0x524084445f88fa 0x2346091811b0022 0x1da412a82c10891 0x134c19048d38502))) (q (q (w 0x99c1b248d589ae 0x21ae435818a91af 0x236601d803305bd 0x1e6e1c4879b0789) (w 0x119a1d6c3ad0b11 0x119a179c40f05e6 0x17ac27448db85d2 0x237e1d388c291bb)) (q (w 0x186a470c39d1185 0x17742f548e386ea 0x17ae27485db8bb6 0x154412448e589be) (w 0x239e02c80e68aa3 0x186a474c2e5078d 0x162c2b848eb86d6 0x13a42ed84e48ae3))))) (q (q (q (q (w 0x23b605a80e68bb7 0x13a411385090be5 0x23c642984e491df 0x14e2479c2330446) (w 0x7b42f985398a92 0x7c1b048f589d2 0x6c16d48f786be 0x23ac34148f985be)) (q (w 0x23f6119822291f7 0x13922f7c5ef09d1 0x16262c4858b0bc6 0xd7a47fc53903e1) (w 0x9ca480c8f704e2 0x134247cc2db11f2 0x740944217842e 0x13a2481c1fb03fa))) (q (q (w 0x2140fe45e78bce 0x100c09984d0920b 0x20ac26f49078846 0x84137490988ce) (w 0x1022485c4010806 0x23723b2c4010eca 0x89429ec53d0bba 0x243620d84ca8bbb)) (q (w 0x10a2487c29b11f1 0x12842714911826a 0x24560f2808c9227 0x92248bc38106c1) (w 0x220c124454f8a9e 0x15ee2c5857a9107 0xf1a29ec53d0445 0x23141c449198ea2)))) (q (q (q (w 0x246e06588c589d2 0x138a48ec26706bd 0x106c23a485390a6 0x248612b82d0923f) (w 0xf5a491c215099d 0x3cc0e343d781ea 0x49e0778126838f 0x12da096c0ef0259)) (q (w 0x3d41ed44b787da 0x53e078814e87b7 0x54a0a8c0f102a1 0x3bc095415381e2) (w 0x1e061f487808257 0x71225ac3ed0969 0x3c40aa41c581e6 0x10a61f4842882ab))) (q (q (w 0x1182216c3e90859 0xfa4215446187d6 0x1e36079878c8857 0x17523f5c0f30fd5) (w 0x3c441a45d580b2 0x1d262788748906b 0xa5214bc243052d 0xf9425642958486)) (q (w 0x115e1f18456895b 0xc32185c2450615 0x90412f430d848a 0xf4e07683d284bf) (w 0xa1a1e8c0ed07a1 0x13cc40e428784c6 0x14be02b852e903b 0x1e223bbc4f50eed)))))) (q (q (q (q (q (w 0x3ac0de478989e2 0x1476007851c837b 0xa2a468c0f111a1 0xec4470428b8486) (w 0x1e6e1d8879a91c3 0xa42fc4f510bd 0x13f400144fb89f6 0x13f628b80f68007)) (q (w 0x3da28bc51901ed 0x147c0af40f78a36 0x9262a6824882bf 0xef213cc55504f1) (w 0x17cc27443bd8afe 0x14462c5851089d3 0x143a28ac58b0a29 0x1524289450f8a92))) (q (q (w 0x9262eb82488a27 0x13ea28bc5c50a2d 0x15f42a744fb8afa 0xe2a380028a33) (w 0x42077c0ef0021 0x3d400840fb81f6 0x3c6078801081eb 0x42079c0f30021)) (q (w 0x19ac00840f981f2 0x147e33b80108a37 0x422a3c6730021 0x19ec00845498c6a) (w 0x153e33780108a9b 0x422008c5fb0021 0x3408440098012 0x3e0078108801b)))) (q (q (q (w 0xf42084c24707a5 0xf7c08443d1848e 0xf461ef83d08213 0x1e021e9c3e707b5) (w 0x1eac3d843db826a 0x15f627788e08aab 0x20b22bfc1e7001d 0x8cc29e458b889a)) (q (w 0x175e06588fc8b8b 0x17ce006800901e5 0x231a2fdc57711b9 0xb1423d4635851e) (w 0x104c20a87a08cd7 0x10562f3846a8827 0x7f2337c21f0875 0x15b41c6467386b2))) (q (q (w 0xb6c01b82aa871b 0x5a4407467785c2 0xe2a33dc47508fa 0xe2a3c0c0cb0bf6) (w 0xe8406584e50f3e 0x12bc48647b18466 0x1a4422685da905b 0x231e2f384668bb7)) (q (w 0x1382470c0850639 0x1c06a48fd9056 0x176e2ed868e924b 0x249e0e180a703f9) (w 0x1a42494c41b08bd 0x113420a492b889a 0x24b609881fa882b 0xb42497c26d06c9))))) (q (q (q (q (w 0xa2a028c05104ba 0x1e7c1c443098612 0x24c62f584e28f3f 0x8cc065879f09c5) (w 0x24c611989308f3f 0x138c2eb84830711 0x17643ce85771267 0x32c119874b11ba)) (q (w 0x24de24184e2926b 0x3ba49cc0a506a1 0x1284242493b8032 0x115c28c85a8927b) (w 0x16a601b865288af 0x1e7a009c0131035 0x114c3d0479f8742 0x344329493f88aa))) (q (q (w 0xc0c1b0494181a6 0x251622d84769287 0x138c10184a1099d 0x25260fb8360928f) (w 0x24ce1d080cb1265 0x1e7a4a5c21509a1 0x144c011479f860e 0x95c1b2494d8ba6)) (q (w 0x254600d8364929f 0x122a186c8830619 0xc0c1af4883879a 0x214190495384ae) (w 0x10024aac36306be 0x10024abc265083a 0x994200495987a6 0x11ec141847684cb)))) (q (q (q (w 0x25761d3863692b7 0x121c24280770615 0x24be059892e80ef 0x194a4afc27d0701) (w 0xac421b4961862e 0x1e4c1e242b18572 0x9fc20142b989c6 0x9b41b149638812)) (q (w 0x259e04381fc92cb 0x11fa337c66f0715 0x96c1a749698896 0x93413d895492d7) (w 0x92c20e867a92db 0x25be25084cc883b 0xd8a4b8c0af12c9 0x85411f4973815e))) (q (q (w 0x8cc2c483c692eb 0xbac2fe4977874e 0x25e44ae83c692f3 0x25e634385f10f2e) (w 0x100c2008021024d 0x7fc0eb81c692f7 0x2b4092897d8402 0xd84054865292ff)) (q (w 0x12c49048f791ee 0x952490c0e706c6 0xddc12a4981884a 0x1084200498386f2) (w 0x9962108264930b 0x22c24b2c0b312c9 0xafc3984987867e 0x109445847318672)))))))) (q (q (q (q (q (q (q (w 0xc3c4a44989849a 0x242c268840312f6 0x106c4c489071162 0x25864b0835e9293) (w 0x262e12682831161 0x12122adc0030ab5 0xfda4c6c5ed0b7a 0x844267498f8816)) (q (w 0xc2618283089323 0x7fa4c9c3670af9 0x25aa4cac36507fa 0xf14343496b860e) (w 0xd9c4cbc74b0b02 0x266e172847a9333 0x25ea4c8c4b11321 0xa0420e4907920e))) (q (q (w 0x2676257837b083b 0x24024cfc33506f5 0xf5413249a18606 0x24ce119893287ab) (w 0x10024d1c45904a9 0x9f447c49a584ce 0xc0c47b48f985b6 0xf3c1f948f7870e)) (q (w 0xb6c3d182570d1a 0x1a4c49a8636934f 0x26a625984ce926b 0x1d9e134876706c5) (w 0xa5a4d5c2e51231 0x4a214bc7c90aae 0x230a2abc4270836 0x23a44d348eb91d6)))) (q (q (q (w 0x102c2c085970532 0x26943a585ed04aa 0x135c34783d304ca 0x1a2c341891d061e) (w 0x9964bc86810d26 0x99249cc36b1271 0x1a144cc868711d6 0x19ec4954265926a)) (q (w 0x22c4250825109be 0x24ae347868b0996 0xfcc152825712c1 0x25863b383cf134e) (w 0x1a3c4b0840b1255 0x165c1e382e50d26 0x1d2c2f685810bb2 0x25e4340868309ae))) (q (q (w 0x99434688eb0d0a 0x9964cc8687126a 0x1e8c3b385a905c1 0xeb423545a984ce) (w 0x16a4042836288d7 0x194a2d4c91d04ce 0x1e4c27148eb8ece 0x24ae47188c28f27)) (q (w 0x1a1a124c2490aa5 0x99434a85539256 0x24ae14482de84cb 0x8fc205818d08d1) (w 0x170c2564935899a 0x23a42d444ad8a32 0x1a041b3875111f6 0xa3425645a992f2))))) (q (q (q (q (w 0xbcc26f866f065e 0x16ac2ec857b0b42 0x1d2c2f888dd045a 0x1a14347844d0bb6) (w 0x19fc34484d509a6 0x16a434686910902 0x74c19784ac851b 0xcbe15382de83a7)) (q (w 0x12b618c80ab06c1 0x74e27281d309bd 0x1a1c132828d132d 0xa36343899711c6) (w 0x16a614e805905bd 0x21222e1c29b05b5 0x124c4d245db85f6 0x19be20d890d123a))) (q (q (w 0xd8426781f5093d 0x23aa0fac311095e 0x19ea471c2fb0b52 0x23a612a82fd084a) (w 0xd82452c2fd1149 0x92c48748eb8632 0x194c2d488e8921f 0xf5c34584ad03ea)) (q (w 0x1d9c34a84d30cde 0x1d9e4bc868106ce 0x23dc18c84310e69 0x135434285a911c6) (w 0x74c22584750816 0x19fc34483c704ea 0x1d2c2ec85810902 0x17b42cb85f10af6)))) (q (q (q (w 0x134c347866f0d1a 0x25e4340869506ce 0x20c3c641d3855a 0x10c61b084cf093e) (w 0x74c4748311095e 0x134c1eb868b0ece 0x1a0434a83670cde 0x7d421841d392f2)) (q (w 0xbec4748311095e 0x19bc26983d703a6 0x1a544bc86810d16 0x1a1c4cb88fb06ce) (w 0x19da0e9c28d04ca 0x7640e241f584c2 0x19dc13f867a838b 0xbf412584d509a6))) (q (q (w 0x74e2a981d284cb 0xf22146c75f0981 0xb641cc443186d2 0x25740e9455386ca) (w 0xcd419041d38d0e 0xd8c042891c8b53 0x20446b466f84ce 0xa143b246778112)) (q (w 0x171c25d46818802 0x1d9e13189848e6b 0x11b2471c2bd05b5 0x23a617c8777075a) (w 0x202a47bc30706a1 0x15b41aa480b8e96 0x141c1124387870e 0x23ee0d681fa8adb)))))) (q (q (q (q (q (w 0x246a4aec0cb0711 0x13bc343491b860e 0x106c20041d383a6 0x25e626a88b092c3) (w 0x8fa4c2c21b09a1 0xf124cbc229031a 0xcec25b45898b12 0x1dda4d6c4cd1333)) (q (w 0x1332235c2f908d6 0x12dc266477783c6 0xae61d382b8935f 0x3ba4d8c23309c9) (w 0xb8a4d9c01d010a 0x22a413489b58726 0xd8c19a876a936f 0x24fa4dcc8a904d2))) (q (q (w 0x1e6a20bc4170832 0x11cc0c4479b873e 0x61a4dec3fb1377 0x13541e949bf833e) (w 0x62a4e1c4011383 0x62a4e2c86b0256 0x1e4a4e3c189106a 0x54c0c247938946)) (q (w 0x272e220847a9393 0x137c1e5844b1335 0x17242e887c10f2e 0x174603182e089bf) (w 0x25aa470c33511c1 0xdfa1c6c307071a 0x4aa1bec37d049a 0x2c05a437f826a)))) (q (q (q (w 0x266e06587f892d7 0x225a4e6c10b0315 0x176442749cf8b62 0xcc1cc49d18eaa) (w 0xa9416d82e30e62 0xbe43eb888c93a7 0x261e4c384ca8faf 0x275611983a70fad)) (q (w 0x26ce1af89b306c5 0x1fa24ebc1b703d9 0x20824ecc0fd033e 0x221a4edc4a30412) (w 0x128429a84cb0eb6 0x190a410c82103da 0xe6c27188878466 0x277e239818693bb))) (q (q (w 0x5e24f0c7bf02ed 0x278e273852b8a56 0x148644b81450a41 0x7ac05082051035) (w 0x211431281b703e2 0x664201810b0242 0x225c149840b0336 0x15742d882cd08ce)) (q (w 0x17942ec85e10a72 0x139c176844d111a 0x12c33086f70d6a 0x95c03886090f5a) (w 0x22dc421839b04e2 0x8cc26a84d707a6 0x9f406883990c86 0xc5c054836106ca))))) (q (q (q (q (w 0x155402e805710ea 0x66e031881702e6 0x66c37f89290701 0xe6426b88a10672) (w 0x9f413886f901a2 0xc5c054836506c2 0x18c40b805710ea 0x66e02e81730aaa)) (q (w 0xa4e23e878705fd 0xd841b2827d034a 0x15c43a83170152 0x1554031881700ba) (w 0xaec17f45e182e6 0x279e26b82a893cb 0x2794138891f0701 0x9f44f382bd04a2))) (q (q (w 0xc5c054836106ca 0x5cc2aa805d10ea 0x66c02b8063102e 0x2e406c806c857b) (w 0x7c40f5822309ca 0x189432181b70466 0x6140858121108a 0x10ec44b813d031a)) (q (w 0x14242d087c10b56 0x157c2ae850f0a72 0xbb422682cd0ace 0x22dc42182bd0dfe) (w 0xa244f3829f09aa 0x95c13e82710336 0x2a418b836506c2 0x155443a8609102e)))) (q (q (q (w 0x15c3d6805d00c6 0x1b60b984e70096 0x227206cc0a9114d 0x2bc07389c70726) (w 0x364150829f10ea 0x271a0cdc81710b6 0x21d444e829f89ae 0x216c40b80d901a6)) (q (w 0xa8640b839500da 0x69437f82ed112d 0x88409e8187031a 0x14d429885b10f3a) (w 0x150215ec06d09ce 0x1bfc11082ed139e 0x62c0c681a5027a 0xaf40f8810b0312))) (q (q (w 0x1b427384d7116e 0x211404e88170d8e 0x6dc304885b0162 0x211440b84d51086) (w 0x39c443885b0162 0xd8a150c06d0542 0x2bc33142bd8b52 0xe4e04180f2859b)) (q (w 0x143e05a87db0fe9 0x9cc0c481210169 0x143c139455584f6 0x9ec036835d063e) (w 0x15760d287f48a1f 0xf3c26589db0e05 0x1a7c37d837f036e 0x155405882670c4a))))))) (q (q (q (q (q (q (w 0xebc19f855d0312 0x143c1cc82bf0e62 0x135c26a86fd0e02 0xa9406985331146) (w 0xa8403686f90cc6 0x21744e3450f813a 0x2bc00f801d0a66 0x11cc4e14555800a)) (q (w 0xb8441a89c50fea 0x7c411988368abf 0x135438081b70c86 0x2742af8187027a) (w 0x271c08580a70d3e 0x143c00580a910ba 0x157e03682a10aaa 0x271409580fd02a5))) (q (q (w 0xa0c4e14567938e 0x1be4170855f04aa 0x2a442e85670532 0x1554287800b014e) (w 0x79a2afc06d0542 0x190c0078233105e 0x61c11d823d033a 0x1bfc226843b027a)) (q (w 0x14c42d987c10cf6 0x1c040db81f10a6a 0x157c1fe82d509aa 0x271c08585670236) (w 0xa2442e82990dfa 0x2c04e86f909ce 0x1a7c03c80830152 0xa842aa850f014e)))) (q (q (q (w 0x208c1a2407980da 0xff40db89870e06 0x1cc413989c70e02 0xe6413d84d709aa) (w 0x1a7c03c85331146 0x20404280a70db2 0x1554287800b0152 0x1e6150806d0df2)) (q (w 0xa7c01083970a65 0x34c06886630103 0xa84036807901ce 0x271401c856680f3) (w 0x14cc3ff82e08237 0x143e10a8380868b 0x594007455f84a2 0x83c0c385a988ee))) (q (q (w 0x171c43286ff034a 0x1c041e783f90e6e 0xcec38183db093e 0x1be42af82551306) (w 0x98412b810b00da 0x1dec150826710fe 0xd9c101811900f2 0x21c04481fd06c2)) (q (w 0x99c07783d70236 0x1dec150834504d2 0x1bf403680e700f2 0x7f43f584cc8e63) (w 0x10a4282873d047a 0x6943edc18d0dfe 0x95c133812b10fe 0x1e2c299818710d6))))) (q (q (q (q (w 0x236401d803905ca 0x42c39880050016 0x39c03c877b0542 0xe44e3473180da) (w 0x1b407387310316 0x16d423884488e63 0x42c17284d30fb6 0x99c095887f04ae)) (q (w 0x1e2c299818710d6 0x236401d80390a5e 0x1dec15080050016 0x1cc403680e700f2) (w 0x16d611e81fc88e3 0x3bc33b8087138a 0x39c03c877b0542 0x1f6e036818708e2))) (q (q (w 0x14cc3ffc79105c1 0x152a41ac2691152 0x1fa241bc7f50882 0xf6c3fa88370882) (w 0x24fa41bc6f906ee 0x104420781d5012a 0xfdc06e84e309ca 0x1d543ad85150bb2)) (q (w 0x8cc11285410a86 0x1ad427386250fe6 0x1bfc32186610dee 0x1cc406188370eda) (w 0x1f6c0be813d0216 0x95c1b0867710fe 0x20d4077808906ca 0x1b407384710df2)))) (q (q (q (w 0x25603c877b0542 0x1f6c04a844705bd 0x1e43bd88350e62 0x25637c806d0542) (w 0x68411d823d0afd 0x134c38088550942 0x1ec0b082010d3e 0x198c0c4818b010e)) (q (w 0x1cc42388835012a 0xa8403686f901ce 0x89203dc0790ef6 0x11b42db85090466) (w 0x10a437f84d10e7a 0x32c0d081a5047a 0x63437384e70c86 0xd6c1308267027a))) (q (q (w 0xf445182e50a66 0x2a4331818b0312 0x1ec2aa80790ef6 0x1bf204ac06d0542) (w 0x69426986ff116a 0x1f04112813d030e 0x6dc380806d0f3a 0x254085809d0faa)) (q (w 0x1a7c37386430196 0x1e43bd807b0162 0x1f0c13387f082c3 0x5f40d2819d138a) (w 0x1f0c1ad853288e3 0x11c40c38149007a 0x14c40f782031046 0x1f540db870102c2)))))) (q (q (q (q (q (w 0xa842aa80a90cc6 0x190c37380cb00da 0x2c434f80950216 0x1ec04e80790ef6) (w 0x2252036c6430466 0xe5444e4079862e 0x2bc0738005053e 0x205c02e83b30d86)) (q (w 0x162a03dc06d076a 0x2561198897074e 0x18f430186d105f2 0x6340a688b7034a) (w 0x3640c4818b0cb2 0xecc1da86c309ce 0x53603d881700da 0x1b4426b87d7116d))) (q (q (w 0xe9c40b84e7034a 0x58603683b50c7a 0x1b44423841b0bc1 0xf2c42782f90946) (w 0x150c3aa87970bb2 0x5840c2813d0442 0x9c431e8233074e 0xd941b0836704fa)) (q (w 0x39443a8603062e 0x139c0db814d00ae 0x1b41d983b50d86 0x1354421807b102e) (w 0x34443a414d902e 0x18f20b0c81701a6 0xa7e1da84e713aa 0x22dc14f82930da1)))) (q (q (q (w 0x180c13883fd09ae 0xd840bf836704fa 0x2a418b80d906ca 0xecc1da86c301de) (w 0x1ec0a6881700da 0x211c3ec87f68527 0xdfc23a42a189ce 0xe6416282bf1252)) (q (w 0x171c15089830336 0x210c0db81f10f72 0x7a440b86cb09aa 0xd9c04e814d0216) (w 0xecc1da86c306b2 0xa4c02b80e700da 0xa820cdc07b02c2 0x2402150c84706ea))) (q (q (w 0xc3c33d835f07fa 0x11c640b825505fe 0x9444bc841b06fd 0x171c150898908e2) (w 0x210c0db81f10f72 0x205c365819b09aa 0x2740a6810b03d2 0xa4c02b80e70c3e)) (q (w 0xecc361807b02c2 0x22320cdc06d076a 0x6dc11981f11026 0xefc26a88430c7a) (w 0x180c0cd86d1053e 0x534085881709ce 0xa4c02b80e7013a 0x1b41da807b02c2))))) (q (q (q (q (w 0xdd442f407b916e 0x205c26b807a829b 0xce4154839880f7 0x100c264838104a2) (w 0x9f4138812103fe 0x1f3418b836506c2 0x2c4073805700ba 0xed4361807b108a)) (q (w 0x13541e9806d0766 0x271a0cdc81709ae 0x34c0718161023e 0x205c26b807b108a) (w 0xa4e09081fe80f7 0xe6203dc07b0335 0x1fd4180831f057e 0x6241e9840308e6))) (q (q (w 0x9cc09084d709aa 0xa9429988a304f6 0x2c405380ad0cb6 0x18c073806d0766) (w 0x2c476819b80f6 0xc0214fc07b00c6 0xd741cc82bf034a 0x18c0738189053e)) (q (w 0xa9429988a304f6 0x4cc41d429f80f6 0x4ac0a4817d01fe 0x14cc0318267138a) (w 0x2c14f80b5054a 0x66c03d806301ce 0x1b840d28186816b 0x1f04110888d027a)))) (q (q (q (w 0x42c0f885310f3a 0x271c36f81b70466 0x1b8c31f83a709ae 0x66c34d809d09ce) (w 0x1ec03180e7016a 0x66e26a806d0766 0xa7e07880ef0315 0x18c05a819b01b2)) (q (w 0x18c073855500f6 0x20414f40b580f6 0x18c05a80d301a2 0x2bc41a408180f6) (w 0x157c0fe40b580c6 0x98422385670556 0x271428e81868337 0xd941b0819b063f))) (q (q (w 0x197c33b80870112 0x2d403180e70076 0x20437583b30dae 0x66e03d806d0762) (w 0x10ac10785a90601 0x4640be855f1306 0xc7c130820103fa 0x39c043808906c2)) (q (w 0x228c29982670cbe 0xecc36b80b50336 0x1b41d880810dd6 0x1d5a1dfc07b00c6) (w 0x134c379884b074e 0x4f41df869d0236 0x99c06184e7063e 0x66c45182e50a66))))))))) (q (q (q (q (q (q (q (q (w 0x2241b083670c82 0x39c37580b50cbe 0x20436b807b00c6 0x46e03683b30762) (w 0x1fd421484cd0701 0x7f43f5823d034a 0x21ac0058261047a 0x2d42998267138a)) (q (w 0x20437583b30dae 0xe40c3806d0762 0x66c45180e70236 0xc8218fc07b00c6) (w 0x61c005849b0aba 0x46c01c819b1146 0xd8403d806301ce 0xec404086d7063e))) (q (q (w 0x61c2da806d0766 0x99c08d8039138a 0x18c073819b0a66 0x1bac1d986d7016a) (w 0x1ec03683b10102 0x4ac13385328237 0x6240c38133007a 0xf44e2419b80c6)) (q (w 0xc7e17082df04ce 0x8241ba894d10c9 0x10a415684d10dea 0x69432083010de2) (w 0x9841ad823d0342 0x21fc4e2803d0a66 0x274359865d0dd2 0x181c015869d0c46)))) (q (q (q (w 0x2c4054865f063e 0x1b5c37580b50236 0x20403d80630766 0x26921dfc06d0762) (w 0x25b4141835f092e 0xc7c0d283010fe2 0x14cc14e80630162 0x2a432f83bf04ce)) (q (w 0xecc36b80b50236 0x1b41d880810dd6 0x3fc41d43bf80f6 0xf429982670256) (w 0x6240c3819b0292 0x197c0588063077e 0x1b5c05a811b0152 0xec404086eb0766))) (q (q (w 0x197a036c07b00da 0x49a03dc0af0152 0x2062008409026a 0x1bf205ac1450df9) (w 0x49e380811b89a6 0x88c11281b7028a 0x1bf20cdc06d0d0e 0x135c05a43bf89ae)) (q (w 0x9ae02f826a816b 0x6b40db82011089 0x147641c822088e3 0x1ce40f8453382ee) (w 0x10222aac115109a 0x99c040455d84ce 0xf3c26b854e8abf 0x88c2a0875b07f2))))) (q (q (q (q (w 0x20a41fc45678466 0x4540db85668aff 0x162e4da83648acf 0x95c13385670a35) (w 0x195c26a851f0b16 0x3444a085490f9a 0x23ca2b3c0c301a6 0x1bbc224844b074e)) (q (w 0x1a1427381b710da 0x7f22c5c06d0762 0x4a407f8133038e 0x162c34e85a992fa) (w 0x95c3bf826707b2 0xe4061834305c6 0x1f2c1d886410076 0x120403680e10ace))) (q (q (w 0x16d60cb86068b17 0x11dc22583a71361 0x102c30381970de2 0x17640ba83f7031a) (w 0x15043aa87a70eb6 0x95c036868509ce 0x1fe41a183b10efe 0x1a1406186ef028a)) (q (w 0x134c2f0c06d0762 0xd0c171877f022a 0xec432086850076 0x1b5e03680e10ace) (w 0x1bd41ba83a70795 0x150c3cb82150c46 0x8040ff81ad044e 0x1bbc2f081450216)))) (q (q (q (w 0x236417182e509a6 0x1a1401d80c309ce 0x159c36b869d0c82 0x1bcc1d8806d01c2) (w 0x159c3e583b10b16 0x1caa2c5c06d01c2 0x30c1f845e180da 0x178403686430d0e)) (q (w 0x1f121f8c58b0dfe 0x112c16087551306 0xf640db84490bae 0x141439e84d30e02) (w 0x17840368687022a 0x16a236bc2e507de 0x1fcc36b869f09a6 0xe43db80e100da))) (q (q (w 0xfbc32186e70076 0xb8c12b87cb11b2 0x1f2c01d83f10dfa 0x1bfc03680e10ace) (w 0x23c40cd43f18b16 0x16a4224869f0896 0x1fcc11984d307b2 0x384061806d09ce)) (q (w 0x1f2c321803b0072 0xe8411988f08337 0x1a7a36bc4e71336 0x30c38085a910da) (w 0x1cc6036868701c2 0xfdc08b810f1035 0x37404980910826 0x1c0c312875b0a2a)))))) (q (q (q (q (q (w 0x15042a18451089e 0x266c11986d706ee 0x1cc418887f306c2 0x95c192819b0dfa) (w 0xfc446c82e30eda 0x1b9c321889b10fe 0x1ad437b86610d0e 0x1f2c015803b0b16)) (q (w 0x3842b387b70186 0x8cc429403b80da 0x127c3f984a11336 0x10bc43683d70e02) (w 0x1b4343887f09ce 0x7aa0cdc6430dce 0x1e6431280dd016e 0x1f542a1853f0a2a))) (q (q (w 0x134c38081b70bae 0x1b9c06183a10466 0x1bf40368687022a 0x30c321869f0336) (w 0x95c036859910fe 0x1e8205bc0e106ca 0xadc0ae8277025e 0x138c27281d50666)) (q (w 0x37406f83cb03d6 0x1e5c3cc85d907ee 0x14fc3aa875b0a2a 0x6dc11185410a86) (w 0xe9c11984d30de6 0x1ba406184e70dde 0x1a1408a86b30cba 0x1fe2097c06d0762)))) (q (q (q (w 0x1bcc24f84a113a2 0x4bc217886d07ae 0xec434286410d3a 0xd8412b8367016e) (w 0x22443f859906ca 0x159c01d8677010e 0xee07080c300da 0x22644b83ad0795)) (q (w 0x38401d87b71371 0x4be0db8488816f 0x38401d89b7016d 0x1bf422686d68077) (w 0x2de036868709a6 0x208c39e84a30f75 0x49a0aec4e70e06 0xfbc381815d0866))) (q (q (w 0x1b434381150bc2 0xd6c14482dc824f 0x225c3e288cb05ca 0x576273844d079e) (w 0x1124161816f0091 0x1bf415382df007e 0x2dc38083d902ba 0x1e9c2d98175027a)) (q (w 0xfbc29a87b90b62 0x1a1c08a86430bc2 0x1a7c312812700da 0x49e01d809d0162) (w 0x57605881b70d3d 0x66e1ad83770ed5 0x7c40ae80b70e01 0x1f2c34f8115024e))))) (q (q (q (q (w 0x27405480b1015e 0x1b9c321806d0d0e 0x2de01d87f301ce 0x11a2093c03b01cd) (w 0x133c20584a111fa 0x8d422a819b09a2 0x1894103820509fe 0x139c1018823024e)) (q (w 0x178433086f70df2 0xd0c1648383077a 0x27405a88aa82bb 0xec08a815d01ce) (w 0x190c2f0806d0d0e 0xec296869f016e 0x5763f68714816f 0x102c427882b08d9))) (q (q (w 0x139c26784d10942 0x190430382f90336 0xf6422441d58762 0x1bbc153823589a6) (w 0x16c43e288970896 0x66c09e85350f72 0x75410188ab03de 0xbe432083a700f6)) (q (w 0x139c04e85b50c0e 0x8240a6419b8762 0x5340cd86f4829b 0x4543208607074e) (w 0x1b43db86850c46 0x39c05b83b107de 0x1284427414d8076 0x102c1b384cb0337)))) (q (q (q (w 0x1e5c3e088630796 0x14d429b85310b62 0x45417c84e703de 0x904124825e83ab) (w 0x14141f18453009e 0x1284205890913c6 0xdcc1b784cf09a2 0x92617c84e706ce)) (q (w 0x218c205819b0999 0x161c2c185b10f82 0x75410182490796 0x66e17c84e7022a) (w 0x97e2d687c11361 0x66c347844d112e 0xbe4164834309ce 0xd9c265419b89ae))) (q (q (w 0x8cc3ca87d70942 0x97c233840b09ce 0x113426a8693079e 0x135c0cd81970d1e) (w 0xbe404e806d09ce 0x92429c87ae8337 0x192c44b80890b6e 0x18dc08a819709ae)) (q (w 0x1b427382f90336 0x66e04e82c90686 0x6540e581b90025 0x7c40f783f90322) (w 0x14c42ca817502f6 0x51421c85a10a46 0x13542268613079e 0x4426b802b0c1e))))))) (q (q (q (q (q (q (w 0x454300860b0bf2 0x1b40cd85fd0027 0x64605780a9013a 0x1cdc268840b07e9) (w 0xf3c2d583670406 0x18ac44b808903aa 0x185c26b82f9032e 0x45426a862f0026)) (q (w 0x1b427381910c36 0x4e05780a9013a 0xe9c29d82a50a91 0x2a405b80130736) (w 0x53401d80e7015e 0x22615f83008027 0x64617182df04c2 0x66e15281958a76))) (q (q (w 0x2bc05484630a9a 0x4c0a6803b01ce 0x153c28580108027 0xa8c15286530c32) (w 0x274231806d032a 0xec07380af0152 0x195a008c013029a 0x118c05480af0336)) (q (w 0x4405b83b10d3a 0xec073803b0a5a 0x4e3df81748023 0x2de30483b10c0d) (w 0x53631283b10c45 0x66e34383b10d09 0x1c120dcc1b703d5 0x72e1f383e9134a)))) (q (q (q (w 0x226c04082a501e9 0x118c0c841d584ce 0x75428d82a50a76 0x364057806d0a5a) (w 0x64601d801101ce 0x118c3f884971239 0x2a43e582a707a6 0xec29680af0102)) (q (w 0x21fc44d806d04ce 0x1a72124c0110322 0x66a12fc69f0762 0x1e4446b419b80da) (w 0x99c44d82e10492 0x440e5819110fe 0x226c3ff88d68023 0xd5c3b5419184ce))) (q (q (w 0xec43784249866a 0xec437942778dfe 0xec437a42b78e02 0x1e0c42442c39046) (w 0xa7416f42dd85c2 0x99c130876d04aa 0x22bc21d429d85ba 0xa9c440814502ea)) (q (w 0xb760cd82df0512 0xc9612383df1035 0xe14159855b0529 0xc9421e84390486) (w 0x5144268225009e 0xccc0c781748667 0xadc2698881028a 0xb74239823f0452))))) (q (q (q (q (w 0x3ac0da81b7016e 0x7c41018207040a 0x14e428485a103de 0xfdc2ce85950f7e) (w 0x95c133887f022a 0xec296825f0592 0x27400882770336 0x2a43e5802b029a)) (q (w 0xb762058127015e 0xa9c199c31109b1 0xa7416e82e306be 0x49c05780a90f96) (w 0xb763db801104ee 0x80c10484d10585 0x1bd41d887028587 0x22044cd8642870b))) (q (q (w 0x190a1d6c6e70336 0x134c15b81b70bae 0x19021d6c6e7075a 0x1f041d683b1109e) (w 0x4540f785310f3a 0x128419b891d10fe 0x1f2c14e809d0336 0x1edc00882770152)) (q (w 0x2bc0a682dd0586 0xec296825f024e 0x134c25182b6877b 0xb8c144843c87e3) (w 0xf3c1fc8257028a 0xf4c15b89a510fe 0xf2a219c8810336 0x19ec1cd845385ca)))) (q (q (q (w 0xfc421983110682 0x171c05e881d011e 0x1d6c2d985110f2e 0x7bc29a85370f72) (w 0xa74128809d09ce 0x4413b80a90f96 0x97c05782c30f6e 0xe141ba803b0a5a)) (q (w 0x53416e83bd0996 0x1dfc203408f824e 0x23c085811510fe 0x14b412f83430dce) (w 0x23e16e819b0076 0x45443f8267080d 0xeb21dec19b0216 0xef40f785310f3a))) (q (q (w 0xb74161808f0762 0x27401d852d04be 0x5d2047c127029a 0x2fc0a2884d00d2) (w 0x14d429b87a70a22 0x2740cd811503de 0xddc1c2820906ce 0x97c0a687b7053a)) (q (w 0xa9c440803b0a5a 0x2bc05487cb05c6 0x49c047835b016e 0xef2034c01104ee) (w 0x1d0c0f784c10816 0x10f42d385a30a72 0x21fc2af83cd028a 0xa24153888100d2)))))) (q (q (q (q (q (w 0xd6c1c282e30412 0xa74047837706ce 0x97c3db806d09ce 0x9dc0cd803b0a5a) (w 0x1f2c0a6809d0022 0x4609380af0152 0x882034c03b032a 0x8cc1e781b70afe)) (q (w 0x23e39187291082 0x209c38084a313b9 0x14dc29887970f82 0xe6c273820903de) (w 0x656047871c824f 0x8cc0a281b70441 0xfdc34687170e36 0x14d4298875b0f3a))) (q (q (w 0x132c101840b03de 0x20820cac195099e 0x6dc14ec4cf0406 0x193c3258651079e) (w 0x1b409381950c92 0xb9412b876d067e 0xb0e12983ae824f 0xf3c0ca84a30f29)) (q (w 0x18a4317862b0c2e 0x75404e8069024e 0x135c29680a9015e 0x95c1cd84d500da) (w 0xafc12a833f06b6 0x14ec171826105be 0x206a034c03b0022 0x64c02780750366)))) (q (q (q (w 0x5ec3fc8221031e 0x16743df850902ea 0xf3c11985ff07f2 0x1a9c3558639028a) (w 0x1a5c350867d0d4a 0x2bc0ea80690caa 0x95c26a852d0152 0xb7c15f82c30056)) (q (w 0xec29d806d09ae 0x206a093c2e30022 0x10e403a81b308a2 0x14242d087f90442) (w 0x8cc0a2859d0b2a 0x1ab43c98826832b 0x6541f9840b130e 0x45c08783cf0466))) (q (q (w 0x187435386ab0c72 0x1a5c350867d0d4a 0xe6c03684e70d3e 0xa7434a40e981d2) (w 0x1a4c1e781b713b6 0x65608a861b0d1e 0x209c0f687e30e39 0x150c29f87970f32)) (q (w 0x5140db82330442 0x18a438b871b0c92 0x139c0ca86fb0d1a 0xcfc09380e900da) (w 0x27401582c304aa 0x14b405480af03aa 0xe6c26a806d09ae 0xb8c1ad826104ae))))) (q (q (q (q (w 0x14ec16f82bf05ca 0x1a2015c03b0022 0x195c333851b022a 0x2bc0ea802b0ca6) (w 0xec29680110152 0x21cc0f8402b80da 0x4541e781b7087a 0x153c28d851f028a)) (q (w 0xa2415286530cae 0x75426b84d50056 0x14b404e80a9015e 0x39c036803b0022) (w 0xed437c40118076 0x9fc1b1402b8d96 0x22744be403b850a 0x5e2034c4d5072a))) (q (q (w 0x1a40b040e980a6 0x1a6008881701ce 0x95c136886d0d99 0xe5445b884306ca) (w 0x22e440b84d709aa 0x21140b080c300da 0x36400880e700d2 0x1892034c011102e)) (q (w 0x1932093c61f076a 0x45440241618466 0x5940b7803e832b 0x8cc1da863c82df) (w 0x20436641d5910e 0x22e4181835d032a 0x22dc057809d00da 0x210c0db84d707a6)))) (q (q (q (w 0x2c4422881709aa 0x7b20cac01100d2 0x1d543cc85d9128e 0xe6c0ea82210a7e) (w 0xa7640b84e70732 0xb0e37f83b50da1 0x8842348203132d 0x14e428485ab03da)) (q (w 0x113421d85a70b3e 0x102c14e82890586 0x205c2738949120e 0x1b445c81450056) (w 0xa764228843036e 0x171c11082a1110d 0x7b429887b90f3a 0xa72150c1b70fb2))) (q (q (w 0x384057808106b6 0x514150819507a6 0x1b445c84d7116e 0x49c40b84d51086) (w 0x1a404e80b1108a 0x137411041278022 0x14c42d9879d0872 0xf3c0f888090a6a)) (q (w 0x51409386cd022a 0x135445b8843036e 0x274058884509ae 0x4440b88b900d2) (w 0x228423f401180da 0xb0c1b088470992 0xc0c25181ff0732 0x42c144844b089a)))))))) (q (q (q (q (q (q (w 0x10e42458487031a 0x16f40bb817b087a 0x150429f87a70b66 0x394071804b0442) (w 0x51401588170022 0x1a60ea806d1172 0x6b423880190b31 0x44072806d00d2)) (q (w 0x1472034c6cd079e 0x1a4422884d036e 0x44025814503aa 0x1a6366806d1172) (w 0xd941b0801b1125 0x1a60348842824f 0xc5403484d7116d 0x205c00880e5024e))) (q (q (w 0x16a400c897c80d3 0x65628e817a824f 0x10220aac03502a9 0x140214ec0190036) (w 0x1f6429f88470e86 0x2114110840b0836 0x139c4be84710806 0xa860ea884301ca)) (q (w 0x34251885702e1 0x8f41078239108e 0x211408e81fd042a 0x1f0411081ad036e) (w 0x42c0bd85230f3a 0x194005802f0542 0x7540a28155053a 0x135445b884307a6)))) (q (q (q (w 0x39402584e709ae 0x1b445c88170022 0x180a015c0690056 0xf4a0aac609076a) (w 0x6c14e8365062a 0xbe417687a883ab 0x135c29088b68543 0x2c0aa81970542)) (q (w 0x4402584e7000a 0xb0c03688b9102e 0x754032402b8056 0x205c00880e509ae) (w 0xae015806900da 0x882034c9e10b39 0x1e742a481558466 0x6dc0a2884d0a46))) (q (q (w 0x135c26a854f0a3e 0x1f342ea86570a36 0x164072804b0f4a 0x756008802b00be) (w 0x117c1e582f90e49 0x102c38887010c26 0x1e5c1fc83f7079e 0x213429285290b2e)) (q (w 0x4402584e7028a 0x23a150c1150736 0x7ac1fb84a11132 0x1e642cb884f0a8a) (w 0x139c29185250f82 0x2032047c233036e 0x23c0bc818d032e 0x183c12a82c50c96))))) (q (q (q (q (w 0xa8438487210dfa 0x1354008804b00da 0x2212047c1150736 0x207c1e5848b05ea) (w 0x269c2cd85950f2e 0x1f5c348845f0816 0x18dc3ca8233094a 0x9541e781b7055a)) (q (w 0x1a2c34786930bfa 0x23c344867f0d0e 0xac1a1806d09ce 0xe3c1cd84d50706) (w 0x14cc1a48718811f 0xb1432482330fae 0x1c6c12a8145036e 0x1bec346860d0e2e))) (q (q (w 0x1b4273808f0396 0xe6c26a80710096 0x95c07185530672 0xac1b282d704c2) (w 0x75418b836106ce 0xfca038c01101ca 0x11ec205818d00d2 0x8cc3eb86a908be)) (q (w 0x5141e782c50c72 0x1a9c355869f04aa 0x1a8c33e85ff0d4a 0x1354025806d09ce) (w 0x38c2a983390736 0xd9416b826104ae 0xc5c1b083670056 0x1c400880e503aa)))) (q (q (q (w 0x1a428781fe80d3 0xd941b0833904c2 0x39407183170aa6 0x1a60ea80110056) (w 0x7fc0458215122d 0x17c072806d0b32 0x1c60ea80110056 0x23e08a85cd1099)) (q (w 0x7d6125878b03e9 0x23c12f81c30b31 0x1b418c836504ae 0xac02f80e50096) (w 0x136443f819b0022 0x22040cd814503aa 0x79404d408f80d2 0x79624f808d0676))) (q (q (w 0x80c10484cd0709 0x165c1fb840b03d6 0x45442685250f32 0x70c12f42a18336) (w 0x7940d684910542 0xd941b08257029a 0x23c1e782b70632 0x394071804b028a)) (q (w 0x440cd83d703aa 0x1a6034888110fe 0x9dc17d88e308f5 0x23e0cd818d032e) (w 0x23c13b87ef04a9 0x66c3db818d032e 0xd9419a802b016e 0x23e00880e506c6)))))) (q (q (q (q (q (w 0x170c05c82e500dd 0xfc41c28983029a 0x143424481eb03e2 0x1494294881f0f32) (w 0x6dc04781790a46 0x22c2cc825f022a 0x1b41b283630606 0x75402f80e50096)) (q (w 0xac05b819b0f6e 0x134c15b887f0022 0x76c48a406f89ae 0x7ac10184cd096e) (w 0x1c41c0825f036e 0x75400880e501c6 0x98426b84d3056e 0x1a403783570056))) (q (q (w 0x8240ff825e8173 0xe141f884bf0406 0x139c1b380b906ee 0x1e643a1801101ca) (w 0x95c2cb83f70816 0x135c0a6887f00de 0x8240f540b980d2 0x22c412f8385036e)) (q (w 0x2e41b0831300e2 0x75400880e5029a 0x98426982b70f6e 0xfdc20587990056) (w 0x21fc03782570b2e 0x9da05cc06909ae 0x11f41b384c1081a 0x12d41a083850856)))) (q (q (q (w 0x80c10a8213047a 0x6fc038807d0116 0x97c038c59903fe 0x1d0c05c83ab022a) (w 0x39403684e70a4a 0x66c26981d500be 0xb5c13084d710fe 0xac008806900de)) (q (w 0x1b427380708173 0x134c0ea805f01ca 0x1bc16b826110fe 0x135c1d5802b0022) (w 0x8241c2407180d2 0xd8429c898303d6 0x9541fb83130b3a 0x9dc23e84590816))) (q (q (w 0x4f40c681970892 0x4540db884d02f2 0x66c3db80e50096 0x5360a68011016e) (w 0x5dc225813d0891 0x9dc0cb840d08d2 0xe1421585b108fa 0x854109823d0b9e)) (q (w 0x53412f81ff00e2 0x754072804b09ce 0xf6443f80b70336 0x95c26b84d3056e) (w 0x1bc16c82d704c2 0x2e4008802b00d2 0x6dc403846c80d3 0xb9417d825f04ee))))) (q (q (q (q (w 0x170c100808f056e 0x9541e9808b062e 0xf3407a840b0076 0xd8c1818335092e) (w 0x235c20484070396 0x139c03483ef04ce 0xac02f805901ca 0x99c04740698022)) (q (w 0xf34433406f8056 0x99c03681e90102 0x235c18c82b70606 0xac02f805901de) (w 0x5e4291881f01ca 0x66c034810b00de 0x7d2038c0110096 0xe141c084bf07e2))) (q (q (w 0x97c0fe8203042a 0x5e4292874300e2 0xcd4045836700de 0x12c27388d70cde) (w 0x16403480ef0216 0xac0cd80e500be 0x26bc1c2406f8022 0x9dc230840d04a2)) (q (w 0xf3c440844908fa 0x21fc08583f907ee 0x4c409a8133037e 0xf6409480fd029e) (w 0xb5c12b81c3056e 0x1664045836505b2 0x3bc036806f025a 0x39402f805900d2)))) (q (q (q (w 0x9da038c0110056 0x1efc0bc819708fa 0xd9416b80710b3a 0x166409a81310116) (w 0x2dc037812d0252 0x42c025806d0336 0x17c02c806901de 0x1be00880e50056)) (q (w 0x4cc038c1311075 0x4a42cc81bf01fa 0x1bc18b88d7025a 0x16402f806901de) (w 0x1b400880e50056 0x4403687b48023 0x2b4053865a8057 0x1be002896a80d3))) (w 0x1b7a040c1970c09 0x181417c84d7012a 0x2043bd84e70c7e 0x206008802b0766)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1761375),(9,1950085030084952102),(17,3122240455364105195389349438561857214248787978),(21,778286),(29,128107534688406),(40,100949106390483070995275783),(52,963870935705796694),(54,1433695),(55,117659959222411),(56,828761299026780327),(59,916177787583101432530488442964),(60,69521315270132641979064454),(61,981902926401323098),(64,7584096351),(68,131956228104392),(90,120402966077483),(108,120410952851598),(116,11142189231282564939793),(119,91819019944070),(120,94018043199622),(121,98416089710726),(122,124804368777350),(123,14905419600110310195234),(124,95117554827398),(125,99515601338502),(132,194621209362531),(141,16308322400),(147,73148498413213370851410063),(148,1035923583082487942),(149,1035927981128999046),(151,1666395641519685687),(167,95669055742090),(168,128654538801323),(169,128654404575370),(170,172626681348125),(174,15369437304),(175,124523344187269095199424524),(176,16107044925),(183,8744666513181148037259),(200,8523422700980246069390),(202,2213834494667856855054),(220,1396179110161997862),(222,282280554095039643588122443794),(226,103916064104594),(227,133052988022930),(229,125908511481958),(233,11677712430),(250,8634058129426230091926),(267,1121523865061089449),(270,136351858475181),(282,1062978720112394410),(292,8412692696942356586638),(306,133606837706953),(309,127007553347719),(316,130567825837508035028238344),(323,8892371093803075444872),(325,2028466290842674116885172300431366),(326,4722911475605470642232),(328,127007620407462),(329,1040432681274695830),(330,12175256455500821782538),(331,2150183031385254387290908018622474),(334,127008760782983),(335,788210208669253766),(344,1630361895557636173),(348,38689906309194081014087709),(350,73148055835491134084399250),(358,968356942811578464),(377,111225898279994892151955529),(388,2332724719933924086383570313297926),(389,12470404365078758055954),(390,2312442308819152052944432278290450),(399,532377088673105276788441964678),(402,245127845437653925773738852358),(407,1058460275534053515),(409,1053962174002274515),(418,70730204160225930346872970),(446,16644776150),(447,1049465169229701254),(451,232760536037201907819716591638),(454,2332732148481149351820365128089626),(457,98416425255046),(469,1810650),(479,14697709664),(488,194620672491619),(489,16242262243),(490,9187573052624927908041),(491,15705358563),(492,16242229475),(493,136355079839911),(521,20106703344301110340738612848971055138),(522,4722875448457719054384),(523,2454451369437833468400015279292450),(526,1085496168560664777),(532,1080992019110232232),(533,1117020816129196200),(534,1117024664621220008),(536,106390195037559124554080336),(553,12987449150588899262552),(555,2271899778577775247328590166507564),(565,316946806196395084416431816721),(572,8892375592454766067885),(598,1094493471136735379),(602,136355885498548),(603,134706416484532),(623,933479633895638947157966028888),(628,28992077918),(635,14351864145614343323654),(636,8486466158039661658246),(637,14942159955973048975366),(638,14315123789751604543522),(639,15089887040847405711394),(641,75264635363109006095352008),(643,2842939),(644,3547451),(648,3514649),(649,3547417),(650,3514653),(651,14647165183078376472610),(652,14942313105852063088706),(653,1035908187906162790),(655,1089951383434608754),(656,38689795673757935764627470),(659,20335034462),(661,316946806048744545341571121166),(662,118209782169742),(663,129204361674891),(665,2213834495217948246030),(668,3547447),(670,576512433376870426),(674,14020102023299734405180),(675,1080944184179867760),(676,80273610948636),(677,132506990739625),(678,1116972981198831736),(679,1053922586415644778),(680,15052993570294320398402),(682,31131869222130632009891854),(683,9187564044322335940742),(686,1040455773166624934),(687,69823804979453883109982342),(689,3481935),(690,3514703),(692,3187027),(693,2892119),(694,190769294295066),(695,3449175),(696,3514711),(698,3383643),(699,3416411),(701,3514715),(702,6510305368),(708,38689611161288901929926716),(713,1035929630799093894),(715,3449191),(716,8486326530506415587462),(719,3383659),(720,3416427),(722,7969961829225159319755),(724,73148498413213370851410054),(727,3088753),(728,3481969),(729,3481963),(732,1360145914492403726),(733,3039535),(734,3449203),(738,576512432705609754),(741,13023977843318680387640),(744,114363102445743),(747,172629432877085),(749,1085492868750647503),(750,576512433376804890),(752,62128850198577),(755,24764219486),(756,3383667),(757,25569525854),(758,28186771550),(759,28455207006),(760,28723642462),(761,8412526043962317013138),(765,23287824478),(780,80273610948632),(794,38689574254288856049926223),(811,819735405792378934),(812,927821796849270862),(815,981864992377716826),(817,80273610948704),(821,1085489020191482032),(825,8006855317920656318642),(829,1085496168627699916),(832,74962256293719262833090758),(917,95665095704625),(918,196819561537603),(919,196819561537571),(921,113813011112078),(922,15200693644017212915800),(925,2941231),(926,1117019159009239136),(927,136354877718617),(928,136355548889177),(929,3449209),(930,136354006204625),(931,1094503917638443206),(932,13872496542763753201752),(933,27717009502),(934,316949223900419807795522879510),(935,4722911482202540408888),(936,23690477662),(937,576514084926324816),(938,3383611),(940,1080990361252012113),(941,3481959),(942,1914086473058533414),(943,25301090398),(944,38690090862213657397018712),(945,963836847221055574),(946,74962256293719262832951494),(947,1121523315976560841),(948,1026940026280878283),(949,8412692695292820635790),(950,72846267160992591470190726),(951,8412670174545636294795),(952,11142297321521979711530),(953,66526896660567),(954,1080983764853334109),(955,1121523863249158325),(956,113811266068646),(957,14631485535),(958,1360145914559586318),(960,4722789871818260430877),(962,208915330334773),(963,132506722082992),(964,13577348635934796931113),(965,118211527385238),(966,101717040849042),(967,1121528814205984944),(971,3514721),(972,3449143),(973,38689205305894383349112858),(974,3416379),(975,38689906390258874508304413),(976,2028448957264014187371642338213922),(977,1040449725382910154),(979,3481903),(981,14362075215),(982,78621524475950),(984,4722852923312555245597),(985,4442268649362103996158782043062350),(990,1121529363693240532),(991,3547439),(992,3416445),(995,113811266068650),(996,14315123807345938333762),(998,824241204979908742),(999,113811198787734),(1000,132503769120943),(1001,2580791),(1002,2213857014314992615446),(1006,1896072624640409638),(1007,9187528005075795230806),(1008,2031745),(1009,136905573990457),(1010,1040432130981970062),(1011,1053905541636317280),(1012,74962293209726508034556072),(1013,16443138194),(1014,16711983288),(1015,132505715417264),(1016,1080983221473689742),(1017,14630518877),(1018,16107872465),(1020,1414189110020775962),(1021,1414215502326923311),(1022,3039547),(1024,132506721845357),(1025,8892384587557446713513),(1029,38690090848697360352739384),(1031,130307833036972),(1032,3121529),(1034,16926990841658739207225358),(1036,136905573728361),(1037,2028404384168011861222355525255174),(1039,3416435),(1041,136345884762167),(1042,3039591),(1043,106390195037559124419805209),(1046,9187573055923462799573),(1047,1711502557166010428),(1048,1666398390298755122),(1049,4243021383170227748886),(1052,2580783),(1054,1085468677347049641),(1055,16174743721),(1056,1116988373153439787),(1063,1711431636585537565),(1064,10335928343),(1068,1085497266394464432),(1069,14362984543),(1072,111225898279992692725637137),(1075,1666395090623021111),(1076,103915594293390),(1077,96218677321870),(1079,1414193508939915290),(1080,1630362445917274159),(1083,103366375375017),(1084,238048294354986),(1085,1085497268072218825),(1086,11437445227251558137903),(1089,1666456664415027250),(1091,786493),(1092,931003754997875986706373214264),(1093,1396207697464320022),(1094,14020102018901151023164),(1095,101167351906355),(1096,113810661916807),(1098,8486470663288824971398),(1099,13577380161132121686064),(1101,1040449725315760270),(1102,118211594215559),(1103,1026942225639637192),(1105,114363102478511),(1106,1085485721589465289),(1108,968389382498336903),(1110,1026940026280837319),(1113,119861129429019),(1117,963886330949066886),(1118,977398780709625990),(1119,4722911481652784595000),(1120,828762948898046099),(1121,576514084926357592),(1122,4722789871818260496410),(1123,4722875449008146071632),(1124,53332421525578),(1125,1630365194696540234),(1126,1121528813870252208),(1127,132505111232617),(1128,69823878608786598065922194),(1129,71032804635589902595661994),(1130,129206845071506),(1131,1040449725517127830),(1132,114363102093451),(1133,111225898279994892219064399),(1134,27918336094),(1135,576514084926324765),(1136,981904030141407383),(1138,576524531226361948),(1139,113809789468811),(1140,316946806048821131826755403793),(1141,1094493471136465043),(1143,576512432705716250),(1146,4722789852024635015190),(1147,103367400751576146292432918),(1148,8486479672687237652682),(1149,101167352037427),(1151,1950088878576943126),(1152,8486475169637500305608),(1153,8486331036855090659496),(1154,950360688727310483),(1157,8560329705974331457736),(1158,1121530463808970968),(1159,8671005660219488985293),(1160,8855486620552901755047),(1161,1711502557165879356),(1163,9150553451042149302422),(1164,576514084926357584),(1165,38689869402194035402792989),(1166,1040450275608510671),(1167,1121528814205984976),(1168,827009236169686802115452338255),(1169,136905573990583),(1170,119857170432135),(1171,133603012305043),(1173,114363101986891),(1174,828762948696940713),(1175,1040449725516931207),(1176,576524530286821405),(1177,940939013525417476617075908637),(1178,911199133549168778855748345964),(1179,114852675747837181495312435),(1180,103366736668787293322403865),(1181,91819019985034),(1182,1666466560019808338),(1183,2292182186367447838471540521107490),(1185,118761685434451),(1186,1085496718383251629),(1189,136904768684215),(1191,118211594076231),(1192,968389378673074311),(1193,118761684885575),(1194,8929206035155875692742),(1195,1085494518957662409),(1196,1089999768255258822),(1197,132506990485680),(1198,12765570287955625000989),(1199,136354006204615),(1200,1121528813870399686),(1201,127008761258150),(1202,1040450275608289415),(1203,828762947153215635),(1204,1085495067505197165),(1207,136904768422005),(1208,127008090284167),(1209,118761685827719),(1210,136901815623856),(1211,4722852924962024063005),(1213,8560329705972183711912),(1214,1089971726278901906),(1215,1089998115698786439),(1216,9187564044325960188108),(1217,1121521666105204940),(1218,136904768684201),(1220,9187568552323634102473),(1221,9187568545176003158217),(1222,4722888963654916227154),(1223,1612416766616059942),(1224,1121529912375042229),(1225,14563418203),(1226,70428452356703584194584726),(1228,134706416525492),(1229,1414189112973713437),(1230,616568195236773888928117366998),(1231,119311374639304),(1232,8486475169637231820883),(1233,8892398125847609508040),(1234,1044962122311327951),(1236,1121515068766748853),(1237,941322697374941276),(1238,9187568547375093317812),(1240,1711438234393477149),(1241,972895730300936330),(1244,8412683685340961161351),(1245,8892380097151891718286),(1246,72846377854976078946623630),(1247,1085463729074946190),(1248,15705333979),(1250,8486322025257252274310),(1251,1053938531213361290),(1252,8633868956249298878602),(1253,1085496716772638891),(1254,96218677100583),(1257,68916852369334729495330955),(1259,1396179110161997846),(1260,74962293209726508034547885),(1263,8892380097151891751054),(1266,114912791191752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253949,get4 s2253949 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253949 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a034c06901cd 0x13543bd408f8102 0xb9449540958022 0x16c42d988970876) (w 0x14cc110804b0a82 0x1784008885b09ce 0xac0a2808f0102 0x25438040b7889a)) (q (w 0x135c37e80b7036e 0x1a7c04080110ef6 0x1243d940958102 0x1dec3d5806d02a2) (w 0x42c47d40498022 0x1efc28481750442 0x7ec0568392816f 0x204427040b983fe))) (q (q (w 0x1c0c1b684a3097e 0x1b642738203042a 0x1c0a096c6250022 0x102c25084a3099a) (w 0x16dc2f2846909c2 0x1c04226812d016e 0x135c26a80b50dfa 0x1dec273808f012a)) (q (w 0x2042f0802b0022 0x1b841d986fe8103 0xb82047c0810022 0x25617e867b04fe) (w 0x1bec0a6c41b0805 0x7b408581151046 0x1b6404780a503e2 0x1e6426a84d707a6)))) (q (q (q (w 0x2d444382210a7e 0x66e008877b0056 0x1334268833b06f5 0x4442d841b0ece) (w 0x42c0ba41d5811e 0x102c23b8403031a 0xdb427084bb0896 0x1d0c2a087a70946)) (q (w 0x7963aa85d90a7e 0x1c0c12fc21503a9 0x1b6404784e703ca 0x135426b83d30e02) (w 0xac05a88870442 0x66c34f80110ef6 0x85426642778c4a 0x128c1f987030816))) (q (q (w 0x122c243834b0942 0x1a7c13b86fb079e 0x14fc3ad85bd0336 0x2d436c82210a82) (w 0x1c0426b86fd0056 0x221c008877b09aa 0x3f4038419b8c4a 0x2b409480ff00e3)) (q (w 0x1fa213bc1fd03f6 0x8f409682150896 0x23c03682770426 0x1a7c0d688870df2) (w 0x1354380819b036e 0xc92150c0110ef6 0x35c24280c1004a 0x8c2a2834d0146))))) (q (q (q (q (w 0x172428985e90f82 0x113c22885d30b8e 0x1ad4101812d097e 0x182437e86610dee) (w 0x6dc34f81b30376 0x3241b684a30336 0x189415081e5044a 0x135438084d707a6)) (q (w 0x2d4273808f0db2 0x443bd88870056 0x5bc23b40238c86 0xbec1ed8049034e) (w 0x198c15282df05c6 0x7ec07280ad014e 0x7943fd802303fa 0x216c04784e70e06))) (q (q (w 0x1bf401580b50db2 0x189444384d707a6 0x66c0db869f035a 0x443bd84d50e02) (w 0x1a7c150825f0542 0xf4c380819b036e 0x443bd84d509ae 0xdd426f84be8047)) (q (w 0x8f410a86e50946 0x114c47c40498406 0xa2425084cf06ce 0x1e5c2de843d090e) (w 0x15042a1853f0b66 0x9dc1e781ad0442 0xf4c03681d50dba 0xac26b86df028a)))) (q (q (q (w 0x18fc1d380490466 0x1dec26a86e30c42 0x23c42d80230766 0x233a036c4e70022) (w 0x209c25d80a385ca 0x2dc3cb8743031a 0x15142f285e30bbe 0x1b437284a306ea)) (q (w 0x1b8c04784e70092 0x135c36f814509aa 0xe9c11986210056 0x1dec01183b30c7e) (w 0x1dc43ef40498022 0x1b623d8475031a 0x24343f1887d0db9 0x1b417283cb06ce))) (q (q (w 0x139425086e50896 0x1e642ec884f0a8a 0x14fc3aa87a70f2e 0x6dc11085410a86) (w 0x8cc1d380490d36 0x1b7c37181450c7e 0x135c26a80230766 0x1dec0158081011e)) (q (w 0x882008c4e70022 0x10e2011c1af045a 0x268a015c145079e 0x9fc13940498fde) (w 0x2060b8800c80db 0x9ca047c44d09c1 0x10c40d40b584fa 0x24406e40438082)))))) (q (q (q (q (q (w 0xf3c24340c1818e 0x35e2128474818f 0x5ea096c25b05a1 0xe9c1e2416f8a4e) (w 0x6ee17482ce8337 0x15820eac4f511b5 0x21e427441e58fba 0x6840ce8008845b)) (q (w 0x6840ce85f284bf 0xab60b181528543 0x2407880ef0309 0xcc49d42b7801a) (w 0xada019c187030a 0xb0440742b7801e 0x3c2161c47708fa 0x6140c4814900ba))) (q (q (w 0x18c09442c5833e 0x258c13742d98032 0x4dc099818484df 0xbac17c86d085bb) (w 0x19441ba86168627 0x1bd41ba8622867f 0xee01d842a8693 0xaa41a5c39909b1)) (q (w 0x174099812a8553 0x4221a6c187030a 0x39a084c4ff0b22 0x10e21abc0af00ba) (w 0x2c43e643859002 0xe5608f818a871f 0xeb6057801b01cd 0x92c1288321122d)))) (q (q (q (w 0xe741d38640875f 0xf2e2518612877b 0x6221f8c3bd0fe5 0x740c441238246) (w 0xa144884433802e 0x1342229c4cd099e 0x12dc19d824d1222 0x94417f445588a6)) (q (w 0x62401a815288bf 0x4dc09980fd05ba 0x4de20684688267 0xe2a16ec04b030d) (w 0x1c1384461851e 0x231a233c32112aa 0x10b2238c4ed089a 0x4ee264813b050a))) (q (q (w 0x1e82242c1450871 0xb7a013c027004a 0x8540fd44df8546 0xf3c3ae85ee89cf) (w 0xe1e18383868a03 0x141600280211365 0x1fa2285c2830859 0x2e2286c10502da)) (q (w 0xda43b9450f81de 0x18c41b587028a27 0x1d8c36c451d8a26 0x125404581c68a4f) (w 0x277c214449583b6 0x34c07745338506 0x149c372453b81a2 0xdac361453f8a3a))))) (q (q (q (q (w 0x76c0fd45538c3e 0x1bf41b5862a8ab7 0x18bc1b587008ac3 0x15c04587cc8acf) (w 0x14b41ab836103fa 0x34077457f8162 0x164601a81848b17 0x7fc0fd8083038d)) (q (w 0x166e16b82708b2b 0x62218fc05b063d 0xcec02445918b22 0x12626882c3099a) (w 0x4e609c81350311 0x1b6036853305c1 0xb0a04ac24b0129 0x134429f45ad884e))) (q (q (w 0xd6447045b586ce 0x17261f489108b87 0x225a289c5130a4d 0x3c2f9452789da) (w 0xbf617e80d68b9b 0x22322a2c4eb0a89 0xedc47b45cf89da 0x175612789888ba7)) (q (w 0x1a22efc01103a5 0x3b419240698a5a 0xc36122830c81db 0xa5a192c00712fd) (w 0x1418f42978486 0x114e3f68452863f 0x1d822d6c0fd0b59 0x13ac45f45e189e2)))) (q (q (q (w 0x17ce1f1893e8bd3 0x11aa1c6c3b90719 0xf8420b446b89ea 0xae627782b8882f) (w 0xbca209c3e10825 0xecc49c42f389ea 0x6ee1da81ba8767 0x18d21dac10513b1)) (q (w 0x13bc4bb45f98772 0xd1603183448bfb 0x14821c3c3b7070d 0x21ac03643b789da) (w 0x148600b895080db 0x60a300c4c908ed 0x12c4284183855a 0x182e26b86a6855b))) (q (q (w 0x2492306c3cf07e9 0x87411f461b800a 0x18a61fe837e843b 0xbac31e46318042) (w 0x5940a946358bee 0x110e221803d0c6f 0x194e03188a3030e 0x19560c285910c6d)) (q (w 0x203a32dc20f047d 0x96c1fb465d8496 0x19be05388c08ccf 0x16540e380070251) (w 0x11da33ec1d90cef 0xf4a342c3e907d6 0x9c41b146878932 0x1a2e00b81fe8d13))))))) (q (q (q (q (q (q (w 0x114a32ec65d0855 0x70c100468d8242 0x1a4601e84f88d1f 0xaaa350c68d03fd) (w 0xe401946a5888e 0x1ace22283d28d5b 0x10b620189630859 0x1332366c53b0a59)) (q (w 0x47c07746d18836 0x2b414f46d78172 0xbb436346dd814e 0x76c0fe46e98c12) (w 0x8cc2a24731899a 0x1c6c20687288e6f 0x34007829e8e73 0x1d5e0ce81a104be))) (q (q (w 0x97c006800f0a35 0x15323aec1a1033a 0x1c54004800d001e 0x9be13784088ec3) (w 0x13e23b1c0a712cd 0x1f3a3b3c005054e 0x18c36b86dd0ec6 0x1d8e226846a8dbb)) (q (w 0x248a3b9c7f506f5 0xf6c170477b86ee 0x6a443b477f8312 0x1e4609a85948f07) (w 0x1c423c9c2f70be5 0x3d2388c7150946 0xf9c004800d001e 0x1e96090842c8f2b)))) (q (q (q (w 0x343d4c00f01dd 0x1ebe25187248f57 0x1ece32883a10de9 0x1ed610d81a1047d) (w 0xb823dbc40d0979 0x24c02147b98042 0x10e06f80dd0122 0xd841b2827d113d)) (q (w 0xc601881708123 0x134206ec0190d15 0xb0a0b8c2830502 0x4840fd42838cba) (w 0xd401e82de8cbb 0x13ac2f585448d17 0x1eee4d6894a8a8b 0x266426847c3884e))) (q (q (w 0x86c21187c5899a 0xdb4052874c8847 0x2c4149436d8412 0x1f2e24084d88e9b) (w 0x153a3bfc0630efd 0x1c24007800d0012 0x3c00480f08faf 0x3400486588fb3)) (q (w 0x25ea365c6cb001e 0x16ec0ba47db8836 0x102c4b745bb890e 0x1f5605287d48fbb) (w 0x1f7e363828f0dcd 0x6123f1c12b0b21 0x1a9a3f9c10b027a 0x2433147f5828a))))) (q (q (q (q (w 0x61a3fbc00d001e 0x1fee002801902a6 0x146a3fbc6f90fed 0x1c14006800f0012) (w 0x19f633e89028a37 0x17ba009c01309d1 0xc1c09747ff89da 0x201625380f6825f)) (q (w 0x201e1f683e90995 0xbe01a802f0101 0x2e2040c44d0909 0xbb420a48098b22) (w 0x15b41c5480d89da 0x1d7e3af84bc8adb 0x104a408c3a30a31 0xe8c2a84813874a))) (q (q (w 0xe944084817874a 0x20762d984389023 0x230a410c39d078d 0x59416148278a7e) (w 0x20743ff48298f1e 0x104c1fa482b889a 0x200620588008827 0x228a41ac3671059)) (q (w 0x246241bc28905ca 0x20ee31f83a705d6 0x10d627284350715 0x133a421c10b0309) (w 0x2082422c4b10432 0x2462410c4ed05f2 0x4436c82f9074e 0x181431f884789da)))) (q (q (q (w 0x212e0d288498dc2 0x1b84361865308f5 0x246442382e505d6 0x181431f84ef074e) (w 0x194e42580110db2 0x22ca425c39b1225 0x75c3e8484d89aa 0x641bf484f83b2)) (q (w 0x21561cf895c90a7 0x13f242bc1b70a79 0x22416f422f845e 0x13c43db40898e66) (w 0x1cce17c891889fb 0x1b7a42dc39f1231 0x194c341814509a6 0x217e119863e90bb))) (q (q (w 0x217446e879d044a 0x1b642778011109a 0x21761ce84e2909b 0x1394110813f08ad) (w 0x1e741b9836f05de 0x211c46189190bb2 0x1ac4217874b11ba 0xe9c27780110db6)) (q (w 0x51411646db8db2 0x18fc36d8620845b 0x13bc11686df0c0a 0x1b8c0db80110db2) (w 0x1a0c34d884d10be 0x6340bc46218ca6 0x11f422e89808ca7 0x514110468388f6)))))) (q (q (q (q (q (w 0x164421983928d37 0x1b6e090829303f6 0x1152423c3cf1055 0x2722426c45303b6) (w 0x7740fd485f8b22 0xa3c438486383b2 0x21ae08c859490cb 0x240a024c04908ed)) (q (w 0x21b610a841b034a 0x101a016c02d052d 0xbac36a487184ae 0x21ce1e283c706d2) (w 0x140612d85010e45 0x1e3a030c0610245 0x1852091c16d02ce 0x59e43983c506d2))) (q (q (w 0xe9c32886350861 0xba4308416782ce 0x1bfa189c3130c06 0xbac362443189da) (w 0x21ce1e283c9073a 0x1f62438c10b10e1 0x140438e47d9801a 0xe7430345018e52)) (q (w 0x1b14065863c90eb 0x47608e859490ef 0xf861f283e10975 0x1c8a43cc41b09a1) (w 0xabc01648419082 0xe2c1848388805b 0xc2608a8666855f 0x34004800f0a8d)))) (q (q (q (w 0x11dc0b682c28ccf 0x21fe1ce86ee90fb 0x33606680cf09f5 0x5ea440c4b10999) (w 0x5b423b48399072 0x140628086d4910b 0x1812306c1150c19 0x142411346059076)) (q (w 0x20ee0d38794844f 0x1c8c328899b0de9 0x181630286c2910f 0x18243748053076d) (w 0x40c0d5488d8d8e 0x5140ca41ab81fe 0x34004865e832b 0xbe43a9465f801e))) (q (q (w 0x199e38686669127 0x1b5630f83750da9 0x17d232fc6eb0cbd 0x1b54175861506ea) (w 0x88a36ac3c5078e 0x1d4436a48979166 0x22661f888c28ea3 0x18f244fc3a70ca1)) (q (w 0xe9c32648a1874e 0x229e1ce86d49147 0x1652455c3f1104d 0x5742e648af90c6) (w 0x1bc40cb87629163 0x1d8e1ce887510fe 0x2252459c33b06c1 0x22d60ff83650042))))) (q (q (q (q (w 0x1a021dbc197076d 0x247405589d301ea 0x22de49788d704ce 0x1b2c3eb839d0bf1) (w 0xd2443945f98cbe 0x1b2e36a88a710ea 0x123c24d86731245 0x13341fd849e8ce7)) (q (w 0xd7c261840090e7 0xd6c1fe894a90eb 0x139c439848d10ea 0x1022439c67303fa) (w 0xd92453c1f906b6 0x229c4ca48b987fa 0x12642488923099a 0x8fa339c67310e6))) (q (q (w 0x1e1a439c1a7110a 0xe0412a836307fa 0x22160828957034e 0x16b2453c33b093d) (w 0x1d8c1e248bf8352 0x1a0634083628ec7 0x72c0fa84970ec9 0x134c1f788d704ce)) (q (w 0x2ac05980f483eb 0x2ce14483988157 0x3d610a87310f75 0x1d9636982eb0c25) (w 0x230636f81450025 0xa943d184731349 0x26e23d1c1250f9a 0x23043d18129024e)))) (q (q (q (w 0x7640df865b031a 0xf4c0858173020e 0xf4c2ae82a88f47 0x136416a83988553) (w 0xaa444a803b08fa 0x94c12885cd034e 0xd8413e83810672 0x2c043808b06ca)) (q (w 0xaa64be8201000e 0x1a0216ac5e90e49 0x1c9a0e5c2670396 0x1c743918841108e) (w 0xfbc0e543398e52 0x49c3dc85a88397 0x3fc08e412792fa 0xe0625184e0823b))) (q (q (w 0x1844309844d0055 0x194c11f402b8c1e 0x194e16a87268b53 0x1d6430883cb0e91) (w 0x84c08e43cb8c2a 0x84c07f87c2823b 0x1ee613383628d03 0x1f0e2e680090b31)) (q (w 0x2600680090f51 0x1ea61b0895f06c9 0xc82420c2670ed5 0x1dee04584950ef6) (w 0xb0a423c2150ce5 0x107e07e81a9083e 0x22f245bc315116d 0x252a45ec01f06b6)))))))) (q (q (q (q (q (q (q (w 0x78c4ba48c18836 0x1ccc30a48c78356 0x1652399c727113e 0x2182467c7ed08aa) (w 0x19dc4814861881a 0x1c7c3d780c68cef 0x128c04740c78e4a 0x1c6438d8717011f)) (q (w 0x23860cb88e891b7 0x1812471c44d11c9 0x59e3a5858102ce 0x1d4c1e582f91145) (w 0x18163a585c71186 0x12e430283691091 0x1b44423899c9093 0x1ea2423c4d31182))) (q (q (w 0x70424d85cd04a6 0x22e2129c0b103fa 0x7f40ff88730936 0x22aa2e6c0b104a6) (w 0x107c2e688e989aa 0x26aa2e6c84709a6 0x5b426a847b07e2 0x12e445881a712ea)) (q (w 0x17340b982770382 0x37406a8068908f 0xc540948069800a 0xd0c05888b503fe) (w 0x94a45ac167124e 0x135421588ab10e6 0x5cc42388b504ca 0x3f441e42538b9a)))) (q (q (q (w 0x9dc0e0825304cb 0x2582129c1730b9a 0x5c413e887b087e 0x3d419d80b106f6) (w 0x9f6460841b0da2 0x22aa2e6c0590a1d 0x235241ec27d09ae 0x235c1b183350116)) (q (w 0x7f43a8884784ce 0x135c1f8883d0162 0xdea13ec25304fa 0x107407a833b06b6) (w 0x230420d86d112c2 0xa94287441d87a6 0x1d442e682de8ea3 0xa6434282548b9b))) (q (q (w 0x5e41a08399031a 0x42c025807d0116 0x2e407381fd096a 0x2c06880a70cde) (w 0xa1c172839b0b9a 0x59c3a988c30f7e 0xa429f837d09d2 0x107408e84d9064a)) (q (w 0x16a2014c25304fa 0x71c03ec7bf03b2 0x19436a800b0b1a 0x71a143c04b02e6) (w 0x47446b87a3062e 0x1f427444b58686 0x12d4032800b038e 0x42c29d80e70096))))) (q (q (q (q (w 0xa405881fd03fe 0x9f426c832502e6 0xd9c44c402984a6 0x240c33787eb1246) (w 0x94c0b986810cee 0x1a203ec4d70052 0xd0c33b81290cde 0x20fc45580b103fe)) (q (w 0x94c0b984d700fa 0xe9c31a40698052 0x49c05685cc80fb 0x230c03e875284fb) (w 0x11cc26c827d0687 0x19bc49184cd06ce 0x19dc0ec823f03b6 0x12d60b98277107e))) (q (q (w 0x1b542d4c3a7067d 0x17363a585810686 0xb9448c85a90ea5 0x12d42e684d904fa) (w 0x5cc41f86770cde 0xa6014806904a6 0x65c23687dd0571 0x1c7c307864b0466)) (q (w 0x193402983b680d3 0xc4c1d388a10bee 0x2dc293816084a7 0x64c0de4161828a) (w 0x73c03a861108a2 0x8942e784e507ca 0x8fc11484e30d36 0x5141298161031a)))) (q (q (q (w 0x1424189848103d2 0x160c2d887c100d2 0xc4c1e4858d0b0e 0x18b41b586e080eb) (w 0x183c17c8068837b 0xbe432640698e3e 0x173c37841cf8bee 0x73c129c99b0466)) (q (w 0x17dc0cb864c84fb 0x9f4284816104a6 0x1f0403481618a12 0x16342c385830b62) (w 0xc4a034c3f10ec6 0x1b7a0cbc2e505c2 0x1f040b082538ac2 0x16342c385830b62))) (q (q (w 0x3941fe8197078e 0x133c24881fd03f6 0xfc403483670b6a 0xa426984d50ce6) (w 0x22ac05881f480d3 0x126c1b0416189aa 0xd9c29f80b103fa 0xa403481610686)) (q (w 0xd9c24884ce80d3 0x1d60b9827700ea 0x9f63a988df039d 0xae61e08931039d) (w 0xede30b836b0c7d 0xae615c8919074e 0x9f41b384cf0942 0x22a4038812887cb)))))) (q (q (q (q (q (w 0x2c40ff8453092a 0x704014807507ca 0x134c034817304ee 0x1d629f827c80e3) (w 0xd2442a85070bad 0xcfc1b08303062a 0x1d4058827d06ce 0x9dc0d6802900e2)) (q (w 0x22e2034c06902e6 0x7f40ff80f50ef6 0xdac31140718162 0x7f40d685d7112e) (w 0x1e5c1e3819701ca 0x138c2f285e30a12 0x16541fe83b70466 0x16d426784a1118e))) (q (q (w 0x1a4038889906ce 0x1c61f881730052 0x2c40fe88470b99 0x1c441384d700e2) (w 0x8fa038c4d707e2 0x233c13b81ab03b2 0xdd443085f481eb 0x1ccc39f87410b62)) (q (w 0x3d430281978bde 0x1a4014817300e2 0x1eec46384cc80e3 0x17dc470864c862b) (w 0x21d415c43e591be 0x165425b83fd066e 0xd9c26784a1118e 0x5cc18a840b07ca)))) (q (q (q (w 0x1a4014807107a6 0x136414386cc8573 0x7fc1b1810b04ce 0x14fc1d380b103fa) (w 0xae413e8367067e 0xa40348071064a 0x16cc430802a850f 0x17bc39f87410b62)) (q (w 0xa1c07a86050672 0x5cc014806900e2 0xae0e585cc8053 0x952034c4a30bc1) (w 0x11f424b82910682 0x102c25084030f0e 0x1d0c44384c1097e 0xf142c685850a12))) (q (q (w 0x135434283f10756 0xdf429f823d0406 0x1c62698029042a 0x3d6014821511d1) (w 0x72e014821500e9 0x192a143c0b101e9 0xffc45342b98bfa 0x12b410083650f52)) (q (w 0x22ac3e681c30632 0xa1c014821509aa 0xd061ba88de862b 0x70c30c854d0a92) (w 0x5cc18a81290402 0xa1c0148213042a 0x192c432863c862b 0x16042cf89b10c82))))) (q (q (q (q (w 0x22121bec5830f82 0x11dc17f83fb04a2 0xdf4225847b12b6 0x1640c843e587e2) (w 0xbfc12887a887ff 0x80423d895b0936 0x8541be83e50896 0x13541f884d3047a)) (q (w 0x1a1400683ff0d96 0x84c10a820f09aa 0xc541438029047a 0x1d141b143e581ea) (w 0x17e423f81050eda 0xdf418183110896 0xfc401d88950d96 0x16340a28226895b))) (q (q (w 0x30c22583c70572 0x14b434287e905ca 0x83c256805908fa 0x84c01d84d3047a) (w 0xa1c0b98599035a 0x3d41f284d507e2 0x3d60148215062a 0x197c3eb899b0c8d)) (q (w 0xe40184227801a 0x89c082802f0a5a 0x16341be85090896 0x58426a83f10d96) (w 0x85410784d30396 0xa411e82390426 0x2252017c0f5062a 0x171419f40318936)))) (q (q (q (w 0x16429680c304fa 0x8040d680750062 0xc5407a802f0252 0x84c10a8173050e) (w 0x126c497402f8052 0x83c003809700e2 0x2b409282010052 0x12742024031805e)) (q (w 0x2594136892f0276 0x49410080310396 0xc601780ad0052 0x17c07384d501a9) (w 0xdf2038c007000a 0xd94188874512d2 0x35436583ad06c6 0x59c26a803b07e2))) (q (q (w 0x1c00284d300e2 0x6424d820080e3 0x3541d680e706ca 0xc4038807509aa) (w 0xbc0028007015a 0xa41098215047a 0x227c1728888805f 0x1d2c46187530b8e)) (q (w 0x1ca449986f48063 0x14fc01840718ca2 0xa41018215047a 0xe6401b8064812f) (w 0x944187809111ae 0x221418b858a80cb 0x14ec07380650f52 0xc9426b83d30552))))))) (q (q (q (q (q (q (w 0x172c03840658162 0x16042ba85830f82 0xfc41e3858d0a12 0xdd4499862e8123) (w 0x1c4048833f0692 0x160c28485750f82 0x102c1e3858d0b02 0x116c23d847705ca)) (q (w 0x3e1f88685001e 0x341ff845b10b1 0x3c4be80ef075e 0x25c058806509b2) (w 0x83c10181730d0a 0xa411e8213042a 0xaa006c02f064a 0x1d405884d707a6))) (q (q (w 0xa410a802f001a 0x15d42c086ca801f 0xd8c181895d04ce 0xd9c19f834906c2) (w 0x2c400783f104fa 0xa410a800d00ea 0xb641248504801b 0xaa42e68593113a)) (q (w 0x2c4109820f02e6 0xbc00680970d0a 0x3e014823d042a 0x1fa4007845b0f85) (w 0x5cc04b80b10d0a 0x3411e8213041e 0x9f2007c029042a 0x854006800f032e)))) (q (q (q (w 0x29c07c400d8052 0xa6382875c801f 0x2152015c3bb0259 0x844398402f8762) (w 0x24607f842280eb 0x4da04bc42710d9 0xec441040f589e2 0x4b634287e8824b)) (q (w 0x115a09bc24f1315 0x2b4007413b87c6 0x5860828682801f 0x21320b3c7ed08a9) (w 0x1a1402441978fda 0x72e277885c8093 0x4da113c3b908c1 0x13b420a41378502))) (q (q (w 0x93e1dc82ae8493 0x3c2136c24d08bd 0x1c62140c0ad014e 0xf2a063c727018e) (w 0x1134307428785f2 0xabe236846905f2 0xae6290801b0579 0x1e6a15ec1650fb1)) (q (w 0x84c3c8430f8196 0x1bf218ac03b01fe 0x105c2704325889a 0x1d0c3e083a90976) (w 0x17b446e85450416 0x82e25182330bd2 0x198436c851d0e02 0x190c35a87030c4a))))) (q (q (q (q (w 0xdf600686ff001a 0x12ac254820d0f25 0x12ec260846908da 0x266c26a86e68753) (w 0x46c1d6c4e90a12 0x34321837d075f 0x63443982c286fb 0x80c25d80b70816)) (q (w 0x1d2c2f484e90b8e 0x3425186fd028a 0x135c3cf86e68763 0x1b6432182330762) (w 0x1c0c00687010946 0xdf400686d90a3a 0xec61d686fc86fb 0x3432183af06f9))) (q (q (w 0x1c626b807086fb 0x1cac13b841d0dfd 0x13a411680b7035a 0x8543218233028a) (w 0x3437e817306fa 0x1b9c1f8891a84ef 0x34380864309ae 0x9de00686d904ee)) (q (w 0x1bf400683ad0c85 0x9de006827709a6 0xdf622685e701e9 0x15121d6c9330dcd) (w 0xebe381870107e2 0x1e243c283df0211 0xaa040c44d0102 0x8b437e410985da)))) (q (q (q (w 0x144c39e828c8773 0x3fc43585de8777 0x1d221e5c21304ee 0x113425180f50b5e) (w 0x1c0437f86fd0df6 0x8fc29f818d1092 0x113428e846a87bf 0x1b9439387230c2a)) (q (w 0x8fc0c683df0e06 0xb542e3828687bf 0x14fc101874b0ea6 0xf8e2f4870085ab) (w 0xb5629f820305aa 0xf96381889f1185 0x1e941ef853f05aa 0x9dc2ef83cb07a6))) (q (q (w 0xe7414386f085ab 0x1d2c46187530b8e 0x1a437d42878a7e 0x14fc14387010dfe) (w 0x14743a9406989ae 0x1b94393861505f2 0x1a616a80690e06 0x61411e80e50525)) (q (w 0x48421684450fca 0x9dc2ef82d500d2 0x17a439c40698796 0x1cdc3174287851a) (w 0x82c32142d58c2e 0x198438086ff0c4a 0x82e29f88490d6a 0x14fc10586050e05)))))) (q (q (q (q (q (w 0xf2e09088ae8417 0x8e413b85df0416 0xc41f1406980d2 0x82c28086e48417) (w 0x61c085853f05b2 0xadc0b2845b030a 0x80c107812d0d0a 0x1e0c0e987d1034a)) (q (w 0x9ba105c27700d2 0xa7423d840905ae 0x1a1415b81650d66 0x69410781850312) (w 0x82c0e987d10242 0x82e03482770f06 0x1c02137c2830259 0x1d2c1a185d90702))) (q (q (w 0x74c220818700c6 0x1622141c44b04ee 0x112c1418703113e 0x8a4096816d04de) (w 0x8e441f853f0476 0x74c1e580690416 0x1a6105823904ee 0x194a105c05b0ecd)) (q (w 0x1cf41d44283850e 0x182431285ab0b8e 0x1d2c35a86610dfe 0x14fc26a83f11186) (w 0x1852143c18d00d2 0xa1c38187271126 0x12640fd42878a7e 0x68414387a50242)))) (q (q (q (w 0x9dc03481d3047a 0xb663ac8752850f 0x14fc146840d0776 0x55c40988c28687) (w 0x199c37f84ab0952 0xd0c33886bd0e32 0xf9429f828d0e9e 0x196c10182130a7e)) (q (w 0x14621c0c287047e 0x66407b82b505ee 0xea410685cf08e2 0x9f430486250dfa) (w 0x171c1f085d90b56 0x1cbc0e884a90e96 0x10341a185e10e5a 0x14fc2f685970452))) (q (q (w 0x15f426a86f08333 0xb6437d41d18dfe 0x8340cc83e4841b 0x1a4269853f03a2) (w 0x3c10041998702 0x54c10987a50932 0x4840c285910db6 0x74c26982870332)) (q (w 0x1eca007c06904ee 0x9ba0ccc9b109aa 0x6943e8883f0a1a 0xc44d8864283a3) (w 0x1d2c2ec853f07e2 0x84c096844b034a 0xc60d281d10406 0xb0c137813510bd))))) (q (q (q (q (w 0x74c26a803084fb 0x1a400784d304ee 0xa0434782c48063 0x6142c881530503) (w 0xc40e981a50242 0x1a400784d304ee 0x134c0e881d2801f 0x1c0c1be86fc8063)) (q (w 0x1a600686ff0df6 0x1bf20e8c72b0dfd 0x23e38086ff011e 0x1a600681d100d1) (w 0x1c0c251873d0ebd 0x74a13bc7010dfe 0x1cfc106406980d2 0x3d41578324841b))) (q (q (w 0x1d2c2d5820d081a 0x207c0c681ad018e 0x2c40fe420d91ba 0x836007820d050f) (w 0x13642ac83830529 0x5040a384110a2e 0x16cc234843705e2 0x20340e4882b0b56)) (q (w 0x1d2c3ff844d0492 0x1c8c3b08615079e 0x19e438987270e3a 0x6840ce820d0e52) (w 0xfda034c069031a 0x42c0fc808b129e 0xa1c0ec8595038e 0x8362f68597081a)))) (q (q (q (w 0x7ec194810b0825 0xf3c0d681b3131a 0x1514270844f08a2 0x1af43d7871f018e) (w 0x236c10687250ce2 0x17b42ec881f0b2e 0x31e114874b11ba 0xfd4208840f0f41)) (q (w 0xac40a088af0216 0x139421c84a7094a 0x17643ad85b309c2 0x1d2c3ff844d079e) (w 0x1c4c393871d0e46 0x31c39486790d82 0x1a4007823f0452 0x9da063c23d00d3))) (q (q (w 0xa0c251862f06ea 0x10343a585c7097a 0x1cfc3a080690406 0x6ce03482030506) (w 0xac419884a70f41 0x194411989b109c2 0x1b0433c8411081e 0x55c1e7844d0e26)) (q (w 0x1ffc2d9874b0bb2 0x83442183f4841b 0x1d6c2d98439027a 0x1d843ff844d079e) (w 0x1c9c38e87230672 0x84c06381b30e52 0x173a034c069041e 0x8fc26a822907e2))))))))) (q (q (q (q (q (q (q (q (w 0x31e22680f5031a 0x1bf207ac1c1050d 0x31c325862b0682 0x1a43a585ab0bb2) (w 0x20411880b6818f 0x3d40144081828a 0x12040c6808103a6 0xe7437d40298cd2)) (q (w 0x8a42e784d50dda 0x16cc2ec8029047e 0x1ffc274874b0b62 0x1a400780c70e2e) (w 0xe8426a86ec8053 0x1d0446f40819362 0xa6014864d0dfe 0x26c4063c33f0c85))) (q (q (w 0x176426a844d07e2 0x80c034874b1016 0xdd437e40f58052 0x80c07a862b1016) (w 0x20432440298052 0x1c5c226874b0bb2 0x1772014c0690052 0x1bc41d080cb086a)) (q (w 0x176438f823309aa 0x193446e85770e96 0x1942014c0690052 0x11343a585d90332) (w 0x1a401487270e46 0x1c041d686428053 0xf141ba82d480d3 0xa426b83f100d2)))) (q (q (q (w 0x17642c084e90a12 0x134c46e85770e96 0x3fc43540698052 0x142403880288103) (w 0x15dc3a585d909d2 0xa4269806911ba 0x8cc2f5808e8053 0xeba034c00d0c86)) (q (w 0x135c038c6430466 0x1a60e9800d00d2 0x11140c2823d0e99 0x23e09087a507a6) (w 0xa408e800f00d2 0x3d61d8864280d3 0x1bf444688b703e9 0x2c40e886ff0df2))) (q (q (w 0x1a40e9800d09a6 0x10b20ccc00f0052 0x7ec36d84990342 0x2ac10041b38242) (w 0x8f43d285910932 0x66409081b30426 0x1a6014800f00d2 0x1b6a0ccc88d0df9)) (q (w 0x2aa0fac2130342 0x6cc100823d0b22 0x3438140ab8932 0x1a603481b38d2a) (w 0x1a400781f5011d 0x7d421680ab0052 0x3c01480690242 0x1a61b389428053))))) (q (q (q (q (w 0x10f406183030165 0xf3c0a287f9131a 0x23742d084e90a12 0x1c42a2839b077e) (w 0x1c0432184a30466 0x6cc0e9800d0df6 0x83c44783b880e3 0x1c408e806509ae)) (q (w 0x1be400780b10052 0x8cc1d781d3001a 0x1960e9800d0c86 0x1c60e9800d01e9) (w 0x23e07f821304c9 0x19603284d300e1 0x61c01c84410c6d 0x1e2c17f87cf00c6))) (q (q (w 0x2c418a847d0f0e 0x694047812d034a 0x1c6007802900ca 0x127a040c2130101) (w 0x1e2c12a83111166 0x7dc0f9803b08fa 0x84c1da845d0caa 0x134c01883d704fa)) (q (w 0x1a140b9800f00e2 0xc60148065034a 0x52c14080b10551 0x7d436d820f056e) (w 0xc409081850b22 0xa403281a50d0a 0x24b4481400f801e 0xc601e81868053)))) (q (q (q (w 0xe2c1c4832b052d 0x19605387ce8077 0xc8412683350d11 0x22c4824071912a) (w 0x2ae225812c8117 0xae2059c5db05b5 0x34c47340f5800e 0x4b6031829e823b)) (q (w 0x54a01bc03705c1 0x9c20d9c2df088e 0x16419741d384fe 0x7de3fe886e83e7) (w 0x189a100c20313ad 0x125c46b420d8412 0x2a4475420f81ca 0x2fc04980268427))) (q (q (w 0x9a44b94027817a 0x100c09885ac8127 0x206a05fc7db0836 0xaac17141318362) (w 0x8f6008874a8363 0xd8a132c5fb044d 0x17c213bc01b002e 0x8cc2b6427d8022)) (q (w 0xa3c13fc0110196 0x89c10f85ce8503 0x16cc2bd85d90876 0x13b43ff85f10e96) (w 0x87e1478011089a 0xa02113c0111185 0x4540b74283828a 0xafc335416f8022)))))) (q (q (q (q (q (w 0x1b1c13286fc850f 0xd2446142658022 0x85e2138216851f 0x246214ac8070a05) (w 0xc9437f42a98022 0x1b1417486f0855f 0x4414786e68563 0xad627786c6851f)) (q (w 0xae638c81150d51 0x17b215fc4ef0861 0x4446242c58022 0xb662e181fc85ab) (w 0xf2216dc011069d 0x441e242f18022 0xc56008838a85ef 0xf1a190c0110711))) (q (q (w 0x441e143258022 0xcae00883528653 0xd42197c01106a9 0x4416743318022) (w 0xb4600882d0859f 0xb4a165c0110595 0x442f442d38022 0xd0600888f48673)) (q (w 0x13a21a1c0110e9d 0x4446e43498022 0xd4600885ee869f 0x24ca1a9c01111dd) (w 0x443d843558022 0x146008805086fb 0x1d4a1c0c0111241 0x443c043898022)))) (q (q (q (w 0xea6008895c8717 0x23921d6c01108e1 0x4429e43af8022 0xed6008856c8763) (w 0x1ffa1dcc0111019 0x4441543bb8022 0xf0e0088434877f 0x922116c0110459)) (q (w 0x4442d42498022 0x4e0088012878b 0x1b521e3c0110bb9 0x4442b43c98022) (w 0x36008800c8797 0x66a1efc01111c5 0x44365419b8022 0xa36008828c87c3))) (q (q (w 0x3a1f1c01111bd 0x4401d400f8022 0xee00b83948023 0x26a21cac4271309) (w 0x26b41ca43e58432 0xffe07f84270436 0xcaa202c8ff0b39 0x704458440d8ae2)) (q (w 0xb6616c849e881f 0x1dc213fc3a104fd 0x51413f4411828a 0xed606583b484ff) (w 0x4aa209c2330c91 0x136c24240198032 0x148c3ce85a10442 0x10561e781450efa))))) (q (q (q (q (w 0x248c48181db0ced 0xea220bc2151182 0x86415b441d8a0e 0x214c0c344238436) (w 0x5c07a442d830a 0xdbc1b9855081eb 0x5e443882d08863 0x85e10b8416886b)) (q (w 0x105e108855b099d 0x1106108855b0da1 0x5a648f81691199 0x3a223c45b0f1d) (w 0x15c4df444f9296 0x11563e0834e88a3 0xd4a22bc00b0d59 0x16c079445d828a))) (q (q (w 0x4be0fb812e81e7 0x54c002805b0d21 0x247c487405b82a2 0x54617e85db04aa) (w 0x7de08a81b70b75 0x4ba17ec1b703e1 0x119c18d412f8196 0x117e212847c8637)) (q (w 0x239a230c28905a5 0x3ee07d846791b2 0x6c2234c00709f1 0x6c62ab8021000a) (w 0x11ae00380ad12f9 0x11c6485827b0801 0xd4222ac45509c1 0xfec0c244858ac6)))) (q (q (q (w 0x7743bb43fb88e6 0x125e10c888083bb 0x115224cc5b306a1 0x61222ac44d09da) (w 0xc9200cc1870032 0xba4178449d85f2 0xd141ed8188894b 0x8241a143db80c6)) (q (w 0x12a62ed81608687 0xd42255c39d0551 0xe9c15444ad8f4e 0x103413e44b589de) (w 0x128c1d7440d84b6 0x12ee4a18320875f 0xc224cc4990879 0xc7c4d2889b08e6))) (q (q (w 0xd4a018c0570162 0x82430a4353836e 0xe429944bf8bea 0x1b2260c06311b2) (w 0x1304296820b00b6 0x18c10886dd000a 0x26ea02dc10301fe 0x18c002868b06fe)) (q (w 0x62423981b280db 0x82e036806306fe 0x1a920d9c0630365 0x18c444882e3072e) (w 0x6cc17d84730312 0x1b6031806d0416 0x62c29986310ba1 0x18c20d805b00da))))))) (q (q (q (q (q (q (w 0x1f3a036c10301fe 0x10a201cc03900de 0x133407f81b3850a 0x514009420b919e) (w 0x1f9c37d43978e42 0x13061b583e28853 0x1bfa26dc36b0be9 0x1ba437f44e1837a)) (q (w 0xd6c13944e98626 0xd6e0d2868484e7 0x1406006822d0df9 0x182437e80530329) (w 0x1b1c14186428a07 0xa0e1f886e70dfa 0x1b42176c2ed05a1 0x2642283c2110962))) (q (q (w 0x8440e084b105b2 0xcec3f7837a8423 0xcaa16cc6d110f2 0x1daa286c36b014a) (w 0x113c26680b50676 0x143f6806300b6 0x2d600782150dba 0x1a841498491032d)) (q (w 0x3c10a81ff03fa 0x1b1c260863c832f 0x65c05886c30c3e 0xadc08c885e8983) (w 0x145e0b187c68a27 0x13541eb82110a26 0x8fc36d87ed09a6 0x233a28cc00f042a)))) (q (q (q (w 0x1464457868d03c6 0x3c10a86db047e 0x233c05880b48a33 0x2d600782150242) (w 0x99c07887730d15 0x3c60c587f1003e 0xa14078801701e5 0x105c0ed84cd0416)) (q (w 0x2d427385950106 0x1d5a00bc00f042a 0x139c346817f0962 0x6840ce8017081e) (w 0x12e40cb84c10a32 0x5e00782150fda 0x2d617182bb05c1 0x248c26683fd0fe1))) (q (q (w 0xdea078c00f042a 0xcec3f8884104c6 0xb8405a830081e7 0x3cc227842107fa) (w 0x8543f6802901e2 0x11b20cbc1f9001e 0x8f42d586ff0e56 0x102c1fe82e105ca)) (q (w 0x6862ef800d089e 0x1fb40d080f301e1 0x8da079c00f042a 0x8fc079890301fa) (w 0x7e40078215032e 0x3c46380f081e7 0x7407980ff0252 0x20bc49a40f181ca))))) (q (q (q (q (w 0x8cc05b85b70bca 0x1bf40a28643055e 0x63400682150dfe 0x6ac2ca84d312ea) (w 0x3c4007821512ea 0x134c28040b78bbe 0x85405b8229115e 0x3c400784e7035a)) (q (w 0x32c1d840b78bbe 0x190c26b86e70466 0x148c3ce815481e3 0x3c437e814502ea) (w 0x42c395800d0c86 0x2dc0fe81ad03fe 0x3437f800f042a 0x134c2ca40b78bbe))) (q (q (w 0x2dc00686c681e3 0x172200bc0170bbe 0x211424b84e7050a 0xafc00b40b78382) (w 0x39413982e0802f 0x7044ba847308d6 0x248c36880f390c6 0x20c3f584cd084a)) (q (w 0x5c10a84e703fe 0x1b9c13f86428253 0x13e414484ef0dfa 0x135407280ad0162) (w 0x1b44094859509a6 0x139c0ff80830fd6 0x2b63f08017042a 0x1402094c0b10db1)))) (q (q (q (w 0x69c26989750452 0x6b425c88b1038e 0x3cc0078083042a 0x1b4449184cd084a) (w 0x139c0ff80830fd6 0x5c056800f042a 0x1b442398126815b 0x6fc0e081db00ea)) (q (w 0xdea079c21503f2 0x39405881f3012a 0x8543f685db0a1e 0x230436884b3014e) (w 0x3cc0fe8029003a 0x1b4448140a7842a 0x29c4ba81d903c6 0x48c3d540a7842a))) (q (q (w 0x3ce0fe8903003a 0x134c26a82fb0361 0x155c33e847b01ba 0x22c4439812302da) (w 0x1fb425c897501e6 0x69c0044127842a 0x29c10a87ed024e 0x49e3f0800e814f)) (q (w 0x5c2ef80ad014e 0x32047c017011e 0x177c04786c7056a 0x29e07281fc811f) (w 0x88c09e81ad030e 0xdcc00840ad844a 0x66c0e58041008a 0x15ec3cb85d901be)))))) (q (q (q (q (q (w 0x2b42a187550a2a 0x180c30f863d10ee 0x135c362839d0d92 0x8a410a86c7085e) (w 0x69415a800f12ea 0xd9c2bf85528023 0x47c26c83e30a76 0x1b5c0b184508083)) (q (w 0x13541088927056e 0xf5c404863d0082 0x25d436386850022 0x23c0d282150db6) (w 0x4600b82b5001e 0x4407e84270091 0x69415a800f042a 0x49a007c017011e))) (q (q (w 0x16c0ee4011842a 0x69400886db0fa2 0x145c15b4041824e 0x443e886850082) (w 0x3c42894041834a 0x10407f80fd0232 0x3c0d280110d0a 0xaf2007c017011e)) (q (w 0x524228401187d6 0x10627a849c802f 0xa02022c4f50949 0x13b41ef405b8742) (w 0x2b627783e2811f 0xeba06fc6810cf9 0x85406f40ff89d6 0x5d620d804881bf)))) (q (q (q (w 0x99c00288411365 0x65e2af855d053a 0x190a0cdc49306bd 0x1f7c1da41a18196) (w 0x240fd41b18dce 0x85425c815d1162 0x11144e341bf824e 0x3a201dc03b0812)) (q (w 0x1e9c074c6090e56 0x85405c41c78776 0x71c00741cb824e 0xafc2ef800d0dfe) (w 0xea0e3c1cb0216 0xa4c1c980dd003e 0x49c10a81210cba 0x1fac10584168077))) (q (q (w 0x57426984330eae 0x20c0e3803b0972 0x85406e84e703fe 0x6cc26641cb824e) (w 0x233c04081db082e 0x139c0e3803b042a 0x60c4ba4081824e 0x57406e81cb04be)) (q (w 0x20405b82150972 0x143c09381c70076 0x85427381ff0106 0x12440534081824e) (w 0x5fc4ba81e302ce 0xec10a808108a6 0x25d2053c127038e 0x2dc0df819d10d2))))) (q (q (q (q (w 0xec0408119024e 0x3ba053c0a7038e 0x85405381670cde 0x20408f81270076) (w 0xc4c154403b838e 0xafc00782c90103 0x15dc1aa40a787e2 0x8f41a785d90f3a)) (q (w 0x29c38086e70c86 0x125422940a7857e 0x2c40fe81ff112a 0x49c10a800f0592) (w 0x46a05bc03b000a 0xfc437f86e7043e 0x29c1f880810233 0x20600782c9057e))) (q (q (w 0x29e1c484b5076d 0x3c16482bf0626 0x212c1cc411b816e 0xcbc1b383031246) (w 0xa24073809d081a 0x15bc01582cb0096 0x8f416285630bb2 0x1b64119825b06a2)) (q (w 0x1bfc37d86e90c86 0xb2415f81270236 0x2dc01d80d3001e 0x3c40cc40818102) (w 0x3c164818d0356 0x3437f8127042a 0x22ba05bc2bf0bbe 0x1cac0cc897509a6)))) (q (q (q (w 0x177c00686ff016e 0xafc10a800f0592 0x14bc1e940b7824e 0x103c20b88bd0812) (w 0x1b6c0fa819d0542 0xb2427381ff016e 0x85425c815d001e 0x20401d800b024e)) (q (w 0x231c3a389988077 0xb44266894b04ae 0x14a429585650816 0x1ba40cc80e900a6) (w 0x854164872b0c12 0x1bfc007810b024e 0xec09085df001a 0x5d201dc2bf0102))) (q (q (w 0x134c06f80818246 0x49c4ba803b042a 0x7742d680f2816f 0x5740fe801d0aae) (w 0x8544ba803b0972 0x13bc006401d824e 0x740d68502801b 0x25d41148173001e)) (q (w 0x2dc085800d024e 0x4a40fe401d82e6 0x175c1d481ad060e 0x1c04373864307e2) (w 0x49c10a84d309ae 0x141c45e895881bf 0x7f401480971182 0x49c10a800f0592)))))))) (q (q (q (q (q (q (q (w 0xec0d381a9037e 0x1bec21483f48053 0x1d438086d10816 0xa40fc840f03b6) (w 0x1e742bb859701be 0x14c0bc85230a4a 0x5cc10a84b90c12 0x6fc0c6810b001e)) (q (w 0x7401d81a70352 0x103a00ec00d024e 0x85425c81a70352 0x1182014c03b024e) (w 0x5ac37d803f04b6 0x8dc36c82d902c6 0x2e407080b101ca 0x8a434d85410ac6))) (q (q (w 0x6b40e0802912ea 0x14c10a81ff09ce 0x74093803b0c12 0x12b2014c00f001a) (w 0x63437d877d082a 0x1654380823f0882 0x6b410a8029115e 0xec304805309ce)) (q (w 0x3c006801d024e 0x15042bc80de8053 0xfe00680290dfa 0x334144838d0251) (w 0x4f409f80f70892 0x5e40bb8117021e 0xf64237803f0f4e 0x13341b381c90df6)))) (q (q (q (w 0x1c040c686e70da2 0x135c3f582170b2a 0xa437e84d3016e 0x1ad4330860900a6) (w 0x7fc041800d0dee 0x3c0b9801d09ce 0x3601d8127042a 0x52c23d89e50891)) (q (w 0x1f140df842508b6 0xf641ff800f0592 0xec0d286db09a6 0x49c10a800d0bbe) (w 0x22c0e1834a803b 0x794015402981de 0x203c23d402b84b6 0xdec128826d1396))) (q (q (w 0x7f421289230162 0x1f6442781dd03c6 0x3c164818710d2 0x20fc3e884b902ba) (w 0x85400685df034a 0xa201fc03b024e 0x256c4f282ff050e 0x6fc00e816d08f6)) (q (w 0x15c0fe81ff109e 0xfc06e80e501c6 0x177c0d287d1107e 0x85400782c9001a) (w 0x89a006c1270076 0x5a2007c38900fa 0x6ec374401d85ca 0x343104029859e))))) (q (q (q (q (w 0xbc417388168077 0xdc452403f85ee 0x18e201bc2610bb6 0x1d630b8209001a) (w 0x5ba03ec4810ba9 0x233202ac14300aa 0x117a041c78f0582 0x20ea045c2550bb6)) (q (w 0xa6c0594097883e 0x2de12c828a8163 0xcc205cc2eb0711 0xdfc2c840cd8ae2) (w 0x58c0a98049000a 0x1f440d285ad0032 0xca423280fe81bb 0x194206fc23d0b02))) (q (q (w 0x1cc18540e18672 0x73431c883103da 0x9240ad84ff001a 0x16f403b83d108aa) (w 0x10641a482c50a72 0x8f42e384bd0f6e 0x20443e4858f0ad2 0xda41b883c1102e)) (q (w 0xe8c1d2807501c2 0x18ec3198645073a 0x190c32884a309e2 0x8f406f873480eb) (w 0x13c43218075018e 0x142a03ac6510946 0x157c18f81390062 0x255a018c0af134a)))) (q (q (q (w 0x19ec12a827b0336 0x20b4486825507aa 0x106c34280831306 0x243ca814c80ef) (w 0xf9c10788408013 0x2bc30d80e681bf 0x58c091842c815f 0x9bc09a859081c3)) (q (w 0x39e216816302a6 0x1a7c312836d0e05 0x1d141b186210552 0x102c1ed80e504da) (w 0xe0c1f880170216 0x11ec17281850c62 0x34434816302da 0x5e3e8887d0fc2))) (q (q (w 0xc941f082e50efd 0xe401888e681d3 0x1f1c1ed89bd08ae 0x31c05c403180c6) (w 0xe0c06588770bee 0xfec24f87208073 0x4f41e183030906 0xe411182250642)) (q (w 0x1394225847b0062 0x14242ba87c109c6 0x3a42c685810b06 0xe61c183f10fc2) (w 0x992018c0310efd 0xc401c86430196 0xadc42781e307e2 0x1f84073841f002e)))))) (q (q (q (q (q (w 0x8a4342800d0706 0x1f8a00bc7d110fa 0x38400c8153000a 0x21f400b85ad0836) (w 0x29a00bc00d0fa2 0x8cc0d8403189de 0xfc401886fd0c86 0xe61c18345015e)) (q (w 0xe2053c4ef0955 0x4cc318812b0302 0x11ec172813d0292 0x3420d842d02ca) (w 0xe600b86850846 0x1bf4363805b0c85 0x3940e983630062 0xe44e3805d00c6))) (q (q (w 0x4f40b2847b05ca 0x108c264842d0292 0x5c342800d0836 0x9c19680bc802f) (w 0xe62b3857c804f 0x1c0202dc4ef0e01 0xa5a01cc6f30072 0x89c193830d0002)) (q (w 0xf1401782ef05ea 0x193c309839f0716 0x613e857b0e1e 0x89c19381b50619) (w 0xbc17782f508ba 0x184c065839f078a 0x34355870f0c9e 0x1bcc000827d0af6)))) (q (q (q (w 0x17e02f80ae8003 0x16c34980390001 0x1d941e240018e02 0x438082c90c9e) (w 0x12d2000c6f300b6 0xb2432780398eca 0x135c00040bd8e02 0x2b417784308003)) (q (w 0x63c27f864f096a 0x1c3c35f86750326 0x13bc1a7879d0046 0x51400686ab0e02) (w 0x8e34980010e42 0x157412b850d0dc5 0x1044085871b0812 0x15bc3d38023072e))) (q (q (w 0x1c0427782c506a2 0x1c841e9800d0d56 0x1a4c05e86d30002 0x622000c62f0c26) (w 0x12d43804023834a 0x19431440bd85ca 0xf1c28f847f0186 0x4f434584430042)) (q (w 0xb8402d81870312 0x694000806305be 0x8cc0008725017a 0xe9c02040018c9e) (w 0x8f42c086130e02 0x6000864f00b6 0x12d201cc0390e01 0x401c404185d2))))) (q (q (q (q (w 0x106c23840018c9e 0x106c414403982d2 0x62431882e080b7 0xb5c20040bd88fa) (w 0x21f2070c8cd0836 0x134c00040e78816 0x3be26a800081d3 0x69443e821d0585)) (q (w 0x93401b40f1801a 0x13b411983b0806f 0x6e43f9822081e7 0x3fe0db85390a12) (w 0x79a087c4ef0c49 0x13cc17841178432 0x47e05286208237 0x514090c4ef0df9))) (q (q (w 0x4a627787f6824f 0x1ad2099c4ef0df5 0x13bc37b413589de 0x4fe27786088273) (w 0x18320a1c2ad03e1 0x1a7a0adc7710e76 0x56a0b3c00d09de 0x29408741699032)) (q (w 0xd920bac16702d7 0x95c0ba86210936 0x424b840b07ee 0x165c0f8809d02d2) (w 0x1dc408a85250f32 0x76c368813302ce 0x343f081290432 0x69c0d4818d035a)))) (q (q (q (w 0x5a615f81270242 0xb8c155800b0f19 0x95c00084d5016a 0x3420583f70c1a) (w 0x4540f585350eb6 0x1e3205ac203035a 0x12bc265898308d2 0x10e414483cf0002)) (q (w 0x11dc045844b0876 0x14d42d980b508f2 0x34099811503d6 0x86c094810502ce) (w 0x14c15a82bf03ae 0x80c09087e1027e 0x49c0d68169047e 0x1a1c05f408b8096))) (q (q (w 0x5cc006808b016b 0x4ca045c7e1057e 0x22c40a8115016a 0x80c15f87e102ce) (w 0x49c0b9800d047e 0x652045c169035a 0x48c09440b58286 0x2d2091c7e1083e)) (q (w 0x71404382210fa6 0x59c11481ad001a 0x59c0918133022a 0x22c0ec8121057e) (w 0x22fc3f04087824e 0x2d627782828117 0x5a6247899f099d 0x1f8402984a90569))))))) (q (q (q (q (w 0xac2ed82b482ef 0x5b40bb847b05ca 0x127c25884af0252 0x21c006862102d2) (w 0xfbc1eb8167022a 0x21f4212840b0fda 0x12a4480402b8fc2 0x12bc24784c30252)) (q (w 0x5a63f084250962 0x1f840b085db0169 0x17c2ed80fa82c3 0xc640b08129016a) (w 0x133c24f8359066a 0x135443e802b02d2 0xf5c3f080870fda 0x8e411d808b07de))) (q (q (w 0x39c306402b827e 0x6dc11085410eb6 0x49c11d802b0002 0xae0b382290242) (w 0x4cc20d81dd0245 0xf4a015c7e10056 0x3420d80bf092e 0x133425081f680bf)) (q (w 0x48424b8001079e 0x6340b9805f0266 0xac3f08219047e 0x26205ac12702ce) (w 0x45c24f833500fe 0x56c00084b1108a 0xf5c09980b50816 0x86411f818d00be)))) (w 0x484043812702e6 0x17e01581670fc2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,15089733908562725388294),(4,75264524642111064458494120),(6,183),(7,113258288390232),(8,130304208887976),(9,576487143736950822),(11,75264524655624611851264091),(12,8486322025807343861928),(14,1121528813869965393),(17,132502896558222),(19,25577393810343913037974723889035387714191533195281),(20,12323352844888927977486),(21,1085496165741371439),(22,262473514573408822846990909467),(23,1558298803491717149),(24,14362091600),(25,792729753094414482),(27,8892357582454437519499),(28,75264524642109967228846253),(29,1753174),(31,1010265462251813287849661947970),(32,62128917176349),(33,3166841946425577600608726120151796729356886022),(34,1585329197751664719),(36,9187564043773251289260),(40,12322888955985366491143),(42,4722830397065665044491),(45,9187564044875917033643),(47,1085496165204500527),(48,1040445325188653191),(50,932345739924947091),(52,118207567044691),(54,9187564044324550647983),(55,117659959222411),(56,599232500292500697545736077446),(58,136347160289308),(59,9187573055923462791344),(60,69521315270132641979064454),(61,981902926401323098),(62,1121528812863561843),(64,9187564043223831085232),(65,1121528813870227632),(67,128654873993263),(68,1080985420496978062),(69,132506856005761),(71,63779258589276),(72,136905439895721),(73,118761685901447),(74,1085496166949920910),(75,8892384612849636769969),(81,132502963167313),(83,6510305360),(85,9150670554525783621741),(86,6510280733),(87,119861196996743),(88,72846451628433328431538374),(89,8892357580805170086086),(91,17115838912021634537753400523654053894),(92,576514084523597841),(94,72845455409661261185933454),(95,75264524655623515695136942),(96,85837127803408787347546131),(99,16643727388),(102,1932092624492707862),(107,1121528814205796553),(108,120410952851598),(110,75264524655622963120750767),(111,73450766959787203031105743),(112,75264524642109966758838415),(116,1925234),(118,29922832695026112912244742),(119,1794162),(120,1117025214444404911),(121,62125762650138),(122,1089990971020664967),(123,14905419600110310195234),(124,95117554827398),(127,130872714015390714659536951),(132,100949475365900790123339790),(135,1056792),(140,1094506665476882511),(141,1585333595798175824),(142,120410416005259),(143,963870379506606103),(144,15704531050),(146,1585329197751689233),(147,128651517878315),(148,98967590600833),(149,1035927981128999046),(150,932341339932147846),(151,35063091929836598136856605),(152,156546505472354227302322950545310788698118),(153,15436095590),(154,1056835),(155,136905439715529),(156,1056869),(157,277331515939597768003812868140),(159,1056784),(161,11437674910282462576655),(166,1121528813870399654),(167,95669055742090),(168,616566986052672832369568940239),(169,128654404575370),(170,172626681348125),(173,284758551638698822890219233322),(174,15369437304),(175,124523344187269095199424524),(176,4888640139335253583449830309503023),(179,1056822),(181,70924338913303),(183,4722830383870988599310),(184,136903225057464),(186,8657756183),(187,4888625279217529178259590771515407),(200,8523422700980246069390),(203,571997215260460432665081200814),(208,6443196443),(220,1396179110161997862),(222,1080981565830078553),(231,131947905556508),(232,131953073061937),(234,13577312604388730871887),(249,129206576603275),(256,1396217597028392982),(262,125902202019895),(265,133605160050835),(275,70375254491224),(278,576519580202450991),(279,117269494126181939113377821),(282,1062978720112394410),(286,3383424),(292,62129588273200),(295,57491443542417847953778846112267059206),(297,128657222615129),(309,127007553347719),(310,14295900366),(315,118761685377159),(316,130567825837508035028238344),(318,3506304),(325,2028466290842674116885172300431366),(326,576527279736946744),(327,1117012562945998938),(328,127007620407462),(330,9187577558973267247304),(331,262473514573395310948597170186),(335,788210208669253766),(340,70375254491216),(343,131957099700320),(344,8855419053355559501905),(346,13825482830),(348,8855473083357954695207),(351,1966209),(353,1085496168627437740),(354,3440768),(358,968356942811578464),(361,1504245711217672206),(362,576511335945879578),(364,9187564043225508806832),(365,1540279456911474758),(366,96768768688143),(374,12322933991431280402446),(377,13577312604388663763017),(379,1585337444088905816),(382,1396179110094749718),(388,108202698242195238399959087),(391,4722803382067185467421),(394,1558296054712582170),(397,599232500292505204447992463560),(405,1540279456911376406),(409,1053962174002274515),(415,136345952133148),(416,576491542320398358),(417,4722911482202137485337),(420,3539072),(422,8486335539904828006570),(423,3408000),(424,3473536),(425,576523977913352218),(426,114860719424489438063583261),(427,118209245298823),(429,16175112367),(446,576520132038836253),(448,100953275899619970961244239),(450,109416679050699346069438506),(451,34760011924705551143452694),(452,70375254458448),(455,968374534997622918),(458,136905372663977),(468,1558296054712647709),(469,1810650),(470,62129588469840),(472,70372771119130),(473,12618009843415447429145),(474,3394610777814605316125),(475,117654254460956),(476,508965587066945553),(478,14630527069),(479,62129588420650),(481,7708172342584394489531290641326106),(482,576514084724932637),(483,70372771053594),(484,12987624833857400610908),(485,576523978249003034),(489,16242262243),(491,15705358563),(492,16242229475),(498,136903694917813),(504,1785949),(511,136905439977641),(514,1616822506151526422),(520,11142315362309238030383),(521,15435874365),(526,1418684466264162333),(527,132506856513705),(529,9187505471139035340972),(533,1117020816129196200),(537,96768768532615),(538,6775072593529606585026371066912782),(547,9187564045425672847533),(554,63779258589244),(555,96768768565387),(558,576519579531337754),(563,114363102052491),(578,2744448),(587,136905507012789),(588,576519582752784426),(602,6510215197),(603,134706416484532),(605,104580053358461655569883162),(607,136343267500048),(621,53332287348752),(623,1058466322915647630),(624,131955757547609),(628,16107814993),(635,14351864145614343323654),(637,14942159955973048975366),(638,13872496542763753201720),(642,118761685573767),(644,3547451),(648,3514649),(650,3514653),(653,1035926881885814886),(668,3547447),(671,16644751449),(675,1080944184179867760),(676,80273610948636),(677,132506990739625),(679,1053922586415644778),(681,963883576465236046),(682,31131869222130632009891854),(687,69823804979453883109982342),(689,3481935),(690,3514703),(693,2892119),(695,3449175),(696,3514711),(699,3416411),(701,3514715),(702,6510305368),(712,96768768655499),(715,3449191),(717,8486443636193032790150),(720,3416427),(722,7969961829225159319755),(726,1121528814071316649),(729,3481963),(732,1360145914492403726),(734,3449203),(743,1711429987989159996),(745,12618090910408166268950),(746,1121529364297220297),(747,172629432877085),(749,1085492868750647503),(751,1425454),(761,279807395206457740615961870370),(768,9187564045974489211056),(773,120408737923126),(774,108203104088588605979025455),(784,14362787926),(811,819735405792378934),(812,927821796849270862),(817,80273610948704),(834,16175112368),(857,16242204843),(872,1121530463808970936),(904,136355684065397),(919,196819561537571),(927,136354877718617),(941,3481959),(948,1026940026280878283),(951,8412670174545636294795),(952,11142297321521979711530),(954,1080983764853334109),(956,113811266068646),(958,1360145914559586318),(965,118211527385238),(967,1121528814205984944),(971,3514721),(972,3449143),(974,3416379),(979,3481903),(982,78621524475950),(986,136901815558313),(988,1040450275608486038),(990,1121529363693240532),(991,3547439),(992,3416445),(995,113811266068650),(997,15705260147),(999,113811198787734),(1000,132503769120943),(1002,26296350433632499542474777),(1005,75264524642109965081100456),(1006,136901546647657),(1007,981897975645864011),(1008,2031745),(1015,132505715417264),(1018,1053942371987087403),(1021,8633868956249298886791),(1024,132502963200105),(1025,8892384587557446713513),(1026,122105824837159730362515490),(1027,16711983320),(1032,14942313113000029519938),(1038,1914089222441812010),(1039,3416435),(1041,136345884762167),(1042,3039591),(1049,4243021383170227748886),(1050,9187573055923462774873),(1051,113811198189643),(1052,1418659723963842574),(1055,16174743721),(1058,136905506881717),(1064,10335928343),(1075,1666395090623021111),(1084,1121528813870317752),(1087,1053962166686457949),(1089,1666456664415027250),(1093,1396207697464320022),(1101,1040449725315760270),(1103,136347495702621),(1104,113256207982670),(1105,131948912320605),(1110,1026940026280837319),(1117,963886330949066886),(1124,53332421525578),(1125,1630365194696540234),(1126,1121528813870252208),(1128,69823878608786598065922194),(1129,71032804635589902595661994),(1131,1040449725517127830),(1152,8486475169637500305608),(1158,1121530463808970968),(1166,1040450275608510671),(1167,1121528814205984976),(1179,114852675747837181495312435),(1182,1666466560019808338),(1186,1085496718383251629),(1193,118761684885575),(1194,8929206035155875692742),(1197,132506990485680),(1208,127008090284167),(1213,8560329705972183711912),(1217,1121521666105204940),(1223,1612416766616059942),(1225,14563418203),(1229,1414189112973713437),(1232,8486475169637231820883),(1240,1711438234393477149),(1244,8412683685340961161351),(1248,15705333979),(1250,8486322025257252274310),(1251,1053938531213361290),(1254,96218677100583),(1259,1396179110161997846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253949 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xecc321899b0dcd 0x14dc29885710f3a 0xc4431080a503de 0x127c26a830302c2) (w 0x59c0908087001a 0x3ac098407f834e 0x21e027804d013e 0x14e40bd81ef03d6)) (q (w 0x18340c9859d0f7e 0x43c03f800102b6 0x4fc09a8203098a 0x4540ab81a7047e) (w 0x109c1eb81330252 0x49c20583e90836 0x59c09c87e10242 0x48204cc05f0056))) (q (q (w 0x64c04340b5870a 0x1dc40bd81ef03d6 0x2d42d387bf0a72 0x4fc09a8203021e) (w 0x69c08a83cf047e 0x2fc094813302ae 0x3424083d307fe 0x4e4090812702e6)) (q (w 0x17c01587e102ce 0x123c1b040878132 0x3404e80a50c42 0x5dc0bd40e782ce) (w 0x39c0f785350f4e 0x43c03f84af098e 0x69c11f813f0406 0x22c1eb8129020a)))) (q (q (q (w 0x1f8409383ef022a 0x402f802b02ce 0x20d4195407f810e 0x101c148825704aa) (w 0x14e42b781ef0216 0x43c2d385a3014a 0x8fc31080b50406 0x1a1423e83cd0106)) (q (w 0x4cc05f809700ee 0x34043800100fe 0x59c3f0812702e6 0xae04c805f0056) (w 0xafa02fc4ef0c85 0x1e6417e402b8056 0xf942ea825480ff 0x22b42034087908a))) (q (q (w 0x42c08a813310f2 0x1fc0b3408b82ce 0x1b9a03fc4b10002 0x18841c3809789de) (w 0xfc4144825704c2 0x137c16f82e104aa 0x5e40258053056a 0xfb4006807f0a4a)) (q (w 0x4259802b08b2 0x1694480407f8962 0xcdc11f8163046a 0x11ec23b8255098a) (w 0x69c22d895b0f1e 0x260c1ca80870252 0x1b9a04cc3ed0056 0x135c02f84ef025e))))) (q (q (q (q (w 0x69c000823f0452 0x21c12a8129095e 0xac21284c5084e 0x18841f684a102ce) (w 0x2512043c00d0132 0x86409440b5834e 0x2d426880e78436 0x1fa043c02b010e)) (q (w 0x35c09f81290116 0x5c40c681a9014a 0xdec05a8049021e 0x21c263833b0986) (w 0xac00680990c42 0xdea03fc3ed02ce 0x21e03f82510496 0x14d415a875b0611))) (q (q (w 0xfb40db81f102a2 0xac03f845904a2 0x59c08a800d0c42 0x21e409984d10816) (w 0x39c006862102ea 0x21e2588001010e 0x16fc3df85630869 0x8d41e684870b82)) (q (w 0x1da4172802b11a6 0x15543ed81328117 0x6dc045813d0d66 0x134417d82b500a6) (w 0x59c0b9800d08ea 0x116412883ed0942 0x12c4000802b00fe 0x78c11f813f031a)))) (q (q (q (w 0xfda04cc12901ce 0x255412b81b7080a 0x106c099811509ae 0xac04c840b0986) (w 0x403f825102ce 0x26609480870962 0xc0c1fb88250911 0x44aa836104ae)) (q (w 0x4cc08a84d7036e 0xac20584c30836 0x1fc12884a102ce 0x2c03840b58002) (w 0x1acc0a787db000a 0x14c26b81b70116 0x11d426882fb056a 0x21c04c809d016a))) (q (q (w 0x411f818d027e 0x39c09484b103c6 0x12840b38173001a 0x1fc22c825107da) (w 0x134c25b40718056 0x152a043c2510206 0x11640438071084e 0x1332038c02b00fe)) (q (w 0xbf203fc07101ce 0x4542e985730a72 0x1c407386d10266 0xaa043c36702ce) (w 0x135c04b408b89a6 0xac0458001010e 0xfc4065824e810f 0x4e412e825900be)))))) (q (q (q (q (q (w 0x7c429b857b012e 0x22e0b38115036e 0x95c04580b10569 0x14d43ad83f70e5e) (w 0x45426b81b703e2 0x102c0b386d10266 0x1c4073807f07d2 0x260c1bb80e90056)) (q (w 0xac00680870c42 0x4fa043c07f07d2 0x20e4111408b80a6 0x8fc4698229027a) (w 0x2da04cc02b08f6 0xc541fb872f060a 0x14942bb85970752 0x2640c681790a46))) (q (q (w 0x6dc08a81390116 0xb1a045c0cb02ce 0xa6c17d8467008e 0xeac1f8808b056a) (w 0x43c050809f00be 0x41ec84d7012e 0xac128845909a6 0x39c368813302ce)) (q (w 0x1fc1f4840b00e2 0x1882023c087013a 0x21c023898302d6 0x1fc1f48167001a) (w 0x11e03880e7099e 0x32c31087d5021d 0x6dc26780971306 0x34269800109ae)))) (q (q (q (w 0x4cc08a810500e2 0xaec02f822902ce 0x1e3c11f8163046a 0x69c015845b08f6) (w 0x175c02f4071808e 0x1e740db84d7012e 0x134c00081b90a62 0x69c3c78133022a)) (q (w 0x11c015816708b6 0x1f8415f80710406 0x11e0d282be8057 0xe2038c02b0bbe) (w 0x1e2c26580e7091a 0xbfc09b87ef02e2 0x1f8420d8083119a 0x641a6883e8073))) (q (q (w 0x61c07287c70072 0x177c0068071057e 0x78c09440398056 0x39c11f84cf072a) (w 0x177c15f81a50fc2 0x1fe01c81630056 0x122c1a382b3004d 0x1cbc1f9843d0872)) (q (w 0x1d6c2d98511103e 0x7b429a85370a62 0x4e409a813d014a 0x80c09f805f021e) (w 0x6dc23b840b02ae 0x1e3c09983cf02ce 0x6943da82190022 0x1f44073814b0242))))) (q (q (q (q (w 0xe401585df00fe 0x122a013c7e1057e 0x1d6c40f83f312a6 0x11dc20585350a62) (w 0x4cc1e78167036e 0x1ed410c80110f1e 0x39c0a58121034a 0xac2ef807f0fa2)) (q (w 0x3401386210072 0x166a041c7e1057e 0x42c1b181890036 0x20c4eb81eb013a) (w 0x340db80270c42 0x256c23d820302ce 0x1ed410c80110f1e 0x1fc3e881a50072))) (q (q (w 0x1f8401585df057e 0x135400b80968037 0x52c23b801b0002 0x1ed410c80e70022) (w 0xafc0d2807f0fa2 0xe43f0802b0bbe 0x59430087d08037 0x1f8401585df02c6)) (q (w 0x372013c01b0072 0x9c07382d909a6 0x1f8401585df001a 0x372038c071057e) (w 0x694013807701ce 0x3403882bf09a6 0x1c63f0802b0bbe 0xa2c012825904f1)))) (q (q (q (w 0xad409f80510086 0x1b417280cb060a 0x25c06083b50752 0x135c02f83f108f6) (w 0x4cc06e872f08b2 0x20408781290816 0x344c183ff0092 0x4d4342801b06ce)) (q (w 0x1d6c2b185090272 0x150c2bd85150a82 0x1c400081b70442 0x8a401c813d02ce) (w 0x177c01380e7047e 0xad2012c7e10056 0x20cc12d810b0ef2 0xb6405281330656))) (q (q (w 0x15c40128621021e 0x8a40db82210a86 0x9c0738167047e 0x1f8401585df001a) (w 0x6c1b38039027a 0x11c15f80710002 0xd2400dc02b0bbe 0x7c4013c539004b)) (q (w 0xb542ec89368057 0xe600d823d0762 0x1342021c01b04f9 0x12041e94047931e) (w 0x14600d82f68093 0x202fc4810645 0x12043de406d8632 0x1fe00d822680e3))))))) (q (q (q (q (q (q (w 0x8f2041c01b0681 0x6c16240878036 0x25e00d834e8117 0xd5204cc01b06a1) (w 0x6c1be40b18036 0x2de00d8388816b 0x1c42060c01b0551 0x120404840d78902)) (q (w 0x37600d83c28123 0xf12073c01b0459 0x6c00940eb8036 0x3ee00d83c68027) (w 0xf2a087c01b0791 0x6c18741178036 0x48e00d828c8243 0x3d2093c01b1361))) (q (q (w 0x6c0b740f58902 0x4be00d828e8253 0x2098c01b05a9 0x120418d41338426) (w 0x4de4228000826b 0x209cc01b06a5 0x6c24c413f892e 0x46608c80008297)) (q (w 0x1172007c01b001d 0x6c1a1414f8036 0xfe00d803e82a3 0x202ac01b00a9) (w 0x1dc00040df81be 0x1de00d80b88003 0x64200dc01b0909 0x2043e840b980c6)))) (q (q (q (w 0x6c0144081834a 0x46200dc6c70fbe 0x1f042bb879d0162 0x3ca08cc6e7012e) (w 0x30c37f80ef036e 0x3434f83570c86 0x4e609e813882af 0x55c0d2803301de)) (q (w 0xd5c061800d0d3e 0x55e07e88028067 0x26a0adc0870bb1 0xd84046833d03c2) (w 0xe3c32b406d80da 0x8cc06e8224811b 0x30204dc0cb0742 0x10742eb40dd85d6))) (q (q (w 0x21444eb80ee82c3 0x59606c829f01a6 0x226c096803d0f8d 0x9c0f7403d80c6) (w 0x2641e7881c804f 0x4d609a8900825b 0x16a0b3c7bf0049 0x2620b4c14d02fa)) (q (w 0x6dc0a7416b8b66 0x5b63ad8098829f 0x3020b7c1a10dcd 0x2a4166417185ca) (w 0x1b1c08c864282eb 0x5de2de808a8233 0x46a090c1210c99 0x154c363411b8ad6))))) (q (q (q (q (w 0x5ee26d860882f3 0x21e448681df0011 0x173a0bec1a3033e 0x1134096415b82b6) (w 0x60e1ba862682ff 0x63e077857d0dd5 0xd9c40381830e29 0x8340ae4183831e)) (q (w 0x57600686a30406 0x50424388111009 0x11340bf83cf05e6 0xe7437584d70e12) (w 0x6dc35b866507ba 0x16f40c180870b56 0x100c28d81110116 0x4141f383e90216))) (q (q (w 0x3435181070202 0x3dc03984fa8283 0x129c11881470916 0x23c0ad817f079e) (w 0x6dc35b866507ba 0x22c2de800d0d46 0x1bac4c9880680e7 0x504039870909ae)) (q (w 0x42c201851b0222 0x6e400a83e707d2 0x14e4351815d13ae 0x4040068183004a) (w 0x13f200ac107020a 0x146c00a871501ae 0x5740dc810b0806 0x171c35183e907ce)))) (q (q (q (w 0x9429c8183010e 0x404083800d020a 0x135c05386ea802b 0x25ec28d84110e12) (w 0xd6c172818d0bbe 0x5438684750d0a 0xfa41f380250f7e 0x40400686a307d6)) (q (w 0x5637c8107020a 0x5401b876f0165 0x1ce1c882aa806f 0xa8c042805f01d1) (w 0x1ee464807a80bf 0x23e12882990639 0x1bc047805f00e5 0x190a02fc00d010a))) (q (q (w 0x5d401b82af016a 0xb8201bc35d0dce 0xfc41ae80e502e2 0x17c1c88289006e) (w 0xde02f83910666 0xa8c153807b02e9 0xa24181805f006e 0x7c1ae88ba806f)) (q (w 0x394171401f801a 0x234200fc037003e 0x544dc4037802a 0x1be00a85da80bf) (w 0x65a039c0150845 0x54004407b802a 0x21600a80b88013 0x3ba00ac01502f9)))))) (q (q (q (q (q (w 0x6dc077408f81fe 0x26c11986e701ce 0x190c059c00d0d3e 0x942bd85d90a12) (w 0x6942ef8043010e 0x8ac11740b58dfa 0x32406280e709ee 0x434089814f036e)) (q (w 0x1bf405985de8173 0x21c2ec80430af6 0x2ce32180250a12 0x1424047809b0dcd) (w 0x21c012857b0bb2 0x8cc006869f0086 0x80c05986fd011f 0xd4428888a818b))) (q (q (w 0x3260a984570b22 0x31605a80c50c85 0x2940d6806d0c41 0x8a407f81ef03d6) (w 0xb0c20d801880db 0x1e6403688230b5a 0x38c331808b004a 0x42c3fd805701ca)) (q (w 0x3434f8185030e 0x2cc0628625047e 0x16c095406d816a 0x9a02dc00d0b5a) (w 0x2144085805b1046 0x1422b8591006a 0x3434f806d02a6 0x23a013c0b50166)))) (q (q (q (w 0x58c00c80811046 0x31411f802701fa 0x1bf405a80b30c86 0x6a013c00d0d3e) (w 0x42c02581b901de 0x1e640c287c7030e 0x1bf4006869f0116 0x21440688118806b)) (q (w 0x42c0c0803703de 0xefa01bc00d0d3e 0xbb412b8409079a 0x1b1c01b81890096) (w 0x1e6402185650c12 0xde09e86ff0116 0x27405280850c41 0x18c0c4810b03de))) (q (q (w 0x22c3cc8625006e 0x47a01bc00d0d3e 0x4ac0f7843300be 0x17e03181890216) (w 0x1c42880ef01a9 0x60409581ef0372 0x1e4310406d8216 0x39400d810901f2)) (q (w 0x1b40c4804b00ba 0xdc37d805f0d8e 0x182431280350292 0x22c3cc80430aca) (w 0x9c37f800d0d3e 0x6e07e81030dfa 0x6e401480ef0fbd 0x61c08586c70096))))) (q (q (q (q (w 0x6c06481850f8e 0x10c04585650f32 0x9c37f800d0d3e 0xcc0b2401b8dfa) (w 0x1a7c04d86e701b2 0x10ea014c063001a 0x63409e8249106e 0x7bc08581890316)) (q (w 0x16840148621014a 0x15ec3cc85090bb2 0x22c0128087012e 0x3434f82af0086) (w 0x1bfc03186250c86 0xee2014c0270dfa 0x9c37f801b031a 0xa436386090dfa))) (q (q (w 0x4f44e681f08037 0x1424061822110a2 0x22c01281170f32 0x3434f8233036e) (w 0xa60b987ad0c86 0x9c119815b0dfd 0x1bf401480ef07e2 0x1f741d640298c86)) (q (w 0x8cc37f84e908aa 0xa416486fd004e 0x1a7c32188230406 0x232a00dc01b001a) (w 0x5140a5402982d6 0xce12382430bbe 0x1ad41b4811b05b5 0x2f402d82e50d82)))) (q (q (q (w 0x90403187c70312 0xd60f481a5048a 0xde48e801f0f71 0x1ac404280a90079) (w 0xd60d28061006a 0x159409e82dd05a5 0xd435780430296 0x90c1208033034a)) (q (w 0x1ca019c42f048e 0xd60d28081088e 0xf6122824710cd 0xce01980e90d75) (w 0xcc01ec1770079 0xf601e80e88067 0x12e08a816d07f1 0x102c22581a508ed))) (q (q (w 0x165c2d983f3086e 0x90c120808b0132 0x1ae401e86bb048e 0x12c33f405d8066) (w 0x90401986b900ba 0xa435d4033848e 0x1af41238243007a 0x3434b40298066)) (q (w 0xe7c15840298052 0x5ea019c07f016e 0xf6018800f05d6 0x12e466826d00e1) (w 0x16e202ec1670ef9 0x6dc32680b90286 0x1e9c3cc800d0d52 0x19c42ef80990116)))))))) (q (q (q (q (q (q (q (w 0x135c38f80ef0e16 0xaa02fc02901a2 0x18c04e89c70216 0x34426b800b0f9e) (w 0x2e07781b700be 0x17c00580650d51 0x13a425a400b81a2 0x2e326800b0dfe)) (q (w 0x142015c30702c1 0x1384090405f8eea 0x1bc437083070dfe 0xc0c44140618016) (w 0x1bfa032c8d70abe 0x6e40f880bb00be 0x1c2ef80650572 0x21c2c081b70c5a))) (q (q (w 0x25c40f80250a72 0x2712032c00b0d52 0x18c04280c30272 0x1c35480650f9e) (w 0x15f437f4007801a 0x1bc4003813306ce 0x26c38f40078016 0x14242ec806101d2)) (q (w 0x1934021857b004a 0x2c3788007010e 0x1bfc270805e800f 0x2a4043858100c3) (w 0xba003c00b000e 0x1bfc030805f00d2 0xca017c64d0de2 0xba019c6ff09c2)))) (q (q (q (w 0x21c02185810af6 0x1c32680330152 0xa400140078016 0x2e01485f28007) (w 0xfa017c0290275 0xa405c40338052 0x22406080268053 0x47400f83990736)) (q (w 0x135c15282df05ca 0x55c41f403f80b2 0xfe069803e80b3 0x1fd431c823301f5) (w 0x10c24180cc80bf 0x82405281510106 0x106c00a804a80c3 0x80c08581ea802b))) (q (q (w 0x19603a864c8097 0x1bba02ec05d0df9 0x2a41b0406981d6 0x9dc4e3406d862e) (w 0x8a002c0050a0a 0x69402c80150256 0x1b3c32580410e3e 0x1b42a7803f00ae)) (q (w 0xdd439180ef000a 0x18ac006836704a6 0x5603b860e800b 0x6940b480e1030d) (w 0x1ce056864a80af 0x28c0914005800a 0x15f43774075816e 0x4400c4079800a))))) (q (q (q (q (w 0x5c000813708ee 0x340d285ad0f96 0x183a000c7230dde 0x1c7c0438581024a) (w 0xd9c12983750002 0x14377862b00f2 0x1ec02480de8003 0x4006803706ee)) (q (w 0x80c12b8046800b 0x27400f81ef06be 0x4c401688c88023 0xdcc00883610606) (w 0x15f4053836706de 0x22c29c859710fe 0x18ac38386ef004a 0x1438b81150592))) (q (q (w 0x3435380010bbe 0xc5c134854e802f 0x7e01f836106c6 0x22c29c85970021) (w 0x1ca008c01f004a 0x1c5c08a801106ce 0x1a9c00085df000a 0x1ca002c017001a)) (q (w 0x52002c00504a6 0x4600286cf04a6 0x27c05d80030065 0x6dc0dc81f10142) (w 0x1c5c077811500aa 0x3435387070cda 0x21c2c086cf0c56 0x177c00280250a72)))) (q (q (q (w 0x270405f40038002 0x2c0ea4015801a 0x81c10284d10816 0x3bc04e89d70406) (w 0x25c42a780d30702 0xd9c1b7837300da 0x5438f804505d2 0x16ac2b285390006)) (q (w 0x21c02180250b02 0x18ac00686a70cda 0x4400080050d9e 0x1a4175860e8003) (w 0x1436780010c96 0x1c8c1ba80ac8003 0x6315864b0002 0x1f2001c18d00e9))) (q (q (w 0xc0c49e400586f2 0x18f2005c901052a 0x15dc3ce86cf0136 0x15c05f40118f82) (w 0x1bf200ac00d0092 0x4436240018002 0x104403581288023 0x3d40574017828a)) (q (w 0x19640208548803f 0x14c02e402d8a8e 0xce2ef81d10c12 0x181a022c5d7025d) (w 0x175c37840478bae 0x73c0db804705f2 0xef401280c10a12 0xd9c01b873e80a7)))))) (q (q (q (q (q (w 0xdac0158622806f 0x14a015c3bd076e 0x5bc079405589ae 0x1bfc32181b709ae) (w 0xe9c093405580aa 0x1524034c44d00af 0x1ae01f806d0126 0x2dc03f83a7039d)) (q (w 0x21c2ec806b06ce 0x2b41b3809280d7 0x1ac003864d0a8e 0x6f40564007807e) (w 0x1c01881cf00d2 0x404385d900a6 0xa4009400780aa 0x6c2ef81d1028a))) (q (q (w 0x1c37b86610c86 0x192003c0550002 0x135c0b740298082 0x2c12680708083) (w 0x19241d683cf0816 0xd9c04585bd096a 0x2dc45180290062 0xeb2005c0c11142)) (q (w 0x275c10184d10816 0xb40698381013a 0xa4036800b12e2 0xc402988a11146) (w 0x13a406080b706ce 0x14e402185650002 0x2e02a8007004a 0x2c00d80330d8d)))) (q (q (q (w 0x3a4003c00700aa 0x49407786408017 0x176403440298bee 0x10c3cb8029010e) (w 0x26c07786f08053 0x14242ec80290c9a 0x10c01280870af6 0x1e0058001000e)) (q (w 0x6bc0da815f01d9 0x19c027804d021a 0x92400983bf01ce 0x8cc0a2808700ba) (w 0x7443048643055e 0x1c37f801b0bbe 0x112003c00b0002 0x6dc19f83a709ae))) (q (q (w 0xfc2005c0250a12 0x10c3cb805109ae 0x2e074800b0027 0x6e30b80b10c45) (w 0xc0c06782971191 0xbbc05483610976 0x19142fb86410a92 0x8840ac802e8053)) (q (w 0x11c119805705de 0x7cc00d836f0052 0xef406082e504ea 0x10bc23184d70126) (w 0x1424021857b0592 0xd9c04385d9004a 0xec26b802a8037 0x1c00981b70036))))) (q (q (q (q (w 0x6e03180228027 0xcdc04e8201099d 0xd9c480813506c6 0x9c4012800f0a72) (w 0x2c00284d7003e 0x5e200fc013000e 0x7c01d800f007a 0x247a009c0e90026)) (q (w 0x25ec1de843f02e2 0x106c01a809109ae 0x3400980e90016 0x6943e3400b800e) (w 0x69403180bc8027 0xc30a401f801a 0x51400b8771097e 0xe01287bf016e))) (q (q (w 0x10aa011c01f0bbd 0x18c0788059012a 0x13742434029834a 0x22c2de83cf025a) (w 0x104c0db80e7028a 0x6dc01485df01ce 0xc41bb83628057 0xb9403784330042)) (q (w 0x6c009801f00b6 0x6344004013834a 0x514208860d025a 0x4c2ef80e70826) (w 0x1c00081b70056 0x22c2cb80250f7e 0x2ac093401b8016 0x63419f8059074e)))) (q (q (q (w 0x943df84110006 0x2b2001c0870bb2 0x177c00186490e7e 0x2c00380010052) (w 0x17dc04d86068007 0x192404d86ec8043 0x177c0608021002e 0xc0778013077a)) (q (w 0x1efc28485d90036 0x10c01280870af6 0xe00580070002 0x17dc06380770c79) (w 0x4c1d3810e8027 0x144d0848a8027 0xd9c32483b7079e 0x942848154800b))) (q (q (w 0x16400c4017836e 0x5142ef81a5001a 0x5c0024019827a 0x22c2de800f036e) (w 0x8406e8010800b 0x942848097077a 0x3bc007c0870bb2 0x1e5c0098019000a)) (q (w 0x1c00180430af6 0x14fa001c00b0002 0x12c0404005806e 0x1240db80bf029a) (w 0x18430b4011801a 0x53c073803b01b6 0x1240db85df0abe 0xb94077826b003e))))))) (q (q (q (w 0x1fc05b83f1113e 0xfbc000800d000a 0x16003800b0006 0xef4004801d0181) (w 0x5420d80ef027e 0xc003841f000a 0x1e5c00940058016 0x4407740098086)) (q (w 0x942bd8539001e 0x400280090086 0x60058003000e 0x9c0748041022d) (w 0x1c00086430466 0x4006860a8003 0x32c01c80e88007 0xc34e8233073e))) (q (q (w 0x3431c869f0d4e 0x24c04640038002 0xd9c1b5862100da 0x187431c803f015a) (w 0x1600680010d3e 0x17c17280230d51 0xc21784b502b6 0x32c34f83a70466)) (q (w 0x431c80050d3a 0x12d431c4003801a 0x17fc001869905d6 0x680010d3e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h29 h31 h55 h59 h61 h62 h76 h79 h80 h95 h96 h97 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2253949 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z3904 u72 72)⟩,⟨(R u65 Z443 65),(R u98 Z1836 98),Z2912,Z4022⟩,⟨(R u82 Z909 82),(R (R Z2063 u72 72) u112 112),Z3331,(R Z4138 u112 112)⟩,⟨Z1167,(R (R Z2275 u76 76) u112 112),Z3758,Z1167⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2681,(R Z3929 u76 76)⟩,⟨Z520,Z1887,Z2965,Z4042⟩,⟨Z961,(R Z2115 u97 97),Z3536,Z4159⟩,⟨(R u96 Z1213 96),(R u62 Z2339 62),Z3803,(R u96 Z1213 96)⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1663 1) 34),(R u125 Z2735 125),(R Z3951 u78 78)⟩,⟨(R Z591 u16 16),(R u98 Z1943 98),(R Z3096 u59 59),Z4099⟩,⟨(R u29 Z1032 29),Z2166,Z3594,(R u29 Z1032 29)⟩,⟨Z1265,Z2446,Z3841,Z1265⟩⟩,⟨⟨Z345,Z1777,(R Z2805 u126 126),(R Z3999 u112 112)⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R Z2009 u111 111) u119 119),(R u62 (R Z3199 u61 61) 62),Z4120⟩,⟨(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3683,(R u82 Z1103 82)⟩,⟨(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),Z3877,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1404,(R (R Z2646 u119 119) u123 123),(R (R Z3909 u72 72) u112 112)⟩,⟨(R u65 Z450 65),Z1852,(R (R Z2935 u59 59) u61 61),Z4026⟩,⟨(R u82 (R Z916 u66 66) 82),Z2083,Z3339,Z4144⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2299 u61 61),Z3762,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1500,Z2696,(R Z3934 u76 76)⟩,⟨(R u79 Z551 79),(R Z1901 u97 97),(R u62 Z2977 62),Z4046⟩,⟨Z966,(R u34 Z2122 34),Z3542,Z4165⟩,⟨(R u96 Z1226 96),(R u62 Z2348 62),Z3816,(R u96 Z1226 96)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),(R Z3955 u78 78)⟩,⟨(R u29 Z626 29),Z1958,Z3117,Z4106⟩,⟨Z1052,Z2177,Z3620,Z1052⟩,⟨Z1288,(R Z2460 u16 16),Z3859,Z1288⟩⟩,⟨⟨Z359,Z1790,(R Z2881 u55 55),Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4125⟩,⟨(R u82 Z1115 82),Z2229,Z3697,(R u82 Z1115 82)⟩,⟨Z1341,(R u98 (R u82 Z2583 82) 98),Z3881,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1424,Z2654,(R Z3914 u72 72)⟩,⟨Z460,Z1867,(R u125 Z2945 125),Z4030⟩,⟨Z926,Z2093,Z3437,Z4148⟩,⟨Z1186,(R u125 Z2319 125),Z3774,Z1186⟩⟩,⟨⟨(R u65 Z225 65),(R u62 (R u29 Z1509 29) 62),Z2706,(R Z3938 u76 76)⟩,⟨(R u79 Z557 79),(R u34 Z1910 34),Z2995,Z4081⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3574,(R u82 Z997 82)⟩,⟨Z1239,(R u63 Z2385 63),Z3829,Z1239⟩⟩,⟨⟨Z307,(R u98 Z1739 98),(R u62 Z2762 62),(R Z3959 u78 78)⟩,⟨(R u79 Z657 79),(R Z1983 u55 55),(R (R Z3122 u123 123) u128 128),Z4110⟩,⟨(R Z1071 u93 93),(R Z2193 u59 59),Z3641,(R Z1071 u93 93)⟩,⟨(R u18 Z1303 18),Z2511,Z3863,(R u18 Z1303 18)⟩⟩,⟨⟨Z406,(R Z1795 u97 97),Z2901,Z4009⟩,⟨(R u82 (R u65 Z862 65) 82),Z2027,(R u63 Z3269 63),Z4129⟩,⟨Z1126,Z2240,Z3722,Z1126⟩,⟨(R (R Z1367 u31 31) u59 59),Z2598,Z3885,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1433 96),Z2665,(R Z3921 u76 76)⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1880,(R u125 Z2956 125),Z4038⟩,⟨Z948,Z2106,Z3491,Z4154⟩,⟨Z1198,(R Z2324 u111 111),Z3789,Z1198⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u80 Z1644 80) 96),(R (R Z2722 u55 55) u61 61),(R Z3944 u78 78)⟩,⟨Z573,(R u34 Z1922 34),Z3071,Z4091⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3579,(R u82 Z1009 82)⟩,⟨Z1251,(R u63 Z2396 63),Z3833,Z1251⟩⟩,⟨⟨(R u79 Z341 79),Z1752,Z2782,Z3994⟩,⟨Z680,Z1997,(R (R u125 (R Z3175 u93 93) 125) u126 126),(R Z4115 u112 112)⟩,⟨(R u18 Z1083 18),Z2200,Z3665,(R u18 Z1083 18)⟩,⟨(R u82 Z1319 82),(R Z2538 u97 97),Z3873,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1824,(R Z2908 u119 119),Z4013⟩,⟨(R u82 Z902 82),Z2031,Z3318,(R Z4134 u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2257,Z3738,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1381,(R (R Z2620 u55 55) u59 59),(R Z3898 u72 72),Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1394,(R (R Z2642 u119 119) u123 123),(R Z3906 u72 72)⟩,⟨(R u65 Z446 65),(R u98 Z1837 98),Z2922,Z4023⟩,⟨(R u82 Z910 82),Z2064,Z3333,(R Z4139 u112 112)⟩,⟨(R Z1176 u95 95),Z2276,Z3759,(R Z1176 u95 95)⟩⟩,⟨⟨Z146,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2682,(R Z3930 u76 76)⟩,⟨Z521,Z1892,(R u62 Z2966 62),Z4043⟩,⟨Z962,(R Z2116 u97 97),Z3538,Z4160⟩,⟨Z1215,(R u62 Z2341 62),Z3805,Z1215⟩⟩,⟨⟨Z261,(R u34 (R u1 Z1666 1) 34),Z2736,(R (R Z3952 u78 78) u112 112)⟩,⟨Z618,(R u98 Z1944 98),Z3111,Z4103⟩,⟨(R u29 Z1037 29),Z2170,Z3595,(R u29 Z1037 29)⟩,⟨Z1277,Z2456,Z3848,Z1277⟩⟩,⟨⟨(R u79 Z346 79),Z1778,Z2859,(R Z4000 u112 112)⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2010 u111 111) u119 119),(R u62 (R Z3200 u61 61) 62),Z4121⟩,⟨(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3684,(R u82 Z1107 82)⟩,⟨(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z3878,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1410,Z2647,(R Z3910 u72 72)⟩,⟨(R u65 Z452 65),Z1854,(R (R Z2938 u59 59) u61 61),Z4027⟩,⟨Z917,Z2086,Z3341,Z4145⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2300 u61 61),Z3763,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z194,(R u29 Z1506 29),Z2697,(R Z3935 u76 76)⟩,⟨Z554,(R Z1903 u97 97),(R u62 Z2978 62),Z4047⟩,⟨Z967,(R u34 Z2125 34),Z3543,Z967⟩,⟨(R Z1231 u72 72),(R (R (R Z2378 u78 78) u112 112) u126 126),Z3826,(R Z1231 u72 72)⟩⟩,⟨⟨Z300,(R u98 Z1735 98),Z2753,(R Z3956 u78 78)⟩,⟨(R u29 Z628 29),(R Z1979 u55 55),(R (R Z3118 u123 123) u128 128),Z4107⟩,⟨Z1053,Z2181,Z3632,Z1053⟩,⟨(R u18 Z1290 18),(R Z2461 u16 16),Z3860,(R u18 Z1290 18)⟩⟩,⟨⟨Z363,Z1791,(R Z2883 u55 55),Z4006⟩,⟨(R u18 (R u1 Z838 1) 18),Z2020,(R u63 (R u62 Z3265 62) 63),Z4126⟩,⟨(R u82 Z1119 82),Z2230,Z3716,(R u82 Z1119 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3882,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1425 96),Z2655,(R Z3915 u72 72)⟩,⟨Z471,Z1868,Z2946,Z4031⟩,⟨Z934,Z2094,Z3439,Z4149⟩,⟨Z1188,Z2320,Z3784,Z1188⟩⟩,⟨⟨(R u65 Z231 65),(R u62 (R u29 Z1510 29) 62),Z2707,(R Z3941 u78 78)⟩,⟨Z558,(R u34 Z1911 34),Z3007,Z4083⟩,⟨(R u82 Z998 82),(R u34 Z2137 34),Z3575,(R u82 Z998 82)⟩,⟨(R u29 Z1242 29),(R u63 Z2388 63),Z3830,(R u29 Z1242 29)⟩⟩,⟨⟨Z310,(R u98 Z1742 98),(R u62 Z2767 62),Z3982⟩,⟨(R u79 Z659 79),(R Z1984 u55 55),(R u127 (R u125 Z3161 125) 127),Z4111⟩,⟨(R Z1074 u93 93),(R Z2195 u59 59),Z3644,(R Z1074 u93 93)⟩,⟨(R u18 Z1306 18),Z2512,Z3864,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1796 u97 97),Z2904,Z4010⟩,⟨(R u82 (R u65 Z864 65) 82),Z2028,(R u63 Z3270 63),Z4130⟩,⟨Z1129,Z2241,Z3724,Z1129⟩,⟨Z1369,(R (R Z2615 u55 55) u59 59),Z3886,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1438 96),Z2678,(R Z3922 u76 76)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1881,(R u125 Z2957 125),Z4039⟩,⟨Z950,(R Z2111 u97 97),Z3495,Z4155⟩,⟨Z1201,Z2329,Z3791,Z1201⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u80 Z1646 80) 96),(R (R Z2724 u55 55) u61 61),(R Z3947 u78 78)⟩,⟨Z575,(R u98 Z1932 98),(R Z3092 u59 59),Z4093⟩,⟨(R u82 Z1011 82),(R u98 Z2157 98),Z3589,(R u82 Z1011 82)⟩,⟨(R u29 Z1254 29),(R u63 Z2399 63),Z3835,(R u29 Z1254 29)⟩⟩,⟨⟨Z342,Z1763,Z2783,Z3996⟩,⟨Z681,(R (R Z2005 u111 111) u119 119),(R u62 Z3192 62),Z4116⟩,⟨(R u18 Z1087 18),Z2205,Z3670,(R u18 Z1087 18)⟩,⟨(R u82 Z1323 82),(R Z2539 u97 97),Z3874,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4014⟩,⟨(R u82 Z903 82),Z2040,Z3325,(R Z4135 u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2271 u76 76) u112 112),Z3739,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2624,(R Z3899 u72 72),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1397,(R Z2644 u123 123),(R Z3907 u72 72)⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z4024⟩,⟨(R u82 Z912 82),Z2070,Z3335,Z4142⟩,⟨(R (R Z1177 u95 95) u119 119),Z2291,Z3760,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z158,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2690,(R (R Z3931 u76 76) u112 112)⟩,⟨Z522,Z1893,(R u62 Z2971 62),Z4044⟩,⟨Z963,Z2117,Z3539,Z4162⟩,⟨(R u96 Z1217 96),(R u62 Z2343 62),Z3806,(R u96 Z1217 96)⟩⟩,⟨⟨Z262,(R u34 (R u1 Z1668 1) 34),(R u125 Z2744 125),(R Z3953 u78 78)⟩,⟨(R u29 Z624 29),(R u98 Z1948 98),Z3112,Z4104⟩,⟨(R u29 Z1038 29),Z2171,Z3596,(R u29 Z1038 29)⟩,⟨(R Z1282 u93 93),(R Z2458 u16 16),Z3854,(R Z1282 u93 93)⟩⟩,⟨⟨(R Z349 u72 72),Z1780,Z2871,Z4002⟩,⟨(R u80 (R u79 Z755 79) 80),Z2011,(R u62 (R Z3201 u61 61) 62),Z4122⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3686,(R u82 Z1109 82)⟩,⟨(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z3879,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1414,Z2652,(R Z3912 u72 72)⟩,⟨Z455,Z1860,(R u125 Z2943 125),Z4028⟩,⟨Z922,Z2088,Z3397,Z4146⟩,⟨Z1182,(R Z2302 u61 61),Z3764,Z1182⟩⟩,⟨⟨(R u1 Z212 1),(R u62 (R u29 Z1507 29) 62),Z2699,(R Z3936 u76 76)⟩,⟨(R u79 Z555 79),Z1905,Z2989,Z4048⟩,⟨Z969,(R u34 Z2126 34),Z3553,Z969⟩,⟨Z1235,(R (R (R Z2379 u78 78) u112 112) u126 126),Z3827,Z1235⟩⟩,⟨⟨Z303,(R u98 Z1736 98),(R u62 Z2755 62),(R Z3957 u78 78)⟩,⟨(R u29 Z637 29),(R Z1981 u55 55),(R (R Z3119 u123 123) u128 128),Z4108⟩,⟨Z1065,Z2183,Z3633,Z1065⟩,⟨(R u18 Z1293 18),Z2488,Z3861,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z375 u16 16),Z1792,(R Z2884 u55 55),Z4007⟩,⟨(R u18 (R u1 Z840 1) 18),Z2021,(R u63 (R u62 Z3266 62) 63),Z4127⟩,⟨(R u82 Z1120 82),Z2233,Z3718,(R u82 Z1120 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3883,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1427 96),Z2656,(R Z3916 u72 72)⟩,⟨Z472,Z1874,Z2948,Z4032⟩,⟨Z935,Z2102,Z3456,Z4150⟩,⟨Z1189,(R u125 Z2321 125),Z3786,Z1189⟩⟩,⟨⟨(R u65 Z232 65),(R u62 Z1520 62),Z2710,(R Z3942 u78 78)⟩,⟨(R Z562 u76 76),(R u34 Z1916 34),(R Z3013 u126 126),(R Z4085 u112 112)⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3577,(R u82 Z1000 82)⟩,⟨(R u29 Z1247 29),(R u63 Z2390 63),Z3831,(R u29 Z1247 29)⟩⟩,⟨⟨Z316,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2768 62),Z3983⟩,⟨(R (R Z669 u78 78) u93 93),Z1985,(R u127 (R u125 Z3162 125) 127),Z4112⟩,⟨(R Z1075 u93 93),(R Z2196 u59 59),Z3660,(R Z1075 u93 93)⟩,⟨(R u18 Z1308 18),Z2525,Z3866,(R u18 Z1308 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z4011⟩,⟨(R u82 (R u65 Z866 65) 82),Z2029,(R u63 Z3272 63),Z4131⟩,⟨(R (R Z1151 u31 31) u55 55),Z2242,Z3733,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1370,(R (R Z2616 u55 55) u59 59),(R (R Z3895 u72 72) u76 76),Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1444 u76 76),Z2679,(R Z3923 u76 76)⟩,⟨Z512,Z1882,Z2958,Z4040⟩,⟨Z952,(R Z2112 u97 97),Z3496,Z4156⟩,⟨(R u96 Z1210 96),(R u62 Z2332 62),Z3792,(R u96 Z1210 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u80 Z1649 80) 96),(R (R Z2726 u55 55) u61 61),(R Z3949 u78 78)⟩,⟨(R Z588 u16 16),(R u98 Z1937 98),(R Z3093 u59 59),Z4095⟩,⟨Z1023,(R u98 Z2158 98),Z3591,Z1023⟩,⟨Z1259,(R Z2404 u15 15),Z3837,Z1259⟩⟩,⟨⟨(R u79 Z343 79),Z1765,Z2795,Z3997⟩,⟨(R Z694 u16 16),(R Z2006 u111 111),(R u62 Z3195 62),Z4118⟩,⟨(R u18 Z1095 18),Z2211,Z3680,(R u18 Z1095 18)⟩,⟨(R u82 Z1325 82),Z2541,Z3875,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z4017⟩,⟨(R u82 Z906 82),Z2043,Z3327,(R Z4136 u112 112)⟩,⟨Z1156,(R (R Z2272 u76 76) u112 112),Z3756,Z1156⟩,⟨(R (R Z1390 u95 95) u123 123),Z2630,(R Z3900 u72 72),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1402,(R (R Z2645 u119 119) u123 123),(R Z3908 u72 72)⟩,⟨(R u65 Z449 65),Z1850,(R (R Z2934 u59 59) u61 61),(R Z4025 u112 112)⟩,⟨(R u82 Z914 82),Z2076,Z3337,Z4143⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2297 u61 61),Z3761,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z159,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2691,(R Z3933 u76 76)⟩,⟨(R u79 Z550 79),Z1894,(R u62 Z2972 62),Z4045⟩,⟨Z964,(R u34 Z2119 34),Z3540,Z4163⟩,⟨(R u96 Z1223 96),(R u62 Z2345 62),Z3809,(R u96 Z1223 96)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u34 (R u1 Z1669 1) 34),(R u125 Z2746 125),(R Z3954 u78 78)⟩,⟨Z625,Z1955,Z3113,(R Z4105 u112 112)⟩,⟨(R u29 Z1043 29),Z2172,Z3613,(R u29 Z1043 29)⟩,⟨(R Z1286 u93 93),(R Z2459 u16 16),Z3858,(R Z1286 u93 93)⟩⟩,⟨⟨Z357,Z1789,(R Z2880 u55 55),Z4004⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2016,(R u63 Z3235 63),(R Z4124 u112 112)⟩,⟨(R u82 Z1113 82),Z2223,Z3688,(R u82 Z1113 82)⟩,⟨Z1337,(R u98 (R u82 Z2577 82) 98),Z3880,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1421 96),Z2653,(R Z3913 u72 72)⟩,⟨Z459,Z1866,(R u125 Z2944 125),Z4029⟩,⟨Z924,Z2091,Z3399,Z4147⟩,⟨Z1185,(R u125 Z2310 125),Z3773,Z1185⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1508 29),Z2700,(R Z3937 u76 76)⟩,⟨(R u79 Z556 79),(R u34 Z1906 34),Z2994,Z4079⟩,⟨(R u18 Z985 18),(R u34 Z2131 34),Z3572,(R u18 Z985 18)⟩,⟨(R u29 Z1236 29),(R (R (R Z2381 u78 78) u112 112) u126 126),Z3828,(R u29 Z1236 29)⟩⟩,⟨⟨Z306,(R u98 Z1737 98),(R u62 Z2761 62),(R Z3958 u78 78)⟩,⟨(R u29 Z638 29),(R Z1982 u55 55),(R (R Z3120 u123 123) u128 128),Z4109⟩,⟨(R Z1070 u93 93),(R Z2191 u59 59),Z3639,(R Z1070 u93 93)⟩,⟨(R u18 Z1297 18),Z2499,Z3862,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z378 u16 16),(R Z1794 u97 97),Z2898,Z4008⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,(R u63 (R u62 Z3267 62) 63),Z4128⟩,⟨(R u82 Z1121 82),Z2236,Z3719,(R u82 Z1121 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2594,Z3884,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1429,Z2664,(R (R Z3918 u76 76) u78 78)⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z1875,(R u125 Z2955 125),Z4036⟩,⟨Z936,Z2103,Z3488,Z4153⟩,⟨Z1192,(R u125 Z2322 125),Z3787,Z1192⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1551 u78 78) u93 93) u126 126),(R (R Z2721 u55 55) u61 61),(R Z3943 u78 78)⟩,⟨Z568,(R u34 Z1918 34),(R Z3016 u126 126),Z4088⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3578,(R u82 Z1007 82)⟩,⟨(R u29 Z1248 29),(R u63 Z2394 63),Z3832,(R u29 Z1248 29)⟩⟩,⟨⟨(R u79 Z340 79),Z1746,Z2776,Z3984⟩,⟨Z678,Z1991,(R u127 (R u125 Z3164 125) 127),Z4114⟩,⟨Z1076,Z2198,Z3661,Z1076⟩,⟨(R u82 Z1316 82),(R Z2537 u97 97),Z3868,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1811 34),(R (R Z2907 u119 119) u128 128),Z4012⟩,⟨(R u18 (R Z900 u2 2) 18),Z2030,Z3317,(R Z4133 u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2252,Z3735,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1375,(R (R Z2619 u55 55) u59 59),(R (R Z3896 u72 72) u78 78),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u29 Z1455 29),Z2680,(R Z3928 u76 76)⟩,⟨Z515,Z1886,(R Z2962 u123 123),(R Z4041 u112 112)⟩,⟨Z960,(R Z2114 u97 97),Z3527,Z4158⟩,⟨Z1212,Z2333,Z3801,Z1212⟩⟩,⟨⟨Z244,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u125 Z2731 125),(R Z3950 u78 78)⟩,⟨(R Z590 u16 16),(R u98 Z1942 98),(R Z3094 u59 59),Z4097⟩,⟨(R u29 Z1025 29),(R u98 Z2160 98),Z3593,(R u29 Z1025 29)⟩,⟨Z1264,Z2436,Z3839,Z1264⟩⟩,⟨⟨(R u79 Z344 79),Z1768,(R Z2804 u126 126),Z3998⟩,⟨(R Z695 u16 16),(R (R Z2008 u111 111) u119 119),(R u62 (R Z3198 u61 61) 62),Z4119⟩,⟨Z1100,(R (R Z2217 u111 111) u123 123),Z3682,Z1100⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3876,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1828 98),(R Z2911 u128 128),Z4020⟩,⟨(R u82 Z907 82),(R (R Z2059 u72 72) u112 112),Z3328,(R Z4137 u112 112)⟩,⟨Z1161,(R (R Z2274 u76 76) u112 112),Z3757,Z1161⟩,⟨(R (R Z1392 u95 95) u123 123),Z2636,(R Z3901 u72 72),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
