import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2536600 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 1522266157712302146) (lf 3187075) (lf 1161964990027087878)) (node (lf 56628003282983) (lf 106994141352965631956762658) (lf 13825064995) (lf 56628003282983)) (node (lf 63225610018867) (lf 9298276040562678857908) (lf 16107962464) (lf 63225610018867)) (node (lf 680003) (lf 3326259) (lf 680003) (lf 680003))) (node (node (lf 43432789794827) (lf 66526963769417) (lf 113259361976336) (lf 43432789794827)) (node (lf 8560118009301034123400) (lf 1612345298024710182) (lf 138550143057966) (lf 8560118009301034123400)) (node (lf 3825655861) (lf 25636356158) (lf 136355146301546) (lf 3825655861)) (node (lf 5973352521) (lf 3522881) (lf 5973352521) (lf 5973352521))) (node (node (lf 50031738740763) (lf 1794250) (lf 16241279000) (lf 50031738740763)) (node (lf 4094042157) (lf 1630362445917470762) (lf 123157785346106) (lf 4094042157)) (node (lf 11584834534455804051482) (lf 3482023) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5436448843) (lf 3318163) (lf 5436448843) (lf 5436448843))) (node (node (lf 53328528744465) (lf 121510733389981) (lf 12482723870) (lf 53328528744465)) (node (lf 96768768688294) (lf 1990771) (lf 123159127523406) (lf 96768768688294)) (node (lf 8389107741) (lf 3178789) (lf 8389107741) (lf 8389107741)) (node (lf 114363102478478) (lf 3457387) (lf 114363102478478) (lf 114363102478478)))) (node (node (node (lf 4764852231) (lf 6241853525) (lf 3416479) (lf 4764852231)) (node (lf 56628540137479) (lf 133056612303075) (lf 15704342563) (lf 56628540137479)) (node (lf 11289920815357093109794) (lf 1693419988130267192) (lf 15435874405) (lf 11289920815357093109794)) (node (lf 1679561) (lf 3506487) (lf 1679561) (lf 1679561))) (node (node (lf 113811198713999) (lf 16711885013) (lf 138548129792016) (lf 113811198713999)) (node (lf 58827831894059) (lf 127558852591782) (lf 14630469686) (lf 58827831894059)) (node (lf 66524279136297) (lf 2040049) (lf 16913399932) (lf 66524279136297)) (node (lf 7047028745) (lf 3260741) (lf 7047028745) (lf 7047028745))) (node (node (lf 120958896832669) (lf 53332555816989) (lf 10469425180) (lf 120958896832669)) (node (lf 12684992683) (lf 129758144512170) (lf 16107651130) (lf 12684992683)) (node (lf 1540283) (lf 3178773) (lf 1540283) (lf 1540283)) (node (lf 7315529805) (lf 3514795) (lf 7315529805) (lf 7315529805))) (node (node (lf 319523) (lf 6510338079) (lf 15033171998) (lf 319523)) (node (lf 96218677297294) (lf 1666395090623021106) (lf 138552290541646) (lf 96218677297294)) (node (lf 516143) (lf 3309861) (lf 516143) (lf 516143)) (node (lf 53331750412365) (lf 3309933) (lf 53331750412365) (lf 53331750412365)))) (node (node (node (lf 2885902347) (lf 7852433429) (lf 3441023) (lf 2885902347)) (node (lf 1384489) (lf 958565) (lf 16912449571) (lf 1384489)) (node (lf 3825639445) (lf 1711436585663037532) (lf 16643981413) (lf 3825639445)) (node (lf 1630279) (lf 3473723) (lf 1630279) (lf 1630279))) (node (node (lf 114908697059465) (lf 1117015867454554312) (lf 442392) (lf 114908697059465)) (node (lf 90068884532266470469812234) (lf 66527500754985) (lf 15435874358) (lf 90068884532266470469812234)) (node (lf 3825541145) (lf 3187075) (lf 3825541145) (lf 3825541145)) (node (lf 1663051) (lf 3490127) (lf 1663051) (lf 1663051))) (node (node (lf 18144022470681) (lf 68725987057693) (lf 123155772080156) (lf 18144022470681)) (node (lf 1433647) (lf 68726792478765) (lf 14630469699) (lf 1433647)) (node (lf 4094124085) (lf 3522841) (lf 4094124085) (lf 4094124085)) (node (lf 14832738507) (lf 3424615) (lf 14832738507) (lf 14832738507))) (node (node (lf 10773348927599370633250) (lf 1843297) (lf 15704342558) (lf 10773348927599370633250)) (node (lf 3288719377) (lf 1990882) (lf 128657491050586) (lf 3288719377)) (node (lf 4228309023) (lf 3309867) (lf 4228309023) (lf 4228309023)) (node (lf 53331750363153) (lf 3391859) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 25840603766799) (lf 1769670) (lf 9663922192) (lf 25840603766799)) (node (lf 7046832169) (lf 2007269) (lf 119858445107246) (lf 7046832169)) (node (lf 11437260579666835947558) (lf 16980549853) (lf 16108011622) (lf 11437260579666835947558)) (node (lf 126457663258823) (lf 3375425) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 32437673631771) (lf 12765570287405265141786) (lf 14630469656) (lf 32437673631771)) (node (lf 102266259734699) (lf 132506789404841) (lf 16912449590) (lf 102266259734699)) (node (lf 16644513960) (lf 3293443) (lf 16644513960) (lf 16644513960)) (node (lf 129207314784459) (lf 3342675) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 2214846481) (lf 123709890977949) (lf 138548935098396) (lf 2214846481)) (node (lf 11142112670088899641358) (lf 132507057873069) (lf 16241279043) (lf 11142112670088899641358)) (node (lf 68723570860077) (lf 3440927) (lf 68723570860077) (lf 68723570860077)) (node (lf 12322848423038629232654) (lf 3342697) (lf 12322848423038629232654) (lf 12322848423038629232654))) (node (node (lf 1876141) (lf 12986944728738332016672) (lf 16912449566) (lf 1876141)) (node (lf 132503030849709) (lf 66528306159669) (lf 15033213024) (lf 132503030849709)) (node (lf 1441185969645944864) (lf 3211569) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 132505178595529) (lf 3424633) (lf 132505178595529) (lf 132505178595529))))) (node (node (node (node (lf 1006706695) (lf 1522279351851835458) (lf 3219847) (lf 1006706695)) (node (lf 56628540153895) (lf 133606435250403) (lf 14630469667) (lf 56628540153895)) (node (lf 63225878454323) (lf 2039929) (lf 133055940280416) (lf 63225878454323)) (node (lf 811075) (lf 3359031) (lf 811075) (lf 811075))) (node (node (lf 25840603750407) (lf 53332287234073) (lf 119856431841296) (lf 25840603750407)) (node (lf 1400875) (lf 128108608413863) (lf 12482723894) (lf 1400875)) (node (lf 3825655849) (lf 2072825) (lf 138554169589866) (lf 3825655849)) (node (lf 7047094345) (lf 3547567) (lf 7047094345) (lf 7047094345))) (node (node (lf 85837127663781805736280084) (lf 1810525) (lf 16643981336) (lf 85837127663781805736280084)) (node (lf 3288702989) (lf 1630361895557480490) (lf 12483076154) (lf 3288702989)) (node (lf 11584834534455803985946) (lf 3514795) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6241755211) (lf 3375457) (lf 6241755211) (lf 6241755211))) (node (node (lf 6509830169) (lf 139103053766813) (lf 548894) (lf 6509830169)) (node (lf 792729753094504590) (lf 64329148424243) (lf 13825253454) (lf 792729753094504590)) (node (lf 103916399665309) (lf 3195173) (lf 103916399665309) (lf 103916399665309)) (node (lf 114363102445710) (lf 3539307) (lf 114363102445710) (lf 114363102445710)))) (node (node (node (lf 1812062219) (lf 5973385237) (lf 3359103) (lf 1812062219)) (node (lf 127005338443943) (lf 827491) (lf 1966115) (lf 127005338443943)) (node (lf 1482805) (lf 1693419988130136120) (lf 15436914790) (lf 1482805)) (node (lf 1745097) (lf 3522871) (lf 1745097) (lf 1745097))) (node (node (lf 13825605775) (lf 15101272265) (lf 10469212184) (lf 13825605775)) (node (lf 58827026554891) (lf 127008761233574) (lf 15033172022) (lf 58827026554891)) (node (lf 66524279136281) (lf 1974497) (lf 136355683172466) (lf 66524279136281)) (node (lf 14564270279) (lf 3293509) (lf 14564270279) (lf 14564270279))) (node (node (lf 10551960982613844549658) (lf 68725718605853) (lf 102265050841116) (lf 10551960982613844549658)) (node (lf 15906218155) (lf 129207784521898) (lf 136351925076026) (lf 15906218155)) (node (lf 12617998506) (lf 3277077) (lf 12617998506) (lf 12617998506)) (node (lf 5436448781) (lf 3539297) (lf 5436448781) (lf 5436448781))) (node (node (lf 352291) (lf 6376087631) (lf 827422) (lf 352291)) (node (lf 1450033) (lf 16376553698) (lf 123159932829786) (lf 1450033)) (node (lf 516127) (lf 3326245) (lf 516127) (lf 516127)) (node (lf 53331750412361) (lf 3285391) (lf 53331750412361) (lf 53331750412361)))) (node (node (node (lf 112161729937549) (lf 14832836821) (lf 3473791) (lf 112161729937549)) (node (lf 3288670247) (lf 1876195) (lf 11677384750) (lf 3288670247)) (node (lf 4094074901) (lf 1711436585663037500) (lf 16644874360) (lf 4094074901)) (node (lf 13893181639) (lf 3506491) (lf 13893181639) (lf 13893181639))) (node (node (lf 1243039680132513813) (lf 1794139) (lf 12482723864) (lf 1243039680132513813)) (node (lf 102816082665643) (lf 13282128667113555558440) (lf 15704342582) (lf 102816082665643)) (node (lf 8120639529) (lf 3227907) (lf 8120639529) (lf 8120639529)) (node (lf 58829979639883) (lf 3260753) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 2214846493) (lf 105180088500219139439820828) (lf 16107405340) (lf 2214846493)) (node (lf 26941189349415) (lf 13429720636300764741676) (lf 15033172035) (lf 26941189349415)) (node (lf 4094124077) (lf 3490077) (lf 4094124077) (lf 4094124077)) (node (lf 15906480331) (lf 3457383) (lf 15906480331) (lf 15906480331))) (node (node (lf 1417385) (lf 12986944728738600517712) (lf 1966110) (lf 1417385)) (node (lf 3288702993) (lf 2007157) (lf 16107913306) (lf 3288702993)) (node (lf 4228243487) (lf 3326251) (lf 4228243487) (lf 4228243487)) (node (lf 12396576851988690042896) (lf 3424627) (lf 12396576851988690042896) (lf 12396576851988690042896)))) (node (node (node (lf 43432789811215) (lf 1777753) (lf 9664118800) (lf 43432789811215)) (node (lf 11879653543) (lf 1892455) (lf 123156980039726) (lf 11879653543)) (node (lf 1396149973103861810) (lf 16980353213) (lf 136354877866086) (lf 1396149973103861810)) (node (lf 1646665) (lf 3408193) (lf 1646665) (lf 1646665))) (node (node (lf 50029859676187) (lf 14765744330) (lf 15033171992) (lf 50029859676187)) (node (lf 3288703019) (lf 9150634525732254580904) (lf 12482797626) (lf 3288703019)) (node (lf 1531963) (lf 3326211) (lf 1531963) (lf 1531963)) (node (lf 129207314800843) (lf 3359067) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 6509830175) (lf 139103053766869) (lf 286750) (lf 6509830175)) (node (lf 11142112669538808283150) (lf 139104127639757) (lf 16643981379) (lf 11142112669538808283150)) (node (lf 68723570860061) (lf 3473695) (lf 68723570860061) (lf 68723570860061)) (node (lf 114912858300615) (lf 3359083) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 1876149) (lf 15101305049) (lf 442403) (lf 1876149)) (node (lf 132503030849705) (lf 68727597867061) (lf 15369764960) (lf 132503030849705)) (node (lf 1441185969377509408) (lf 3162419) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 132506252353743) (lf 3449251) (lf 132506252353743) (lf 132506252353743))))) (node (node (node (node (lf 2617319431) (lf 6241820755) (lf 3375485) (lf 2617319431)) (node (lf 56628540203047) (lf 128658297356515) (lf 15033172003) (lf 56628540203047)) (node (lf 63225878470707) (lf 66528305946681) (lf 136354475212896) (lf 63225878470707)) (node (lf 598083) (lf 3408183) (lf 598083) (lf 598083))) (node (node (lf 43432789794823) (lf 66526963769369) (lf 123154966773776) (lf 43432789794823)) (node (lf 58827026571307) (lf 127558852821190) (lf 548918) (lf 58827026571307)) (node (lf 3825655833) (lf 2072817) (lf 16242311282) (lf 3825655833)) (node (lf 5436416009) (lf 3178821) (lf 5436416009) (lf 5436416009))) (node (node (lf 85837127663781805736280076) (lf 53332555817037) (lf 16912449560) (lf 85837127663781805736280076)) (node (lf 7315267629) (lf 129207851638955) (lf 126456320278586) (lf 7315267629)) (node (lf 11584834533905444192282) (lf 3547567) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315497035) (lf 3440993) (lf 7315497035) (lf 7315497035))) (node (node (lf 6509830161) (lf 6510338139) (lf 13825064990) (lf 6509830161)) (node (lf 96768768688270) (lf 1666395641519816786) (lf 16107814990) (lf 96768768688270)) (node (lf 516155) (lf 3227941) (lf 516155) (lf 516155)) (node (lf 113813011087502) (lf 3178861) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 2885804043) (lf 7852499029) (lf 3383707) (lf 2885804043)) (node (lf 11678318759) (lf 860261) (lf 16241279011) (lf 11678318759)) (node (lf 4094074931) (lf 1693419987324829752) (lf 1966181) (lf 4094074931)) (node (lf 1745101) (lf 3359035) (lf 1745101) (lf 1745101))) (node (node (lf 1187857) (lf 16711950553) (lf 245784) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 1908841) (lf 827446) (lf 90067113590792198824411146)) (node (lf 3825639449) (lf 138555110064352) (lf 138555109113976) (lf 3825639449)) (node (lf 14564335817) (lf 3342661) (lf 14564335817) (lf 14564335817))) (node (node (lf 86441664369572614550798350) (lf 68725987057749) (lf 10469531676) (lf 86441664369572614550798350)) (node (lf 12684992653) (lf 1941613) (lf 138550948364346) (lf 12684992653)) (node (lf 1532074) (lf 3375385) (lf 1532074) (lf 1532074)) (node (lf 7315628109) (lf 3309923) (lf 7315628109) (lf 7315628109))) (node (node (lf 417827) (lf 6376087583) (lf 1875998) (lf 417827)) (node (lf 3288719405) (lf 16376553698) (lf 14630559834) (lf 3288719405)) (node (lf 4228341791) (lf 3162411) (lf 4228341791) (lf 4228341791)) (node (lf 53331750412305) (lf 3482023) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 1171471) (lf 16443449557) (lf 3506559) (lf 1171471)) (node (lf 3825606697) (lf 1908965) (lf 102266258800686) (lf 3825606697)) (node (lf 7852236853) (lf 1711436585662906428) (lf 16912449637) (lf 7852236853)) (node (lf 15503794375) (lf 3522875) (lf 15503794375) (lf 15503794375))) (node (node (lf 10330573028833030774804) (lf 12765570287955625001034) (lf 548888) (lf 10330573028833030774804)) (node (lf 129205167038635) (lf 13282196222757233557544) (lf 1966134) (lf 129205167038635)) (node (lf 8120639513) (lf 3260675) (lf 8120639513) (lf 8120639513)) (node (lf 120410416455883) (lf 3162451) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 2214846489) (lf 123709890978005) (lf 133051376877596) (lf 2214846489)) (node (lf 26941189316623) (lf 13429788191944442740780) (lf 15704342595) (lf 26941189316623)) (node (lf 4094124061) (lf 3359007) (lf 4094124061) (lf 4094124061)) (node (lf 14832771277) (lf 3211625) (lf 14832771277) (lf 14832771277))) (node (node (lf 1482921) (lf 12986944728738600517664) (lf 16241279006) (lf 1482921)) (node (lf 3288670225) (lf 68727597867123) (lf 136354072559706) (lf 3288670225)) (node (lf 4094107697) (lf 3457327) (lf 4094107697) (lf 4094107697)) (node (lf 123709085573325) (lf 3252619) (lf 123709085573325) (lf 123709085573325)))) (node (node (node (lf 43433863553039) (lf 66526963769429) (lf 102264245534736) (lf 43433863553039)) (node (lf 15637749927) (lf 1612345848116297798) (lf 16107552814) (lf 15637749927)) (node (lf 1396149973103861798) (lf 139104664395965) (lf 138553901154406) (lf 1396149973103861798)) (node (lf 5973286983) (lf 3440961) (lf 5973286983) (lf 5973286983))) (node (node (lf 32437673615371) (lf 14765744330) (lf 1875992) (lf 32437673615371)) (node (lf 4094009387) (lf 1925227) (lf 113262180548666) (lf 4094009387)) (node (lf 33539064487963) (lf 3350935) (lf 33539064487963) (lf 33539064487963)) (node (lf 128656686547147) (lf 3391835) (lf 128656686547147) (lf 128656686547147))) (node (node (lf 2214830105) (lf 121510733455517) (lf 11677319198) (lf 2214830105)) (node (lf 97318524510351) (lf 9298226494919463764140) (lf 16912449603) (lf 97318524510351)) (node (lf 8389107765) (lf 3490079) (lf 8389107765) (lf 8389107765)) (node (lf 113813078204559) (lf 3391851) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 125356406571176) (lf 63229100089443) (lf 12482723875) (lf 125356406571176)) (node (lf 132503030849681) (lf 139104933028083) (lf 126458870415456) (lf 132503030849681)) (node (lf 581699) (lf 3277107) (lf 581699) (lf 581699)) (node (lf 132505178595473) (lf 3506553) (lf 132505178595473) (lf 132505178595473))))) (node (node (node (node (lf 2617368583) (lf 7852433491) (lf 3391869) (lf 2617368583)) (node (lf 56628003266567) (lf 133056343867619) (lf 15435874339) (lf 56628003266567)) (node (lf 11289668611578937106466) (lf 1693419988130267224) (lf 138553498501216) (lf 11289668611578937106466)) (node (lf 11953940565911115726914) (lf 3424567) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 43433863667727) (lf 15101272277) (lf 136349106503696) (lf 43433863667727)) (node (lf 58827831877675) (lf 127558852821158) (lf 13825065014) (lf 58827831877675)) (node (lf 8120639543) (lf 2072801) (lf 16644964472) (lf 8120639543)) (node (lf 7047159881) (lf 3227973) (lf 7047159881) (lf 7047159881))) (node (node (lf 120957017759884) (lf 68725987057755) (lf 10469228572) (lf 120957017759884)) (node (lf 7315365933) (lf 129758144512202) (lf 128655343566906) (lf 7315365933)) (node (lf 12617998506) (lf 3383707) (lf 12617998506) (lf 12617998506)) (node (lf 6241787981) (lf 3490145) (lf 6241787981) (lf 6241787981))) (node (node (lf 15033704592) (lf 6510338127) (lf 14630469662) (lf 15033704592)) (node (lf 96768768655502) (lf 1666395641519816754) (lf 136353267253326) (lf 96768768655502)) (node (lf 516151) (lf 3260709) (lf 516151) (lf 516151)) (node (lf 1712209) (lf 3244397) (lf 1712209) (lf 1712209)))) (node (node (node (lf 5033287691) (lf 6241820693) (lf 3408255) (lf 5033287691)) (node (lf 15436415143) (lf 893029) (lf 16643981347) (lf 15436415143)) (node (lf 7852171315) (lf 68727329366077) (lf 1966309) (lf 7852171315)) (node (lf 125358554317000) (lf 3391803) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 44532435656719) (lf 16711885001) (lf 11677319192) (lf 44532435656719)) (node (lf 90068884478223274941366282) (lf 66527500755017) (lf 1876022) (lf 90068884478223274941366282)) (node (lf 8120639541) (lf 3162371) (lf 8120639541) (lf 8120639541)) (node (lf 15638143177) (lf 3457359) (lf 15638143177) (lf 15638143177))) (node (node (lf 10551960982613844549646) (lf 68725987057741) (lf 119857237147676) (lf 10551960982613844549646)) (node (lf 15906349229) (lf 68726792478797) (lf 13825065027) (lf 15906349229)) (node (lf 1548349) (lf 3490073) (lf 1548349) (lf 1548349)) (node (lf 14027432139) (lf 3342691) (lf 14027432139) (lf 14027432139))) (node (node (lf 811043) (lf 6375989279) (lf 15435874334) (lf 811043)) (node (lf 3288719401) (lf 1999091) (lf 126458467762266) (lf 3288719401)) (node (lf 4228309039) (lf 3244331) (lf 4228309039) (lf 4228309039)) (node (lf 53331750395921) (lf 3359091) (lf 53331750395921) (lf 53331750395921)))) (node (node (node (lf 17043571204103) (lf 16443482325) (lf 3539327) (lf 17043571204103)) (node (lf 3288670217) (lf 1941733) (lf 11677491246) (lf 3288670217)) (node (lf 16443220149) (lf 1711436585126035516) (lf 16913309820) (lf 16443220149)) (node (lf 15503843527) (lf 3350935) (lf 15503843527) (lf 15503843527))) (node (node (lf 10330573028833030774792) (lf 12765570287955625000986) (lf 13825064984) (lf 10330573028833030774792)) (node (lf 129205167055019) (lf 132506789404873) (lf 16643981366) (lf 129205167055019)) (node (lf 16644513972) (lf 3285391) (lf 16644513972) (lf 16644513972)) (node (lf 129206509478091) (lf 3277139) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 53328528793625) (lf 123709890977997) (lf 136349911810076) (lf 53328528793625)) (node (lf 11142112670088899674150) (lf 132507057873101) (lf 1966147) (lf 11142112670088899674150)) (node (lf 8389107771) (lf 3408159) (lf 8389107771) (lf 8389107771)) (node (lf 12322848423588720623686) (lf 3309929) (lf 12322848423588720623686) (lf 12322848423588720623686))) (node (node (lf 1876137) (lf 12986944728738600452128) (lf 16643981342) (lf 1876137)) (node (lf 11215841098488869093392) (lf 66528306159701) (lf 138553095848026) (lf 11215841098488869093392)) (node (lf 1441185969646010400) (lf 3522863) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 132505178595533) (lf 3375481) (lf 132505178595533) (lf 132505178595533)))) (node (node (node (lf 25840603750411) (lf 53332287332377) (lf 9664225296) (lf 25840603750411)) (node (lf 15637815465) (lf 1612345848116297766) (lf 136351119769646) (lf 15637815465)) (node (lf 1396149973036711974) (lf 778303) (lf 16108044394) (lf 1396149973036711974)) (node (lf 7047028807) (lf 3506497) (lf 7047028807) (lf 7047028807))) (node (node (lf 50029859659787) (lf 1802459) (lf 1966104) (lf 50029859659787)) (node (lf 7315234859) (lf 1630362445917470794) (lf 119859250413626) (lf 7315234859)) (node (lf 11584834534455804051498) (lf 3449251) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 128657491853515) (lf 3244381) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 6509830173) (lf 139103053766861) (lf 442398) (lf 6509830173)) (node (lf 96218744414351) (lf 1085497268139327664) (lf 119860592590926) (lf 96218744414351)) (node (lf 8389107757) (lf 3522847) (lf 8389107757) (lf 8389107757)) (node (lf 114363102478534) (lf 3441003) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 1368103) (lf 106993846205060452603936802) (lf 548899) (lf 1368103)) (node (lf 32439284441139) (lf 139104664576213) (lf 128657893703776) (lf 32439284441139)) (node (lf 614467) (lf 3309875) (lf 614467) (lf 614467)) (node (lf 132506252353681) (lf 3539321) (lf 132506252353681) (lf 132506252353681))))))
set_option maxRecDepth 65536 in
private def p2536600 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8620d6c1ad031d 0x10341aa452f8326 0x12c298c39906ab 0x14d620683988a67) (w 0x149c2808225087d 0x5ac020804a8a6f 0xe861a283a08a73 0xd740bd8343073d)) (q (w 0x14f61fd83f88a77 0x104260453f873a 0x150e14182a48a83 0x15160b481670925) (w 0xf161fc83fb0789 0x9e21fcc30b04f2 0xf0a2a3c05b04d2 0x1054190454986aa))) (q (q (w 0x152e1ae8343082b 0x102c190454d809e 0x153e1fb8347868e 0x151a2a8c40d07ed) (w 0x103420545478a92 0x9e42a4c3210786 0xe36206838c8aa7 0x1c41d583c106d1)) (q (w 0xc2a2abc1870aab 0xd041e9454f8a9e 0x12a2acc2a107a7 0x15441c145478a8e) (w 0x156e0dd823a8aa3 0x78c2aec1cf0359 0xd7e1a2835e8abf 0x114a2b0c08501ad)))) (q (q (q (w 0x104026456382aa 0x157e2af81e48acb 0x159e132826908cd 0x159c275826d08d1) (w 0x16c02c84248acf 0x5a40b2849480b3 0xdee200837a892b 0x63a2b4c1270231)) (q (w 0x53c0a4456b83ee 0x5c402b804e8adb 0xe361c683988adf 0x16c0ab8177027e) (w 0xefc1fa83a68ae3 0x141a129c253030e 0xbf417743a7864a 0x5e4298804e85fb))) (q (q (w 0x5940bc43bf82d6 0xf1e1e483c68ae7 0xec21d7c3ed075d 0xcfc1c343b18792) (w 0x101c204839a867f 0xf0c20683ba870f 0x15d6204838e8777 0x65c0ef457786ae)) (q (w 0x104620883208af3 0xc221a0c34106e9 0x10341c14375851a 0x15ee2a8811c8707) (w 0xe622bec53f0615 0xcfc1ac457f8706 0xdde1a283768b03 0x101a12fc25f031d))))) (q (q (q (q (w 0xd0c1ae45838812 0x12ac09385048687 0x42419b837c86bb 0xe940c3433786ce) (w 0x145e28b807c86cf 0xcf6038833d06d5 0x4460c381110aa9 0xbb21b5c16708bd)) (q (w 0x9da176c2930532 0x10241de45558a92 0x161e14182f08b0b 0x5560ab815508b1) (w 0xc840bc85350815 0x5ac29d804e8817 0x13f4134846e8a6b 0x162613e84708a77))) (q (q (w 0x9f427f458b88ea 0x162c13485030b1b 0x11b413484fa8b17 0x141c12584ea88db) (w 0x10341ed424b88a2 0x4e403a813687b7 0x3c6078817a826f 0xfba09cc3fb07e5)) (q (w 0xe1c0bb43ef881a 0xfce0b08387862a 0x103618f805f04a2 0xe161f884090709) (w 0xb721f8c3f70619 0x10041974297852e 0x1c4000836105bb 0x2ae05280ab0b1f)))) (q (q (q (w 0xc2a17bc2f70615 0xbd423b4591844a 0x165605480da8b27 0x22c9c59308f1) (w 0xc32197c331065e 0x110a198c11d0aa2 0x127a2cbc125024e 0x5122ccc4cb0152)) (q (w 0xe522cdc31f020a 0x4ac2c84345868a 0x164604282a0872b 0x1192143c293050d) (w 0x11a22cec26704d2 0x16762ce84e104de 0x10ea2cfc5670376 0x117a2d0c42d04d2))) (q (q (w 0x97a2d1c4ab04d2 0x9a422e425b84b6 0x9a4238425f8936 0xfb41f045a589fe) (w 0x166c161839107c3 0xe4628184c10152 0x50204dc09b01c9 0x10241ee43ed820a)) (q (w 0x169e1a2813e87bb 0xe941dac4010769 0xf461fd83d08b53 0x77a1fdc213031d) (w 0x74411f45ab8326 0x89c115818e8b5b 0x8ae0fd81de844f 0x61c00082dd0749)))))) (q (q (q (q (q (w 0xe9607f858e85bb 0xc7618e81170601 0xbaa142c2930509 0x16c611f85af842e) (w 0x106a2d9c1bb03bd 0xcdc03845b58032 0x16b62d68240866f 0x153a2dbc40906ad)) (q (w 0x152413a45b985ea 0x16162c2840e8a93 0x91c2ddc321046a 0x160402745bd84ca) (w 0x5840bb45bf8236 0x15f62be81768b83 0xef2162c2c50299 0xe402543bd8b6e))) (q (q (w 0x26c07445b782da 0x8dc1dd82748137 0xb6e16d82c68b87 0x14e22e2c1eb04f1) (w 0x103c190454b8a96 0x172612885488b8f 0x103a2e5c2470a91 0x101e19084070812)) (q (w 0xeb40c3440f8622 0x126c195849c875b 0x104e20983208937 0xc840a28345082d) (w 0xf2c1d085c08b9b 0xe2e1d1838a8b9f 0x1746190811b082e 0xe3e1c784090b8d)))) (q (q (q (w 0x1040a241438286 0xeae1d58186828b 0x10ba204c05b08b9 0x16a40c3442f844a) (w 0x16a62e7827488bb 0x5da1c7c38f0281 0xc9424e453f8a7e 0x161411b44a18942)) (q (w 0x65c10c42378642 0x173e00d804c8b0b 0xaea180c2990601 0x85c18e42bb852a) (w 0x2be03580ae863b 0x2c2159c28d0565 0xa3415a40b180d6 0x4260368108856b))) (q (q (w 0xb52083c06d020d 0xa3c16942d5851e 0x8060c0820085a7 0x2b2101c1810405) (w 0x1bc14040ad80d6 0x9fe037827e8503 0x14e22b7c2690add 0x59c2b4453984da)) (q (w 0x15c60b585708ad3 0x16fa055c06b0155 0x9942e545bf82e2 0x151e13485468b97) (w 0x22e1c2650b85 0xcec00043398672 0xcce19980008677 0x1c2000c3350001))))) (q (q (q (q (w 0xd8c038433586c2 0xd8e1b2807086c3 0x61a038c36900e1 0x105c19041878752) (w 0xd3e1e4834e8643 0xd421a9c3c906a5 0x10041b643518746 0xd86201836086cb)) (q (w 0xd8a199c3f50665 0xfac1d9436387ea 0x61f5800086d3 0xce20c3c3eb030d) (w 0xf041d543398782 0xdce1cb837286db 0xcea1c0c3970701 0x60c140433b872e))) (q (q (w 0x9fe0c1827e8503 0x9fa140c28b0501 0xa4c144427f8516 0xa6614c831c8513) (w 0xc7615782b10aad 0xdfa1cbc3470731 0x57c19e43a38672 0xeae1cb817a8753)) (q (w 0xece20a83430095 0x5da1e0c3a102ed 0xb8c18a43c9872e 0xb4c1b683e887d7) (w 0xf5415940c7818e 0x117410143d586c2 0xfa60d985ba8407 0xa92169c3e705a5)))) (q (q (q (w 0x127a15bc195056e 0xa0c15b43e7885e 0xfd62048548856f 0x91c25043e787ce) (w 0x85417543e787ce 0xbfe17f82ea8803 0xb1a201c20105c9 0x8fa204c2d70372)) (q (w 0xf9c24c84178486 0x7340e182be87cf 0x6560ca82188387 0x127c21783e707e9) (w 0xfd608b830087cf 0x5ea18cc31905dd 0xe5c2b9442f8732 0xc1418a445d82ae))) (q (q (w 0xf9e1f3849a860b 0x63a24cc4070629 0x2ba130c26104ba 0xf9a057c36306de) (w 0xb1a1f3c49d0652 0x8a40c742d785ae 0x7540d6449b845e 0x55c0bb41ad8426)) (q (w 0x12760ab857283ab 0xb920dcc1b905b5 0xa9216dc4110272 0x32c05c449f832e) (w 0x3dc1b083788173 0x3de109855a8197 0x90216bc1b705ad 0x27404643618376))))))) (q (q (q (q (q (q (w 0x128617a831486f3 0x65c1558379093d 0x15ce1e2827486f3 0x16ee1588083053d) (w 0xfea2e9c1b103c1 0x86c2c243fb83a2 0x6de0db81de8bab 0x15e20fcc1f90b55)) (q (w 0x63411845ab837e 0xdf408341898312 0x175e05182c28463 0x4722ecc2f50af9) (w 0x82c08845db8716 0x10c04a80c30396 0x9442d44043808a 0x30e09a84b6808b))) (q (q (w 0x44625c83250969 0x12ac0e5c32b0969 0x16a605b814c8417 0x5da2eec3270971) (w 0xcd22efc12f02ba 0x1c22f0c0ed01de 0x1f22f1c0ed01de 0xbd417245e5895e)) (q (w 0x1006141840085cb 0x26e04d808f01d1 0x6fa074c08b054d 0xeec11a41bf839e) (w 0x5ac20a423584ea 0xeee04e808e854f 0x11c02480cd0025 0x11e19284728027)))) (q (q (q (w 0x159a024c14f02f1 0x6b411f40cd8482 0x167406681db0432 0x8fa0edc56708da) (w 0x4ac20645e784b6 0x168c19484770b26 0x11a411f8261088e 0x63c2d884750b42)) (q (w 0x65c2cf8285036a 0x78c0c985e708f2 0x159c2ce80cd03b6 0x84c11f41db88da) (w 0xc02206c1b5031e 0xa2404682ef00ea 0xe5203ac2a50552 0xe0c2c9808d87ee))) (q (q (w 0x214178811d08ea 0x6bc03a853b050a 0x11a418f840d0316 0x4ac014825f0b3e) (w 0x168410c849b08ee 0x7742d1846d036a 0x16742b380cd03b6 0x118203ac473064a)) (q (w 0x17640a781570292 0x11e418f82f108ea 0x126c23b821b050a 0x11b410c85a100c2) (w 0x4ac23480750832 0x126c23b85a10b46 0x159a0c5c46d0432 0xa6c0c541db847a))))) (q (q (q (q (w 0x76e0d681da8317 0x62c0da830183be 0x159c2ce846d0432 0x164c09583f28317) (w 0x168c239832908ee 0x9842d7844708ea 0xa1423c831f0486 0x63c2d080610536)) (q (w 0x3342368193036a 0x10642ce818b0ace 0x159c11f846900ea 0x16cc0d6821880c3) (w 0x167c12040758ab6 0x1862b38061019b 0x1820c5c23f0acd 0xc641444061808e))) (q (q (w 0x62c12d81af093e 0x65c236858500ea 0x159c2ce806108de 0xffc09585da84b7) (w 0x164c2d083070b46 0x86410d849b08ee 0xa9415582ad00fe 0x11b418f84750512)) (q (w 0x96c030846f032e 0x16742b381b50b3e 0xe0c179808c84b7 0xaa403f811d05de) (w 0x168c0c7812b035e 0x8fc23b85a10426 0x6d412d82190936 0x11a42b3846d063e)))) (q (q (q (w 0x1674030846f032e 0x8640d6823c811b 0x65c2bc856708da 0x184237808d0b3a) (w 0xab403f833080c3 0xa22046c2a50556 0x1414095808d05de 0xc7c10a82290b42)) (q (w 0x16142d1821b00ea 0x159c0308269032e 0x15ea046c59d08da 0xaa4095830b00fe) (w 0x63c24d81af0a0a 0x90417781b505e6 0x16842d1821b063e 0x9a40cb8585011a))) (q (q (w 0x1674236856700c2 0x6d40ed8578847b 0xa2415281af031e 0x161403a808d047a) (w 0x159c2ce846d032e 0x16741808218811b 0x38412f41db88da 0x47416180850146)) (q (w 0xffc1fb838b07b6 0xaec04e809f061a 0x14ec18f82ad035e 0x18413485050436) (w 0x864109818a813b 0x140417a83a6813f 0x62e1c183f70616 0x37414b82df0a01)))))) (q (q (q (q (q (w 0x5240a6831b0192 0x41412f84c1047e 0x62c08e811b010a 0x27404f855f0aba) (w 0x14ec18f85030b16 0x86c03a85a5011a 0x126c282812b0362 0x76c0da85a10b46)) (q (w 0x11b410c85670b3a 0xa14178806104d2 0x159c2ce846d00ea 0x3342b34075811a) (w 0x27414282f0813b 0x26c12f409d811a 0x169426080390722 0x184134853b0b16))) (q (q (w 0x12204dc14d0b46 0xc7c073814901d6 0x130401c859a8093 0x1fc042825f0092) (w 0xe841a283d10542 0x28c16183e307be 0x168c0d881dd0136 0x97422880510482)) (q (w 0x18413485030322 0x14ec04e858b0b4a 0x167403a85a1011a 0x3342b3823f0ace) (w 0x6d412040498ace 0x1d40c98049031e 0x1262b3859d08da 0x15aa028c0d30581)))) (q (q (q (w 0x78a030c1df03f2 0xb441894075837e 0x26e0ab83a6811b 0xb1a04ec0630871) (w 0xaaa04fc2cb0172 0x2042c740b9832e 0xd9419a4081810e 0x3261bb80d6810f)) (q (w 0x142a066c1050231 0x34e1498295093e 0x3760c1828b0b1d 0x10620c5c1e70ba5) (w 0x108200ec01d004e 0x7600e84650032 0x114a0dfc0270a99 0x76e26484730072))) (q (q (w 0xc820eec2d90591 0x7e60ab81df8b4e 0x8f6056833906e1 0xc2a12dc16b06d5) (w 0xc94264425d8ae6 0x1162130c4cd04bf 0x10aa124c2470492 0xa02145c457044a)) (q (w 0x6f2140c33d079e 0x13da0dec2410b5a 0x926124844f04a2 0x1792149c27d0961) (w 0x59c224429582ce 0xaa617982ee854b 0x392124c2490495 0x7dc0db40e5802a))))) (q (q (q (q (w 0x6bc0d5854283ef 0x18c09283aa8357 0x9f42ac84128497 0x7ec0ff801c8557) (w 0x10640328468803b 0x95c113405980b2 0x7ee01384a680cb 0x15920ffc26f0b9d)) (q (w 0x9a415342bb84da 0x37603780dc854f 0x8f2101c1810405 0x59422e423d80d6) (w 0x7e60b281f88593 0xc72034c0690101 0x59c1254081851a 0x5b60b682ba8497))) (q (q (w 0xfa215dc22f0a5d 0xa8c1dd426b84d6 0xb2e289807c8547 0xa5a16cc1b30585) (w 0xbd425b41d383a6 0x6d60da82268603 0x11c218cc4070941 0x46a18dc4750b0e)) (q (w 0xcac024431d820a 0xcc624a83e6863f 0x1f2066c1650199 0x32419043658a16) (w 0xdae0b2838e8193 0xdc6092805502ed 0xdb21c7c1270755 0x5741d44391849a)))) (q (q (q (w 0x3600680b0874f 0x2c6127824d0759 0x3606b800d01b1 0xe4206bc2210b89) (w 0xbec14040d9849e 0xae4074428185ea 0xbee1f082c081d3 0xb4a1c8c03d065d)) (q (w 0x16c1e442d386c6 0x28c071426984d2 0xd8e0b283ec81c7 0xa7c150819f0569) (w 0x9ce1108272833f 0x77e0b280a903bd 0x1c413f82f905cd 0x7c19c429f879a))) (q (q (w 0xf640cf42b58046 0x5941a3419f867a 0xea615a85e28673 0x4221d5c1270891) (w 0x91c27a43a38746 0x1b41d143bb8a5a 0xf3e07a817a8747 0x12621edc1210669)) (q (w 0x7ec22f43df848e 0x165c061843083f7 0xf8e013804e8187 0xfa621482470845) (w 0x11dc22f81270791 0xc540e480c687db 0xe9c05840c78622 0xfce02084a28623)))))))) (q (q (q (q (q (q (q (w 0x9ca1ffc5990a41 0xeac22b427383d6 0x129c09384e68757 0x179409382ca880f) (w 0x143426b8556881b 0x2a40a244198916 0x16c031842c828b 0x1114112852c8873)) (q (w 0x133402084f6888b 0xfc61a383f0889f 0x52204fc1bb013d 0x5940a0445d82c6) (w 0x4fe0b2813e8283 0x35a1b8c16706e1 0x5a407840d784ce 0x1be037828081e3))) (q (q (w 0x1732140c28f05a5 0x59c1c7428f82ca 0xe3e03683a485a7 0x50a0dfc26f037d) (w 0x96c1f6414382ca 0xc760b2831c874b 0x1ba133c26704e5 0x5940a2406f8522)) (q (w 0x9a60b58268828b 0x112132c26507bd 0x5cc0df404580be 0x60008230837f) (w 0x56e0ad80390281 0x9a20cac195031d 0x16c2234231829e 0x98c11f405f80be)))) (q (q (q (w 0x5a41cb80f084e7 0xa4609983ce81e3 0x78a1cbc27d05b1 0x9bc27243cf83fa) (w 0x9b4239426f88e6 0xcac137426d89e6 0xc7c136426f8092 0x63a18fc23f04db)) (q (w 0x9ec10c81930a1e 0x12412a82570656 0x126136831f04de 0xe920c9c32b0a1d) (w 0x6c214426d8092 0x9ee0ab826c84df 0x10aa0eac16503a9 0x14cc1b8431f80aa))) (q (q (w 0x12416443718092 0x9a42c183048593 0xc1602485c70a92 0x47204ec09d09d5) (w 0xc7a041c1290106 0x14c234412980a6 0x152a02fc05f08a2 0xf2218fc04902ca)) (q (w 0x111a1d2c0490186 0x176094842d00ba 0x14e229805308e5 0x52a094c21d0405) (w 0x12d20a5c177029e 0x11da101c519010a 0x8da1e4c50500b6 0x12412e42378092))))) (q (q (q (q (w 0x12e024804a84bb 0x9e2027c049009d 0x12413a42798092 0x136024804c84eb) (w 0x8e213bc04904ed 0x1240eb42398092 0x76602481d883af 0x15321dfc049077d)) (q (w 0x12429a43df8092 0x10a602485be87db 0x16e2215c0490a91 0x1242db446d8092) (w 0x11d602485d088e3 0x153a1a3c049068d 0x12419044958092 0x104602484108643))) (q (q (w 0x105224cc0490b8d 0x12420944158092 0xa3e024828e8827 0xce21d9c0490765) (w 0x1241f343398092 0x142e024855287cf 0xaaa0fcc04903f1 0x12416d42ab8092)) (q (w 0xfe602483f885b7 0x1552125c0490495 0x12420745338092 0xcc60248330881f) (w 0xdaa18cc0490631 0x124169436b8092 0x77e02481de85a7 0x322205c0490815)))) (q (q (q (w 0x12402240c98092 0x50e0248142808b 0x17221f8c04907e1 0x12407845358092) (w 0xf8e02483e281e3 0x13a024c0490469 0x126c2c242358036 0x87c11183ac8a77)) (q (w 0x7a412282768447 0x152601c804c8a87 0x14aa107c20f05b9 0xd7c02742dd8652) (w 0x152e1af83208a57 0x7922a6c5830931 0x9f4290407580ea 0x8e61de82388a9f))) (q (q (w 0xf9a1dec347085d 0x1541b843e78a8a 0x52e05b814a86e3 0x9d21e0c3c10641) (w 0xf84209442f848e 0x23e04780e08a8b 0xf52070c10d066d 0xec420a43d58132)) (q (w 0x155612385328aa7 0x14ca18bc54d062d 0x44c2c7454d84a2 0xd404b80030182) (w 0x25e027803702f6 0x103a089c157062d 0x25c0bb431785ea 0x103e12d8498812f)))))) (q (q (q (q (q (w 0x132a161c5450585 0x1042644499824e 0x734140454589e6 0xa3a2acc3130aaf) (w 0x15fc0ea428f820a 0xe441ed455d863a 0xe3e1c783b308ea 0xe3a1edc0c50aad)) (q (w 0x54c0918021004a 0xe640bc817b07be 0x4941f64179868e 0x49402a8428871f) (w 0x159601381d88aaf 0x10e421d805508d1 0x10ee2c684fc8873 0x5b20b4c1690829))) (q (q (w 0x73c0f1416d8a96 0x2d40ee41cf83ca 0x5ce0b983e2816b 0x15220b7c16f0ac1) (w 0x59c1b841dd82ca 0xdc602a838e83cb 0xf52057c06b015d 0x594089438f851a)) (q (w 0xf560b5852a8227 0xa5a0b5c16b0609 0x49c22f40cf819e 0x2360ac808c852f) (w 0x11da0acc26f08f1 0x1264251426f852e 0x12d40938526860b 0x12661e3841487c7)))) (q (q (q (w 0x1392295c12703a9 0x1332272c473004e 0x5560aa844b02c2 0x282225c081071d) (w 0x2c2050c08b01f6 0x7ae13a827903d6 0x4fc00880bb015d 0x68402140118282)) (q (w 0x2be0e682528087 0x12a209fc0a90285 0x72415f414187e6 0x9f426241438382) (w 0xa4c25941a1898e 0x7260d2820e8383 0x6ae20081ab031d 0x11da129c01907a9))) (q (q (w 0xc82149c44300aa 0x14c429c425384a6 0xca422943f383aa 0x552145c28b0803) (w 0xc940aac14f0292 0xaa42be444388a6 0x10041d584570886 0xcac02f42a9854a)) (q (w 0xa2c154405f88a6 0x114c195845100be 0xeac0aa83c080bf 0x1144193840104b6) (w 0x114a02ec05d0516 0x5562368459064a 0x11540aa84010755 0x174200845700be))))) (q (q (q (q (w 0x73c0c7405d854a 0x130202fc19701a6 0x5c1c840d38656 0x5e0b2804f0096) (w 0x112a0aac25b0931 0x454060820d0346 0xf041de849507e2 0x55413a8279038e)) (q (w 0x18c12d84d9091a 0xb742208225026a 0x4c41de40638a4a 0xcac281411581de) (w 0xc22031c52500c6 0x96c1294131871e 0xf041a98042826b 0x94420a85350a9a))) (q (q (w 0x55609283c08087 0x56e0ad857703b9 0xf020eec33b0445 0x9461d3820d824e) (w 0x10aa129c1a3071d 0x1c406c836d043a 0xa4407981f103de 0x1c61a383990bbe)) (q (w 0x7c607382a303c5 0x11d20dbc1f5036d 0x4f61d983c1027a 0x31416a832f07c9) (w 0x36c064800f0012 0xb0c0e2832106ee 0xbc4031400984fa 0x106c00d84a6801f)))) (q (q (q (w 0x109c00d84e681b7 0x7d60688378838b 0x132145c2fd00c5 0x8541fa42a38a96) (w 0x96c00a83de842b 0xfaa149c29308ee 0xd1c1b58237080a 0xa8e01382a2846f)) (q (w 0x42152c0c50501 0x4604a81050242 0x18a154c2ef00c5 0xb8414442838506) (w 0xa1e17082868513 0x18a16ac58700c5 0xadc03142dd85fe 0xb861758062856f))) (q (q (w 0x18a175c2ed00c5 0x158c26440638356 0xbb622285068357 0xef2106c1670419) (w 0x41423a42ef8186 0x104c13e82fa85e3 0xbf60ab831285f7 0x10fc25a812505e1)) (q (w 0xd4e121842a85ff 0x96c10d80c308d9 0xc4a116c22d096e 0x2be17a84a1015e) (w 0x8fa116c22d0bb9 0x86c218805706a6 0xd4e12d822d0956 0xdae116805b0955))))))) (q (q (q (q (q (q (w 0x86c1b585cb0221 0x117c12d822d0956 0x44622f83530952 0x8b6218805508bd) (w 0xb7a04bc0c3012d 0x7f40f081f103a6 0x3bc0cf41d38052 0x1cc059808e83e3)) (q (w 0x49c29f830880e7 0xd4e17982a8811f 0x12c027800b012d 0x12b40e8849b0862) (w 0xd7c1d084a508f6 0x12ac13a83cb06a2 0x86c11684af00ca 0x96c22f823f0486))) (q (q (w 0xd8414240978482 0x74604b800f0b0a 0x7a4012802103b9 0xf0c0eb81d904ea) (w 0x7761ad8355075e 0x9dc13a821f018d 0xd1c10fc3c3080a 0x11c422482630972)) (q (w 0x124c2d484a304b6 0x11ec25681dd02e6 0x8fc121822d094a 0x66c25382bd0322) (w 0x74410c82830332 0x3c22f84310362 0x25c12082a905e6 0x25e0e881bd0416)))) (q (q (q (w 0xc220b9c12702ed 0x1dc14a41998562 0x8fa0e8c07900f6 0xca420641dd84b2) (w 0x11b4112843c8417 0x144c0c984fb03a2 0x1e403b85170652 0x1dc105419380f6)) (q (w 0xbac0c9807900f6 0x8e203bc50f064a 0x9da03cc5390082 0x63a03dc42507d2) (w 0x1dc113418f80ee 0x74603b855e8327 0x6b203ec07700f9 0x1dc1fd41ad80ee))) (q (q (w 0x18603b80608417 0x6520dac0770369 0x1dc031419580ee 0x86603b853a80c7) (w 0xda032c07700c9 0x1de0e380350392 0x71e0c0818305c9 0x5fc19880a90585)) (q (w 0x2a625d81650306 0xec405180e503b1 0x5fc0be84150586 0xca426d40e58306) (w 0x3960b380e482cb 0x75c01782d302c9 0x5f420a83b103b2 0x3f420f816702fe))))) (q (q (q (q (w 0x118a017c0e501d6 0x5f40b483b10aca 0x133c01783e702fe 0x51c11884d2805f) (w 0xca426d81270656 0x60c16180a308c6 0x136a072c16702fe 0xca41c7853d061a)) (q (w 0x107c07f80f306b2 0xa42ab83710ade 0xa6c0c2847f002a 0x4942c2821b0152) (w 0xbc07284bb086a 0xe4009844c8053 0x79c0fe854700ce 0x7440e781e30426))) (q (q (w 0x65c0b384d30052 0x10d402a85850436 0x4e01780e50976 0x134400981b50455) (w 0x5fc21a805500f2 0x65c07284bb0302 0x4e231802f0b0a 0xa60a581d50975)) (q (w 0xe641f781c705a9 0x136c26e81270052 0x4c26a8329064a 0x55c0b9402982e2) (w 0x134c02d8028805f 0xb5c03140298656 0x3dc03040678506 0x1e62a9856480c3)))) (q (q (q (w 0xb840c78217047d 0x2a614182b70812 0x1e60bf817d00f1 0x6ec2c2819700c1) (w 0x4c26a8079099e 0x186014849702e2 0x134c21c82470091 0x5fc192819309ba)) (q (w 0x16140fb821b0302 0x134400984d5032e 0x1e4267401380c2 0xa424b81710026) (w 0xbd416d401388c6 0x3a014c1810306 0x1861208049858a 0x12ec0ab826908c5))) (q (q (w 0x5fc2de84d100c2 0xcac26984dd0302 0xa140074061864a 0x49c014806100f3) (w 0xc940b384db09ba 0x4e26b80130652 0x39a014c1b70325 0x6b42bc406181f6)) (q (w 0x4c25240e58b0a 0x8401f804c8027 0x13604580608043 0x1862c281af093d) (w 0x12d4293802f0991 0x35408e402f8a52 0x1044169833f07be 0x22e1f18527096a)))))) (q (q (q (q (q (w 0xabc14e819d060d 0x46c2c0804a81cf 0x96c20a40f784b6 0x51e0d581e481ff) (w 0x9720a5c5ad0431 0x149c280812b00ae 0x90c10d822f00ca 0x140429b825c82cb)) (q (w 0x76c0a341678a4e 0x11cc121816704b2 0x4ae21f85270256 0x15c0a3c2590a01) (w 0x51a0b3c47300a6 0xd1c29481db043e 0x59c095828b0766 0x59429781bd057a))) (q (q (w 0xbcc10b818f0336 0x1434239843f0552 0x4c11f82430b5a 0x124095c4b504b6) (w 0x52c0de40498482 0x3e0078049050a 0x8fc00782990291 0xaca007c12b0552)) (q (w 0x774280404987b2 0x14e239805300b6 0xd042ca83a90191 0x16e12d80130826) (w 0x14e12d80530781 0x53c0298125087d 0x552029c4b50292 0x9f428f412584b6)))) (q (q (q (w 0x132412d82fe8257 0xd1a007c00f00a6 0x96c215405384b6 0x1540a78124828f) (w 0xc7a0a5c4730292 0x13cc0a584c900aa 0x12d421f8473001e 0x52e12d817a80ab)) (q (w 0x13a025c25b0095 0x96c08d404f84b6 0x47612d811c8237 0x4620aac25b02ed) (w 0x96c08f411984b6 0x59612d83de823f 0x1702055c0130155 0x96c236416784b6))) (q (q (w 0x5c612d85ca82d3 0x12520bbc25b0a8d 0x96c190417b84b6 0x5fe12d841082fb) (w 0x9aa0c0c25b0825 0x4c199418384b6 0x63e009833a830b 0xdb20c3c013030d)) (q (w 0x4c1b341938026 0x67600983ac8337 0xeca0d5c013065d 0x96c0ff41ad84b6) (w 0x6de12d8386835f 0x17620e3c25b0bbd 0x96c28541c984b6 0x746009823c839f))))) (q (q (q (q (w 0x202034c01300d1 0x96c15540818026 0x76612d82da83af 0x320edc25b0a65) (w 0x4c06c400d84b6 0x79612d831881b3 0x102a058c0130161 0x4c15a41f784b6)) (q (w 0x84e009839083ff 0x992064c25b0191 0x4c063421784b6 0x11612d8044818f) (w 0xfc210cc0130745 0x96c041421f84b6 0x89e12d82348107 0xef2111c0130445))) (q (q (w 0x4c107422b84b6 0x8b612d8316841f 0x5e2117c25b0521 0xb0a0bcc01304b6) (w 0x96c1e0423184b6 0x5b612d816c846b 0x4520f5c01303d5 0x4c000411584b6)) (q (w 0x4c12d80428003 0x5e00980168087 0x2211bc25b046d 0x1c2004c01304b6) (w 0xa8a038c01304b6 0x4c188423984b6 0x96612d83a4847b 0x94209ec25b0279)))) (q (q (q (w 0x96c177425184b6 0x23e12d808e84bb 0x2ba0b9c25b02e5 0x96c17840af8026) (w 0x99612d855484c7 0x1da135c25b05f5 0x96c01040138026 0xbe12d802e8043)) (q (w 0x5ea03bc25b0115 0x14ac290408b86a6 0x96e29184b3098e 0xa1617b81ab0335) (w 0xb6415f80bf03a1 0x4cc19a40bf8366 0x71c0fb822b02be 0x83a0d9c0530732))) (q (q (w 0x9e40d28003048a 0xf1c01b803504ea 0x3dc0058389069e 0x2e02b84290236) (w 0x9e4001803f0025 0xdc025856f04ea 0x15c1a78343078e 0x91417185c28007)) (q (w 0x6ac0c38109007e 0xcc1a4834b06f6 0xd40d480050422 0x160878057006e) (w 0x9140d182850431 0x9d413c803f000e 0xd541e5804b0ade 0x43c002834d06a2))))))))) (q (q (q (q (q (q (q (q (w 0xe241ca830d023a 0x15c005800307fa 0x241354003844a 0x58402181f6800b) (w 0x261c5817c800f 0x5ca005c0a107cd 0x8b2009c363071a 0x24c0654033848e)) (q (w 0xb4c2b4815102a6 0xbd417e403582e6 0xfe19e819c806f 0x152021c0fd07cd) (w 0x15e21c804b8656 0x492050c0b307cd 0x16a41f340b382ae 0x3f62a084ea81ef))) (q (q (w 0xc74008c1750021 0xc342a880cc821f 0x3e40394125855a 0xb2400881d480e7) (w 0x103c2ba80530732 0x58613d847881f3 0xd20bac1c70bc1 0x57c09841a3820a)) (q (w 0x71c11580d70263 0xc14265817305ea 0x1040a0844f08fa 0xe8407f83c701fa) (w 0x6b402983f702fa 0xd20a0c29b064a 0x13d42548105044e 0x50424184ed097e)))) (q (q (q (w 0xe2c1d080ff0686 0xd602b80d102fa 0xd41f3802707a9 0xb5401ac05702fa) (w 0x99c09481828283 0x10bc26184cb098e 0x1042278543048e 0xd40a081ad01fa)) (q (w 0x15c19280ff078e 0xe840b984a8806b 0xc9427b817d02ae 0x27407ec4bf09ea) (w 0x4a01ac32b006a 0x14ac274401382ae 0x27625e84e7094e 0x132c18281690999))) (q (q (w 0x161410d831f0253 0xc940be83a1013a 0x101c11a4141806a 0xd425e84e902ae) (w 0xc2194035864a 0x11f4261821b008a 0x1334251830501a6 0x6242d540038996)) (q (w 0xfcc28340458b0a 0x1140f380c302ee 0x1042c280670436 0x5042c280030656) (w 0x492001c035064a 0x2e424f821b00fe 0xc07e40358b0a 0x65c014400380ae))))) (q (q (q (q (w 0xc7c26440298b0a 0xe02b800309e6 0x1160f4824f04ed 0xcf4033c22303d5) (w 0xb22069c045025a 0x1204274821302ea 0x3f6013802309c6 0x4960e3855903c9)) (q (w 0x5f41d080fd02c9 0x4b613f840281fb 0xd542c183990249 0xf14184412586ae) (w 0x57411e838f04ee 0xf5a0a0c3f90442 0x23c0db82b301b2 0xfb407980f50282))) (q (q (w 0x133417a83f90442 0x132c23e84c30536 0x7b400d83050946 0x107419284c1097a) (w 0x14b40ab83be8283 0xb4c25c4175838a 0xf3409641778592 0x60e0c38193076e)) (q (w 0x5a0bac17702e9 0x4841c983350686 0x157407a80f30022 0x123c25b84270a5a) (w 0xd7c11340118a22 0xe1408d418782fa 0x49c2144189853e 0x89a0c9c4b9020a)))) (q (q (q (w 0x106c07980f5024a 0x5040ab82bd08f6 0x3640c440f385ea 0x2640d3806b0176) (w 0x15c40e481b7051a 0x3cc0828127011e 0xa6c0c9815705ea 0x50419281750022)) (q (w 0x49c2ae4099857a 0x4404c80db02b2 0xaf40a0832502ea 0x129c07c84e88023) (w 0x50415e801109c6 0x160c0574011864a 0x2661cd8209034e 0x56c0e481b7011e))) (q (q (w 0x55c17a81050a56 0x141c255835d0036 0x13e428284e1084a 0x2be09a84268037) (w 0x108205dc0fd0471 0x4405780bb026a 0x8cc0a083250036 0xed409640118006)) (q (w 0x60a00dc19b079a 0xc2c02280d7043a 0xe7c1f7853d078e 0xa6c0a58399073a) (w 0x12f426180030466 0x2be26582f50982 0xfdc110815d0261 0x11f40298129046a)))))) (q (q (q (q (q (w 0x132c26682f5060a 0xc9426680af01b7 0xaf414d83050982 0x144415e80f8815f) (w 0x139c0df84b70a5a 0x93406c801a81e7 0xf1c250804501ae 0xe6c1cf83ef0b06)) (q (w 0x6e17a84ad0732 0x31418983390809 0x12740ea80950196 0x55c17a801b038e) (w 0xa6c256847b0972 0xc7200dc2bd0466 0x52c07ac3990706 0x2406640fd824e))) (q (q (w 0x54c0a880cb0126 0x14542488127005a 0x2407a81728013 0x49c2ae80fd024e) (w 0xc9407980bb0036 0xc008802d015e 0x101c2ae84e88013 0x2bc1928009094e)) (q (w 0x6dc01c80988013 0x4c29581c9011e 0x12ac1ae815705ea 0x2427c85050a0e) (w 0xc11980af064a 0x2400780028013 0x2405480028013 0x18c16e81948023)))) (q (q (q (w 0xcb400182830372 0x8ea004c0110012 0xc00481bb01ca 0x1324008c32b0013) (w 0x72c09382628027 0x4429380130012 0x12e2004c05705aa 0x61c065401183ca)) (q (w 0x7e404a8121014e 0x5e40ab81d503be 0x132c25b852d020a 0x96c04e8511091e) (w 0x4e00480530732 0x130425180db05a5 0x124428a81a28037 0x4cc065402d8972))) (q (q (w 0x71c04684ad08f6 0xb417a852b03aa 0x10141cc8187037e 0x5dc0bf833f00a6) (w 0x27412d80130036 0x14c1cc829b064a 0xf8c09e40138012 0x4c264801b896a)) (q (w 0x8740f5401380ae 0xb602280d7033a 0x12dc05c807f023d 0x12dc0bf8105067e) (w 0x18e00482890996 0x87c06082f904a5 0x73c169817302f6 0x13042ea84a3060a))))) (q (q (q (q (w 0xd2047c29b08fa 0x23c2c28111024e 0xa24031817d0742 0x4e02b80130012) (w 0x2600481bd0005 0x161410d8417028d 0x14140048003006b 0x4242b440098792)) (q (w 0x32c01680930702 0x57406083c7067e 0x9a4153817f030e 0x130c19284cd05a6) (w 0xc1425184bd08fa 0x18e06880130012 0x23e04b81270279 0x24009800300c6))) (q (q (w 0x23c0df84bc80c7 0x4c001806307ce 0x26c11a40638012 0x132403184c106ba) (w 0x240098003011e 0x49c045406380ae 0x22e2c280970436 0xc009800900c6)) (q (w 0xa004c32b0007 0x1940ca4003864e 0xba009c25504ae 0x2402983990006) (w 0x4c0da823a8007 0x15c00140098b0a 0x5407183e68007 0x1040b68145051e)))) (q (q (q (w 0x4e0be8345020a 0x6e12f83250035 0x128c182819904a1 0x131425e82f5005a) (w 0x130c23e84cb099a 0x6c02983f70786 0xa94189402f8006 0x12dc0df80f880c7)) (q (w 0x6ba032c5110a5a 0x21406583350426 0x5440a980890126 0x124408281730ad2) (w 0x22628e84b90a2a 0xc4c23d81330549 0x1140ab81d5038e 0x5dc04482f50a56))) (q (q (w 0xe64017809d00ca 0xd0c02984050786 0x6c0bf833f01fe 0xf6a017c003057a) (w 0x71c18a83130266 0xbd40ab81d50592 0x130424285050a0e 0xe64202802f00cb)) (q (w 0xbe15e801b00a6 0x13d41dd8041046d 0x90c11d40418a5a 0x6ec16382cd0226) (w 0x132c29681570082 0x87411080c68083 0x1014123826502e2 0xac411e408980a6))))))) (q (q (q (q (q (q (w 0x8840b98309045a 0x4a42518305059a 0x22425f81bb058e 0x11f426684c505ea) (w 0xe6415e82870986 0x13da047c05307ee 0x120c1404093863e 0x85c099824f018a)) (q (w 0x7540e3816b0626 0x24c17a81570592 0x24e02984050732 0xdc28a810f0971) (w 0x3441638177059a 0x23c049809f0376 0x101415e82870082 0xd140bf833f00a6))) (q (q (w 0x1014032800302fa 0xaf400d80530732 0xf8c11a402f805e 0xb3c03881f2806f) (w 0xb40d9822d03b6 0xe041bd836901b2 0x76a020c37d06fe 0x8f410e80810286)) (q (w 0x16ec094830902be 0x104083812702e6 0xf740e380e705ce 0xf1c1fb83d10272) (w 0x14c0bf840f0742 0x6840be82f501fe 0x132c26384cd098a 0x802020c4c308fa)))) (q (q (q (w 0x81c19e80130772 0xb9c0a8815300fe 0x3342dd80eb05d2 0x5dc082812702e6) (w 0xe2c1e881390972 0x5f413e817f0742 0x14b428a84910a46 0x6c01780410a3a)) (q (w 0xb4416040138006 0x1a402d4065814e 0x4fc0ef803d0206 0x123c28883e707fe) (w 0x5c065403d8a42 0x34425b8121066a 0xf7404a8065007a 0x103c16482350686))) (q (q (w 0x146c29080ff04fa 0x4c0ab8511091e 0xc00d802f0082 0x4bc0998062802f) (w 0x5ac11a8405049e 0x12240ab80530592 0x11ec073803e807b 0x2340e084b1095a)) (q (w 0x934093812f0266 0xfdc20283d1049e 0x5fc0b58235007a 0x5c17a815700a6) (w 0x6c01780410026 0x81401f40138006 0x39c04680950386 0xf7411a81e5038e))))) (q (q (q (q (w 0xe641fb840507a2 0x103c0ab82c903b2 0x141c17a833902fe 0x121427c850509fa) (w 0x4c21d84ff0982 0x4e001801b005e 0xc9c00940178656 0xa02009c0170a52)) (q (w 0x8d409780950916 0xc4c06281e5039a 0xbd40ab8053080a 0x106200dc2c90a4e) (w 0x9f40ec80e7040a 0x734062801b0a32 0xf4404a812f0626 0x8d40f283f7080a))) (q (q (w 0xbd4029817f0592 0x5c29384c902ae 0x1512009c0130006 0x51a00bc44f064a) (w 0x9c411f824305da 0x6c0ee85068037 0x98401c832508b2 0x9cc229401b802e)) (q (w 0x6c00b82610072 0x15200bc01b0a52 0x5c0d6401b864a 0xbe0af81f6802f) (w 0xe604180e10235 0x128c182817302be 0x130c23e84cb098a 0x14c1cc817f067e)))) (q (q (q (w 0xe00980170006 0xe6400180c303a9 0x6ca001c01700a6 0x7c0ff81ab0bc6) (w 0x4e0298399038e 0xca4001c0570005 0x96012804e802f 0x17a007c329001d)) (q (w 0xf614d85850452 0x47c01181010155 0xfe0bf833f02ca 0x79c2ad824303b5) (w 0xbd404440418b66 0xf615d803c809f 0xf9a02dc0b707cd 0x37c1f3405f81f6))) (q (q (w 0x19607483e680c7 0xf9a034c07307cd 0x1341f3407383a6 0xc940018472809b) (w 0x55c02b823480ff 0x1184137807f08f2 0x1fe29483230006 0x10fa040c12b0a31)) (q (w 0x15c264807f0166 0x5ba041c32500ff 0x7c2044c0a501da 0xe640aa822b02ba) (w 0x2360bf83d100a6 0xcda047c123033d 0x8ac08c815d01de 0xe2c029839902aa)))))) (q (q (q (q (q (w 0xc0b0409382fa 0x15c00184610106 0x1261d380488007 0xe03f83290005) (w 0x5c22f407f896a 0x19a001c00300fe 0x4ec0014017808a 0x19e07b8002808b)) (q (w 0xa03fc14d0005 0x16c001408382c6 0x2560a4800280b7 0xa04bc0450159) (w 0x1140e840998142 0x36022800c8137 0xa04ec45d0005 0x114000409f816a))) (q (q (w 0x1a603480028003 0x2fa001c56d0005 0x11401c40a1808a 0x11602280928073) (w 0x24e04a814f04b1 0x146a052c35d0469 0xc9403940a78a9e 0x15c04940438086)) (q (w 0xe5c253400f801e 0x117a039c4b10952 0x2c40ed409385a6 0x8bc03883a701ce) (w 0xb4c0b9827d05ea 0x13bc27884f70846 0xe8427a848309da 0xf4c02983f702fa)))) (q (q (q (w 0xc0b940718302 0x8c2054c17d0742 0x148405182650316 0xa4c03f852d014e) (w 0x1a402180710152 0x3c033801b00aa 0x71c117833c80e3 0x88410e819d0742)) (q (w 0x9940f7817d05a2 0x12e420d803302e2 0x12b425984b70952 0x1a4021807108f6) (w 0x3c033801b00aa 0xcc03380788067 0x292019c0550652 0x15401983290006))) (q (q (w 0x154034804300b2 0x16ec1d3403380ce 0x13dc0b9827d005a 0x120c27684ef09e2) (w 0xe8425484df09ea 0xf4c02983c302fa 0x8405040438302 0x139c29080a7004a)) (q (w 0xf840be835f0152 0x25a02cc0430302 0xb410b80bd06e6 0x12e418080730042) (w 0x12b425984b7094e 0x5f41af804300b2 0x6041f080530786 0xb42dd82508087))))) (q (q (q (q (w 0x11dc23c84650b12 0x117c22d846b08de 0xf4c02983c30086 0xcc007801b0302) (w 0xb6033807900ce 0x30404d83970071 0xf8416980250042 0x6041ae835f0716)) (q (w 0x13fc28280a502fa 0x13e424284eb09c2 0xb4255846909fa 0xca40338033001e) (w 0x3e025805700aa 0x111a010c09308ed 0x11dc14b847902ce 0x2540a78036804b))) (q (q (w 0x82c11f402d80ae 0xa242c280610482 0x1d2019c00f00b6 0x16c0cb80b900c6) (w 0x3c019805b0512 0x1a019c05b037a 0x141429684f50076 0x42003c511091e)) (q (w 0x1741248007041a 0x9b401980830656 0x19403e8095029e 0xb402d8289064a) (w 0x1fc02b8099001e 0x161410a82a8800f 0x3c0038325012a 0x45c1544011805a)))) (q (q (q (w 0xb7c018800a8067 0xfd40c680cf026e 0xae402f802b0552 0xc94019807d009a) (w 0x25404c802d001e 0x1fc008805b000e 0x2e1948054800f 0xc8c0164007800e)) (q (w 0x46043800c801f 0xae08081210231 0x178c0fb815f0019 0x7c0c281ff06de) (w 0x14a415e81650046 0xd0428684730916 0x23c046400d8302 0x34040851f0112))) (q (q (w 0xd041e9833f0056 0x14a4101818102fe 0x122c28684b50a32 0xb41818007001e) (w 0xc94007c057001b 0xc6093811c805b 0x2140bf833f0a5a 0xcfc04280308067)) (q (w 0x472018c00702fe 0x9c0bf833f080e 0x3742f1802e806f 0x78c0c882a103fe) (w 0x109c015809103fa 0x144424782cb09ce 0x9c00f80190062 0xcc0b280150046)))))))) (q (q (q (q (q (q (w 0x27c0168007010a 0x6041e9800f050e 0x122015c17f067e 0x5a4184802f834e) (w 0xbd409381730122 0x142428d851d06ca 0xe641fb802b090e 0x3c04f802d00a6)) (q (w 0xbc185402b850e 0xe641fb81730612 0xc11a402f824e 0xe0158477052e) (w 0x12dc0b280230025 0x12b422f802b8972 0xb4003800308f6 0x16ec01f80048007))) (q (q (w 0x1454291827d03ae 0x2140c083d30922 0x49c1ba8012800b 0x8c17a805307ee) (w 0x49c08c806d02ca 0x2140bf833f000a 0x9c1e784e6800b 0x5942138191002a)) (q (w 0x1405381350b22 0xba002c18107a6 0x147417a82d301de 0x1424385090a36) (w 0x472002c00700a6 0x14237808504de 0x16003817f067e 0x12ac08680b103c9)))) (q (q (q (w 0x7c1958001031e 0xb9c07381650046 0x12e40e084b70602 0x11ec25684b108be) (w 0xfdc1e98139000a 0xc029818102fe 0x6016800f000e 0x79c00e81fd00f5)) (q (w 0x1c1b0800383c6 0xca40004013802a 0x322000c057001e 0xca4006400f810a) (w 0x74169851a803b 0x3bc029802e805b 0x1c28e82f5005a 0x7428d8509090e))) (q (q (w 0x42016c00d064a 0xb4c091815f0a22 0x3c035822b03ee 0xcc0c08341010a) (w 0xda007c007057a 0x37415081910026 0x7400780ef01da 0x594011801f0032)) (q (w 0x21400680010216 0x6041e980ff078e 0x92007c007005a 0x4007801d013a) (w 0x3419280530732 0x13c1b084a88003 0x72c0b284ab03f6 0x1c22f84ad057a))))) (q (q (q (q (w 0x400e84b9096e 0x12000c00d064a 0xc94000800d0652 0x175c03f4005801a) (w 0x16d40fe81e10362 0x6041f0801503f6 0x117c0b284b308be 0x3400080050382)) (q (w 0xba000c057000e 0x354169400585ea 0x3601384e7006e 0x1da007c0d50239) (w 0xc8c0238007064a 0x3e1c5800e8023 0x4e2cb817d04ba 0x1200cc16508e5))) (q (q (w 0xca400c400581de 0x116c00280208033 0x1623b805308d6 0x1c0b284790032) (w 0x6600880010536 0x64003832909c9 0x64003800d003b 0x11e400e8004801b)) (q (w 0x414d8007001a 0xf400940058022 0x540008005000e 0xa240fa400d82ca) (w 0x5c402084668027 0x65c2c284690436 0x4423c80050052 0x14009800d0002)))) (q (q (q (w 0x117a002c001000e 0x1400384a7037e 0x400281110b0a 0x34c1d381548003) (w 0xf0c00b80ed01de 0x15c00040058732 0x3607680448003 0x129a008c1bf000d)) (q (w 0x4427084370496 0x11406a81648027 0x138c24084a709d2 0x15419480c30022) (w 0x1c000801301da 0x92a008c01b0872 0x116c23c8053000a 0x10e4003801b08d6))) (q (q (w 0x10b422f846908ca 0x1412002c04b0022 0x419480350116 0x26002800900aa) (w 0x1540b280150005 0x65c02980f10786 0x30c00d8009000e 0x142001c0050016)) (q (w 0xf74022830f00de 0x14c20780ed005e 0x11e4010826d022a 0x10b422f831b08ee) (w 0xa6c001845b08d6 0x2c061801b000e 0x3c0b240038002 0x16003817d0456)))))) (q (w 0x1423d84ad0055 0x2c061801b000e 0x116c0068092800b 0x117c000800708d6) (w 0x11bc23b8479010a 0x30c001800508be 0x15c00d80070016 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2536600 : (runProg 5 (evenMask 217) (s2536600,get4 s2536600 0) p2536600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h59 h61 h67 h69 h73 h75 h95 h96 h107 h123 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u75 (R u73 Z542 73) 75) 107)
  have u79 := (R u107 (R u75 (R u73 Z551 73) 75) 107)
  have u91 := (R u107 (R u75 (R u73 Z554 73) 75) 107)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2536600 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z2086 u9 9) u43 43),Z3866,(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨Z924,Z2512,Z3993,Z924⟩,⟨Z1239,Z3017,(R Z4137 u56 56),Z1239⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3561,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z315,Z2240,Z3906,Z315⟩,⟨Z1021,(R (R Z2620 u55 55) u59 59),Z4033,Z1021⟩,⟨(R u32 Z1395 32),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4160,(R u32 Z1395 32)⟩,⟨(R u34 Z1810 34),Z3619,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨Z634,(R (R (R (R Z2328 u77 77) u105 105) u111 111) u125 125),(R Z3937 u76 76),Z634⟩,⟨(R u18 Z1087 18),(R (R Z2722 u55 55) u61 61),Z4056,(R u18 Z1087 18)⟩,⟨(R Z1470 u61 61),Z3335,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u34 Z1906 34),Z3756,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨Z795,Z2364,(R Z3965 u79 79),Z795⟩,⟨(R (R Z1177 u95 95) u119 119),Z2912,Z4105,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1516 32),Z3488,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2008 u111 111) u119 119),Z3806,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 Z2128 34),Z3875,(R u1 Z101 1)⟩,⟨Z937,(R (R Z2539 u81 81) u97 97),Z4007,Z937⟩,⟨(R Z1260 u9 9),(R (R Z3093 u59 59) u64 64),Z4141,(R Z1260 u9 9)⟩,⟨(R u98 Z1735 98),Z3578,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z336,(R u107 Z2252 107),Z3917,Z336⟩,⟨Z1038,(R (R Z2645 u119 119) u123 123),(R Z4040 u91 91),Z1038⟩,⟨Z1403,(R u128 (R u127 Z3295 127) 128),(R Z4164 u56 56),Z1403⟩,⟨(R u34 Z1815 34),Z3637,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z2333,(R Z3944 u91 91),(R (R Z720 u74 74) u77 77)⟩,⟨(R u82 Z1107 82),(R (R Z2748 u119 119) u125 125),(R Z4061 u56 56),(R u82 Z1107 82)⟩,⟨(R (R (R (R Z1496 u77 77) u89 89) u95 95) u125 125),Z3412,(R (R (R (R Z1496 u77 77) u89 89) u95 95) u125 125),(R (R (R (R Z1496 u77 77) u89 89) u95 95) u125 125)⟩,⟨(R u34 Z1917 34),Z3763,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R u63 Z2392 63),(R Z3972 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2938 u59 59) u61 61),Z4113,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3495,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2013,Z3816,Z2013,Z2013⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u34 Z2137 34),Z3883,(R u1 Z211 1)⟩,⟨Z970,(R u34 (R u18 Z2561 18) 34),Z4015,Z970⟩,⟨(R u18 Z1302 18),(R (R Z3198 u61 61) u64 64),Z4149,(R u18 Z1302 18)⟩,⟨Z1746,Z3594,Z1746,Z1746⟩⟩,⟨⟨Z386,(R Z2275 u76 76),(R (R Z3923 u76 76) u91 91),Z386⟩,⟨Z1048,Z2656,(R Z4044 u91 91),Z1048⟩,⟨(R u32 Z1411 32),Z3318,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z1852,Z3686,Z1852,Z1852⟩⟩,⟨⟨Z778,Z2345,Z3952,Z778⟩,⟨Z1129,Z2762,Z4083,Z1129⟩,⟨(R u32 Z1501 32),Z3439,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u98 Z1936 98),Z3787,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z2435,(R Z3976 u79 79),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1190 32),(R (R (R (R Z2964 u89 89) u105 105) u123 123) u125 125),Z4128,(R u32 Z1190 32)⟩,⟨(R u63 Z1572 63),Z3524,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2029,Z3835,Z2029,Z2029⟩⟩⟩,⟨⟨⟨Z308,(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123),(R Z3897 u79 79),Z308⟩,⟨(R u18 Z983 18),(R u98 (R u82 Z2587 82) 98),Z4024,(R u18 Z983 18)⟩,⟨(R Z1363 u59 59),(R u128 Z3215 128),(R Z4154 u56 56),(R Z1363 u59 59)⟩,⟨(R (R Z1795 u67 67) u97 97),Z3614,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨Z621,(R Z2302 u61 61),(R Z3930 u76 76),Z621⟩,⟨(R (R Z1070 u69 69) u81 81),Z2680,(R Z4049 u91 91),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z3325,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨Z1886,Z3706,Z1886,Z1886⟩⟩,⟨⟨(R u32 Z785 32),Z2359,Z3960,(R u32 Z785 32)⟩,⟨(R Z1154 u55 55),Z2783,Z4097,(R Z1154 u55 55)⟩,⟨Z1509,Z3463,Z1509,Z1509⟩,⟨(R Z1984 u55 55),Z3800,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩,⟨⟨(R u82 Z912 82),(R Z2460 u64 64),(R Z3980 u79 79),(R u82 Z912 82)⟩,⟨Z1212,Z2969,Z4133,Z1212⟩,⟨(R (R u32 Z1630 32) u64 64),Z3546,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2043,Z3860,Z2043,Z2043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z2088 u9 9) u43 43),Z3868,(R u1 Z89 1)⟩,⟨Z926,Z2525,Z3997,Z926⟩,⟨Z1242,Z3071,Z4138,Z1242⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3572,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z317,Z2241,Z3908,Z317⟩,⟨Z1023,Z2630,(R Z4034 u91 91),Z1023⟩,⟨(R u32 Z1399 32),(R u128 (R u127 Z3291 127) 128),Z4161,(R u32 Z1399 32)⟩,⟨(R u34 Z1811 34),Z3620,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z694,Z2329,(R Z3938 u76 76),Z694⟩,⟨(R u18 Z1088 18),(R (R Z2726 u55 55) u61 61),Z4057,(R u18 Z1088 18)⟩,⟨(R Z1471 u61 61),Z3337,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u34 Z1910 34),Z3758,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u32 Z796 32),Z2365,(R Z3967 u79 79),(R u32 Z796 32)⟩,⟨(R Z1178 u119 119),Z2922,Z4106,(R Z1178 u119 119)⟩,⟨Z1532,Z3489,Z1532,Z1532⟩,⟨(R (R Z2009 u111 111) u119 119),Z3809,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u34 Z2132 34),Z3880,(R u1 Z205 1)⟩,⟨Z950,(R u34 (R u18 Z2551 18) 34),(R Z4009 u56 56),Z950⟩,⟨Z1288,(R (R Z3094 u59 59) u64 64),Z4142,Z1288⟩,⟨(R u98 Z1736 98),Z3579,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R u107 Z2254 107),(R Z3918 u76 76),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,⟨Z1039,(R (R Z2646 u119 119) u123 123),(R Z4041 u91 91),Z1039⟩,⟨Z1404,(R u128 (R u127 Z3298 127) 128),Z4165,Z1404⟩,⟨(R u98 Z1827 98),Z3639,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R Z747 u11 11),Z2339,Z3945,(R Z747 u11 11)⟩,⟨(R u82 Z1109 82),(R (R Z2752 u119 119) u125 125),Z4063,(R u82 Z1109 82)⟩,⟨(R (R (R Z1497 u77 77) u95 95) u125 125),Z3417,(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R (R Z1497 u77 77) u95 95) u125 125)⟩,⟨(R u34 Z1918 34),Z3764,(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R u63 Z2396 63),(R Z3973 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,(R (R (R Z2959 u105 105) u123 123) u125 125),Z4124,Z1182⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3496,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2016,Z3823,Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u98 Z2154 98),Z3884,(R (R Z296 u66 66) u69 69)⟩,⟨(R u18 Z971 18),(R u98 (R u82 Z2577 82) 98),(R Z4017 u91 91),(R u18 Z971 18)⟩,⟨(R u18 Z1305 18),(R (R Z3199 u61 61) u64 64),Z4150,(R u18 Z1305 18)⟩,⟨(R u107 Z1777 107),Z3595,(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z2276,(R Z3924 u76 76),(R (R Z484 u2 2) u9 9)⟩,⟨Z1051,(R Z2670 u56 56),(R Z4045 u91 91),Z1051⟩,⟨(R u32 Z1412 32),Z3321,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z1866,Z3692,Z1866,Z1866⟩⟩,⟨⟨(R u32 Z780 32),Z2351,(R Z3957 u56 56),(R u32 Z780 32)⟩,⟨Z1130,(R Z2776 u56 56),Z4085,Z1130⟩,⟨(R u32 Z1502 32),Z3456,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u98 Z1937 98),Z3789,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u82 Z906 82),(R Z2456 u64 64),(R (R Z3977 u56 56) u79 79),(R u82 Z906 82)⟩,⟨(R u32 Z1196 32),Z2965,(R Z4129 u56 56),(R u32 Z1196 32)⟩,⟨(R u63 Z1573 63),Z3525,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R Z2034 u56 56),Z3837,(R Z2034 u56 56),(R Z2034 u56 56)⟩⟩⟩,⟨⟨⟨Z309,Z2223,(R Z3901 u91 91),Z309⟩,⟨(R u82 Z997 82),Z2594,Z4025,(R u82 Z997 82)⟩,⟨(R (R Z1364 u11 11) u59 59),(R u128 Z3219 128),Z4156,(R (R Z1364 u11 11) u59 59)⟩,⟨Z1799,Z3615,Z1799,Z1799⟩⟩,⟨⟨Z622,(R (R (R Z2323 u105 105) u111 111) u125 125),(R Z3931 u76 76),Z622⟩,⟨(R u18 Z1077 18),Z2697,Z4051,(R u18 Z1077 18)⟩,⟨Z1447,Z3327,Z1447,Z1447⟩,⟨Z1892,Z3733,Z1892,Z1892⟩⟩,⟨⟨(R u32 Z787 32),Z2361,(R Z3961 u79 79),(R u32 Z787 32)⟩,⟨(R Z1155 u55 55),Z2787,Z4099,(R Z1155 u55 55)⟩,⟨Z1510,Z3464,Z1510,Z1510⟩,⟨Z1985,Z3801,Z1985,Z1985⟩⟩,⟨⟨(R u82 Z914 82),(R u128 Z2473 128),(R Z3983 u91 91),(R u82 Z914 82)⟩,⟨Z1215,Z2978,Z4134,Z1215⟩,⟨(R (R u32 Z1631 32) u64 64),Z3553,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2045,Z3861,Z2045,Z2045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u34 Z2122 34),Z3873,(R u1 Z91 1)⟩,⟨Z935,(R (R Z2537 u81 81) u97 97),Z3999,Z935⟩,⟨Z1248,Z3087,Z4139,Z1248⟩,⟨(R u34 Z1714 34),Z3574,(R u34 Z1714 34),(R u34 Z1714 34)⟩⟩,⟨⟨Z318,Z2242,Z3909,Z318⟩,⟨Z1027,(R (R Z2641 u119 119) u123 123),(R Z4036 u91 91),Z1027⟩,⟨(R u32 Z1400 32),(R u128 (R u127 Z3292 127) 128),(R Z4162 u56 56),(R u32 Z1400 32)⟩,⟨(R u34 Z1812 34),Z3632,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨Z695,Z2331,(R Z3939 u76 76),Z695⟩,⟨(R u18 Z1089 18),Z2745,Z4059,(R u18 Z1089 18)⟩,⟨(R Z1473 u61 61),Z3339,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u34 Z1911 34),Z3760,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u32 Z797 32),(R u63 Z2385 63),(R Z3969 u79 79),(R u32 Z797 32)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2933 u59 59) u61 61),(R Z4110 u56 56),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3491,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2010 u111 111) u119 119),Z3810,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u34 Z2134 34),Z3881,(R u1 Z206 1)⟩,⟨(R (R (R Z964 u67 67) u81 81) u91 91),(R u34 (R u18 Z2557 18) 34),Z4011,(R (R (R Z964 u67 67) u81 81) u91 91)⟩,⟨(R u18 Z1293 18),(R (R Z3096 u59 59) u64 64),(R Z4145 u56 56),(R u18 Z1293 18)⟩,⟨(R u98 Z1739 98),Z3589,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z353,(R u107 Z2255 107),(R (R Z3919 u76 76) u79 79),Z353⟩,⟨Z1044,Z2647,(R Z4042 u91 91),Z1044⟩,⟨(R u32 Z1406 32),(R u128 (R Z3316 u96 96) 128),Z4167,(R u32 Z1406 32)⟩,⟨(R u98 Z1836 98),Z3641,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z748,Z2341,Z3947,Z748⟩,⟨(R u82 Z1119 82),Z2753,Z4064,(R u82 Z1119 82)⟩,⟨(R (R (R (R Z1499 u77 77) u89 89) u95 95) u125 125),Z3432,(R (R (R (R Z1499 u77 77) u89 89) u95 95) u125 125),(R (R (R (R Z1499 u77 77) u89 89) u95 95) u125 125)⟩,⟨(R u34 Z1922 34),Z3773,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R u63 Z2398 63),(R Z3974 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1184 32),(R (R (R Z2960 u89 89) u123 123) u125 125),Z4125,(R u32 Z1184 32)⟩,⟨(R u63 Z1569 63),Z3517,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2020,Z3830,Z2020,Z2020⟩⟩⟩,⟨⟨⟨Z300,(R u98 Z2157 98),Z3885,Z300⟩,⟨(R u18 Z981 18),(R u98 (R u82 Z2583 82) 98),Z4018,(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),(R (R Z3200 u61 61) u64 64),Z4151,(R u18 Z1306 18)⟩,⟨(R u107 Z1780 107),Z3596,(R u107 Z1780 107),(R u107 Z1780 107)⟩⟩,⟨⟨(R Z588 u11 11),(R Z2297 u61 61),(R Z3926 u76 76),(R Z588 u11 11)⟩,⟨Z1058,(R Z2673 u56 56),(R (R Z4046 u56 56) u91 91),Z1058⟩,⟨(R u32 Z1413 32),Z3323,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z1880,Z3697,Z1880,Z1880⟩⟩,⟨⟨(R u32 Z783 32),Z2356,Z3958,(R u32 Z783 32)⟩,⟨Z1135,(R Z2779 u56 56),Z4093,Z1135⟩,⟨(R u32 Z1503 32),Z3460,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u98 Z1942 98),Z3794,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u82 Z907 82),(R Z2458 u64 64),(R Z3978 u79 79),(R u82 Z907 82)⟩,⟨(R u32 Z1199 32),Z2966,Z4131,(R u32 Z1199 32)⟩,⟨(R u32 Z1617 32),Z3540,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2039,Z3854,Z2039,Z2039⟩⟩⟩,⟨⟨⟨Z310,Z2235,Z3902,Z310⟩,⟨(R u82 Z1000 82),(R (R Z2615 u55 55) u59 59),(R Z4030 u56 56),(R u82 Z1000 82)⟩,⟨(R (R Z1366 u11 11) u59 59),Z3222,Z4157,(R (R Z1366 u11 11) u59 59)⟩,⟨(R u34 Z1801 34),Z3616,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨Z632,(R (R (R Z2324 u77 77) u105 105) u111 111),(R Z3933 u76 76),Z632⟩,⟨(R u18 Z1081 18),Z2700,Z4053,(R u18 Z1081 18)⟩,⟨Z1453,Z3328,Z1453,Z1453⟩,⟨(R (R Z1901 u69 69) u97 97),Z3735,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩,⟨⟨(R u32 Z789 32),Z2362,(R Z3963 u79 79),(R u32 Z789 32)⟩,⟨Z1158,Z2804,Z4101,Z1158⟩,⟨(R u32 Z1513 32),Z3465,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z1997,Z3803,Z1997,Z1997⟩⟩,⟨⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2499,Z3985,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1218,Z2992,Z4135,Z1218⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3559,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2047,Z3863,Z2047,Z2047⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u34 Z2125 34),Z3874,(R u1 Z100 1)⟩,⟨Z936,(R (R Z2538 u81 81) u97 97),Z4005,Z936⟩,⟨(R Z1256 u9 9),(R (R Z3092 u59 59) u64 64),Z4140,(R Z1256 u9 9)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3575,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z320,(R u107 Z2250 107),Z3916,Z320⟩,⟨Z1032,(R (R Z2642 u119 119) u123 123),(R Z4038 u91 91),Z1032⟩,⟨(R u32 Z1401 32),(R u128 (R u127 Z3293 127) 128),(R Z4163 u56 56),(R u32 Z1401 32)⟩,⟨(R u34 Z1813 34),Z3635,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z2332,(R Z3940 u79 79),(R (R Z719 u74 74) u77 77)⟩,⟨(R u18 Z1094 18),(R (R Z2747 u119 119) u125 125),Z4060,(R u18 Z1094 18)⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),Z3341,(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,⟨(R u34 Z1916 34),Z3762,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R u63 Z2390 63),(R Z3971 u79 79),(R (R (R Z828 u76 76) u79 79) u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2934 u59 59) u61 61),Z4112,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3493,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2011,Z3813,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u34 Z2135 34),Z3882,(R u1 Z207 1)⟩,⟨(R (R (R Z967 u67 67) u81 81) u91 91),(R u34 (R u18 Z2560 18) 34),Z4013,(R (R (R Z967 u67 67) u81 81) u91 91)⟩,⟨(R u18 Z1297 18),Z3195,(R Z4146 u56 56),(R u18 Z1297 18)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3591,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z362,(R u107 Z2257 107),(R Z3922 u76 76),Z362⟩,⟨Z1046,Z2655,(R Z4043 u91 91),Z1046⟩,⟨(R u32 Z1407 32),Z3317,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u98 Z1839 98),Z3684,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R Z749 u11 11),Z2343,Z3951,(R Z749 u11 11)⟩,⟨(R u82 Z1120 82),Z2761,Z4079,(R u82 Z1120 82)⟩,⟨Z1500,Z3437,Z1500,Z1500⟩,⟨(R u98 Z1932 98),Z3774,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R u63 Z2402 63),(R Z3975 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1187 32),(R (R (R (R Z2961 u89 89) u105 105) u123 123) u125 125),Z4127,(R u32 Z1187 32)⟩,⟨(R u63 Z1571 63),Z3521,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2026,Z3833,Z2026,Z2026⟩⟩⟩,⟨⟨⟨Z305,(R u98 Z2160 98),Z3886,Z305⟩,⟨(R u18 Z982 18),(R u98 (R u82 Z2586 82) 98),Z4020,(R u18 Z982 18)⟩,⟨(R u82 Z1332 82),(R (R Z3201 u61 61) u64 64),Z4152,(R u82 Z1332 82)⟩,⟨(R u107 Z1789 107),Z3613,(R u107 Z1789 107),(R u107 Z1789 107)⟩⟩,⟨⟨(R Z590 u11 11),(R Z2299 u61 61),(R Z3928 u76 76),(R Z590 u11 11)⟩,⟨Z1064,Z2679,(R Z4048 u91 91),Z1064⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z3324,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z1881,Z3703,Z1881,Z1881⟩⟩,⟨⟨Z784,Z2357,Z3959,Z784⟩,⟨(R Z1151 u55 55),Z2782,(R Z4095 u56 56),(R Z1151 u55 55)⟩,⟨(R u32 Z1504 32),Z3462,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z1979 u55 55),Z3799,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩,⟨⟨(R u82 Z909 82),(R Z2459 u64 64),(R Z3979 u79 79),(R u82 Z909 82)⟩,⟨(R Z1205 u56 56),Z2968,Z4132,(R Z1205 u56 56)⟩,⟨(R (R u32 Z1629 32) u64 64),Z3543,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2040,Z3858,Z2040,Z2040⟩⟩⟩,⟨⟨⟨Z314,Z2236,Z3904,Z314⟩,⟨(R u82 Z1009 82),(R (R Z2616 u55 55) u59 59),Z4032,(R u82 Z1009 82)⟩,⟨(R (R Z1367 u11 11) u59 59),(R u63 Z3246 63),(R Z4158 u56 56),(R (R Z1367 u11 11) u59 59)⟩,⟨(R u34 Z1802 34),Z3618,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z633,(R (R (R (R Z2325 u77 77) u105 105) u111 111) u125 125),(R (R Z3936 u56 56) u76 76),Z633⟩,⟨(R u18 Z1083 18),(R (R Z2721 u55 55) u61 61),Z4055,(R u18 Z1083 18)⟩,⟨(R Z1469 u61 61),Z3333,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z1903 u69 69) u97 97),Z3745,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩,⟨⟨(R u32 Z793 32),Z2363,(R (R Z3964 u79 79) u91 91),(R u32 Z793 32)⟩,⟨Z1167,(R Z2908 u119 119),Z4104,Z1167⟩,⟨(R u32 Z1515 32),Z3467,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3805,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z917,Z2511,Z3989,Z917⟩,⟨Z1236,Z2997,Z4136,Z1236⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3560,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2057,Z3864,Z2057,Z2057⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2536600 ok2536600)
