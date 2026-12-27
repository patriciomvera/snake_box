import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (lf 90119) (lf 1417261) (lf 14094483606) (lf 3350935)) (node (lf 5301723143) (lf 12685090997) (lf 133056612294818) (lf 3539313)) (node (lf 50029725442067) (lf 598083) (lf 16175177933) (lf 113260167282716)) (node (lf 2214797329) (lf 15906480331) (lf 1933500) (lf 131953878499386))) (node (node (lf 9597689991) (lf 3288686607) (lf 1794139) (lf 3342667)) (node (lf 792713258540826760) (lf 828762948696850582) (lf 1044962122311188646) (lf 3187075)) (node (lf 120407060603019) (lf 15503794375) (lf 16175169712) (lf 123155906297886)) (node (lf 1466531) (lf 113813011087502) (lf 3293443) (lf 131955220676686))) (node (node (lf 2885804043) (lf 7583703081) (lf 120410617757850) (lf 3440993)) (node (lf 12013756563) (lf 103916399648939) (lf 136904835915977) (lf 102264245534736)) (node (lf 720662262378037388) (lf 15638143177) (lf 133605831098546) (lf 14631067738)) (node (lf 88859811120682653817520134) (lf 12470512450370236071954) (lf 3473695) (lf 15435874405))) (node (node (lf 86321394720907) (lf 92487031319405306755432466) (lf 106390194929471084095537232) (lf 3359083)) (node (lf 30238650327059) (lf 12685058205) (lf 130307900137643) (lf 12482723864)) (node (lf 720663361889681550) (lf 120410282221707) (lf 66528306077785) (lf 113261912113206)) (node (lf 12416524425) (lf 7852499029) (lf 3522863) (lf 12416524425)))) (node (node (node (lf 1204359) (lf 4094042157) (lf 66526426865689) (lf 3473729)) (node (lf 113809185431691) (lf 16443154581) (lf 958565) (lf 3473779)) (node (lf 50029859659795) (lf 1679561) (lf 1080994218401956012) (lf 126454307012636)) (node (lf 88521357631633) (lf 1695823) (lf 25636634718) (lf 14630469699))) (node (node (lf 13355835527) (lf 166029477363726) (lf 51133398212635) (lf 3539279)) (node (lf 1204243) (lf 136351858458792) (lf 66528037642343) (lf 3383707)) (node (lf 120409073901723) (lf 127007486173319) (lf 1666395641519816786) (lf 131951999451166)) (node (lf 1482915) (lf 53331750412305) (lf 3482023) (lf 14630559834))) (node (node (lf 9597722763) (lf 97318323159184) (lf 53332555767837) (lf 3162467)) (node (lf 15944596496403) (lf 12550758555) (lf 132506789159081) (lf 123154966773776)) (node (lf 1302559) (lf 50033081294923) (lf 13724904574675183108148) (lf 15435874339)) (node (lf 819747502366670982) (lf 133605361361107) (lf 3195173) (lf 16643981413))) (node (node (lf 112710479126669) (lf 133602945163411) (lf 1843416) (lf 3506539)) (node (lf 10671546515) (lf 1532063) (lf 129207784521898) (lf 15033171992)) (node (lf 53328528793629) (lf 129207314768011) (lf 1693423836756508760) (lf 126456051843126)) (node (lf 1400875) (lf 16443449557) (lf 3359031) (lf 1400875)))) (node (node (node (lf 1335443) (lf 12684992683) (lf 15101272277) (lf 3178821)) (node (lf 113810124955787) (lf 170427993604118) (lf 1612345848116297798) (lf 3342709)) (node (lf 50031738707987) (lf 1630279) (lf 62129454063665) (lf 136349911810076)) (node (lf 123156108132508) (lf 12322848423588720623630) (lf 8657969249) (lf 16107044931))) (node (node (lf 7305658333200028598407) (lf 401453) (lf 12765570287955625000986) (lf 3391835)) (node (lf 3422773267) (lf 33539064422427) (lf 66528037642313) (lf 3506559)) (node (lf 8043618172539877081226) (lf 5436416071) (lf 134706483716307) (lf 12215148598)) (node (lf 98967590600866) (lf 53331750363153) (lf 3211535) (lf 133055537627226))) (node (node (lf 11476787339) (lf 63225610018867) (lf 6510338127) (lf 3408231)) (node (lf 117108525670547) (lf 4094124077) (lf 1117024664621220008) (lf 131951059927056)) (node (lf 10551960966121102983182) (lf 58829979607051) (lf 136905641320629) (lf 16107044899)) (node (lf 7046832169) (lf 133605361344659) (lf 3211559) (lf 136354877866086))) (node (node (lf 2080514063) (lf 8929061900174174208146) (lf 1859683) (lf 3309933)) (node (lf 12282159239) (lf 175930450870320) (lf 13429720636300764741676) (lf 16107044888)) (node (lf 2214846481) (lf 1053962173263995018) (lf 136905574121688) (lf 136351656640566)) (node (lf 3959775243) (lf 14564352151) (lf 3522871) (lf 3959775243)))) (node (node (node (lf 4764852231) (lf 15906250925) (lf 16711885001) (lf 3342661)) (node (lf 97316511015053) (lf 12416639127) (lf 128108608643271) (lf 3424633)) (node (lf 120407194837147) (lf 12027736542807803314182) (lf 13577380161131920359472) (lf 102265185058846)) (node (lf 417827) (lf 13893189830) (lf 3187075) (lf 123159127523406))) (node (node (lf 92918464454791) (lf 401425) (lf 14698561738) (lf 3244381)) (node (lf 14161191059) (lf 1414163272302936090) (lf 108807751488355205353373736) (lf 86871082516496)) (node (lf 85837127663781805736280076) (lf 7047094345) (lf 134156727894226) (lf 1335363)) (node (lf 56628540153895) (lf 63228026200147) (lf 3391773) (lf 128657893703776))) (node (node (lf 13624500363) (lf 63225878470707) (lf 6375989279) (lf 3539303)) (node (lf 30238247673875) (lf 11658617006051033448476) (lf 1630362445917274154) (lf 10603446296)) (node (lf 10805829775) (lf 120410416455883) (lf 16712114357) (lf 16643981347)) (node (lf 15637749927) (lf 6241820755) (lf 3359023) (lf 133057014022256))) (node (node (lf 43432789794827) (lf 7852236853) (lf 106994141370980030466244642) (lf 3408241)) (node (lf 1269787) (lf 581699) (lf 132507057873069) (lf 10469269532)) (node (lf 2214830105) (lf 7315497035) (lf 1121530463204868280) (lf 123157785346106)) (node (lf 90068884532266470469812234) (lf 118761350283414) (lf 3473723) (lf 90068884532266470469812234))))) (node (node (node (node (lf 155655) (lf 3288703019) (lf 1777753) (lf 3375425)) (node (lf 5301854223) (lf 16443187381) (lf 827491) (lf 3359091)) (node (lf 50029725442059) (lf 827469) (lf 16175177901) (lf 119857237147676)) (node (lf 53328528744465) (lf 13758980237) (lf 16376496316) (lf 133053390143546))) (node (node (lf 13355786375) (lf 3288653839) (lf 52233044189259) (lf 3359055)) (node (lf 792721505079378060) (lf 136901614297269) (lf 127558852591782) (lf 3219847)) (node (lf 120409073885339) (lf 13490512007) (lf 16175136944) (lf 10604027934)) (node (lf 1859747) (lf 53331750412365) (lf 3326211) (lf 133054732320846))) (node (node (lf 5033287691) (lf 7583703057) (lf 53332555817045) (lf 3490145)) (node (lf 14161240211) (lf 103916399648923) (lf 136904835915945) (lf 9664225296)) (node (lf 846764701413228692) (lf 14564270217) (lf 2007157) (lf 15033172003)) (node (lf 127005875314855) (lf 14698586323) (lf 3490079) (lf 15704342629))) (node (node (lf 95117487743115) (lf 133602945179827) (lf 106390194929471084095537184) (lf 3391851)) (node (lf 30238650327047) (lf 12684992669) (lf 129758144512202) (lf 548888)) (node (lf 1318945) (lf 129207314800843) (lf 13872528070710125199448) (lf 119858981978166)) (node (lf 15637881001) (lf 14564368595) (lf 3162419) (lf 15637881001)))) (node (node (node (lf 1335431) (lf 7315267629) (lf 66526963769417) (lf 3506497)) (node (lf 87420906365063) (lf 1499191) (lf 1892455) (lf 3539315)) (node (lf 32437673615371) (lf 1745097) (lf 1974385) (lf 128653330300956)) (node (lf 123705863954589) (lf 44535523139599) (lf 8658034801) (lf 15033172035))) (node (node (lf 11208417415) (lf 166029477330958) (lf 52232909840411) (lf 3178833)) (node (lf 1812127763) (lf 1531963) (lf 62129454243881) (lf 3408255)) (node (lf 120409073868947) (lf 15503777927) (lf 1666395641519816754) (lf 133051511095326)) (node (lf 1417385) (lf 62127843434513) (lf 3514795) (lf 126458467762266))) (node (node (lf 10403029131) (lf 131953275011240) (lf 53332555702301) (lf 3309923)) (node (lf 29139004497941) (lf 846779546229620890) (lf 1117024664621465800) (lf 9664503824)) (node (lf 18144022421519) (lf 58829979623499) (lf 13724918087123332661300) (lf 15436374118)) (node (lf 1035927981128999074) (lf 16309248211) (lf 3260709) (lf 128658296356966))) (node (node (lf 112711552868493) (lf 133603213598867) (lf 15101264032) (lf 3539307)) (node (lf 12282159251) (lf 1499295) (lf 1941613) (lf 827416)) (node (lf 18144022437905) (lf 1053962173398221003) (lf 136905641238745) (lf 128655075131446)) (node (lf 3959791659) (lf 14564368533) (lf 3408183) (lf 3959791659)))) (node (node (node (lf 89070240874630) (lf 15906218155) (lf 16711885013) (lf 3195205)) (node (lf 113810124955783) (lf 1396146124410372118) (lf 1612345848116297766) (lf 3252619)) (node (lf 50031738707979) (lf 56630151028807) (lf 13577380161132188991568) (lf 10603487262)) (node (lf 1335331) (lf 12322848423588720590862) (lf 1056881) (lf 16241279043))) (node (node (lf 13745036271623) (lf 7583703085) (lf 12765570287955624935450) (lf 3440987)) (node (lf 5570453523) (lf 32439015923739) (lf 66528037642281) (lf 3539327)) (node (lf 1286173) (lf 5973286983) (lf 134706483716275) (lf 12482723875)) (node (lf 1368103) (lf 62128917192721) (lf 3162391) (lf 136354072559706))) (node (node (lf 13624270987) (lf 63225878454323) (lf 6510338079) (lf 3424615)) (node (lf 116560313360530) (lf 4094124061) (lf 1925227) (lf 133050571571216)) (node (lf 10551960966121102950414) (lf 99739700883462732043010058) (lf 16443662549) (lf 16107462768)) (node (lf 10920940892388331929608) (lf 1089990970819895442) (lf 3457321) (lf 131957099724906))) (node (node (lf 43432789811215) (lf 1482805) (lf 63229100089443) (lf 3342701)) (node (lf 819742003734659206) (lf 175930450870304) (lf 13429734148748914294828) (lf 16241279000)) (node (lf 53328528793617) (lf 1679437) (lf 136905574121656) (lf 12482797626)) (node (lf 7181131819) (lf 14564253847) (lf 3359035) (lf 7181131819)))) (node (node (node (lf 2617434119) (lf 15906349229) (lf 136904298930389) (lf 3162439)) (node (lf 97317584773263) (lf 101717107859607) (lf 127008828350631) (lf 3449251)) (node (lf 102814874558611) (lf 13893181639) (lf 132507057856689) (lf 10603749406)) (node (lf 811043) (lf 113813011087502) (lf 3195139) (lf 13825253454))) (node (node (lf 109960827576454) (lf 925745) (lf 120410617757850) (lf 3342685)) (node (lf 10403111059) (lf 1414162721943142426) (lf 136905372803303) (lf 9663963152)) (node (lf 103914654638235) (lf 14564270279) (lf 134156727894194) (lf 13825064995)) (node (lf 3691307015) (lf 63227623530515) (lf 3359007) (lf 131956428636256))) (node (node (lf 7453250302387237781643) (lf 63225610002451) (lf 1843297) (lf 3178857)) (node (lf 17044108140551) (lf 12685107381) (lf 1630361895557480490) (lf 286744)) (node (lf 10671579287) (lf 129206509478091) (lf 16443416757) (lf 16644333688)) (node (lf 12416589993) (lf 7852433491) (lf 3408175) (lf 136355548954736))) (node (node (lf 5301723147) (lf 12416622771) (lf 133606435250403) (lf 3441009)) (node (lf 17044376608779) (lf 614467) (lf 15906726093) (lf 10940022812)) (node (lf 53328528777241) (lf 6241787981) (lf 1999084) (lf 12483076154)) (node (lf 129204227498123) (lf 14497235094) (lf 3522875) (lf 129204227498123))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094009387) (lf 66526963769429) (lf 3408193)) (node (lf 81605370651179753903570950) (lf 12685058197) (lf 860261) (lf 3391859)) (node (lf 50031738724379) (lf 827477) (lf 132507057627309) (lf 123155772080156)) (node (lf 6509830169) (lf 15906480269) (lf 16376496316) (lf 136351925076026))) (node (node (lf 10134610055) (lf 2886000655) (lf 51133398278219) (lf 3457359)) (node (lf 792721505079378056) (lf 136901614297257) (lf 127008761233574) (lf 3416479)) (node (lf 120407194820755) (lf 15503843527) (lf 132506990739632) (lf 126454441230366)) (node (lf 434211) (lf 53331750412361) (lf 3350935) (lf 136353267253326))) (node (node (lf 2885902347) (lf 132503030833297) (lf 53332555817037) (lf 3514795)) (node (lf 14161436819) (lf 12550824107) (lf 136905372803273) (lf 113259361976336)) (node (lf 846764701413228684) (lf 15638012041) (lf 66528306159701) (lf 15033720928)) (node (lf 127004935774343) (lf 16309199059) (lf 3522847) (lf 16107044965))) (node (node (lf 112709673787531) (lf 133603213615283) (lf 106390194929471084095471648) (lf 3441003)) (node (lf 10256524826167014998022) (lf 851282596235411612) (lf 129758144512170) (lf 13825064984)) (node (lf 18144022470681) (lf 120410416439435) (lf 1693423836756607080) (lf 123157516910646)) (node (lf 15637749897) (lf 16443416787) (lf 3277107) (lf 15637749897)))) (node (node (node (lf 1204363) (lf 90673421238059478307651596) (lf 53332287234073) (lf 3522881)) (node (lf 113809185431687) (lf 170427993702438) (lf 57731273482279) (lf 3277173)) (node (lf 50029859659787) (lf 1745101) (lf 62129722695761) (lf 131951865233436)) (node (lf 123705863954577) (lf 52232104534087) (lf 8658034785) (lf 15435874371))) (node (node (lf 13355901063) (lf 166029074677774) (lf 50033349713947) (lf 3277139)) (node (lf 3422740499) (lf 33539064487979) (lf 66527500755017) (lf 3441023)) (node (lf 120409073868939) (lf 1035941177416278150) (lf 1666395641519685682) (lf 136350046027806)) (node (lf 1482921) (lf 62128917192781) (lf 3547567) (lf 128657491050586))) (node (node (lf 13624254603) (lf 1466419) (lf 12839352759550854397980) (lf 3342691)) (node (lf 46731190542357) (lf 1548349) (lf 1080992019110232232) (lf 126453501706256)) (node (lf 17044242358287) (lf 58829979639883) (lf 16712114419) (lf 15704342563)) (node (lf 1384489) (lf 14698569875) (lf 3309861) (lf 131956831289446))) (node (node (lf 918828892453707914) (lf 6863008549520194945170) (lf 1843360) (lf 3178861)) (node (lf 10671546503) (lf 12483739806) (lf 62129722712141) (lf 15435874328)) (node (lf 2214846489) (lf 981897982156300426) (lf 136905641238713) (lf 131953610063926)) (node (lf 7181017131) (lf 1098997070630109332) (lf 3424567) (lf 7181017131)))) (node (node (node (lf 1105927) (lf 12685025453) (lf 15101272265) (lf 3227973)) (node (lf 711647915559436422) (lf 101717107957911) (lf 1612345848116068390) (lf 3375481)) (node (lf 87421711769747) (lf 56630151012359) (lf 13577380161132188991536) (lf 10940039198)) (node (lf 319523) (lf 12322848423038629232654) (lf 1056865) (lf 16643981379))) (node (node (lf 22541666230281) (lf 401449) (lf 12765570287405265141786) (lf 3473755)) (node (lf 10403094675) (lf 1414163272303001642) (lf 108807456308923179341512744) (lf 9663873040)) (node (lf 51131384569877) (lf 7047028807) (lf 134706483585203) (lf 12483584058)) (node (lf 3691323431) (lf 101553901283135817486237712) (lf 3211543) (lf 15033213024))) (node (node (lf 11476885643) (lf 63225475784723) (lf 6376087631) (lf 3457383)) (node (lf 1237015) (lf 4094074909) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 10805829787) (lf 99740291179273090748661770) (lf 16443662517) (lf 16241279011)) (node (lf 11879653543) (lf 1744981) (lf 3309867) (lf 133056611369066))) (node (node (lf 5301739535) (lf 4094074931) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 10330573015638421454868) (lf 1441222253529661472) (lf 16175177963) (lf 16643981336)) (node (lf 6509830175) (lf 5436448843) (lf 136905573990584) (lf 113262180548666)) (node (lf 7181000715) (lf 14161600663) (lf 3391803) (lf 7181000715)))) (node (node (node (lf 4764917767) (lf 15906218125) (lf 136904298930377) (lf 3211591)) (node (lf 6493974569610265067656) (lf 12282388631) (lf 127558852821190) (lf 3473785)) (node (lf 120407060603027) (lf 127007486189767) (lf 16175169768) (lf 113260301500446)) (node (lf 1368227) (lf 13893189774) (lf 3260675) (lf 126457662455886))) (node (node (lf 109962438189190) (lf 7583703057) (lf 14698561690) (lf 3318163)) (node (lf 12013723795) (lf 12685107379) (lf 132506789404873) (lf 10939924496)) (node (lf 103914386186389) (lf 15638012103) (lf 134156727763122) (lf 13825761358)) (node (lf 6912663591) (lf 63228026183699) (lf 3408159) (lf 133055940280416))) (node (node (lf 15944059559947) (lf 63225878437907) (lf 53332555800657) (lf 3211625)) (node (lf 30238650343447) (lf 12685107373) (lf 130307900334283) (lf 1335320)) (node (lf 10671579279) (lf 113813212455051) (lf 1117027414004367540) (lf 102266795671606)) (node (lf 11879653513) (lf 6241853525) (lf 3440943) (lf 136355683172466))) (node (node (lf 2080497671) (lf 12685058227) (lf 128658297348258) (lf 3457393)) (node (lf 32437673631771) (lf 680003) (lf 15906726061) (lf 100066027552796)) (node (lf 2214830097) (lf 7315529805) (lf 16376496316) (lf 126456320278586)) (node (lf 837764100167843978) (lf 118761350283414) (lf 3277117) (lf 837764100167843978))))) (node (node (node (node (lf 1138823) (lf 7315234859) (lf 53332287332377) (lf 3440961)) (node (lf 87420906365067) (lf 16443220149) (lf 893029) (lf 3424627)) (node (lf 32437673615379) (lf 11953940565911115726914) (lf 15906480301) (lf 10469810204)) (node (lf 6509830161) (lf 129756131049612) (lf 1056863) (lf 13825065027))) (node (node (lf 11208351879) (lf 166029477363750) (lf 51133398278171) (lf 3490127)) (node (lf 792721505079361672) (lf 101717040857256) (lf 1908841) (lf 3359103)) (node (lf 120407194820747) (lf 13893165191) (lf 1990771) (lf 128653464518686)) (node (lf 10773348927599370633250) (lf 62128917192783) (lf 3449251) (lf 123159932829786))) (node (node (lf 5033385995) (lf 132503030800529) (lf 53332555816989) (lf 3539297)) (node (lf 7748434236364146507923) (lf 12550824091) (lf 136905372803241) (lf 119856431841296)) (node (lf 846764701413179532) (lf 1663051) (lf 66528306159669) (lf 1335397)) (node (lf 127005875298439) (lf 14295916691) (lf 3178789) (lf 16241279077))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 106390194929471083827036192) (lf 3457387)) (node (lf 10256632912558071889926) (lf 1532087) (lf 129758144315562) (lf 14630469656)) (node (lf 2214846493) (lf 129206509461643) (lf 1693423836756607064) (lf 12214640694)) (node (lf 8560118009301034123400) (lf 14295916693) (lf 3309875) (lf 8560118009301034123400)))) (node (node (node (lf 1335435) (lf 11879686315) (lf 66526963769369) (lf 3547567)) (node (lf 113810124972175) (lf 170427993702422) (lf 56631493189671) (lf 3309941)) (node (lf 50031738740763) (lf 14228750536) (lf 62129722695729) (lf 133051376877596)) (node (lf 123705863938193) (lf 12322848423588720623686) (lf 1056889) (lf 15704342595))) (node (node (lf 13356032135) (lf 1450033) (lf 12765570287955625001034) (lf 3293523)) (node (lf 5570224147) (lf 33539064487963) (lf 66527500754985) (lf 3473791)) (node (lf 6862900449933387776138) (lf 1646665) (lf 1666395090623021106) (lf 12214255651)) (node (lf 1482925) (lf 62128917192777) (lf 3383707) (lf 131956025983066))) (node (node (lf 10403045515) (lf 32439284441139) (lf 6510338139) (lf 3359079)) (node (lf 99516339626131) (lf 4094124085) (lf 1117020816129196200) (lf 128652524994576)) (node (lf 10551960966121102983190) (lf 50033081278475) (lf 136905641320661) (lf 15704809578)) (node (lf 3288670247) (lf 16309182611) (lf 3326245) (lf 133056342933606))) (node (node (lf 1171471) (lf 8929061901273753084066) (lf 15101264032) (lf 3244397)) (node (lf 12282224791) (lf 4094042145) (lf 62129722712109) (lf 15704342552)) (node (lf 53328528793625) (lf 1053955576194228362) (lf 136904835801273) (lf 133053121708086)) (node (lf 58827831877675) (lf 14564352199) (lf 3473719) (lf 58827831877675)))) (node (node (node (lf 1543626759) (lf 11879686285) (lf 16711950553) (lf 3293509)) (node (lf 927820697673220230) (lf 12416639143) (lf 1612345298024710182) (lf 3408249)) (node (lf 87421711769739) (lf 12027628456416746422278) (lf 13577380161132188794928) (lf 100066161770526)) (node (lf 352291) (lf 113813078204559) (lf 3162371) (lf 119860592590926))) (node (node (lf 40133852274697) (lf 7583703081) (lf 120410684874907) (lf 3490139)) (node (lf 12013707411) (lf 1414163272303001626) (lf 108807751456828358694338600) (lf 85771570872336)) (node (lf 85837127663781805736280084) (lf 5973352521) (lf 133605898215603) (lf 548899)) (node (lf 6912548903) (lf 1728595) (lf 3424537) (lf 126458870415456))) (node (node (lf 13624369291) (lf 32439284424723) (lf 6376087583) (lf 3506535)) (node (lf 17044108140563) (lf 4094009373) (lf 1630362445917470762) (lf 10469212184)) (node (lf 10805829783) (lf 99740291233316286277107722) (lf 16712114389) (lf 16241680498)) (node (lf 12416524455) (lf 5973385299) (lf 3391789) (lf 136355146301546))) (node (node (lf 2080497675) (lf 7852171315) (lf 106994141352965631956762658) (lf 3375473)) (node (lf 10330573015638421454856) (lf 175930450772000) (lf 132507057873101) (lf 86871887822876)) (node (lf 18143888220177) (lf 6241755211) (lf 136904768684216) (lf 119859250413626)) (node (lf 58827831861259) (lf 14497235142) (lf 3440955) (lf 58827831861259)))) (node (node (node (lf 4765048839) (lf 3288686631) (lf 1117015867454554312) (lf 3293515)) (node (lf 720655664502898824) (lf 12282290327) (lf 127558852821158) (lf 3539321)) (node (lf 102814874558603) (lf 113812943986823) (lf 132506990739632) (lf 119857371365406)) (node (lf 1400995) (lf 13893157006) (lf 3285391) (lf 128656685744206))) (node (node (lf 1138699) (lf 7583703085) (lf 14698496154) (lf 3375457)) (node (lf 14161207443) (lf 12685107371) (lf 132506789404841) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 1099011914909499570) (lf 14630469667)) (node (lf 6912532487) (lf 12470404363979179180050) (lf 3440927) (lf 136354475212896))) (node (node (lf 24740957921293) (lf 92487031301390908245950482) (lf 53332555735073) (lf 3342697)) (node (lf 30238247673863) (lf 12685107357) (lf 130307900334251) (lf 12214255640)) (node (lf 10671546511) (lf 129207314784459) (lf 2039929) (lf 12214362166)) (node (lf 15637815465) (lf 7852466261) (lf 3457327) (lf 15637815465))) (node (node (lf 43432789794823) (lf 16443154611) (lf 133056343859362) (lf 3482023)) (node (lf 50029859676187) (lf 811075) (lf 130307900154029) (lf 102265050841116)) (node (lf 6509830173) (lf 7315628109) (lf 1999036) (lf 128655343566906)) (node (lf 1053944578930204834) (lf 14497136790) (lf 3326269) (lf 1053944578930204834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe3a3efc3cb07ed 0x12423f0c3a708a2 0x124a3f1c2f905fe 0x193a3f2c1950336) (w 0x1aa42dd464f8d52 0x53c3f3c6030b77 0x177634d85dc8fd3 0x12a43df47eb8ca6)) (q (w 0x103c37647ed8f6e 0x1fc635486028fdf 0x18323f9c10f029d 0x1fbc3db460d8b5a) (w 0x16ac30547ef8fa2 0x1a623fac5c305ee 0x1fe630387f78d36 0x1fee34c869b0cf5))) (q (q (w 0x1de23fec24305ed 0x11ec24e47ff821e 0x200e35485d89003 0x119c34c869b0c81) (w 0x5d422984668c83 0x201625485628d33 0x1622403c5bb0c7d 0x1a522d7c5af0d4e)) (q (w 0x1aa435348098d52 0x20362c4863f1017 0x193c34a480f88ce 0x12a440284911023) (w 0x17ce35485f29027 0x125c40ac5a90ca9 0x202e4058694902f 0x1fc42ec48198b12)))) (q (q (q (w 0x17a240dc2f70bb3 0xd8c21c48099012 0x207e0ec84d0903b 0x1712410c025073d) (w 0x1a4c33748238b5a 0x13c618384f10c2a 0x19da412c1bd044d 0x8ec17b48279006)) (q (w 0x1ebc223870c9053 0x1ac635885889057 0x17142c485ad0d65 0x177c33f85c08b8b) (w 0x206e40d8226905b 0x542417c2d30e19 0x20ce0ba8831821e 0x1c7a41ac04f087d))) (q (q (w 0x1c8241bc44f08a6 0x20e641b87a708ae 0x1c6441dc1f30451 0x20fe30182f6907b) (w 0x21060d0826b0025 0x97c2e386a10bc5 0x12cc28a45e3834e 0x20b40a84237846e)) (q (w 0x5bc06e81529087 0x211e13d826c908b 0x212610882130af9 0x1472425c5f30c05) (w 0x153429e484d89ea 0x214627a84e2909f 0x182c321c6450c85 0x189633f862490a7))))) (q (q (q (q (w 0x1ba242ac5950e41 0x191431348578b2a 0x169e2d385ec8c4f 0x17d242cc80708c9) (w 0x16543bc45f58d4a 0x21762ca87a690b7 0x4a3a0c7410025 0x1cd4009485f8e8a)) (q (w 0x218608a81170e6b 0x173c18385a50c31 0x2196192839890c7 0x10fa356c6ad0b11) (w 0x214c17a486786b2 0x1d04048879690a7 0x21ae2d485de90d3 0x1e62436c6090456))) (q (q (w 0x17a2437c85f0122 0x202414845e98d52 0x21ce3fc856690e3 0xa4443ac5e90c05) (w 0x21e62d385be90ef 0x1aba398c7310025 0x177e2c485df0cfe 0x16b42f0487b8456)) (q (w 0x16ae2d585c28bc3 0x172c130859f0bc9 0x167e308830684c3 0x16960d385a50b9d) (w 0x10f22e1c365087d 0x15342ba45cf817e 0x21f61e683fa8bcb 0x17aa43fc5010a39)))) (q (q (q (w 0x153429d48818bea 0x221623d84e49107 0x18fc311c6a90c45 0x22263528630910f) (w 0x15c2445c58f0e59 0x18942e0488d8a9a 0x22462808520911f 0x224e2ca858f0f7d)) (q (w 0x2522eec5dd0bd9 0x2561cf839900a6 0x1a9a2f6c3650871 0x1a9e2c482f50fe2) (w 0x1fc63be82d30e11 0x225638782d30f05 0x225e39684570f65 0x226639684590f49))) (q (q (w 0x4a3fac7f502a5 0x114c392473d8e7a 0x11cc393489b8f6e 0x11cc3dc489d8e56) (w 0x227422987bd113f 0x1d1422987149143 0x1c1407f87a68e8b 0x7540ec85229147)) (q (w 0x229e2e28152914b 0x19f2454c3410a45 0x139c24048ab8b52 0x86c27348ad80ae) (w 0x1aa433048af8422 0x22c6194839e8cc3 0xbda459c23905ed 0x22d62c3823910da)))))) (q (q (q (q (q (w 0x1a1a413c8270a29 0x1aa434148b78d36 0x1aa60ed82488d07 0x23c0de88b50d8d) (w 0x1bc228844f0f2e 0x22ee0de88b49173 0x17aa45ec3c3061d 0x15a245fc6850d4a)) (q (w 0x212c15b48c18d2a 0x11543d348c385e6 0x1a842cb48c58f32 0x69c00285c7118f) (w 0x232e0f681f51193 0x159a466c5450acd 0x1a9434248cf881e 0x234e0f9822c91a3))) (q (q (w 0x1a1634286a50ca1 0x235611485d905e9 0x165e2cc85970009 0x217a2ccc02d073d) (w 0x20242b448d7824a 0x1a942ed48098522 0x236e42582b891b3 0x1e120e5c19d0395)) (q (w 0x11443d148dd83e6 0x11443b048df8f7a 0x4a421e48e18eca 0x113c228879691c7) (w 0xc441fc48c5918a 0x16b62d685fa91cb 0x17ba23fc1a308fd 0x15c27445fb8b52)))) (q (q (q (w 0x12a446048e780aa 0x23a625485689183 0x1822475c4f509c9 0x114c38e45a98b52) (w 0x116439048ed88a2 0xd8c476c8ed0f32 0x150c2bd48ef9072 0x161c16988c291e3)) (q (w 0x16a62d4867c9187 0xb342bf467d85ee 0xa3247ac54311e7 0x13d42bd48819102) (w 0x230e12c88c291ef 0x23e636c84530dd1 0x23ee3b284530e2d 0x8a247ec2590a5d))) (q (q (w 0x1d140094827904e 0x23fe1f4855c8e8b 0x24061798875051d 0x240e29484eb11e1) (w 0x10f2482c5430afd 0x114c39349078256 0x19fc33349098f72 0x15ea486c5f91217)) (q (w 0x1952487c581050e 0x125c14685fb8bf6 0x244612c82b68cab 0xae2489c1f309b1) (w 0x1a943314915921a 0x246626d85eb122f 0x246e42f84510e79 0x243615c890d09ad))))) (q (q (q (q (w 0x160248ec47309b5 0x199248fc2cd09d6 0x1354343c6870d36 0x16b415a49218a52) (w 0x249625e851c9247 0x21a2331c8d90cc5 0xe24049886f089e 0x6f41464869918a)) (q (w 0x1ddc227877891b3 0x24a6275851c924f 0x24ae3db844f0f55 0x24b63dc844f0f59) (w 0x24be3db84510f39 0x1ff2498c4a70ad1 0x155c2bf47fd8b0e 0x8ec11c86d09267))) (q (q (w 0x24de2c388e8926b 0xfec18d8411061d 0xcec19649398802 0x24f620083fb1277) (w 0x105449fc31b07fd 0x250e1e584409283 0x1252329c69b0ca5 0xe723f5c2270fd6)) (q (w 0xbc2004945809e 0xc6c1cc49478056 0x252e19d83fa9293 0x147429081df099d) (w 0x104420a830e929b 0x254610a82e4929f 0x11b24a9c3270801 0x177411349558316)))) (q (q (q (w 0x107620e830e8bbb 0xaa24abc33b061d 0x56423642a98356 0x256e0ab846e92b3) (w 0x15c24aec90309a9 0x9ec153495f8a86 0x15d40f184cc92c3 0x242c26c44cd8ae2)) (q (w 0x1b7636e801292c7 0xc1c00288c70c21 0x32401b80330c23 0x5dc07a80f7019a) (w 0x93c12b88c88067 0x1e9422a87b2806f 0x1d8c22a8760819b 0x1b9422a86e681ef))) (q (q (w 0x2596238853a918f 0x1492431c863034d 0xfa42bd4525845e 0x6f42ee829292cf) (w 0xa4e3dd87650476 0x17763cf84510f71 0x119a429c85308c5 0x15c1d049698766)) (q (w 0xfea4b5c09102c2 0xd7c21f496d8796 0x25c61b1839892df 0x25ce2b881e30ae9) (w 0xbda4a5c94b0801 0x69a43ac28f10ea 0xf2c21c426184c2 0x304161812e92eb))))))) (q (q (q (q (q (q (w 0x99e133854092ef 0x159a4bcc6a50b79 0x118a405c5891016 0x2224355497b901a) (w 0x25fe2c4842f12fb 0xd3e1a4834f0c21 0x15ea308c47b0a71 0xdba4c0c57f0436)) (q (w 0x260e21e843900ae 0x2616147887902a5 0x21ce2c7887305e5 0x261e26d82b30a5d) (w 0x262625385430ac5 0xcfe011833f0079 0x12ec29141e183c2 0x18c64bc86309317))) (q (q (w 0x148a357c6af0b11 0x26361178979894e 0x10724c7c2f70ad2 0x3fc219441d8836) (w 0x19143584991869a 0x19fc31a49938c6e 0xd3426d842f0cce 0x54440384668c6b)) (q (w 0x15a2333c0730752 0x1906254840f0c82 0x201e18783c306d9 0x29c05180210079) (w 0x265619284008043 0x265e1cf80270129 0x18824a2c0571289 0x141aa85a30c02)))) (q (q (q (w 0x266627d84e286ab 0x23c1cf499b86b6 0x119c443838e933b 0x26861d38512933f) (w 0x268e0e184bf093d 0x1fca4d2c3a508cd 0x1aac2c449a78b8a 0x186630c83068d57)) (q (w 0x53a4d4c29d07f5 0x16b435945c58b8a 0x26b62c482bb1357 0x1acc2f8c60f0be1) (w 0xfea307c589051e 0x25ea016c3f7005a 0xa41cc49af830a 0x941d049b1873a))) (q (q (w 0x11b24d9c953064e 0xcb41fb49b582c6 0xa942bb49b7805a 0x26ee1d385169373) (w 0xc3a4dec41708d1 0x12a424849bf89f6 0x127c0eb85769383 0x70c24f49c38986)) (q (w 0x98c29d49c58986 0x185418349c78aa2 0x272619484a48c2b 0x207e24e881f0949) (w 0x15ea4e5c4bb0ae1 0xd1c27349cd8a9a 0xd7c21c49cf83d2 0x274e08782ba93a3))))) (q (q (q (q (w 0xfda4eac10f0865 0xc1a4ebc311083e 0x20642b446178c2e 0x18de32286369033) (w 0x10f2322c9ab0b11 0x191415b49ab82b6 0x138c02c836c8c8b 0x154c2bd49d989ca)) (q (w 0x16244be843093b7 0xb0410881fc92fb 0x277619283f68583 0x11f24efc4bb0a39) (w 0x684138447d8346 0x7260ce81c884e3 0x7f2240c1a30901 0x67c0ff41fd833e))) (q (q (w 0x9be0d0826e83ff 0x211a136c1a104d9 0x21a441c48478342 0xb060d082c090d3) (w 0x12d2402c58b1009 0x12242a444b5890a 0x1a662ca86988a93 0xd5a18cc2f90631)) (q (w 0xbec1a9435785f6 0x7e60cb81f886a7 0x12e225bc485096d 0x12242a544b9890a) (w 0x97e0cc825e8a97 0xefa279c48709e5 0xbf41e043bf85fa 0x7060ca81c08783)))) (q (q (q (w 0x11da18bc2f9062d 0x66c23a44778336 0x11e60cd847888eb 0x233a422c4531089) (w 0x115c3f948cf8b1a 0x8de2c582368fe7 0x25a2409c58b1025 0x114c41949698b22)) (q (w 0x178e0cc85e29067 0x22b21aac2fb06a9 0x22e441b48ad8346 0x22e60cb88ca906f) (w 0x214a1a7c2fb069d 0x11444cf48538b2a 0x199e22c86669197 0x12320c58d0c81))) (q (q (w 0x168c00245a18b42 0x166e2cd80048b47 0x69a002c59d0009 0x17240d3459d8b8e) (w 0x17262e581a68b8f 0x74a0d3c5cd034d 0x175c10641d38ba6 0xc1e3098306841b)) (q (w 0x16e22c4c6b30b11 0x1a9410645b98d4a 0x16de34d85b6841b 0x19220e9c67f03a5) (w 0x1a8430d45cb8d42 0x16ce35085b28b9b 0x171a2cdc6a30b35 0x1a8c18345c78d46)))))) (q (q (q (q (q (w 0x174e3498614860f 0x1722002c6750009 0x18f430f45c98cea 0x184e31e862e8baf) (w 0x185a2d0c63d0b41 0x18042ff46158c7a 0x168e30085a28bff 0x4a0cec19d0025)) (q (w 0x68c00941a98352 0x64e0c980128347 0x4a0cfc19f0025 0x1ce400941a18342) (w 0x185e3a380128c03 0x4a30dc7150025 0x1d5c009461f8e96 0x18f63a980128c5f))) (q (q (w 0x4a324c6fb0025 0x1d3c00946758eb6 0x4e35e80128cff 0x6c2005c00b0361) (w 0x440d8400f801e 0x6c617f84768023 0x11e223ac2ff08e9 0x120c0d8447785fe)) (q (w 0x11d624184748363 0x22b223bc48308ed 0x5cc333447980aa 0x199e188839882e7) (w 0x68214ac295108d 0xbca349c00f0016 0xb4c179469b91e6 0x1a8e280857a8d43)))) (q (q (q (w 0x218a352c5011299 0x180a359c4ad095e 0xd8421f46bd8b5e 0x1c562f8828e8df7) (w 0x1ce629d83e50a81 0x1d1e1ca888f02a1 0xdc23a5c2430a2d 0xe7c1cc874f80a6)) (q (w 0x15fc10d85088ea7 0x1af417b45098af6 0x1d6e2d1864c8eaf 0x63c23648638362) (w 0x267e0e885a4915b 0x278617b87f90ad1 0x148428e822f094e 0x279606a816093c7))) (q (q (w 0x13524b2c24d12c9 0x85412449e7922e 0x14742908581097e 0xb3443949e98a02) (w 0x15ec2c088738a86 0x27b621c89eb8702 0x10024f7c3cf0801 0x12ec43f49f18656)) (q (w 0xd3e1de834e90ff 0x15fa4f9c6bd05e5 0x150c29449f585be 0x276627a89d893ef) (w 0x27e62e3865d0969 0x15d24fdc481103d 0x155c28449fd8532 0x27fe07c843e8a13))))) (q (q (q (q (w 0x10e2500c5570af5 0xedc1fd4a03868e 0xbdc2d48518940b 0x281e14385808b53) (w 0x18ca143c2870ab9 0x2d40694633916e 0x1002504c147028a 0xa1c2c04a0b8052)) (q (w 0x81c27942878af6 0x5fc429420789aa 0x25fe1a6897e90a7 0x107a506c4710a5d) (w 0x16943394a0f861a 0x15ec1f482869423 0x28560c282f29427 0xffc1fb80bf07a5))) (q (q (w 0xc8425e849c942f 0xc2c1908a169433 0x287618582869437 0x147250fc3210939) (w 0x71c2524a21867a 0x11ec2714a238656 0x289e1e28538944b 0x289a0e1c1c30945)) (q (w 0x155429d4a278aa6 0x260a515c2631453 0x10fa516c4f50a02 0x28c60908a2f86d2) (w 0x18e62e986390899 0x14ac29480b3077d 0x13dc1af84e28167 0x28ce1c1809e877f)))) (q (q (q (w 0x107a4f8c0f113e1 0x10041f48a358676 0x135251bc0eb0a7a 0x128a51cc37f06ee) (w 0xc8425e894b053e 0x28f610881fc9477 0x28fe21f805509d1 0xcf424f4a4186d2)) (q (w 0xb4c4294a43894a 0x291619583fe90a7 0x283a523c323061d 0x28841fb4a0f8612) (w 0x292e1a0884c9493 0x14ea524c4f51492 0x6c2526c55504ca 0x35450241b18b96))) (q (q (w 0x293e1a3843e8b97 0xa1a237ca4b08dd 0x23d41794a518a02 0x294e2c4860d1016) (w 0x119252ac0ed1489 0xbc0e4480d901a 0xedc1a3895c805f 0x12724aec43d087e)) (q (w 0xffa017c49f005e 0xba52bc3210832 0x127c4e18577052e 0x29661af830e852f) (w 0x138a52dc4f70a39 0x13141874a5d89ee 0x1064209830e94bf 0x13fc02a81fc94c3)))))))) (q (q (q (q (q (q (q (w 0x127227fc4e309d2 0x130450f4a638982 0x29960788a44943f 0x22be27e88af0b01) (w 0xa5a533c11d0879 0xa6c0e44a698976 0xffc250802b03ae 0x156415185728537)) (q (w 0xc8414d85768943 0x26661af89988537 0x29ae2ac82db0afd 0x29b635688b70a51) (w 0x29be27e82e30b01 0x15da538c4c31371 0x29ce263851f03b6 0xee41a74a7589ea))) (q (q (w 0x29de46886aa869f 0x298453cc4fb0af5 0xf442a04a7b8ad6 0x29fe275857c94fb) (w 0x10e2540c0dd029d 0xf2c5308a838702 0x19c04e4a85939a 0xc3c28089cc813b)) (q (w 0xd1c3334a878792 0x2a26192849c8ccf 0xc3a545c3e31039 0x84c0fe4a8d86b6) (w 0xc9c41083fe951f 0x2a4e2ab84cc9523 0xc2c5494a95861e 0x14bc13b854a9527)))) (q (q (q (w 0x14241874a978a52 0x2806500830e8a13 0x2a6618784fb050d 0x2a6e185831b142d) (w 0x13a4028c0510739 0xd6c52e4a9d86ce 0x1876183861c94bb 0x2a7e11f82410b49)) (q (w 0x2a8625781b90925 0x722551c3470739 0x129c2514aa5804e 0x2aa61b3839c954f) (w 0x2aae1e780eb07f5 0x1472556c35b0739 0x2abe25d88650702 0xe62558c3ef0731))) (q (q (w 0xf3c1fd4ab386b6 0x292c4b3830e956b 0x76c2914a4b89ea 0x148410a857c956f) (w 0x21943a7839e9573 0xc6c3a9474f864a 0x2af630a868e9577 0x128a4e4c1c71391)) (q (w 0xf445334abf838e 0x71c19484a294cf 0x2b0e1f183d29583 0xc941ff80bf13b9) (w 0x30c05d8994958b 0x12741a0881e958f 0x2b2e16682f49593 0x298a528c30d14a1))))) (q (q (q (q (w 0x7540e44a63863a 0x2af655e8a96959b 0x2b3e26182a50ae5 0xbda565cacb0b01) (w 0x180c23385690a22 0x1ab42d786430fee 0xc7c1cf4ad18d62 0x2b5608a816095a7)) (q (w 0x15d2460c5af1181 0x15642bf4ad78ab2 0x2b6e2b5857a95b3 0x15fa56ec0dd1309) (w 0x16b415c4adf8aaa 0x2b8e2f8829095c3 0x140456dcadb0a39 0xc3c1f1898295cb))) (q (q (w 0x2ba62b5851c95cf 0x207a575c1050861 0x2fc0ce4aed88f6 0xc9c1ff4aef8056) (w 0x1dc420786de95e3 0x2bd60c086de95e7 0xf3420083970881 0x2be60bd86de95ef)) (q (w 0x254c19384370741 0x2bf6193839e95f7 0x8a257fc34d0ec5 0x42c2d145d98bb2) (w 0x8d42ce4b01820e 0xdf42794b038462 0x2c1e16782f2960b 0x2c261188235034d)))) (q (q (q (w 0xcfc0f081e50aed 0x44007873083c3 0x2b360138acc9617 0x14e2585c00b1615) (w 0x11ec586c3e907c6 0x2c4613e857e961f 0x10e2589c4990a39 0x15fa58ac43f0186)) (q (w 0xe041b64b1785c2 0x16543584b1989ca 0x28c0ee833e9637 0x12a44f04b1d813e) (w 0x204424a49e18476 0x51a408c4a90ad2 0x8205ac145016a 0x29e05381e5068a))) (q (q (w 0x2c7e10a82190b01 0x2c8604680890e61 0x1482591c341061d 0x115c0a84b25842a) (w 0x207423e4b2781fe 0x3e40bd88c29653 0xc9c41089529657 0x2cac37b811d0e8a)) (q (w 0x23b447c843706ca 0xa42595c4531072 0x2cbe2f88b2d837a 0x284c27584d50cd6) (w 0x241c3a2895301aa 0x149c2398b2b0e32 0x242421b8365068e 0x23b41ac8a6111de)))))) (q (q (q (q (q (w 0x1c52595c4531072 0x233c4a9869f01aa 0x93406085430e8a 0x2cac39585410a72) (w 0xd94477848b08fa 0x23e4530872d086e 0x114c41c88ed06b2 0xc9441087448e2b)) (q (w 0x1c543928995158e 0x20e44768365086e 0x2194476471588a6 0x233e4d888ec9043) (w 0x2cae18783c30871 0x10ec598c0bb0e89 0x2cd621c88389667 0x19942bf88b713ed))) (q (q (w 0x7cc48684d7059a 0x4b41c3871909d6 0xe724fbc3b701f2 0xe6a59bc8ed0112) (w 0x2cd259cc327011a 0x1d1259ac839079a 0x23b459c8b35166e 0xc9c046839e966b)) (q (w 0x1b40c88b1c966f 0xfa42bf894d0436 0x2ec08e83fb14c2 0xc6c1878325079a) (w 0x2cdc3a28359073e 0x23b441c8b3506ca 0x2cdc3a283cd087a 0x20e44768b3506ca)))) (q (q (q (w 0x100405d843c9673 0x1d141e68b39072e 0x20e459a8365166e 0x1c5421e4b3991da) (w 0x20e459a83f70e42 0x3ac07887449677 0x2cf459d88fa967b 0x20e459a83650802)) (q (w 0x257259dc8ed0636 0x23ea59fc91711a2 0x2cdc3a24b41967a 0x20e41b28b3b079a) (w 0x2d0259dcb3511da 0xd941fb84010e2a 0x136a5a0c8ed1072 0x1244328891703e6))) (q (q (w 0x11f451388a10952 0x1c925a1c9090916 0x104c3968b43064a 0x2ec48383fb0e32) (w 0x2d0418883270e8a 0x2cec18783c3087a 0xd6447783470e42 0x23b441c8b3506ca)) (q (w 0x2cca59acb390e52 0x26ce41c88ed1366 0xd941d0804f0875 0x1a1634285288877) (w 0x23b41938a9d0e89 0xf341e5847f12e2 0x2cce41c88ed103a 0x233c41ac8350e89))))) (q (q (q (q (w 0x20e41e688ed0742 0x14a445f8290919f 0x27da45fc5710a86 0x1cac484843f0096) (w 0x122c59983cb1142 0xc3c1e683270e8a 0xf0c47688cf0636 0x13ac56548cf9072)) (q (w 0x161c1d9823d0a2e 0x10644c7872c93ef 0x27dc3948a910806 0x2cfc30286970cf2) (w 0xc3c3a288f90306 0x233c1ac8365086e 0xf2c1e1872b1142 0x1c844768587079a))) (q (q (w 0x242441c8b350d72 0xfea33cc48b1666 0x2d0438a83271662 0x23b42f68439087a) (w 0x9404a46979072 0x1c5618d894b073e 0x1bdc27582d31219 0x1c6408e896703e6)) (q (w 0xb9c3a288a107f6 0x23ec1938a27167a 0x1a5c07c8b41061e 0x10e421e835906ca) (w 0x2cd439088ed0e2a 0x2ccc23e89091072 0x23ea33cc6790916 0x265421d8b3d0d2e)))) (q (q (q (w 0x19e439283250e42 0x2b2234bc83911da 0x1204530830f1432 0x1c9419288ef06b2) (w 0xf0c1e588ed0cf2 0x19e439288211072 0x219439247158d2e 0x290a410c8ed0cf2)) (q (w 0xd94240830f15de 0xffc41088ef06b2 0x1a5c1e583c30e2a 0x19e439283251072) (w 0x2bbc1ff467991da 0x6cc404469787ee 0x1c5624e84a5094e 0x17a425186951261))) (q (q (w 0x2f40d0828f128e 0x1c54240853d049a 0x161c1f484130f7e 0x23ec20180d5103a) (w 0xc944ee843b167a 0x265441c867908a6 0x6cc438471591da 0xd043df84a30ace)) (q (w 0xd642a1830f14c2 0x3542c389430a7a 0x2b1c59e88fb0806 0xe7c0128745017a) (w 0xc944ee843b0e2a 0x265441c867908a6 0xd644d9480991da 0x120424e8341061e))))))) (q (q (q (q (q (q (w 0x207421d87151012 0x23b4192899513ba 0x26cc20047159072 0x202647688390876) (w 0x129c2b48b2f0d3d 0x1efc201889b0b0e 0x1eea34fc67908a6 0x135449b84eb0a3a)) (q (w 0x17bc2f4890b0d2a 0x226c450869f165a 0x100c40e89090e2a 0x29843df834701aa) (w 0x100421d8b3d11f6 0x20e4476880906b2 0x1a7e33c845307ee 0xe7c05e80250341))) (q (q (w 0x11f421d869f0a82 0x20e4476881d0802 0xd6421c443b8e2a 0x202641c88ed0d3f) (w 0x1d12410c7151665 0x1ce41fd80bd0bda 0xc3c410847d161a 0xc9c38a88391012)) (q (w 0x2026476843b0636 0x17ee14885fb092d 0x7cc169891509b5 0x1de407c811d0e0a) (w 0x10e4483843d068e 0x242433c84531072 0x1c5444d88091142 0x23b421d83270e8a)))) (q (q (q (w 0x208647688390bda 0x11041fd80551661 0x20844778a8b09d2 0x23b421d83271072) (w 0x1c5638a880908fe 0xc6c38a869f061d 0x10ee47688390876 0xe6234fc5e10451)) (q (w 0xfbc41c88ed086e 0x23bc21f44378876 0xd641cc47159072 0x20e44768ac914c2) (w 0x2026285843b07de 0x10dc41c85c311d9 0x1efc0b589e09043 0xe641ac8a6111f2))) (q (q (w 0x20843a2808d0d92 0x100c1e688ed0b0e 0x1204404889b07de 0x10ec1e5867908a6) (w 0xe7c21b87151072 0x10de21d83ef11da 0x263a38ac92909a9 0x19ac332860d0fee)) (q (w 0x29843df84030b0e 0x1d1459b86c902d6 0xd6447c83cd06ca 0x114c21b87bb11da) (w 0x1c5441c843b0cf2 0x28641a0889b1142 0xd644848481061e 0x1eec1e5834711de))))) (q (q (q (q (w 0x23b441c83c3086e 0xe6421d867908a6 0x10de21d88ed07de 0x23b454888350739) (w 0x10dc41c843b079a 0xd9454887448cf3 0xf3447684370cf2 0xbd221bc8390876)) (q (w 0x161c480443b91b6 0xbda38ac2d30cf3 0x3b442f474590ee 0x208605e81a09013) (w 0x14e441ac27f04d9 0xf3449e48398a82 0x21de1e5854090e3 0x226e12682590f7a))) (q (q (w 0xf2c29c827f0a81 0x81610288c89143 0xf2c450826d0a81 0x21d62c38874919f) (w 0x10dc09381251235 0x3a43a048db918a 0x7640e448ed81da 0xbda0e4c49d094a)) (q (w 0x14bc34588ef8c1a 0x8e412c81c908e2 0xf3c36387b1030e 0xe7c434808f0126) (w 0x10dc2c38995076e 0x1d8c46283250f4e 0x95c0dd85a091f3 0x2c1c14782911612)))) (q (q (q (w 0x19ac30685f105ee 0xd9c3d681f309b6 0xe842388185068e 0x57c0e486e7007e) (w 0x23e406a80ed11da 0xbac17487630eee 0x231421b8587064a 0x1e2439f87a90f4e)) (q (w 0x1b1c0c388ba91f3 0x1d8c1cf806f011e 0x12bc46448fb85d6 0x7c400b80ad049e) (w 0xa44146849503d6 0x17a432782270456 0x161c17b86031006 0x79405244af837a))) (q (q (w 0x133e29186c7099e 0x1ebc257822f0472 0x1ea42c387b31022 0x12be0de87890e7e) (w 0x1b1c1ce83831639 0x15043d848118472 0x125c126825908e2 0x180c2f4864f051a)) (q (w 0x12bc530881105ee 0xfbc3738185106e 0xba43bb85870806 0xc441758763037a) (w 0x11da257c8fb0636 0x5c05682590eb6 0xa3424b81f303e2 0x193c113822b0522)))))) (q (q (q (q (q (w 0xbdc30188030bd2 0x29223bc1bd0b0e 0x8bc11c86c703c2 0x1e2439f883708ee) (w 0x61437341e18622 0x8e426787ae8eb7 0x20dc23b822f0476 0xc443c4873f03c2)) (q (w 0x23ec257875b0636 0xbac17487630eee 0x24ac3d388c5086e 0x148c3dd41e191f2) (w 0x5f417a44af894e 0x60437444cf85a6 0x23c364806f116a 0x7842278437118a))) (q (q (w 0x1204559830e9023 0x128c1f183cf0682 0xc9456281c9132a 0x20440d981bd0f6e) (w 0x113c1758765118a 0x10dc074800903c2 0x20de0bc86e89023 0x1d0c3c588f988ee)) (q (w 0x87403649018622 0x14841ce80a30702 0x8ec11c87bb0d92 0x1c142008901045e) (w 0x2b1c08a80c31256 0x34074881102c2 0x1de41758765118a 0x784227843705d2)))) (q (q (q (w 0x2cdc4a2885e80db 0xffa10ec2390d92 0x2046193895307c6 0x45c18888f90e09) (w 0x1de43a1878b12d6 0x21a40b0821d05d2 0xbac3b288c500da 0x8760f0844f086e)) (q (w 0x25ac10e83250f6d 0x231421b8afd10be 0x1b443481e1089e 0x23e60c087fc843b) (w 0x240611c818108ed 0x1b241ce804d1639 0xc44192892b1202 0x1de43a1878b118a))) (q (q (w 0x3b442f886905d2 0x1d9410e86e900da 0x784227843705d6 0x23140368869073e) (w 0x78609388d680db 0x10fa10ec2eb086d 0x7cc3dc886986c6 0x2406166814291af)) (q (w 0x2e43de8259056a 0x136a484c06d07a2 0x1ee4252890d88e2 0x11041a38363072e) (w 0x180c26787051212 0x176c40185f5122e 0xba43bc88d70452 0x24c364886f0472))))) (q (q (q (q (w 0x10dc2c3806f011e 0x1edc0d9838900da 0x21be10e8765037a 0xca41b285cf10bd) (w 0x21bc0b0839f073a 0x6f43db806d086e 0x22c2437c21d0eca 0x1edc43781e10126)) (q (w 0x1d940368437037a 0x8ec257486f843a 0x20541138495045e 0x7cc15c85f910d6) (w 0xe7c1b183110f72 0xb4c07c886f1362 0x4a43bc81190e0a 0x78404988b10f6e))) (q (q (w 0x2792257c43700da 0x17a4115829100de 0xa2406945f99006 0x50c2bf80b907ce) (w 0xb341698705087a 0x12bc036858705e2 0xa242fc86028513 0x21bc10e8765086e)) (q (w 0xcfc1cf421d895e 0x148c04780a503ca 0x8ec11c87bb0d92 0x1de421b821d045e) (w 0x10f210ec43705d2 0x21c42f8289879a 0x23f219fc4370116 0x13a446f83b708e2)))) (q (q (q (w 0x201a220c9430882 0x291420084a30682 0x14c1af80970052 0x7a40f987b90882) (w 0x1edc40186830452 0xbdc45d81b30c06 0x23842c38181116a 0x1bc174877905d6)) (q (w 0x1b2411c843702be 0x87403686e9067e 0x7a427a8292867f 0x1ee41b484e30882) (w 0x11c40e4892f08e6 0xa3c2f588d10a5e 0xf2c1fa88df04b2 0x3541748779076e))) (q (q (w 0x238407680e91236 0x58421e843705d6 0x10dc10e806d067e 0x2c240f885a08527) (w 0x18342d682f10572 0x195432c8257049e 0x95e0de8587092e 0x11c444d8881056d)) (q (w 0xcac49781bd04ae 0x1ed43c584010622 0xcfe00a88e10e86 0x6f43db832b0949) (w 0x11c414684418366 0x17dc2d388b70a5e 0xf2c46f8259056e 0x1c14169833f076e))))))))) (q (q (q (q (q (q (q (q (w 0x3e408c88db02b6 0xba447087790526 0x874036843705d6 0x13a454784e282b7) (w 0xa4e0ae8436843b 0x24ba19fc3410945 0x201c1a084a31176 0x7cc2ee843f06be)) (q (w 0x2344482852c895f 0x8a446a85db059a 0xf2c46f8259095e 0xffc0c38239076e) (w 0x9c01486c50802 0x1b42c380070116 0x1dd417588e100de 0x114421b829305d2))) (q (q (w 0x14c21f44af82b6 0xa4c03683cd0e7a 0x10f4257815b08a2 0x21d2149c29300da) (w 0x57c14944af8472 0x3a436e4293886e 0x17e619284a48bef 0x4c0ce88bb0c3e)) (q (w 0x23c048806f0346 0x10da32ac4370126 0x24436e465982be 0x21be21b82930126) (w 0x21bc43ac12515ed 0x196421b829300da 0xa4c43a806c90df 0x1cc232cc659086e)))) (q (q (q (w 0x24c04882eb0caa 0x19640098183086e 0x244047809310de 0xa4e0ad84370526) (w 0x233c317817f1185 0x1cc439a86490346 0xcac12b892e8cab 0x233c20084710622)) (q (w 0x5446188df0796 0x1c040bf82d311c2 0x1e6c3c3873b0eea 0x56c228865515f6) (w 0x46407c82e905d6 0xa4c0368161024e 0xc4424b4257886e 0xd94093843e8cab))) (q (q (w 0xa4423989188cb3 0x1cd446781f30c5e 0x1cc40de81a305d2 0xd1c1b1861f0cfe) (w 0x6740d183a1094a 0xfd44d546598cb2 0x3b407780d50cb2 0x21be03081448cb3)) (q (w 0x12bc38082cd0d8a 0xc3a257c7150cf2 0xf2c21e46798642 0x12bc12c88df0e2b) (w 0x1b941748775030a 0x196439e88db11c2 0x95c06a80ef01da 0x56c228806d086e))))) (q (q (q (q (w 0x173c0b0415b8526 0x10dc149815b024a 0xc940e4406d80da 0x95e1b184e882b7) (w 0x6de0df81b71191 0x10da149c4730a51 0x10da257c06d02aa 0x11da2e7c06d02ae)) (q (w 0x187418b44778622 0x8ec3a2431785f2 0x19660ab806c8c3b 0x10fc1e683650e61) (w 0x1d8c175843d15fa 0x12bc1758765089e 0x23442964875886e 0x226e2f082269103))) (q (q (w 0x22d6374844f0dcd 0x2bf421e83cd0e69 0x10f41e5862e9187 0xa3412c828915fa) (w 0x58c17b86030bd2 0x96414648c39186 0xba42e188c291af 0x1ddc23b88fa9187)) (q (w 0x65c17487a70f12 0xbdc3018803044e 0x10dc03681630b0e 0xd40e94477837a) (w 0x16c42ce80850956 0x166c2cb81eb049e 0x113c3c587b50ef2 0xa340cb804108ee)))) (q (q (q (w 0x200c2f482270456 0x36406f86030c12 0x5242c3861d05ee 0xba41c4806d02c6) (w 0x22d421b823b037a 0x161c0de823b1186 0x10dc257887500da 0x187c0ce8a42806b)) (q (w 0xd641b28481061e 0xf2c1e183cd06c6 0x12bc57e843d087e 0x113c3b14085806a) (w 0xc941cf41d38eca 0xd4042892b08ef 0x2161f7839e806b 0x16c63dd844f0f5d))) (q (q (w 0x14840f9822f1035 0xe741ad8381125a 0x1b40b18587061e 0xba449380350b62) (w 0x74c23b892b037a 0x10dc042894b05d6 0x1ef422787b08c3b 0x964238853f1037)) (q (w 0x193c1468497049a 0x1a6a29fc1bd0bd2 0x18741f4853f0c06 0x161c04284010622) (w 0xbac0e9806d02c6 0x11dc49582e9124e 0x161c179453f886e 0x206a30ec06d02c6)))))) (q (q (q (q (q (w 0x180c2f4828d04b2 0xf141f288f30c3a 0x6f421b82e9124e 0x8bc25387ea8c3b) (w 0x24b4290851d03e6 0xc3c1ce835b0702 0xffc188831b0c3a 0x24ac0de853f07f6)) (q (w 0x74c174892708ee 0xd42d8843705d6 0xbfc24188c8806b 0x14fe19284a283a7) (w 0x10dc03681570069 0x21449f830e806b 0x173c433843d0786 0xffa01ac4af006a))) (q (q (w 0x24ba042c341067a 0x6cc0de8471093e 0x10fc46241578a5e 0x10dc01a806d02aa) (w 0x1a0c0ab828c895f 0x161c17b86030bd2 0x1de412c806d02c6 0x10dc17588e105d2)) (q (w 0xad447a852c82af 0x89c2ed85f511a2 0x12042ee844103e6 0xc3c1b0835f1236) (w 0xf0c1db8157010a 0x237c174877904b2 0x1b40aa843d0796 0x10dc17588e1118a)))) (q (q (q (w 0x110610f82b482af 0x180c2f485f3051a 0x1c142d8c2d305e6 0x55c11c86c90312) (w 0x58c2c3877904b2 0x237c17588e105d2 0x1b40aa843d0796 0x1c020abc8c5086e)) (q (w 0x8e436281890b62 0xd8439e45b182c6 0x129450c832b061e 0x23140d981bd125e) (w 0x1a0c2978471051a 0x9642d8883f0bd2 0x55c22887750f42 0xba40b18587095e))) (q (q (w 0xf0c1db82eb11c2 0x55421e83cb11be 0xd4462843700da 0x16c60b18828895f) (w 0xcac18786fb0e79 0x6f449784a51486 0x14bc238828d0366 0x16c430185e90d06)) (q (w 0x161c228877504b2 0xedc17588e105d2 0x10f41e588df0786 0x12bc462806d02aa) (w 0x10fa257c035086e 0x10dc0aa84af02ae 0x55e01a88c500da 0x55c257c1250511))))) (q (q (q (q (w 0x196401a88c5086e 0xa041534035886e 0x24ea0abc57512e6 0x16c620083fb0052) (w 0xa601380290949 0x8722e7c32107fd 0xc2455d4397872e 0x1776468852e8bb7)) (q (w 0x1b421b81590069 0x1b608c843e806b 0x127a21bc1bd0f6d 0x11a401a461d8976) (w 0x17c277820c8cb3 0x11a2106c2d703da 0x17c46442d7883a 0x32409b405d80ba))) (q (q (w 0x11cc295405f8202 0x13be262851c8203 0xb1427284fd0d25 0x15d44b9884704f6) (w 0x14ec15e857e8d37 0x2c8c2b947eb8a9a 0x31434d87eb108e 0x1a6e2a6853b0a72)) (q (w 0x1a4c27e82dd0af9 0x15d44b9884704f6 0x1fac586869a8fd7 0x14ec29c80c514f2) (w 0xe04274469b8a9a 0x8ec41347eb89ca 0x20c35c481b8b26 0x1c4362482780ea)))) (q (q (q (w 0x1462413c8270e3a 0x20c45345198756 0x10de21b876490eb 0x1dd438e80fd0e01) (w 0x1ca407e870c916b 0x8ec28a48c38f02 0x23262c889a0918b 0x18ba46dc9230b11)) (q (w 0x1cd246fc00f0016 0x1db2470c00f0016 0x4447048f58a42 0x2c007861a91c3) (w 0x11ec25248fb8022 0xea41d987a09213 0x1ecc20786e6922b 0x60c1d986409233))) (q (q (w 0x1de422386fe8307 0x248e27a851e9237 0xe3a019c0df0065 0xd341c84927869a) (w 0x24ae1e7893c9253 0x15f2496c3c7061d 0x11cc3b4492f8a9a 0xfec01680f29263)) (q (w 0x24fe20786d89277 0x14ea4a1cb0d08d1 0x14524a3c28304f6 0x25ae11d89678952) (w 0x268627a8a0711ed 0x2c924d5c4bb0a3d 0x140c2c049b38a06 0x27de02b812e93cb))))))) (q (q (q (q (q (q (w 0x281e2ac82db0af9 0x26ba545c8b70a5d 0x26be22d80350b2a 0x1b62547c4c7156d) (w 0x14045304abb830a 0x14aa57bc51d1597 0x131c57b4a7794ee 0x2bdc55b857695ef)) (q (w 0x29ac55bc8fb098e 0x96444e8a7695ef 0xa9424f87170e4a 0x29d42bb848103ae) (w 0x15343958543098e 0xd42ca8af70e32 0x25ca0ebc97308b6 0x11a4390489d8aae))) (q (q (w 0xa042bf41d783ae 0x13d42be4a778ab2 0x156453b857495ef 0x75e0eb88fb14ef) (w 0x27ca57dc6a30839 0xb8437b81790b2a 0xd436c857f059a 0x23ec2b58afb0e42)) (q (w 0x15ca0ebc1d7098e 0x2adc2ac857f0502 0xd3421941d783ae 0x2bee091843c956f) (w 0xcb2342c6850921 0x2c8e1e98a170012 0x15bc0f1834109a1 0x15be0f984d683c7)))) (q (q (q (w 0x2c9637b817b0db1 0x2cbe1a0833b1001 0x1602598c05903f9 0x13845988b338422) (w 0xf3c30d4b35858a 0x16459a85410656 0x289c1874b3588f6 0x11ec59a87eb0642)) (q (w 0x26fc23d8a26966b 0x26fe1908b35144a 0x23ec27e88491109 0x1a6c29d8263138a) (w 0xc3a424c47b0a9a 0x23ea442c4f7097a 0x1c0fd81c91456 0x200423d84a503b2))) (q (q (w 0x9940fe41fb937e 0x23ec132c5550a76 0x11ec25281d90426 0x2cd60fd89bf1002) (w 0x7ec23d81af04c9 0x84459a858083f7 0x12940ec81fb11f6 0x7ee4df880108f6)) (q (w 0x169420486910a91 0x8dc2b485650466 0x17a445586950a2a 0x1c4c36c828d0bde) (w 0x162c25281b30e46 0x14ec12682630e2e 0x1ca447d82730aaa 0x212427a84fd0e5a))))) (q (q (q (q (w 0x12940ec84a70a4e 0x139427589bf1002 0xffa0fdc47b03f6 0xd8c1ce4233853e) (w 0x6142ca8756846f 0x11cc40b86ae84c7 0x10261db854084cb 0x17be1fb833d136d)) (q (w 0x14e405e829d1069 0x1ce458683c507f6 0x7ee0fd872a902f 0x20d618483710739) (w 0x1d82424c1651501 0x139a4dfc76d074e 0x20c3b04a8183d2 0x186403b85a2966b))) (q (q (w 0x156e2ad830e9673 0xe1403482e50b01 0x2cee0c6846c870b 0x1a4a4eac45713a9) (w 0x11544c846938022 0x20c622b88309323 0x74a58dc4531635 0x162c4b541d38336)) (q (w 0x28562ca8a1492d7 0x231231ac4550c69 0x6540db48c58b22 0x1ace24286b2836f) (w 0x278a035c06b0709 0x163c4c743858b1e 0x278e20c8a9a931f 0x25fa414c5931051)))) (q (q (q (w 0x164c4f0497f88aa 0x2cf616986a693c3 0x4ba505c0251415 0x124a097c0070012) (w 0xcb41ff4b3f88e6 0x127c52184d09683 0x139459884e29687 0x1b241d587989663)) (q (w 0x3c0088674968b 0xd3426d4b478016 0x2d2e1f283fa9693 0x68a1a2c3450079) (w 0x2d36005800f0022 0x17f25a7c0110339 0x12a42b245fd8b92 0x324065805c96a3))) (q (q (w 0x14e202ec139026e 0xf2c01640c98796 0x4de06d85a28197 0x1ae209cca9f0c31) (w 0x9641474a9f847a 0xa8c1528b4c96a7 0x1ac4313839496ab 0x2d6607685f696af)) (q (w 0x2c00780110db9 0x3c005867e96b7 0x2c0cf4b5d8022 0x2c39e4b5f8022) (w 0x1d825b0c011001e 0x1c0a5b1c79d037a 0x5444188b6581fa 0x15bc343852a96cf)))))) (q (q (q (q (q (w 0x15ca343c25908e6 0x11cc3d54b698a9a 0x1e641a687a696d7 0x2d960878b6496db) (w 0x1daa5b7c0750f45 0x20325b8c75d03e6 0x111c3a04b738b1a 0x217a5bac64910be)) (q (w 0x2dde00780110016 0x1bda5bcc58d101d 0x1c725bdc105021e 0x1bb25bec45508ae) (w 0x2e060de8b7f81ba 0x24a63b589290ec1 0x20b6114882d1061 0x3c008800b0c3d))) (q (q (w 0x237e00888de9707 0x1f4244dc89b0b11 0x1d1a5c2c771037a 0x104102474788b2) (w 0xfea020c22b044e 0x19f44b542059042 0x150c4b2467d8476 0x194c2b2828d0926)) (q (w 0xbd24b2c7f70b4e 0x5b43744b878476 0x2e2e0b682f29713 0x1e625c6c5591125) (w 0x6f43e54b8f8106 0x2e46115883b0ed6 0x2e4e2c9858f0fb5 0xaa25cac0bd07f5)))) (q (q (q (w 0x1c40a842a9835e 0x102c4d24b97821e 0x8de0378236934b 0x241a5ccc06f073d) (w 0x23445843d187a2 0x2e760378aa29737 0x135a278c37f09e1 0x7540174b9f9216)) (q (w 0x2bbe1b28aee805f 0xe725d0c3631361 0x165a5d1c08906ca 0x12ec2b94ba58216) (w 0x2b865708588974f 0x114e229817513e5 0x13dc5d4c35b09cd 0x2eb607185969757))) (q (q (w 0x2baa09cc3ad0271 0xf6c2a54aeb888e 0x2ebe2a6857e87b7 0x12e25d8c58b16a1) (w 0x12e62498497066a 0x16745d2c1071749 0x2eb60708bac9767 0x114a46dc1f311b5)) (q (w 0x13d429044538b2a 0x2ede280830e976b 0xf6e29583db0a5d 0x14aa5dcc47b0d35) (w 0x192c0d384750a8e 0x1f403b85a08c97 0x2ef6062826c9777 0x11aa5dfc5530afd))))) (q (q (q (q (w 0x23dc23e4bc182c6 0xd8c51f821c9787 0x83c10c84e6947f 0x148c2828a5e8433) (w 0x7cc15a45058a42 0x2f1603380a294bf 0x2f1e14182810af9 0x16125e4c3bf1401)) (q (w 0x8444f24bcb859a 0x138c02c81fd179b 0xf7c2a44bcf91d6 0x13ca1efc5650ad2) (w 0xde427945499422 0x2f4625f85229423 0x1a9a5e9c4bd0a45 0x8bc5da4bd58476))) (q (q (w 0xde433984f297af 0x2f662b784db0b4a 0x277a5edc4bb1099 0x8ec3ab4bdd8a06) (w 0x229c00d8ba497bf 0x16ac041822d02a2 0x2f86357886b0d62 0x2f8e2d2865f0971)) (q (w 0x2c225f2c0831061 0x13241874be79776 0x29f61348a7c8993 0x11a216bc50105ad) (w 0xb5e16b857b15d2 0x263a489c34d1225 0x2e7426c4ae98fee 0x2fa603a8228973b)))) (q (q (q (w 0x1db25f5c5a11611 0x16225f6cb0b098e 0x17f416c469f8d3e 0x1b425f7c2750bfb) (w 0x245648a86c5074e 0x2fc626382470a45 0x54a59acb350e2d 0x3c5af4bf38106)) (q (w 0x2ea627d8ba896bf 0x21ea5faca8d09c5 0x1f459c487b837a 0x2c9c1de83d706ea) (w 0xcdc41184310866 0x20342c4897b1112 0xf5e07f84470d56 0x2ce612282470d25))) (q (q (w 0x19b24ddc23b1375 0x112430c4bf78b2e 0x16ac58d44498896 0x544158869e8897) (w 0x12142b1444b8896 0xac4114469f8912 0x2fee25d857697f3 0x2f125fec5ab164d)) (q (w 0xdd42194bc5848a 0x1114355880d1112 0x3006087875c97ff 0x1cf2601c0690281) (w 0x1f5a602c121023a 0x75405248dd91ba 0x5d42ca844a83ab 0x1f143c88bea8897)))))))) (q (q (q (q (q (q (q (w 0x16d40734beb8476 0x5441588be0980f 0x2c6c22585ab1606 0xb3c04181750b2a) (w 0xbe417d87468563 0x2f862c78bde8897 0x2f52604c24717a1 0xd3c2184bd58b26)) (q (w 0xb84470434f8866 0x4431e4c0b85c6 0x2cf2606c00f0016 0x168259ec59502fe) (w 0x2fd2607c1110226 0x18625fac30f09f6 0x52c0a685a317fe 0x15a20a5c07700fa))) (q (q (w 0x7cc4e94c11895a 0x2646223899093a7 0x304e0ef820f16bd 0x26463bf89910dfd) (w 0x1b1260ac1bd167d 0x1e1260bc71d172e 0x30663be878116a2 0x21662238859164d)) (q (w 0x1f4a54fca9f0e51 0x1c62593c78103e6 0x15ba60dc7750106 0x6143784c1d88e6) (w 0x2aee0ba8aba983f 0x1b9c3708be50db1 0x2c3a04c218dca 0x1b5a611c011001e)))) (q (q (q (w 0x5be592816f02d2 0x2c96372840f0f49 0x30963c08be50f5d 0x2b5a613c40f0f09) (w 0x309c3704ad78546 0x1e5c03a86c6984f 0x30a411e822a9853 0x87211ec7af0d8e)) (q (w 0x1a4c4414c2986c6 0x30b627a8b309857 0x1002617c3a7101d 0x2b241ff449b8936) (w 0x1b1c08786c09863 0x30ce0a9814f00e2 0x30d607580f10345 0x305e3ba8c170f2d))) (q (q (w 0x30de3c088310f5d 0x2192618c3251861 0x207c4ee8a1b15de 0x27765a183251592) (w 0xffa564c381087d 0x2c5a74aef864a 0x28744a64b43801e 0x306c0878796943b)) (q (w 0x2d3e0a9814f0106 0x15342f283f10a71 0xfec51a84009873 0x246e48d8776946b) (w 0x157647f8b4b0ab9 0x219429083810ea5 0x265c2fc48ff864a 0x1bfc07f87769697))))) (q (q (q (q (w 0x1e1446d87d69877 0x30fe0db889a987b 0x8a24aec47312b9 0x244c38048439086) (w 0x1c52620c7030e16 0x2dbc3694c43824e 0x7960f2834496df 0x249a1a2c2df1815)) (q (w 0x113c575492788aa 0x114622889a495d7 0x13c24b3c58b12cd 0x121c2a444f1890e) (w 0x19f62c9867c8a93 0x21d201bc199006d 0x113c42c487588b2 0x269622a8b5690b3))) (q (q (w 0xf5a02ec17700b9 0x16342284177889e 0x113e22a8ab687af 0x26ea228c457172d) (w 0x163c45949bb8b26 0x1d5e2c78756956f 0x2162282c2450a09 0xb8c4f2485982d2)) (q (w 0xd3e22a834e96af 0x2d7a0b4c16902ed 0x29442ad41778426 0x13ac60e42138afe) (w 0x1ca40b2870c972f 0x259c3fd880482cb 0x5960b286f08ff7 0x15921a9c62106a5)))) (q (q (q (w 0x12a428c867b0fee 0xc5e2a283168a33 0xf2c4e8894f136d 0x30c40ec89dc8c43) (w 0xada33dca890bf2 0x100c502480581fa 0x27761928b4a92cf 0x178c2e880030381)) (q (w 0x15ba001c1990b8e 0x73c0018483090e 0xae4116820904ea 0x21ac0f9883b13a6) (w 0x16f42e085f5122e 0x20f43934003821e 0x1ae428c871c8383 0x1466394872d0e4a))) (q (q (w 0xe041800317c9 0xf3c5558269146d 0x1746075887c8b8f 0x178e30f89e10c79) (w 0x1b8241ec23b044d 0xbac55d487d830a 0xc6c433830e940b 0x2aa60448aa8946f)) (q (w 0xfea5a5ca0517bd 0x2fac61f4c0b8806 0xae413a80ad05a2 0x1d443e98b2713a6) (w 0x16242d687c50f22 0x2aa45f5c781021e 0x11443d0807d0da2 0x30944d38833183b)))))) (q (q (q (q (q (w 0x16ac01f87810f5e 0x123c1ca4c3f8d62 0x1e8426d8083045a 0xda41b287d3164e) (w 0x884570448f868e 0x1c340a882d3167a 0x30fc247843e967b 0x178448b82eb0e52)) (q (w 0x1ac42c486ab0c4e 0x123e5a587cd05ce 0x17140a88c251839 0x1e043d782eb0e52) (w 0x1ac42d580f9007e 0x2cf43944c1d8f9a 0x16ac60e81270242 0x123c07c87810d62))) (q (q (w 0x3042247c2e71696 0x110c1db814b1816 0x134c1aa89d5086a 0x1f403b8bff17d6) (w 0x269c419810f01aa 0x1ebc1758729184a 0x1e043e287910ea2 0x16ac2d786950152)) (q (w 0x18f414486b10c6e 0x49408a882a8297 0xed4256881886ab 0x1f403b85970c56) (w 0x1ca40a880710106 0x25ec2d5837b06aa 0x1e443a886b116f2 0x30c60580f90152)))) (q (q (q (w 0x123c31e814b0176 0x52e5a587cd05ce 0x52c0ba82eb0e51 0x1fcc48c414b9696) (w 0xd5606a86d9184e 0xed606a85c50db1 0x1b5a247c3c50a79 0x186a315c17f030a)) (q (w 0x2f7c3ed4b3d82ea 0x259c2184b4b8296 0x10c6358863712f6 0x2d2c0ba82eb0e59) (w 0x1af4459414b8296 0xc2c1f18b408d7b 0x66c297496787a6 0x1640284b418332))) (q (q (w 0x180c57486ac80a3 0x2d2e0a58ae98b5e 0x27ca1aac0ef06a9 0xf4c1f2857f059a) (w 0x2d2c20783551816 0xb9c00686b10b56 0x259e4b3893c97bf 0x2fae1a68c1b0729)) (q (w 0x1dd2608c6a5061d 0x1dfc60885db17d6 0x2fae18886b10c4e 0x1c7460ec5db1821) (w 0x10c6218897f021e 0x305c2818247001d 0x2142ed8a210a46 0x10c422e89271822))))) (q (q (q (q (w 0xc4435886270b56 0x28ac377840307fe 0x302c1ff83b717d6 0x2d2c201840f06aa) (w 0x1ac42d582eb102e 0x52c1738bdf08fa 0x23dc4c4884c8863 0x139a4c4c6ad0fee)) (q (w 0xcb4028c36700a2 0x103c1aa83ff1442 0x1ac44c485ab0806 0xb9c218814b09ea) (w 0x1a54301898e8863 0x52c6138ae89313 0x18bc5cb857a931f 0xc3c1e383e50cfe))) (q (q (w 0x2886355891714a2 0x24b254dca9b1841 0x2a6c510861f14a2 0x103c1aa8c0b05d6) (w 0x16ac4c78b4b0806 0xb9c218814b0d62 0x186c5f2873c86ab 0x2aac40b8735183a)) (q (w 0x16ac5a5840305d6 0x11f4218814b0d62 0x23aa1aac35505ce 0x11fc4c7cc2d179a) (w 0x28860a5835505ce 0x2a6e0d1819f11d5 0x116c1aa8a210b8e 0x25321aac4310296)))) (q (q (q (w 0x1d4c1cc83090702 0x135c2758a1c8863 0x11cc355891703e6 0x11fc3bb898f0f5a) (w 0xd543d887ab0296 0x24645294a1d85ce 0x844616435586aa 0x25743774a2191d6)) (q (w 0x2c424aec6ed0de6 0x103c4ae427f84fe 0x1aac45b891714a6 0x11fc0a5898f0d5a) (w 0xd5438a835505ce 0x1956327865486ab 0xbda4aec28105c9 0xc3c0428523045e))) (q (q (w 0xfec30183c314a2 0x103c17583b50b5e 0xd5407c8a530806 0x15021daca1d0296) (w 0x308250ec0c10186 0x208c1758131128a 0x103c17383550b12 0xed41aa8a1d1696)) (q (w 0x15c21c4ae988fa 0x28741e588770342 0xd541da847d15d2 0x15427a84e695d3) (w 0x52c1aa8a9b00ae 0x150c405405595d2 0x2ec061853d1816 0xed41aa80550182))))))) (q (q (q (q (q (q (w 0x61c0c286b480ab 0x156502805486ab 0xc3a1dac17f0c91 0x263c46e4a0587c6) (w 0x2472574c2390452 0xe743eb88dd068e 0x2f9403787a5131e 0x245c17387851066)) (q (w 0x1ecc35886ab0b56 0xbac39681750296 0x1543ee847f0fa2 0x2ba60388ae8923b) (w 0x8b4588c253036d 0x1f243ca88dd187a 0x263c3c285890bc2 0x54435381070462))) (q (q (w 0x2e8c3d280830562 0xb9c3c28ae90daa 0x1ac42c485ab0bc2 0x1f243ca87590296) (w 0xfc175872d02ea 0x1f7423f87d10cea 0x102248ec91d00aa 0xd1c4e98435049a)) (q (w 0x2aa41ce847d0fae 0x2f9403786d50f4a 0x1e14087883308a2 0x16ac31b85ad05ce) (w 0x1cb40ba86b10b12 0x19d43d9891d05d6 0xac4229440980aa 0x1e543ac85c30f4a)))) (q (q (q (w 0x102417387850f92 0x15433a82eb0e5a 0xe7435283708563 0x1e944c788350813) (w 0x1e144198be500de 0x1ecc35885ab05ce 0xbac39681750296 0x15423f82b1001a)) (q (w 0x52c14482b08297 0x52c22d85c68297 0xbac097414b8562 0xac620b86588513) (w 0xd2228c8670a11 0x11643cb45c3937a 0xbac2e3cb7d0e3e 0x11b409d82889067))) (q (q (w 0x253c21e8a830b02 0xd41e580cb04ce 0xc3c1ac89b084cf 0xd407889411022) (w 0xd44a784688513 0x1e743fd87a0906b 0x161c49a851908b2 0x4ec2bf85431132)) (q (w 0x11b421f812f031e 0x13ac23483810806 0xa2441a830d050e 0x11f413385c3006a) (w 0xffc1e18a46825f 0x4ee01a894f005a 0x1e72144c9e10e51 0x1e8228cc72508b2))))) (q (q (q (q (w 0x4ba41ac72908b2 0x1f52097c2eb05ce 0x99c528486783e6 0x3c409d85c308fa) (w 0x1204252412f825e 0x71c4f8832b0796 0x274409d412f825e 0xd7c27f42678796)) (q (w 0x99c23f813b12de 0x13fe17380f1025e 0x6b415082e704e1 0x7f20d6c4d103c6) (w 0x9c629084e70432 0xd7c0d6888505ce 0x128c1e184150276 0x71c4f88a650656))) (q (q (w 0x3c4097826709fe 0x170c0048007006a 0x1eac22b8724825f 0x115c4f087ae8277) (w 0x225c23681630512 0x100c01a813b0b86 0x4bc2e3832707fe 0x11543ce41ad81e2)) (q (w 0xf4c4a942678f56 0x6b2144c0091022 0x11543d041ad85d6 0xc9c21844d18f5e) (w 0x13fe22a86c68863 0x4bc2e184311065 0x2acc4a741ad835a 0xbac2e383271522)))) (q (q (q (w 0x6b60d68035025e 0x14dc25181e30541 0x71c07888330bf2 0x299420883d30656) (w 0x27c4004812f006a 0x1aa447f41e3835a 0xaa42e3847b1736 0x129429b82a105d6)) (q (w 0xcac20883d303c6 0x6b40e389f114ca 0x242e1812f01e2 0x251421f412f806a) (w 0x4bc2f681a0835b 0x78e1e5854114fa 0x10c630d84590e79 0x15040f1829d1279))) (q (q (w 0x10e20f1c3cb025e 0x2aac0d1853786d2 0x78c23e89d1129e 0x78e09780350796) (w 0x204630d84570e81 0x24763d784570e51 0x1fec007822f03cd 0xe1c01d84eb0a0e)) (q (w 0xe6c2a180490112 0xfc4265835d0a72 0x100c20a83f3129e 0x225c61c803508d2) (w 0x171c09d8a2b1106 0x247409780eb1022 0xa6414e81e301de 0xfcc1cc403b853e)))))) (q (q (q (q (q (w 0x79e2a9848e8093 0x11a423e83670091 0x204401a85c70076 0x78c077812f01d6) (w 0x126029839e8077 0x11c41888813112d 0x100420184170a86 0xf3c555853d0a82)) (q (w 0x2ac214ec03504d2 0x25041e2830f06ba 0x247414e8811006a 0x4bc0f1803b0276) (w 0x58c4f0429d8cb2 0x105c44b829f88da 0xd414e83fb0806 0x78c01d813b123a))) (q (q (w 0xee0f1883305d6 0x178c0f1c40308d1 0x19d401a86dd02da 0x26f4097861b025e) (w 0xd6449c429d806a 0x3ac1e68b15127a 0xa7601a812f053a 0xd9e4a0892d1271)) (q (w 0x225c14384eb0cf9 0xc3448e813b0076 0x3ac1b3846d02c6 0x20444de80350b8e) (w 0xee0978035053a 0xa763d684570e4d 0x284a0d6c3650359 0xd41f8894f1506)))) (q (q (q (w 0xa7e201829e86cf 0x146401a889908d2 0x26f401d81ad106a 0xd8421c403b806a) (w 0x123e22c87a287e7 0x116639384590f3d 0x4ea247c48f0e55 0xd414fc91d053e)) (q (w 0xd4234803b112e 0x1ec422b872a8077 0xd4158803a88af 0x1054608403b85d6) (w 0x11a4158c9bd0822 0xee01d84cb806a 0x21b22f1c0eb10e1 0x17e233ec8290476))) (q (q (w 0xc9456286970346 0x68c61a89ee8ff7 0xbac4ee48118902 0x207c23688ff0136) (w 0x253c1ac8ab31022 0x14c3fd8417082a 0xd44328325073e 0x241a097c03b025e)) (q (w 0xfbc4fd4811879a 0x58c4f648138796 0x2264201894f08da 0x204c097803508d2) (w 0xd423484150076 0x27441e58a988077 0x104420a894f0076 0x260a01dc03508d2))))) (q (q (q (q (w 0xbac01d43f387e6 0x69a01dc035137a 0x1e1c3cf861503da 0x11541d586c6903f) (w 0x23342a3881e90db 0x8f45b7819708aa 0x1a7c2b3822b044e 0x161c2b484b10966)) (q (w 0x13fc362423d89a2 0x4bc01d883289ff 0x1c0422a87028077 0x253c4de8a5088ab) (w 0xd401d883388d2 0xec1e589ec8077 0x22640b18403129e 0xd44de846d08d2))) (q (q (w 0xee09782eb0b8e 0x260a097c2330945 0x20cc01a45378a6e 0xa1c4098a829067) (w 0x253c20a84111066 0x2a6401a89bd08d2 0x26f423484150822 0x122418b4813806a)) (q (w 0x144c149838d0662 0x100427583b709aa 0xc4400f8367050e 0x1a0c45589c10926) (w 0x1a5434e864f0cc2 0x20cc41a84a9126e 0x123c2c3845908e6 0x253c1b984110806)))) (q (q (q (w 0xd44de889908d2 0x105454c88130a32 0xd44de84690822 0x14dc05d8430850f) (w 0xb41fd89d1087a 0xcc61ac894e862f 0x2ac421c4367806a 0xd4234828706ce)) (q (w 0xe045668520850f 0x21942fc84770e9e 0xe361ad894e86cf 0x19ea218c4f7129d) (w 0xd222cc48106ce 0xe04509448f8562 0xc443a983990a27 0x24dc34a864f1382))) (q (q (w 0x4ec239848f123a 0xec234840308b2 0xa7401a85c708ae 0xd44de8287112e) (w 0x104420a8a988277 0x4ec01a89bd08d2 0xa1e0b183848277 0x1604201816310e5)) (q (w 0x2a0c234846d0af6 0xf2c01a88991306 0xcc4234429d8276 0x4ec1e58439053a) (w 0xc5a14ec5c3006a 0xf2c40e89d1129e 0x4ee14e813b006a 0x123c4328381050d)))))))))) (q (w 0xd4236894f0806 0x171c4f58864850f 0x26f444b894f0806 0x4ec01a846d02c6) (w 0x26f444b8287053e 0x11a409d85c7006a 0xa1e0aa813b806a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312459644815663563120083932020767),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(16,7379490355387953193100),(20,127008760782983),(22,14497235079),(23,8560329705972183736487),(25,3122240455364105195389047207106953556619509767),(26,1835103),(27,2028404386284037923462673126735878),(29,1499231),(32,411077715929231053555777610326019267510278),(36,113813078196363),(40,129758144356491),(42,614087779472288341232139903070),(46,3166841946425577600608726120151796729356886022),(47,703177750965524787600633831443),(53,923340190273118349),(54,120410080534685),(66,15638012054),(74,932353985121222790),(78,53199119357155448965939336),(83,1049435480939176076),(89,111838108835827811588194388),(90,846764701413171340),(100,134156727894235),(101,133605361385607),(102,1117012568180719711),(123,981897980679020598),(128,13651113095330943262770),(151,1044962121640100023),(155,1012654900665982928595003260938),(156,18777373921608059924081185396179214370),(157,1294431),(165,614087779472378416523691958366),(171,1121530462130905270),(173,1040455772629549190),(178,1080950782457413665),(180,2596433185703174020308356240236573),(183,86871888371745),(185,38689205292378633242099729),(187,130304208887976),(193,36574175471427285135073297),(201,80273610948643),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(211,14905419600110310195234),(212,99515601338502),(214,14698537099),(216,213862662848611),(219,255045873673483131460744527882),(224,91282533294887394091450382),(225,1044962120432017577),(228,1040455772025569414),(229,126456052383911),(233,29922832695026112912244742),(234,6235751686022261489800),(235,1121528809910419486),(240,8265127720761850642528),(241,1843289),(242,15637487750),(243,16309199026),(252,10994736881380184383498),(253,1058472916629209118),(254,102266125508746),(255,128655344107691),(258,972892980246560902),(259,901329760518984575619112189995),(262,126034686140897301249630225),(265,9150675064174335721653),(268,129206173704365),(270,1058470170803519626),(281,118760544854183),(283,129207314800655),(286,281384191747968282360599322195048673347118239779782694),(299,1058470171944542378),(303,11289920813158069854226),(304,2312442300355490579888528234397714),(305,53332622573593),(306,38689869460746878073749542),(307,1035947774887903327),(310,837769598330101906),(311,1089973376620331187),(312,8892393622246237094026),(319,1482931),(323,10805796959),(324,1089990970483851399),(329,13651113095330943262802),(330,837771247530205330),(331,1121523866068074712),(333,9187523510829668040905),(340,16644513965),(344,132506588029145),(352,103915862712458),(363,16712081633),(387,14499591248083033849922),(396,1468229558448218118),(408,1013430327245922507),(415,1040450824424702118),(418,103915124400186),(423,57491443542417847953778846112267059206),(425,15052948530999511834634),(426,9664471073),(427,12175328519691929477130),(435,72846414748463677214154934),(450,1085497260689260576),(454,1058469622054510795),(459,71032730763035317487394954),(474,5756041752418271895585),(479,1085496717980950733),(480,1522279351851835410),(488,133605361148051),(491,12987052816778052313120),(493,112443752355270242096021554),(495,113652751997893262736949300),(505,1053962723422486667),(516,5030634339535196750059664454041738),(526,136904298930380),(536,1085497818096607449),(539,1035951071812124711),(541,38687840102695747849551898),(544,11584825526706189508647),(548,123314123386407213708361757),(549,2914887322415409610766),(551,12765628834750780792858),(552,75264487762128769931346074),(553,6510051359),(554,981897978934190108),(556,74962330094208005283897526),(567,1085496717913694368),(570,194620672491619),(571,15503843470),(572,1090000867430719627),(574,15705358563),(575,16242229475),(576,16242262243),(583,132506587963487),(589,1040456322586566806),(592,136904768413877),(599,14698143891),(602,13282160193960348811304),(603,13282196222757367775272),(604,891425031574052344718489354278),(612,1085495617529675945),(613,16175120479),(614,9187577558973267247304),(615,11806492700365230940177),(616,1080983771161690207),(631,136905372827849),(632,32947139713123221101887532),(633,1639371844329504812),(639,981897978128883728),(642,1121528812594897041),(644,1121528264315732168),(649,1117025763059146955),(658,132506990739505),(667,986403780941152395),(671,127558852665510),(676,33853944681719847509622818),(677,1675405039931916340),(685,134703866249397),(686,1117027414004105366),(695,1630362445917470779),(708,28992077918),(715,14351864145614343323654),(716,113809588076679),(717,14499438098204019736582),(718,14315123789751604543522),(719,14315123807345938333762),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,3449143),(724,4722875446807511826464),(725,3514655),(726,3547451),(727,27717009502),(728,1035943376841785487),(729,3186967),(731,3449113),(732,3416349),(733,3383583),(737,2039903),(738,4722789838828884672534),(740,14794739135668052885538),(741,14496194583),(742,3187015),(743,127008090169494),(744,120411020255379),(745,14647165200672710262850),(747,3318091),(748,176474837827598),(749,128657491878089),(750,1878064273109434418),(751,20335034462),(752,3547439),(753,8486488675486767669382),(754,136905506881720),(756,3383607),(758,120410617798795),(759,1049465171511754958),(760,3547447),(761,3383611),(762,3416379),(763,716155363141926936),(764,127008761307302),(765,3800470670434248212502),(766,247606446115881701997610811420),(767,3350845),(768,80273610948675),(774,3547457),(775,576512433041326102),(776,1099011915513651410),(777,3318099),(778,14942313105852063088706),(779,80273610948709),(780,15052993570294320398402),(781,711649014735487006),(782,1121528813870399654),(783,1035908187906162790),(784,73450914547254989904527560),(785,3383631),(786,3481935),(787,3514703),(789,10469777441),(791,1089951383434608754),(792,2842911),(793,3039579),(794,32342381650910976496230442),(795,3514715),(796,247616118703174372530829410332),(798,1080944184179867760),(800,299615645461932319830211559449),(801,3514721),(802,4722789854223926706202),(804,702641815480746012),(805,549957784193497929607120731413282958934050),(807,3383655),(809,3449191),(810,1860096054423994406),(812,1769567),(816,3383659),(817,2973999),(819,13892149319),(826,1116972981198831736),(828,127007821758663),(829,9150675063626660593871),(830,62124957368334),(831,1053922586415644778),(834,35063091988392191936053318),(835,35063092006408789804146743),(841,98968060395688),(843,118760544723082),(844,1585320401054597151),(845,1121529913650462902),(847,1693423836756484184),(848,1441222253462421533),(849,16376537293),(850,1117025214175748296),(851,576512433376854048),(852,101716705247376),(853,27918336094),(854,28186771550),(855,28455207006),(856,28723642462),(857,2454431560583041301546289728946210),(862,70375052673041),(878,80273610948632),(893,120410281820299),(906,16309248154),(920,819735405792378934),(922,837749804301860922),(924,133605831123122),(926,927821796849270862),(928,981864992377716826),(930,4722614207239980056598),(931,23879015370781403396653070),(933,13577380161132188794897),(935,1053969321029132492),(939,66526762106912),(941,119853277724705),(1007,133605361385670),(1008,12322934001327489499206),(1009,196819561537603),(1010,196819561537571),(1011,2629919),(1012,11843233051280771596310),(1013,129207784546474),(1014,9150621011627119288416),(1015,1117019166458298457),(1016,1035930179346415677),(1017,10551947470165694996502),(1018,38689094431744367366684686),(1019,3449209),(1020,3088705),(1021,1040450275071049862),(1022,1441214009541132305),(1023,8264979067335235330075),(1024,1094503917638443206),(1025,3383599),(1026,11584825526706189361181),(1027,7785453852792479875210),(1028,8264857500385557954656),(1029,576527280542302296),(1030,4722803383716721328160),(1031,4722803383716452892704),(1032,14698373267),(1034,3481959),(1035,133605831123130),(1036,576527279736995928),(1037,508966138500431886),(1038,129207314825423),(1039,318538525087338821254070603741081563889698),(1040,98416425255046),(1041,3547423),(1042,1360143716006101034),(1043,113260302041103),(1044,21475762208),(1045,8855419025868775497821),(1046,27505239328229385457360910),(1047,1080949679992578107),(1048,10551947470165694996494),(1051,123151745032221),(1052,8966135548799832473746),(1053,1360145915297792014),(1054,166033839439910),(1055,226507985649696),(1056,1094477525801844870),(1057,28411527837543640338743310),(1058,10551974489564368805902),(1059,837771247731761298),(1060,86441664338046867269173273),(1061,2629947),(1062,16175161576),(1063,136905506832562),(1064,132506923581642),(1065,29319919527920163071852573),(1066,123155906568222),(1067,15033442328),(1068,38689205305889981880049678),(1069,123157785616442),(1070,123159933100122),(1071,1008886590141939808),(1072,6862904954082770862138),(1073,282281160218219458583758716934),(1074,15503843530),(1075,1089999760335003691),(1076,129207314800794),(1077,3481903),(1078,8043428996612488831055),(1079,6936696433977169420427),(1082,576504185160458262),(1083,133605831172274),(1084,2547999),(1085,4722830405312002261006),(1086,102261091418145),(1087,136905372786893),(1088,1878064824006098994),(1089,136905506963634),(1090,8892398125847945208020),(1091,2892111),(1092,3416411),(1093,136350046101534),(1094,136905507012824),(1095,2744607),(1096,16174915760),(1097,16644833409),(1098,1089973374874959933),(1101,576512432571498534),(1102,136903694917801),(1103,8634085096041432768608),(1104,133605831172277),(1105,8265123215508995563547),(1106,16174620839),(1107,4722789838828884639758),(1108,132505715417264),(1109,3481969),(1110,15100780689),(1111,15772237997),(1112,127007485706375),(1113,175930450640913),(1114,7600896314770914394139),(1115,3449203),(1116,264949393987766173110248816646),(1117,3800457151387485216782),(1118,120410684883144),(1119,5050894460773731803735194545209366),(1120,4722911480553876996184),(1121,8855274911783164182555),(1122,1657386792527921249),(1123,119860592631832),(1124,13577312604388730871887),(1125,316941969755170293510409076768),(1126,13872528070710057959509),(1127,8966135553747634798738),(1128,3416435),(1129,1360145915297710094),(1130,4722636725238385344526),(1131,1396179110363324454),(1132,170431214968882),(1133,4722848419710847377458),(1134,1117021362931564587),(1135,1089970077414260850),(1136,837768498281513018),(1137,120410617634975),(1138,118761349890119),(1139,129207784136843),(1140,13872528070709923864664),(1141,132506923581610),(1142,981872140075745370),(1143,238052857741344),(1144,1933429),(1145,1998909),(1146,1062949579429642294),(1147,16376537323),(1148,1441214009541074961),(1149,810742502202261534),(1150,13651108582383788974135),(1151,8892384612849033011376),(1152,720662262378037309),(1153,1666395091361349714),(1154,1540213),(1155,120410617634963),(1156,1094503917571063974),(1157,3481963),(1158,1630427866859126826),(1159,1933493),(1160,11585073225236054728730),(1161,13355929156955451023419),(1162,1080977169931051089),(1163,3416427),(1164,1117012560865607769),(1165,8265123232005697019962),(1167,892989),(1168,35063092006408789468790858),(1169,132506923630768),(1170,132506990731465),(1171,12322906976431257542726),(1172,6774904225824438227951665614864398),(1173,8966153560996902494342),(1175,136905507045564),(1176,8486321992267675230262),(1177,16711852220),(1178,16107307057),(1179,13872496541113814605912),(1181,972892980448051346),(1182,1035943376841785478),(1183,711635268088307742),(1184,123708951306390),(1185,133605831221461),(1186,13892804747),(1187,133605830893749),(1188,13893189833),(1189,14094508182),(1190,1117025214578606280),(1191,15101272268),(1192,851282596235452572),(1193,115462613680263),(1194,15100797085),(1195,119311240364231),(1196,15100797071),(1197,123709554942103),(1198,851282596570955932),(1199,136904768684149),(1200,101717040849064),(1201,1914089222441615402),(1202,1042418960044743255793500348454),(1203,73148498570856949995421830),(1204,106389641527148872540094481),(1205,1657391190910009447),(1206,133605361385622),(1207,129207314784410),(1208,129207314800838),(1209,136905573990569),(1210,16309248202),(1211,6973675491067398676618),(1212,16174678121),(1213,4722803383716721393696),(1214,4722789871818260496410),(1215,4722848418613416312911),(1216,1999021),(1217,1053962723422486732),(1218,28411786127989469291397134),(1219,7505387856700126030729720984199195),(1220,1855615545748684832),(1221,136905372786864),(1222,16174096433),(1223,132506923581626),(1224,7018293135022669957784852675117087),(1225,23287824478),(1226,127007687565462),(1227,932353985725317264),(1228,129207784661197),(1229,129207784562893),(1230,113812742332561),(1231,123616539322239865447612450),(1232,16175161525),(1233,1085494518957400233),(1234,4722776353871411855374),(1235,38689094625413994817773590),(1236,118761350160563),(1237,1121528814205984944),(1238,4722789853673566847002),(1239,53332488683545),(1240,13893189767),(1241,16174784685),(1242,1843233),(1243,1035946675645563080),(1244,1121523865061089449),(1245,1657386792527863887),(1246,2040033),(1247,8855364996965891448886),(1248,13208413754460270772294),(1249,1121523315976634537),(1250,1121523315976364201),(1251,1121529913046130869),(1252,1040455772629557383),(1253,1121530463808970968),(1254,16712098028),(1255,129758143275051),(1256,129207314825421),(1257,11585037213481465954335),(1258,12765561280205473407007),(1259,9150593983438795636807),(1260,8892389113699881304268),(1261,16309387477),(1263,136905372827879),(1264,544997684231733280),(1265,1121529362753642697),(1266,16174776493),(1267,1878060425422848074),(1268,132506654974096),(1272,127007687368839),(1273,70375052902432),(1274,16376094877),(1275,7490215850328657715346),(1276,2271889873848535090615370251567138),(1278,1121530462130856087),(1279,14698496027),(1280,136905037021384),(1281,14698561611),(1282,119311173255368),(1283,136905036882101),(1284,7822266262949580742796),(1285,14094033031),(1286,1666456664415027250),(1287,136354476007629),(1288,1639371844329496620),(1289,136355684122841),(1290,175928370495513),(1291,1089990971088339142),(1292,132506655146185),(1293,1089998118048170185),(1294,133605830647955),(1295,136904701657289),(1296,1085496717980704954),(1297,127008761110663),(1298,1094504467595583690),(1299,16309305557),(1300,133605830860978),(1301,133605830877365),(1302,1085497817022742734),(1303,129207314366603),(1304,129207314391179),(1305,7564079388915934544008),(1306,1117015867118993558),(1307,986404880519848090),(1308,1630361895557636173),(1309,1085494517883805879),(1310,103916332474506),(1311,1058470171944542394),(1312,129207784661131),(1313,127008761258150),(1314,127008089751687),(1316,132506923450569),(1317,132506923507916),(1318,133605830910133),(1319,14698102859),(1320,136355684163789),(1321,576527279065858080),(1322,127008089825415),(1323,136904701452438),(1324,1058466323184050376),(1325,132506923630797),(1326,1085496717980852429),(1327,1414189110893436978),(1328,16711885004),(1329,1121523315976560841),(1330,127008090022023),(1331,133605360902291),(1332,1121528813870399704),(1333,16711639221),(1334,4722888963654916227154),(1335,15772000413),(1336,1121523315305275561),(1337,1121528814205862057),(1338,1121528814138753193),(1339,16711876789),(1340,16376488141),(1341,136904970150105),(1342,1094498968963309715),(1343,16376103021),(1344,129758144315435),(1345,130306826453197),(1346,136905506906329),(1347,9187573055922657452232),(1348,127558852821199),(1349,1896078671618916402),(1350,1058462474557808840),(1351,136905372410025),(1352,14497210503),(1353,1121528264047395029),(1354,9187559539076260004040),(1355,112443752355270242096283730),(1356,1117025764267163848),(1357,1085496712611577990),(1358,129207784562827),(1359,1080950781651591198),(1360,13208413748962376736809),(1361,13892698187),(1362,100066833784975),(1363,127006881923177),(1364,129206508986507),(1365,133605159788691),(1366,129206509478030),(1367,1121528813870244045),(1369,129206509478086),(1370,133605159518355),(1371,175929980878865),(1372,134156593758381),(1373,10603995169),(1374,61479228978961233119319965065135325250),(1375,1044962120432017543),(1376,1044962121035997319),(1377,1089990971155439762),(1379,127007485812883),(1380,130306826412186),(1381,136905372836057),(1383,1121530463137489065),(1384,38690090848694061817856032),(1385,113812943519879),(1386,5903674262249538740366),(1387,136903694672053),(1388,16711647413),(1389,136905372827865),(1390,28411786127989469291421710),(1391,16308994229),(1392,4722789854223926640666),(1393,238047958712342),(1394,136905372672205),(1395,8634062634125302005960),(1397,12765583798204147130397),(1398,74962367014719950362837190),(1399,127008090218646),(1400,118761148563591),(1401,1116992769656299574),(1402,100059182276625),(1403,134156593750204),(1404,819708462119526429),(1405,120410617634973),(1406,13892698247),(1407,8043600130098720235574),(1408,123615100291544634567647238),(1409,1747451634491203618),(1410,1639371844329545772),(1411,1441222253462593568),(1412,1819509228529131554),(1413,819754099772031030),(1414,133605831155925),(1415,1094503917571219669),(1416,19109741775205299105091097890216099850),(1417,1085497268072374471),(1418,14698496147),(1419,16376045725),(1420,71032730812578762820239498),(1421,28723388447),(1422,896304296508899468),(1423,1450157),(1424,7637771781922016583734),(1425,599232500292505204447992463560),(1426,1117005963795832910),(1427,1080992565912535083),(1428,1035952723563528399),(1429,120410215104712),(1430,170431214968854),(1431,1094503917571219657),(1432,1062978719843827884),(1433,15839109291),(1434,927841589400092687),(1435,13892722823),(1436,1085466478256726161),(1437,15100797073),(1438,5829828728713110102049),(1439,13208386729564038815782),(1440,203417369329699),(1441,98967590600871),(1442,8265069165717538734161),(1443,1116991675178483832),(1444,13355924648408021327914),(1446,124806650757288),(1447,5801308950768048777618012655312918),(1448,13872528070710125273191),(1449,1396179110363324438),(1450,1121521114201645228),(1451,16174653597),(1452,87421308977176),(1453,98967590600728),(1454,1053941280395296874),(1455,98967590625448),(1456,927840490828922958),(1457,1035941176207327271),(1458,981870484633411611),(1459,708167594684214036332414230542),(1460,136905507012792),(1461,8486484121854260568154),(1462,8265123242997524987979),(1464,1053944579600334891),(1465,4464548966684787605536),(1466,67707889381477186628796509),(1467,1008905284121591904),(1468,4464548966684519170080),(1469,711654509138894875),(1471,1035883993079472151),(1472,1035858153482477591),(1473,1035926881885814886),(1474,1117019163639873575),(1475,1441222257086529568),(1476,123151745032223),(1477,1441222253529522201),(1478,134705208270977),(1479,1008919572671356943),(1480,91282533493058972573630478),(1481,16644964481),(1482,118761350127763),(1484,13893156879),(1486,13356375013869389955087),(1487,1914089222441812010),(1488,129207314800775),(1489,120410415964299),(1490,117570471193471488694116358),(1491,1121530463808970936),(1492,129206509478058),(1493,1085496716705767594),(1494,117570471175457090184601610),(1495,16712097980),(1496,1693419988130340967),(1497,16616688732437931716369072554770653190),(1498,16175161520),(1499,132507057684680),(1500,1121529913650503862),(1501,14942159955973921456143),(1502,950361788171845811),(1503,16309199036),(1504,15101263905),(1505,134156593709283),(1506,8892109854235006476430),(1507,15839207605),(1508,75264524664632913973436616),(1509,16376496189),(1511,1085497268340801722),(1512,132506654736553),(1513,132506654941360),(1514,62128715694112),(1515,16175161393),(1516,492747478663925329136632426847865212829730),(1517,136905372819687),(1518,136905372786861),(1520,66528037552160),(1521,487304290122605574901487157182466651111458),(1522,10551947481162623221791),(1523,247607957051781775102520213519),(1524,1360130521396756497),(1526,75264229273503114548084790),(1527,247606446115877198397983440924),(1528,136905372278929),(1529,10551960991959693385750),(1530,1058470171474780360),(1531,13466420430076284846086),(1532,11142108172536653242382),(1533,1121528813870317752),(1534,15827716260403152658446),(1535,38689205319406831163146266),(1536,6863008500583537827867),(1537,7563885732483294199953),(1538,8080601732130087682126),(1539,14462490561363849658374),(1540,132506654679185),(1542,1080962878159519856),(1543,122407096840672632358789126),(1544,1117025214175805640),(1545,128105185681579),(1546,13208386729564038815799),(1548,931005871798895159291025457210),(1549,927843788423381007),(1550,74962293200719308109021391),(1551,131948912320545),(1553,981883686357368922),(1556,8670987648569691291786),(1557,9187573047673702678696),(1559,38689795628729638756933664),(1560,9150666051479267827862),(1561,708167595791243879977809338390),(1562,124806851911818),(1563,708174246064032542235635736590),(1565,8043618171433854951451),(1568,896339318646771018263444283420),(1569,133605360918667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec50981551591 0xd42368035129e 0xf2c143843c853b 0xa1e01a846d053a) (w 0x58c14ec5010709 0x8f214fc03508da 0x12041b9849f0366 0x99c30188030486)) (q (w 0x1fdc2b484a7126e 0xa7c26887fd0c0e 0x63427f8163129e 0xa1c06685870806) (w 0x8f601a813b08da 0x108c2cf81b109a9 0x401941b187c2 0x40c43184d48003))) (q (q (w 0x17c000805d0856 0x1cec3cb879f0362 0xb3428b886d0f0e 0x150c2bd857f09d6) (w 0x159c34f84b30962 0x16dc45589370ad2 0x182433085b90fee 0x1ff430186050c0e)) (q (w 0x149c14f84d10486 0x13fc4a78373047a 0x3dc0668455118e 0x58c0c5818d050e) (w 0x4ec01d858708da 0x1ad2019c0350806 0x10c41c2405d82fa 0x253a02fc403006a)))) (q (q (q (w 0xd409d815512de 0x253c1e589d081ef 0x11b2081c4111532 0x3de019803501ee) (w 0x1fdc2b3854314f1 0x17c26888f90c0e 0x11b40b1818d09fe 0xcc201813b0b0e)) (q (w 0x33401a88c7129e 0x944146403381ee 0xce019865880bf 0x33618683c91305) (w 0x3de0bc81810d6d 0x55609d815908ed 0x5663b688d90f99 0x9f41e782e904d9))) (q (q (w 0xec2bf85390a76 0x11b40aa847d0276 0xba446e417d806a 0x150c2b38b85044e) (w 0x181c40187f702fa 0x123c49a82f70c06 0x100c0b1818d02aa 0xd42c3846908da)) (q (w 0x556019813b0076 0x1bc30186550735 0x161c0de88bb1166 0x11cc289803b0eda) (w 0x1f643e986d10f9a 0x4ec236818d02c6 0x8340d3417d806a 0x12cc46685470c2a))))) (q (q (q (q (w 0x1d2436687cf0962 0x1a7c2b487090f1a 0x181c3fb8567126e 0x161c49a82f70c0a) (w 0x6c44f087ca8363 0x94425588b88363 0x89c146849301b2 0x2e1400084730e8a)) (q (w 0x1bd438886d50fa2 0x1e543e487d70fba 0x193c2db87710eb2 0x181c0d888030bd2) (w 0x5f449a82f70c06 0x63422c83730996 0x100c4a781630316 0xd42c3865908da))) (q (q (w 0x554019813b0076 0xee0748ab48003 0xe7202ec05d0dad 0xcc1c6813b12b2) (w 0xa1c0008659006a 0x49c51740018cb2 0xd633c87de8067 0x15d44b989610a75)) (q (w 0x62e180008277 0xfea0aac4dd0731 0xba43c0417d92b6 0x17607b805c8363) (w 0x27ca106c993089d 0x5d438f423d8002 0x9b60b686d684cf 0x25ea143c1850ddd)))) (q (q (q (w 0x3743f4429f8002 0x1ee218bc0011716 0x6043644287850e 0x113a1aac3550dd2) (w 0x177c11643858c62 0x1e9a1c6c001037a 0x5d45c4426784ce 0x91c1228c228737)) (q (w 0x1e6410687b88847 0x131c4dc420d8002 0x10c60b686b48857 0xa52227cc1f0f75) (w 0x59c1364295817a 0x1e5c1d387ae84db 0x1e9c5f2872088ab 0x116600085ae88af))) (q (q (w 0x5bc38281670e41 0x20e405e854082df 0x2e24390448f87f6 0x18458e44ab9576) (w 0x12ce11d82f08963 0x307a265c6610add 0x435344d1874e 0x1b640bc86f689ff)) (q (w 0x3fc424426d84da 0x1bd4388872d0ee2 0x6f435f45138002 0x2e5449d45198d9a) (w 0x41c281508ad3 0x91412388e0870b 0x16be1db88e48b0f 0x68a2dcc87d0ef1)))))) (q (q (q (q (q (w 0xe9c3e9411b8236 0x46e08f811a8b87 0xe541c9834d0b85 0x3745f9411f8002) (w 0x43b687290de2 0x1afc06e86b48b87 0x177e06e86f08b8f 0x18160de8b810e49)) (q (w 0x193e3e681bd0ed9 0x1d5a32ac2790bf9 0x20dc38246598002 0x5d4396462b8c56) (w 0x44be46838f7e 0x1a7e27a85808d3b 0x1472353cb4d1855 0x40a746b5898e))) (q (q (w 0x54e0008152829f 0x118a233c00108cd 0x40a844638002 0x10ce000843282a3) (w 0x1192217c001085d 0x423044658002 0x10d6000843488c3 0xe4a1c8c0010721)) (q (w 0x41c743938002 0xe560008394871f 0x1fd2364c001114d 0x44c2471f8002) (w 0x1d5e00089688ea7 0x183a320c0010c81 0x4405460f8002 0x162600085888fbf)))) (q (q (q (w 0x1aaa356c0010d59 0x435846ab8002 0x1abe00086ae8d63 0x17123f4c0011359) (w 0x440745c58002 0x99600082648feb 0x60a3fec00114d9 0x413141838002)) (q (w 0x202e000885284c7 0x2122406c0011019 0x4494480f8002 0x20ce0008b669027) (w 0x2de2322c0010c89 0x45b948358002 0x212600088da906f 0x21ea429c0011135))) (q (q (w 0x45ff48638002 0x21c60008ae090db 0x2b72439c00117c1 0x45ea487b8002) (w 0x225e00088c090fb 0x30ca421c0011085 0x440c48998002 0x226e0008b4e9033)) (q (w 0x1af202ac00100a9 0x461746bd8002 0x22ee0008ad0914f 0x2fca460c001134d) (w 0x452948c78002 0x6000814a91b7 0x14820a5cbfd0d61 0x54a10cc4f90432))))) (q (q (q (q (w 0x172c21a407380e6 0x101c206861889f3 0xa0e14182a691cb 0x2bc2044c089073d) (w 0x20c1c942a781e2 0xe8c222846491f3 0x24a607e8150923b 0x1bca496c0d70b45)) (q (w 0x18fc2334937830a 0xf344ca49398b76 0x256e28188de92b3 0xbc24b0c5571395) (w 0x7c42d081a7059e 0x8a40da81bb03d6 0x6d630685e10456 0x18be04580870c5d))) (q (q (w 0x1caa4b4c8230b11 0x24dc3de816d1676 0x24de37981810da6 0x25be03081170281) (w 0x18bc05a82cd05e5 0x7cc3f4462f926e 0x1a431780a292f7 0x22443ec462f8312)) (q (w 0x8bc31786d30766 0xaac17982f7112a 0x298422c8603126e 0x22562c788da8c5f) (w 0x100c20d87dd126e 0x1bcc0c2823c8837 0xb3420d87bd0b2a 0x21f220dc3e90afe)))) (q (q (q (w 0x4a421f48db859a 0x14bc31984348253 0x296c25f8c108c67 0x21324bec309061a) (w 0x75c39644c98992 0x18c63188434930b 0x5424c9cbf709e5 0x2dda4d3c6291046)) (q (w 0x2e3458f89ad8b2a 0x11a42bb8575098e 0x277623488929373 0x140c2b88b8d1359) (w 0x26b2277c4ef098a 0x13bc1878501178e 0x27744dc846903b6 0x140428e856d1572))) (q (q (w 0x11a40ed84ef061e 0x2eda277c9dd1372 0x13bc2918521098a 0x164c3dd44ef93ba) (w 0x13bc23489b98b2a 0xa640ab857e89df 0x2a4c2ab8aef0aea 0x140c2bd41579726)) (q (w 0x11a414089ad0533 0x27742ab857512e6 0x155c2bf84ef02ae 0x29820abc4ef13ba) (w 0x2b6c4dc44ef8d46 0x29842808157082e 0x55c20b89eb9372 0x15f416e89ac93db))))))) (q (q (q (q (q (q (w 0x27a4187457d940e 0x2e4c20884151822 0x55e0ab89ed1126 0x15c24f6c58f0f09) (w 0x16543db49ef8aae 0x27ee2ca87b893e7 0x281e4d982811359 0x1ef2517cb8d0ae1)) (q (w 0x16543b24a478b2a 0x243c4d989ac94a7 0x9643c04a5b8b02 0x2a4e2c78b4694db) (w 0x281e4498a8f140d 0x222c0c5858f0e21 0x11da082c105021e 0x253c28085210136))) (q (q (w 0x11b423489bd1726 0xac45c9488b82ae 0x11a420b888b08d2 0xac44f588928563) (w 0x2e342bf8a070aea 0x2fc452d8503135a 0x55c15888931372 0x55c2ca879882af)) (q (w 0x245c0f98b488563 0x11cc15884910ca2 0x303c1de84349117 0x13cc33686710b2e) (w 0x2d240cb81f703de 0x195c3288637122e 0x9743194651869a 0x19b42794633877a)))) (q (q (q (w 0x7dc0f789928caf 0x264e5e582b883df 0x7bc5a4866b0b5a 0x14a24f5c34d0c66) (w 0x199431a88b707c2 0x7bc2cf8b490772 0x27ac08981110b2e 0xc4c18a86510fca)) (q (w 0x142c243888b05f2 0x121e23982b11372 0x109c54b83e11241 0x18d626a8665116e) (w 0x264a328c5950f69 0x18ca089c11303ee 0x18d421741118222 0x1a4430c83b9086a))) (q (q (w 0xc4c08981110b46 0x1f942498491003e 0x16b432986370fc6 0x135433586650cd2) (w 0x1474253856b090e 0x11cc53083730a02 0x1944449855f1372 0x13ba00fc2b1069a)) (q (w 0x217400f8a470a9a 0x2b9a00fc9b91126 0x27ec00f841915ca 0x27cc4dc889302ae) (w 0x7c5728a4a803f 0x15f200fc9b91126 0x224c28e86b50ad6 0x7c42d8acb1372))))) (q (q (q (q (w 0x277a00fc9b91126 0x224c00f81139596 0xa94423401f9372 0x14e413d80c5135a) (w 0x27ea062c8931106 0xb3451082b903e6 0x7a13dc85b1372 0x253c00f42a58822)) (q (w 0xa942458c108627 0xa9600f82d70682 0x2a4a1a0c58f0fa1 0xa941a084bf1366) (w 0x1604487801f05ae 0x140418942a58a3a 0xba44f642a5854a 0xa9420b8b928627))) (q (q (w 0x63c235401f803e 0xa9600f8468831f 0x6f42fd43419372 0x294c4fd89f308e6) (w 0x121e0c5846a885f 0x27ea0bec01f02f9 0xaec16681f30d3e 0x2d4c2f585f51222)) (q (w 0x5f442d8a5304b2 0xfec17480d501de 0x5f61a083b7003e 0x272c15dc5ef0ae1) (w 0x11ac08283128afb 0x10ba082c01f1126 0xc442938a491436 0xa941fd80d507ee)))) (q (q (q (w 0x277c4db4313803e 0xfec07781570626 0xc4c5db442f803e 0xfec2ab80ef085e) (w 0x55c0be81050afa 0x10841db8341003e 0x14e425d8bc281df 0xb5c523888d0a9a)) (q (w 0x7c4ee4105803e 0xedc077810502fb 0x26cc17240ef8682 0x464516890f0b02) (w 0xc4e0ab843d11c6 0xedc07782a510ba 0xc4c1a040ef8682 0x150c23989208627))) (q (q (w 0x13ac50c857113e6 0x22342408a4713f6 0x13d41a38893003e 0x10bc4f7830e885f) (w 0x17ae449801f0a02 0x4a42bf895d0af1 0x224c00f830f0aae 0x7c2b8406d80da)) (q (w 0x1a1c52945799126 0x2864215885b13e6 0x150c2ac89ad0252 0x12042f5806d0af2) (w 0x224c00f888d148e 0x27ec280850309d6 0x131445e406d89ea 0x3bc1a0850100da)))))) (q (q (q (q (q (w 0x2c42036c3131126 0x124c26d80b1008e 0x2054485827b056a 0xbe434586890b5a) (w 0x216c342852903e6 0xb3416e84730402 0x291c2a189fb135a 0x1a8c1df890f0b02)) (q (w 0x2804543847f13e6 0x129c26284c70976 0x147a058c6511126 0x1472094c581042a) (w 0x3bc189806d0162 0x14741a0406d8682 0x15ec2ab8b228163 0x1b400f8157139a))) (q (q (w 0xd0405884bb098a 0x3142f240b19126 0x303a062c893003e 0x1f943f18435062a) (w 0x194c31b868f0922 0x248433286690a96 0x314523847309aa 0x155c1398a6b10b6)) (q (w 0x26b44f9847d07aa 0x131426384bb061e 0x224c2af8341094e 0x2482100c9fb069a) (w 0x291c1a6847312be 0x9ee449801f111a 0x27cc4b086790939 0x804446848104f6)))) (q (q (q (w 0x140c28084f513f6 0xd0400f80b109d6 0x1b442e889301de 0x13d42408a688163) (w 0x26b410a85808403 0x15dc10089ab03b6 0x7c4e584bb0ab2 0x224c05881050a4e)) (q (w 0x1ad452d427b8682 0xc4e1a082b59126 0x11cc49085430af9 0x13ac27a89fb069a) (w 0x41413d89f30626 0x224c036885d0162 0x3bc1a0801f02ae 0x269c1c8406d854a))) (q (q (w 0x10f41a380f90163 0x20c42a40ef8872 0x4a2082c06d054a 0x4a625089ad0a06) (w 0xd0400f817d0856 0xd1c07c874684f7 0x2f22152c439087a 0x140452d431389ea)) (q (w 0x12ec2f783c3061e 0x7c215815704f6 0x4a213dc17d0682 0x7c215827b098a) (w 0xe52094c17d0682 0xffc21f8311068e 0x54c0a880d501f2 0x1a2c34488230c4a))))) (q (q (q (q (w 0x26044b989ac84f7 0x21444fd43bf803e 0x11c453489f308e6 0x5f41a0801f0a52) (w 0x15d414083be8a97 0x27ea1dfc01f0afe 0x26b44f98a7508e6 0xd0400f82dd14d2)) (q (w 0x14b22bcc47102fa 0x172e3a9857d8b96 0x14a41db89071275 0x172c12c885b0af2) (w 0x215413d812914a6 0x150c00f810500da 0xefc2a68a470ab2 0xa4c4fd412982fa))) (q (q (w 0x27cc23f8313076e 0x15dc5fd84c50bde 0x215413d834102ae 0x150c00f810500da) (w 0x5f41df854d148e 0xedc217854a8527 0x16042808a2d061e 0x291c149856d0252)) (q (w 0xefc2a185570a9a 0xd0400f815704f6 0x1b442a810502fa 0x21540b688568253) (w 0x11a4036812902af 0x29d42404129803e 0x9ee263888d1386 0xd340a9888f0729)))) (q (q (q (w 0x217452989fb01ba 0x285c23488570622 0x41453a89730aae 0x6ac0eb842b0252) (w 0xd04263888d00da 0x55a0d5c17d003e 0x58c23581ab00da 0x11aa0d5c01f0356)) (q (w 0x26b2149c163003e 0xa4c0ab431396ae 0x11cc4f3415780da 0x20c452384eb0b7a) (w 0x216c5d78585069a 0x268453582e113f6 0x2d5c4f989ad171a 0x4140be83410976))) (q (q (w 0x1b442a81570356 0x28ba149c12910ba 0xd041498313003e 0x7ba149c1ab02fa) (w 0x135426d8a390fca 0x245c32983150222 0x112c1c2874708e6 0x43c52385bd0b7e)) (q (w 0x216c1a680c51066 0x268453589fb08fa 0x41428581af171a 0x2174036885502ae) (w 0x27cc25382930252 0x3160be83410976 0x3144d685030569 0x228a062c1ab0682)))))))) (q (q (q (q (q (q (q (w 0xc4450b41118b2a 0x7c062888d0e8e 0x4a4149811102fa 0x1b442a8157020a) (w 0xd3445789fa8223 0x15c42ab8111068e 0x4a442e817d003e 0x96443d4111818a)) (q (w 0x29ac42b8a5310b6 0x291c08889ad0942 0x5f400f80c5111a 0x21540ab81ab020a) (w 0x18c4418406d80da 0xb5c03640c5821e 0xac2036c34102fa 0x7e00f806d08d2))) (q (q (w 0x156413d8bdd16c1 0x298c187406d9396 0x2f744ef8b4d0a02 0x258413d855900da) (w 0xba42c3406d9396 0x245c17b856f167a 0x1aa422c86ab0c06 0x20fa082c22f003e)) (q (w 0x11cc082411188b2 0x237c2348b8316ee 0x44007800b16ba 0x13ac2818a8f0ab2) (w 0x213428e85770ae2 0x1352082c88d0a46 0x194c48b84910cce 0x237c23986ad0d56)))) (q (q (q (w 0x1a4c5ae8b831106 0x13ac28184f5169a 0x41426384a7003e 0x2384037883a8253) (w 0xc445f682e7073e 0x194c2498491037a 0x7c2c486ad0bc2 0x220c46f8473094e)) (q (w 0x23ac33f8b4d0d26 0x3c0058b5f1706 0x131c2858b4d0022 0x4a4290822f020a) (w 0x41603881508023 0x2e443be88630eb9 0x444d9858082af 0x460368a770252))) (q (q (w 0x180a094c4590c7d 0x7c11e417d88b2 0x1de435087048357 0xa645b04293803e) (w 0x1a8214cc42b15ae 0x14145ab870101ee 0x1dd207bc4590c06 0xa642ab80f705ce)) (q (w 0x7c2158ad716c2 0x3de00886e50022 0x183c18880d507f9 0x194c2b884a70922) (w 0x14bc2a183b70d5a 0x22dc3ce82590a56 0x1b407b87610d5a 0x2d8214cc01f0022))))) (q (q (q (q (w 0xac62c082dd14e6 0x156414c8775145a 0x7c2a187fd076e 0x207a15ac0110f46) (w 0xc3c1a581cd065e 0x140426a84d716c2 0xee415884eb0a06 0x1cec3cd82b50f2e)) (q (w 0x1dd426986ab122e 0x1ff42ab85590532 0x22dc2a1852b04a2 0x1d843d1801f0d5a) (w 0x124a14cc01101ee 0xa642b884a716c6 0x3dc35686530f3a 0xa6600f801100da))) (q (q (w 0x3de07b854d0275 0x3dc3d184730531 0x443ce84d308fa 0x23dc3cf40f780da) (w 0x2d8209dc01101ee 0x15642c082110d6a 0x1e7c27a88eb0276 0x11fa09dc01101ee)) (q (w 0x1e7c27a813b139a 0x1b6036801101ee 0x3de06e816d0e89 0x16a209dc16d062d) (w 0x220435542998476 0xad607f880e8563 0x15da16bc9630d5d 0x1aba141c5710506)))) (q (q (q (w 0x20c2ec43139216 0x3da18bc23b1052 0x8ec08840f78476 0x98613a8260865f) (w 0x1ac21a0c1d113f1 0x794050434b8c4e 0xb5e1a682d683cb 0xb1e29a82c70879)) (q (w 0x10d21c2c2cd0355 0x21ac35743b9869a 0x162c4748768877f 0x7c27f43fd8ee2) (w 0x40e20a81028857 0x105621c89f70879 0x1aaa217c1670d41 0xc4c26d444b803e))) (q (q (w 0x131600f81108627 0x131e3d7810f0f01 0x1b229ac2590fd1 0x13543c7454b9496) (w 0x13e22b6c2fb05fe 0x148a27cc7f3021e 0x7c42941e583ca 0x6f40f2822f0af3)) (q (w 0x106c27c41e58ede 0x162444488230837 0xbac395801f0896 0x1343d8830f03ca) (w 0xd1c49b8ba306ba 0x1e0c18d8327073a 0x1361cf83250f9e 0x14840f2c22f0221)))))) (q (q (q (q (q (w 0xc9e0f984d909d6 0x29743d8841b061d 0x208c19387d51852 0x112c2c48889122e) (w 0x24dc175872b003e 0x11fc18d839d068e 0xc9e1cf83250f06 0x125425381e50a45)) (q (w 0x6f400f86ad0ca6 0xc4449b83270ede 0x7961cf83250f9e 0x79454e88670099) (w 0x1e0c1cf832508fe 0xc3c49987dc809b 0x16042a183811762 0x21f43fb82cd0afe))) (q (q (w 0x1343ec801f0d5a 0x1f3c49b839d0636 0x1f62026c39f064a 0xf7a0f2c93710e6) (w 0xb3c2e4868d12f2 0x8d430687f705e6 0x1624356822f0462 0x24dc3aa87c70cb2)) (q (w 0x79400f82e90f06 0x5f60be86a083cb 0x24dc236818b0e1e 0x62e00f82e90f06) (w 0x1e0c49b862f0fe9 0x62c3de801f05d2 0x62e0f287dd0806 0x1ec04080370519)))) (q (q (q (w 0xe342f88231046a 0x1f540f9858910a6 0x6f43c187c70f26 0xba423f87cf131e) (w 0x1b400f82eb0ede 0xc9e0f287dd0316 0xc9c25d82010a39 0x62e0f287dd0316)) (q (w 0x8ec00f89370221 0x62e0c587d903cb 0x8062c0821109c9 0x3e408788690f61) (w 0x20c2108c18b0e56 0x134037832792d2 0x1e0c0c5872b126e 0x1264426404d803e))) (q (q (w 0x30a44b8847f06bb 0x2c1c58143df9746 0x8b40a8801b174a 0x180c0f9883b0d92) (w 0x162441185e108b2 0x243c46f441b803e 0x13ac2908247048a 0x1bc1ce834709b2)) (q (w 0x7cc35589170836 0x1343d883df0faa 0x24dc3aa87c70f26 0x7c3c1818b0e56) (w 0x106a026c1e50fb2 0xb3c2ce424580e2 0x183c0a68bad056e 0x7c2c485ad006e))))) (q (q (q (q (w 0x1e4c12287d487bf 0x1cac49b87550f8e 0x13436987830316 0x62c038872a848b) (w 0x13e64b48150892b 0x1cac49b8211092a 0x1b4c122801f0316 0x1a7a026c783009a)) (q (w 0x2f5c4774211859a 0x91600f89370b12 0x20c20d44958fb2 0x1d5449b818b0e56) (w 0x12543ea87930f8e 0x1e0c02687a303ca 0x79618e8398809b 0x77e5da81df1099))) (q (q (w 0x15da20dc0dd0e3d 0x12562b9855712ae 0x1eda2bbc0830729 0x4043d64585913e) (w 0x16a600f86b08203 0x15da1e9c3e507a5 0x1eea1f2c8c7111e 0x9b22dec915168a)) (q (w 0x18c05145c985be 0x1ee41a680b080c7 0xa8c2a88ba68b97 0xf3c07584008547) (w 0xf0c21e45d9864a 0xe2453080108bd7 0xf2c24d847c8bdf 0x22404a449b90ee)))) (q (q (q (w 0x17d62a68538812b 0x2e1a2f1c0090bc5 0x6244b745fb8b26 0x1562c680548c5f) (w 0x14da1f9c5ed07e5 0x5b420d45378bda 0x18ce0a4889a8837 0x3da1a0c4850681)) (q (w 0x1c04a40f78b26 0x18d62808580812b 0x7ba328c5951175 0x164c14c41ef832e) (w 0x163e2c789648533 0x15217ac01f05e9 0x162c44b40558abe 0x16462c888a68b17))) (q (q (w 0x5a2081c4170205 0xb6c5a641698b1a 0x8c41a042dd85ba 0x56c01484768b1b) (w 0xa5614a853c8053 0x13dc2908c130a39 0x43c3ba45938fd6 0xee2332c71d0f2e)) (q (w 0x30ec0a843b9821e 0x9ac2a046679066 0x2d44396426b879e 0x164c4ec46698e4a) (w 0x1ca40c186b88b27 0x1c84392872d0db2 0x1e9c2e587988307 0xc5c3dd45cb8e42))))))) (q (q (q (q (q (q (w 0x1f6a342c7210f32 0x24d442146878b22 0x86c4e64689904e 0x24e40a8421b975e) (w 0x1a365c787208d17 0x1a3e39480830f41 0x2c5a094c01f0251 0x1acc1a046a38aaa)) (q (w 0x1aa611c86c68683 0x11c43568653092d 0x138c0bb84e88d67 0x138e51e84e682ef) (w 0x134623184d108c1 0x1ad2273c3a70f01 0x68c2a044e989ee 0xfec21e88210176))) (q (q (w 0x25d41e5802d06d2 0x9fc502853c8d6b 0x1ce4187427f8aaa 0x9fe13f8693169a) (w 0x12618d80491291 0x15023a2c635061d 0x9a41e785d908fa 0x1d4e1a6839084d3)) (q (w 0x1ddc07f8b7b0dfd 0x140c49247b196ca 0x1f8e2a689728f9f 0x21c23f2c2d30e01) (w 0x276c264481f83e6 0x12a436644c989ea 0x30043b144a98daa 0xeae1d5874a9043)))) (q (q (q (w 0x21941cf80530ff5 0x1a1c3df474b9522 0x5e437a46878f4a 0x20ce004892a8ff7) (w 0xdd61ba837d09a9 0x1a9a100c4fd0401 0x2ebc2f287e30502 0x2cbc34b8a428503)) (q (w 0x8121bec47b0642 0x8161e28739161a 0x2d32265c4cb0c05 0x1f3c25188a515be) (w 0xc3c19084bd1432 0x5fc37445e58c6a 0x11cc3be46978dae 0x24c43b546a78efe))) (q (q (w 0x1f3e5288a4a8daf 0xd2a3f1c01f0b11 0x17540fc483f803e 0x17561e58a0a83f3) (w 0x1aca423c5ab0b51 0x86c14046b3803e 0x2c3c597830e8503 0x34c142814490a3)) (q (w 0x10d2142c00d00c2 0x8e44774855821e 0x1b44038872890af 0x217649a811090b7) (w 0x219e0f4822f10a5 0x166243dc2eb0955 0x27345614599804a 0x26c453083590702))))) (q (q (q (q (w 0x2415380f112a6 0x222e07889529103 0x582150c2a90541 0x11da154c117010e) (w 0x2d3430e488f811e 0xbc24f461d9686 0x56c5528afc805f 0xa542ba48938bf2)) (q (w 0xa561e2854f07f6 0x8640fe454f861e 0x265210ccbab06b6 0x2440d183cf01d2) (w 0xaa2048c4770126 0x2bac38542a98312 0x126405e8400912f 0x1d3205ec5390a7a))) (q (q (w 0x66e0cb819b1692 0x2e7244dcb071765 0x227e35786c91216 0x614451c01f065d) (w 0xf8419c8340914f 0x1f7c40c82790412 0x119c1bd823d0222 0x1e4c3aa812908c6)) (q (w 0x229c2078185003e 0x37446341298de6 0x22ee155804c8683 0x29ac5f8895b0a41) (w 0x22ec3c187dd045e 0x4a609486f304c6 0x1363b782e70099 0x1bcc09488a70fb1)))) (q (q (q (w 0x110c1d286188253 0x2474472829f0fea 0x4423b7c6b10c86 0x8e41314783846a) (w 0x4a609486f30da6 0x1f6235ec01f0d79 0x7c22c47dd865e 0x1f7245dc603114f)) (q (w 0x91649b801f048a 0x165c58182d50479 0x36c456870f01f6 0x21d4477815101ae) (w 0x215c36988230106 0x1e4c3e3818b0e56 0x24dc00f85890eaa 0x3ee37981290f7a))) (q (q (w 0x4a63648221113d 0x13ac09480dd0099 0x4443ec822f0a42 0x1cac07d87a3065e) (w 0x24dc12287d50316 0x10d2026c01f0de6 0x18dc08485c5015e 0x26cc4f240fb8d62)) (q (w 0x4a6212838e8223 0x183a0c5c92d11c9 0x7c2e2823d055e 0x91618486a4847b) (w 0x261a039c16b00e5 0x10f41db843f068e 0x9541dd852e865f 0x19b433785970ba6)))))) (q (q (q (q (q (w 0x74428784f30a92 0xcd402180190416 0x178459f822d10a6 0x234435788150b12) (w 0x11cc18983790d56 0x15fc2e488948033 0xba400f87df0a86 0x26d444a86f484ab)) (q (w 0x160219ac4170806 0x13ac4a642c38586 0x13ce192874a8777 0x11a21a5c34b124d) (w 0x7c0be4335866a 0x143e275891282fb 0x1322e4c8890895 0xbbc42945d39212))) (q (q (w 0x11142cf466f90e2 0x4a423046a58886 0x20e41a7804c8253 0x4a423883a508be) (w 0x10040de8311092e 0xba40b086df01f2 0x24076808b05d6 0xedc0b186eb0db6)) (q (w 0x1b7c06a8b2c8253 0xe241db82eb127a 0x2aec2c485f10916 0x189c09486e90b2a) (w 0x20542d486430c6e 0x16541aa8abb0d5e 0x2ed426841298dd2 0xd34212822f0dde)))) (q (q (q (w 0x6fc18a83950456 0x190c2f081290102 0x16542d485890c4e 0x57c25841298dd2) (w 0x100c1fd83f716b2 0x1ba455d86970252 0x4a61db816306aa 0x2c721a7c2850c5d)) (q (w 0x1ba455d808702c6 0x118634b835500c2 0x45c31783eb0509 0xedc23083f7050b) (w 0x2aec0b183550d2e 0x10b432244618dd2 0x189c0da839505de 0x10b612c85a90b12))) (q (q (w 0xd34377847b0439 0x16a43138395068e 0x584037842d009a 0xcac36e80a9022a) (w 0x11845ac84010622 0xba417585b90dbe 0x165437586e30db6 0x58c3748abb0d2e)) (q (w 0x4a609486ed076e 0x1bbc4bf845f0ea5 0x6d411d86f10d3e 0x1bac37186db0b12) (w 0x2ebc026442d8b2a 0x1ac4313842c88bf 0x2a42fb816100de 0x2aec2ca81630dba))))) (q (q (q (q (w 0x22c5ac8160885b 0x58c17586df085a 0x10b60b1886f1576 0x13ac27a89bb0de1) (w 0x10d41a686ef0b02 0x116435886770c6e 0x10b621680f90b2a 0x16542c4860d0965)) (q (w 0x13d448986ee88b3 0x1bc4123852109d6 0x1654357890b08b2 0xb8c1708b5b059a) (w 0x4a417485b9085a 0xd543748abb0d2e 0x10b6530854e8253 0x267222cc0691639))) (q (q (w 0x1b72230c30f0636 0x2c740308b5915aa 0x12c6047899d166e 0x1b92259c69b0099) (w 0x2aec34b81290962 0x4a6374816306aa 0x110612c844111ad 0x1b72258ca670099)) (q (w 0x10f40b083cd0116 0x17ac1a744d196b2 0x4a4373811909a2 0x58c1aa8abb0d2e) (w 0x21dc02644d18dd2 0x162606e83348a9f 0x1322a0c5410099 0x20cc0264595909e)))) (q (q (q (w 0x191654f84c48bef 0x1e04417816509fd 0x20c27c44ff803e 0x85450444f9803e) (w 0x10c435c4217842e 0x6040b886d88863 0x24fc39644318862 0xf2e1e5804c8d2f)) (q (w 0x1322a8c5510099 0x14ec02645558aaa 0x14e629c804c8a77 0x13229ec53d0099) (w 0x2104026447b88f6 0x120629384808d37 0x132299c5330099 0x7c17b45318a62))) (q (q (w 0xbc600f82f085ef 0x118a233c01f08cd 0x15340264463803e 0x154e2a9804c8a9b) (w 0x158a2b3c01f0acd 0x7c2b24563803e 0xf161e2804c8acb 0x1321e4c3c90099)) (q (w 0x7c28b43cf879e 0x145600f85148a2f 0x9ba232c01f08c9 0x7c179426f8a4e) (w 0x1aae00f86c885e7 0x11e2358c01f0e3d 0x149c23f44798a4e 0x1b2600f88cc88ff))))))))) (q (q (q (q (q (q (q (q (w 0x232a14fc01f053d 0x7c0b946d3803e 0x183e00f860e82e7 0x285a36dc9cd0099) (w 0x289c02646f38a4e 0x1c7e400804c8e1f 0x1ab2395c01f0fbd 0x7c35746ad803e)) (q (w 0x1d2e00f897e8d5f 0x1323aac01f0fd1 0x7c2e247398e72 0x1e4e512804c8b8b) (w 0x1323d1c5271435 0x2aac02647bd950a 0x1f562938a128f8f 0x1323ecc52714a1))) (q (q (w 0x149c4f147dd95da 0x1fa600f8b068fbf 0x132400c01f11a9 0x22840264833919e) (w 0x1fd600f87f49083 0x992267c01f099d 0x7c3fe4265803e 0x213e4a1804c8ffb)) (q (w 0x132429c9470099 0x32c026486f9106 0x326064804c8197 0x132406c01f1019) (w 0x205c0264877925e 0x220e514804c902f 0x13244fcb690099 0x1c5402648399072)))) (q (q (q (w 0x2286526804c8e2b 0x2122465c01f1349 0x28ac0264849803e 0x233e4e3804c919b) (w 0x13246acbb90099 0x7c45943d187a2 0x218e00f88629167 0x21b243ac01f10e9)) (q (w 0x7c438486d803e 0x237e00f8c1890e3 0x19ea42cc01f10b1 0x149c2ae467b8a4e) (w 0x1846308804c8abb 0x132109c5270425 0x7c40c46218c42 0x23a6621804c9033))) (q (q (w 0x132483ca7d0099 0x7c46041e783ce 0xa2629382889183 0x2484c52712cd) (w 0x28740264001803e 0x4ee00f813a9227 0x1321c6c01f0719 0x334026448f891e)) (q (w 0x24564ba804c819b 0x13201ac0350099 0x7c34e458f8b1e 0xee01d804c8d3b) (w 0x23ba48ec01f1239 0x7c0da48ef803e 0x55e00f8156836b 0x1322fac5f50099))))) (q (q (q (q (w 0x7c217488d911a 0xefe00f83be885f 0x106a29ac01f0a69 0x7c350441b803e) (w 0x52e00f814a8d43 0x132189c01f0625 0x7c16b42c7858e 0xa8e151804c85af)) (q (w 0x132490c5271585 0x7c158449b8936 0xf4e29383d28563 0x1a2a2ecc5d90099) (w 0x86c026468b803e 0x1ad635a804c8437 0x132264c4c90099 0x7c1d546a38d46))) (q (q (w 0x249600f897a8757 0xc9a334c01f0cd1 0x9a40264327803e 0x9ae135804c84d3) (w 0x13213fc27f0099 0x2efc02645e58bca 0x1e0e00f8782924f 0x207a1bec37d0099)) (q (w 0x2f4026481f803e 0x2146428804c817b 0x832048c0910099 0x7c42e420d803e) (w 0x1dbe00f876e90bb 0x132433c01f10cd 0xa5402642818502 0x816102804c852b)))) (q (q (q (w 0x215a495c96d0099 0x7c44d4857803e 0x149e29387ce9137 0x3ea2eac5d50099) (w 0x7c21d40fb803e 0x6600f80188877 0x19ba1a5c01f0695 0x10b4026401f803e)) (q (w 0x10b64178780809b 0x107c1f783430061 0x11cc5a44031946a 0x15fc280855a883f) (w 0x11cc5cf455b8b02 0x1e743cf866f8d5e 0xb5c5b584d68f9f 0x1dda417c6af1216))) (q (q (w 0x1df2496c77505ae 0xac2497c77f04ca 0x16b41298a5f04f2 0x4c40a249318fc6) (w 0x22b436340b5816a 0x6043d387030263 0x516373875b02f2 0x1dfc3be8c150eb9)) (q (w 0x4e61d78138926f 0x183a094c1850251 0x964492493984b2 0xe642c887609277) (w 0xe04541876d07de 0x1d9420185810a02 0x1db249fca61082e 0x250e166850110fa)))))) (q (q (q (q (q (w 0x21f421585250ed9 0xb344a1857b0ad6 0xa7a49fca61127e 0x100c49f8763088e) (w 0x1b7c20b876502f6 0x100c14f417b8dfa 0xc94590839e9287 0x16441d987610d7e)) (q (w 0x251c4c4876c928f 0x1d8c40888a70fea 0x1bf42018943088e 0x1bf457c817b0ee2) (w 0xcd40bc88949023 0x1bf420188110eca 0x1db2408c17b0ee2 0x1dc420189e1048a))) (q (q (w 0x5e4408876902f6 0x204637e894f066a 0x1dc44a1c4031129 0x20443b2817f128f) (w 0x1db20bdc6fd02f6 0x1d74169887d0fb2 0x5fc0be875c9023 0x20424abc17b0dfa)) (q (w 0x1d9420b833502f2 0x20460bd86fd12ae 0x253c3b2817f0355 0x5ec3ae86fd05a6) (w 0x105c4a3417b9022 0x5ec45686bf02d6 0x5ec4aa86df0e2e 0xb444cf84c482d7)))) (q (q (q (w 0x15142a381ab0c32 0x1d942c888f482ff 0x1d92408c40302d6 0x23d636f81851676) (w 0x1b7c47a816d0e2d 0x23d457a86be91eb 0x251e126853c91eb 0x2bba4abc0f90b89)) (q (w 0x23d435e495b81aa 0x1c424afc8ad0d7e 0x61426847fb8ff6 0x259640a86ae92c7) (w 0x1c06380817d0ee9 0x14aa4b3c23517c5 0x1fe417948f191e2 0x3fc27c47f98aca))) (q (q (w 0xc9c38b496982ce 0xcfa4b6c75d0ec6 0x17c43f1433f8676 0x25c617588f492df) (w 0x27c58e834307ed 0x2026074880892e7 0x1452220c2ef0881 0x17ec11d86091156)) (q (w 0x20cc489871492eb 0x28659c80a09067 0x253c54182c30879 0x322161c54f0796) (w 0x326419854f058e 0x1b4c1d3894d0ed9 0xd7c26e876514c2 0xcac3b0847d0c42))))) (q (q (q (q (w 0x10044a983110646 0xd1c06483cb11ea 0xb1e0658403122a 0x23d407685c50e2d) (w 0x10f407c82c701aa 0x14342b142c78796 0x19843fb838f09aa 0x1a8430186070c46)) (q (w 0x14743b686db0ee2 0x1d84196876b0932 0xc3c541835906be 0xcec201854307d2) (w 0x24ac37e853d0622 0x12c4060875d0802 0xb1c39883d10176 0x245421e834700ae))) (q (q (w 0x32423883cb11ea 0xb1e2a189468193 0x1d8219dc4f50db5 0x277c3ec43598052) (w 0xd641d3876d0a02 0x5ac3b287f50902 0x1f621c7c8f50806 0x16441e8c76d15ca)) (q (w 0x100c0b5876511ea 0x158e50c830e8a1b 0x1204286863907aa 0x5ec099875f0ece) (w 0x16443b6829f06f6 0x1d9420188f50fea 0x5fc32a43d582d6 0x1cac0e882090672)))) (q (q (q (w 0x1b7c17b8a151032 0x298422286030ee2 0x1d8c14f88a70fea 0x1d7c39787670806) (w 0x1d940bd813311ea 0xce431c417f82d6 0x1d7c3b386c91032 0x1ab43fb817b0266)) (q (w 0x1d9414f87f506f6 0x1dc447a840302d6 0x5fe530817f0842 0x108436b83d506b1) (w 0x14a4238899908e2 0x1d9c31c83e107b2 0x5ec1b981330ebe 0x1d9414f842102fe))) (q (q (w 0x22dc47a840302d6 0xebc1e843398d5a 0x23d420187f50672 0xce60bf816b0eca) (w 0xd660bf816b141d 0x110c45b84251579 0xa7c35683130762 0x1d7c3b386d70fea)) (q (w 0x204a1bdc76b11ea 0xea403a8467110e 0x2dc41bd80290ec2 0x1db21bdc8f50902) (w 0x182c321875709d2 0x2c2c166823905ea 0x13ec537890f0b02 0x157c1b9837b11ea))))))) (q (q (q (q (q (q (w 0x2c2c123881086f7 0x2d5c280858105c2 0x1d9447a83a70eda 0xec60bf817b02d6) (w 0x2dc41c786d70625 0x5fc1a3835b0ed6 0x1dac5b8866e871f 0xe1c3b484eb09f6)) (q (w 0xec43b0838f10ca 0x100c1bd86bf00d2 0x5ec19c876306b2 0x1fd40b5876502fe) (w 0x5ac3b288f50806 0xd6647a85908673 0x245c3fe842509a9 0x24fc3b1829f0896))) (q (q (w 0x1dac275854311ea 0xd643b088650dae 0xc343a2876d13ea 0x100c0b587650612) (w 0xb7c2c084fb0702 0x283c0bf817b0672 0x9ba0b5c17f02d6 0x22dc356417b84fa)) (q (w 0x9be13d828282ff 0xa2209cc1391019 0x90c28b427b81e2 0x14c1cc42838766) (w 0x9405f861b07ea 0xa26451872880a7 0x14e1fa8053073d 0x1b0444c810f0c61)))) (q (q (q (w 0x4c1b282e70d8e 0x1c43554013868e 0xe6421883b70026 0x2fc02983f1054e) (w 0x228c3c0401381aa 0x4e04480128613 0x1b740b68b990d55 0x3541f882a70026)) (q (w 0x10c2009c053017e 0x12ac029c26d115a 0x4e1fa80128673 0x2fc0098a9101e5) (w 0x18dc21a401387e2 0x13321acc5a9017f 0x7cc1c643658a9a 0x57c1fa839e86f7))) (q (q (w 0x100c14040138026 0xe3e173875e82bf 0xc4a1d8c83f0aed 0xbfc17d83b383e6) (w 0x1c6a1eac77307a3 0x189c2bb83e185d2 0xbec17c85a907aa 0x298427943f58f0e)) (q (w 0x277a233caaf084b 0x112c48b856d09d6 0x100c27944cd89a6 0x1474253881909d3) (w 0x15b427584cd0f2a 0x134c1fa844b122e 0x133610882f287eb 0x143617e82ff11f9))))) (q (q (q (q (w 0x145e23d8a5d10a1 0x147617e82fb10a9 0xec20bfc17f0a19 0x292a1d8c2fb05f2) (w 0x1e3c19284f31566 0xec43c3450d87ea 0xf84286c50d0adb 0xf8423d8bce87c3)) (q (w 0x1e3c27a83f50f1e 0x2abc3ea43e187ea 0xfd627984f51496 0x1dca1f0c17f07c1) (w 0x143438d83e105d2 0x14361e5881c87c3 0x125a0bfc17f0ee5 0xbfc17c81bd12ca))) (q (q (w 0xf861f0861b8f1a 0x1e2a310c16d0dc5 0x5c40ba86c3115a 0x20a2318c71b04da) (w 0x180c1f087910c42 0x1956174871b114e 0x1e2a330c1c50ba5 0x1f8403a86c31676)) (q (w 0xec4312871b072a 0x1e4417d82f90d5e 0x19540bf439587c2 0xf8623d802882ff) (w 0xe543c3828b0c36 0x19541ea878f02fe 0xe562e4851c82ff 0x17263b9850d0f12)))) (q (q (q (w 0xc3a1c0c381061d 0x18040e38a430aa6 0x241c30889d10a6e 0x14de0bf875f08f6) (w 0xb9c187835f0439 0x241c30081c71486 0x29040bf875f08f6 0xf2623d85370792)) (q (w 0x1d7c1e882e70ee5 0xf241e8c78f02fe 0xe3e0bf838e8793 0x270229bc2eb0e35) (w 0x1e3417f82f912ca 0x21f4166845e8c23 0x1e5417586310c37 0x5fc3af83c90c22))) (q (q (w 0x3541f287868793 0x11b449585c902c6 0x1c6c1e589d1129e 0xbec17c82e705d6) (w 0xf961e8817f0ebe 0x17b21e4c3c90f21 0x20c3a345c98796 0x5d417d82f901f2)) (q (w 0x1c541f2878b0e36 0xbe647485c90f0e 0xf2435a835f1495 0x28436145c9922a) (w 0x21040b980230706 0x10043c3836f0a9e 0x3c4445847d0806 0x1d7c2ea89f10196)))))) (q (q (q (q (q (w 0xbe41f2878b02fe 0x3e448a83c90e36 0x2862e483cb087a 0xdbc2008a831625) (w 0x9a407589070bc6 0x24542e480a10c02 0xf2c1e4817f0ebe 0x5fc3af82eb05f2)) (q (w 0x5fc175875e8143 0x1534277828081e3 0xbac1ca871a82e7 0xe3c3b9817f0ebe) (w 0x112a050c0a10f12 0xbf417f82698bba 0xb4c40242f98142 0x1e1c51f87888707))) (q (q (w 0xf541d8851d0f1e 0x112c44482e70ee6 0x3c438d80a108fe 0x11da1c7c17f0ebe) (w 0xbec062839580de 0x3c438d817505fa 0x542062c38f0f16 0x2c6c2d5823713fe)) (q (w 0x1e2c078871b02ea 0x1dcc062878906c6 0xb9c078871b0ada 0x3161e8817f0ebe) (w 0x5fc3af83b10a6d 0x206413b858c81e3 0xbe43fe84c51146 0x13cc20184170f2a)))) (q (q (q (w 0x1cdc17f80f10f0e 0x314050830105fa 0x188429b40a18916 0xe3c050817f0ebe) (w 0x31623d884e8143 0x1fac44288670a41 0x3141be830f0fba 0x1c23d871f0366)) (q (w 0x71c23d84b30ba6 0x11ec0e440c58ba6 0x214411940c5818a 0x3142e9847b0fd6) (w 0x164466817681e3 0x1c7c0ec847b01e2 0x2cca078c0c50ba6 0xb9c10e81fd09c2))) (q (q (w 0x31607880c508f6 0x1fac078c85108d1 0x31623d80c502ff 0x3c20bfc47b02fd) (w 0xfbc23440f189f6 0xb042a040c5818a 0x1e4c02c80c50b02 0x3160bf847b01e2)) (q (w 0x3c603c810d02a1 0x4de05080d7026d 0x8601082150495 0x13120bfc3e90b05) (w 0x14ba0b8c24302e2 0xbda0ecc4910b5e 0x11920fec1510fce 0x296421f42158746))))) (q (q (q (q (w 0x71c19f83c30467 0x11a2121ca6513e2 0xf3c0cf41038206 0x1b440c386588583) (w 0xbbc09c41878fb6 0x9042fe84470142 0x3ac4ac4139847e 0x8ec11a854885df)) (q (w 0x9d42d2420b8416 0x183c0d587830462 0x2840c282630ede 0x1ad44e8894e85f3) (w 0x5e435042fb8796 0xbf60c088b282f3 0xbfe18788510b9d 0x283c1fd8a450581))) (q (q (w 0x1e4c36d87eb00b2 0x1c3c17f80c509f6 0xafc510405988f6 0x12cc3ee84f50b02) (w 0x21442e987eb038e 0x1c522832b06fa 0x228c3d041c788f6 0x20403d85968583)) (q (w 0x1145d6407b8142 0x1ca2040c0a109f2 0x1e0404082ff85d2 0x2c0c03d822d055a) (w 0xa3432c80ad04ea 0x1db432787db0522 0xb0445187c50ea2 0x1abc43586ad0b4e)))) (q (q (q (w 0xab40d840818356 0xdf6174842c8603 0x58408a8afd0c79 0x165c01f837d0312) (w 0x23c180838d002e 0x354056885d0f9a 0x9d4581864f0522 0x6ac35685a702b2)) (q (w 0x1f6c3b686590f8a 0x54201fc0a10ea2 0x2eb45dd822d008a 0x2c0c584803f0512) (w 0x56414880ad04ea 0x19642d3886b0b56 0x1ab435785a90356 0x1db43a887c50c9e))) (q (q (w 0x1aaa01fc0a10fb6 0x16720acc76d0bbe 0xa441468bad04ea 0x8d40ac822300ee) (w 0x6ac32c85a70462 0x1db43a887c50d5a 0x2b520acc0a10fb6 0x1e0c2d243018312)) (q (w 0x2d821bec0a10ede 0x1a921c7c1df1342 0x16ac1d280f1175a 0x2842d487f5053e) (w 0x1a94199834a874b 0x164a199c0a108ba 0x21e40a7434b9342 0xcac2e943b1851e)))))))) (q (q (q (q (q (q (q (w 0x170a015c1c70056 0x1b4438688ad0956 0xb9c3b68073056a 0x211c3d087290de2) (w 0x35401280ed073e 0x1292012c32b0f5e 0x1d2c41589f50a62 0xcac0128401076e)) (q (w 0x1ce01587d30f5e 0x105c3ed8aa71031 0x291420180730f76 0xbfa012c32b004a) (w 0x17c4148807381ba 0x6cc3b686f10fc6 0x106a012c2e7004a 0x24c39486f1126a))) (q (q (w 0x1e8423b8b3700de 0x96173876d004a 0x1d4437880dd05f1 0xba4394876d0f8a) (w 0x18f2049c7bb0f5e 0x6aa0e3c12b025a 0x88449442b5885a 0x16a427f88710b56)) (q (w 0x10b438687810e52 0x49409580f902ca 0x59415a411d823a 0x153c59485f6824b) (w 0x2ee06180c10176 0x2002060c60d05e5 0x47421e4165845e 0x1f4c1df883a823b)))) (q (q (q (w 0x234c5f38578877f 0xf2605086af10d6 0x6d208ec3cd0239 0x58c0b0806f0882) (w 0xe5c0e443d18142 0xefc43187cd08f6 0x34004808f126a 0xe5e03787810eda)) (q (w 0x28321dfc0e900b1 0xf564ca815b076e 0xf541f2c64f11ad 0x1f8c2f882590012) (w 0xbac3b6844b11a2 0x1b44180870c87ab 0x180c1cb82fd02f2 0x1bc41ea82eb114e))) (q (q (w 0x5e438642fd8556 0xe5e45386030de2 0x217217ec0e905f9 0x3a40b0830102c6) (w 0x1fa41be43d5822a 0x22b43dd8c1f06fb 0x1f8c30181b50462 0xf540378097114e)) (q (w 0x24175876d072e 0x1f143a880a9001a 0x1e8408e87af0de2 0x360d880a105fa) (w 0x2d2204bc2cd0275 0x117a0d8c34d040e 0x22e204bc6f1012e 0x28400242078142))))) (q (q (q (q (w 0xbf605085a0800b 0x18e21cbc0a10b45 0x28430a43d58142 0x1106050859e8837) (w 0xc1a223c0a10c31 0x2842cb43078142 0x1246050859a88bb 0x6da259c0a11601)) (q (w 0x28402041b78142 0x13860508bba8083 0xda277c0a11759 0x2845d240378142) (w 0x13c605084f089ff 0x5a2224c0a10891 0x28447241698142 0x7be05081ee8a3b))) (q (q (w 0xf7a0dac0a10369 0x2843b743df8142 0x15b6050889a8a6f 0x1a9200cc0a10031) (w 0x2840c545838142 0x118c06086468143 0x117c16682df1056 0x2b8c3f1418b8842)) (q (w 0x164e3b6864f0b1b 0x1ce173876d00e6 0x118a0e3c1c70e29 0x16dc31f80f5026a) (w 0x4ec40785bf0b76 0x1c34378817501ba 0x1eec38a80f90246 0xb9c3b680cb0806)))) (q (q (q (w 0x1c52065c1c705fe 0x2bec386816712ae 0x1ca207ac0d50796 0x3d61e580f511c6) (w 0xb0c19582fb08f9 0x3d40e3892b0802 0x952065c3cb0196 0x3d620b87db0806)) (q (w 0x16a42d582e90b85 0x1cc27982e70f42 0x3d45e080f50de2 0xb9c1b2803e81eb) (w 0x48e22784f30636 0x189c08f82e90d1d 0x1ebc19680590b52 0x1e8418887bb0196))) (q (q (w 0x47e07a83ff0246 0xc84039c0730de1 0x1ca08fc3ff023e 0x96065811f004a) (w 0x3d406582e70125 0x56439440738f42 0xb9c01f8c310122 0x94201818b00e6)) (q (w 0x113c3dd80cb0f5e 0x3542c9402581ea 0x1f6a01fc2e7004a 0x150c29f872b0ad6) (w 0x934148853d0366 0x100c356860f0b4e 0x9400980d509e6 0xfe01f82e70eda)))))) (q (q (q (q (q (w 0x1ce39582c70c1d 0x1f6c06a840307e2 0x940658093082e 0x2463b6803f0f42) (w 0x1f143dd82f90de1 0x35406587af0ea2 0xfc3d0876d004a 0x1ca40c6885c8127)) (q (w 0x24c235816310ea 0xfc3d0802501aa 0x1ec2012c2e70122 0x116c094403f8292) (w 0x24e0d782168123 0xbd2065c1490d11 0x17840a880f597f2 0x16a43f185ab0c1a))) (q (q (w 0x1ae411c81c0823f 0x4a622e84408247 0x2fa209ac32b157d 0x259459f41678472) (w 0x13dc028821882eb 0x62e1d380ee80a3 0x39a00cc0190cdd 0x29b43b640e78a6e)) (q (w 0x6be30182f6831b 0x70612c80dd0761 0x71e488884b05e5 0xef42238351072d) (w 0x1a744368433002e 0x18dc07f814b0b8a 0xb842ad40ff8b52 0x1fc08483968297)))) (q (q (q (w 0x14dc09b86ab0b8a 0x16ac078872f0ece 0xddc40641378b52 0x16a431383a30722) (w 0x17fc0d282d8842f 0x36c222851d0142 0xd242e68440834b 0x188c1c983910632)) (q (w 0x8fc0d284650c7e 0x54c06d82f705e6 0x183441180f11062 0xe9c42c840d080e) (w 0x12dc27888c8834b 0x16ec0d78241047e 0xc1c214865d02a2 0xe443a9891d08ca))) (q (q (w 0x69431486470d02 0x6961d3840d080e 0x11020d7c491180d 0x3c427783a5080a) (w 0xa5210cc5a90b56 0x7c401b42558826 0x16b415b887103d6 0x13840d340378fc6)) (q (w 0xffc490840083e3 0x464236862a852b 0x1b5215bc16302c2 0x105c25388190302) (w 0x9c1aa84a3066a 0x295420182b70116 0x24076832b052a 0x1e9c5b68358804f))))) (q (q (q (q (w 0x26d42688287030a 0xedc07c815d15fa 0xcac20083cb00b2 0xd52013c02701da) (w 0x584045815d88da 0x9e0768163004e 0x60604589b506a9 0x11b42dc893b050d)) (q (w 0x3e417482eb11ea 0x58c076818102c2 0xd544aa805c830b 0xa5422c836c80bb) (w 0x174236862b0232 0xba457e8185043a 0x58c23f818102c2 0x9c0768009000e))) (q (q (w 0xedc21a814480bb 0xdb40348b1d0802 0x18dc07c8007068e 0x11b431581190b52) (w 0x3b40458afd02c2 0x214c2b9414582c6 0x154427b851b08fa 0xe4049800b0496)) (q (w 0x283c04f80a3070e 0x7540e5409380d2 0x298418780310686 0x18ac17580270126) (w 0x514045816308da 0x1741ff840107c6 0x3640da403181da 0x65c112821f0f82)))) (q (q (q (w 0x1d5414688d90c1e 0xb41f4853d049a 0xb63f185f1078a 0x24e1878069013d) (w 0xc40118323005a 0x3e4268862b0b72 0xba40b088f508da 0x3b40b1808b05d6)) (q (w 0x58c0ae805d004e 0x258c42f40278672 0xce44da84af004e 0xaa406a8938805b) (w 0xbac47a871506aa 0xce44da802d0b72 0x782016c9b50c56 0xb40938119076a))) (q (q (w 0x9c19c84af136a 0x2024180885e805b 0xa1423d89b68063 0x35449c8817078a) (w 0xc2c17588f50552 0xefa02ec1630ef2 0x16c40a180c702f6 0xc408a83c701a2)) (q (w 0x9c02e880910be 0xc202ec16305d6 0x9c02e808f1552 0x13a4039405d8c56) (w 0x95440b87bf08fa 0xaa406a80131272 0x23d4013808f0062 0x18ac02e877905d6))))))) (q (q (q (q (q (w 0x7fc10780628063 0x45c043806100b6 0xb34126884880b7 0xf1c0688143018e) (w 0x16c404885f022a 0x1743dc803106d6 0xb401381630ef2 0x1d6a018c30d0c56)) (q (w 0xc402dc02d0122 0x7cc556867e8063 0x21840de801f08c2 0x584180861f01f2) (w 0x9c0b182a9111e 0x7e04782eb11ea 0x27c05181dd0079 0x17608b834e807b))) (q (q (w 0x1f8c2f885ad07a1 0x21243a687c300c7 0x11c4545409184b2 0xb34048821d0d5a) (w 0xf3c05c82590286 0x454187894b076e 0xbac47a81630152 0xb6154802d06da)) (q (w 0x1de2048c94b061d 0x217c018801f005a 0x18ac02d80270552 0x283c05b8594803f) (w 0x18c01d83cf0282 0x2a408a801f00d2 0x23d401382a910be 0x1de43da874305d6)))) (q (q (q (w 0x7e0b1862b00b6 0x16c00f805d1011 0xd5431581630062 0x22b4136401f936a) (w 0x12ac00f8431003e 0x4c1fb4027803e 0xce2016c9410636 0x20ca013c02705d2)) (q (w 0x2d6417c88ed1272 0x180c1be403181aa 0x8c436e803b914e 0x1cf40c98617004e) (w 0x18e13186dc80b7 0x27e08c874100b6 0x148c0428381087d 0x1d0421e83c30a42))) (q (q (w 0x8bc11d805b0c7a 0x1cf4018809f00c6 0x185c0d187350e62 0x1182018c2eb0326) (w 0x18f416682050c6a 0x17c445181ab11ae 0x56c30f81bd0fc6 0x217c39a81a30062)) (q (w 0xba417580270e62 0x34c1f583fe8063 0xb3404e81470046 0x9c17b82f3045e) (w 0x19c076808b0312 0x29202dc00b1176 0x16c01c84c5045e 0x62401388d70d46))))) (q (q (q (w 0xc44b781bd0116 0xee01d86de8073 0x1d9c397887103d6 0xea02dc0270ec2) (w 0x1cbc3b3805b05a2 0xe43b187650ec2 0x3e457e82eb004e 0x62407681610232)) (q (w 0xb0201cc0310116 0xd3440f82cd0bca 0x3024005403b804e 0x164435187d3178a) (w 0x10d401d87b90f3e 0x16a431b80f9004e 0x58457e8a550806 0xedc1e2808b0312))) (w 0xee076832b0802 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150620989089882620001),(1,2312459644815663563120083932020767),(2,1805962143481282566),(5,98967590600839),(6,131952066846832),(7,98967590600843),(8,1121528812863610958),(9,14161666199),(12,284758551601791832739608313890),(15,12483551265),(16,72542928725779933591380108),(18,131953945624688),(19,33),(20,127008761307318),(21,129208119517298),(22,123709555335369),(23,1044962122311057585),(24,67705712670180088998871174),(25,129207314407563),(26,8523382169133691535474),(27,30225359365397191783038982),(28,554645198194115289078752403515),(29,38884604667972431012415068308203331643),(30,7379418285148323545222),(31,981886983817388059),(32,50180385232885341968700090921890496518),(36,13893181579),(38,1121508470824583282),(40,1085496716705767610),(41,15100788769),(42,1035928528602734689),(44,129208119640178),(46,7822140150614940852363),(47,1396179110094872614),(53,923340190273118349),(54,136905372663886),(57,7748177509190992322582),(61,1751943688038268943),(64,9150666050928169631776),(66,15638012054),(68,113812742217867),(72,116562327077014),(73,64080447857867091854082184),(74,113812742324363),(75,75264487221637980572868634),(80,16617317561419300461217300369379508230),(83,1049435480939176076),(88,24181431311140196295327758),(89,111838108835827811588194388),(90,539798683504857145659517665418),(93,1035948321221533810),(94,9003060573691125588082),(95,1932094273424539674),(96,29058629664),(98,129208120254578),(100,120408737988662),(101,72543149883977557050908698),(102,1053962723623813234),(115,555387015516306246437576397800479463194630),(119,66196436616743308373516302),(120,10551947481160811274251),(122,96725207668329622987300878),(123,508936997013020697),(125,409868250168680467),(127,1282438506385870561152142138621458365651607581),(128,916146359274931756155043266610),(129,15772426459),(130,1288047087694594065),(136,1974445),(137,136905372786905),(141,1022419930287661190),(142,131956093378672),(143,265738768441663502),(145,91282533294887400533901326),(146,1080966175754780784),(148,247613398103517339262421909510),(151,1044962121640100023),(152,1013429773462618128),(154,127558852468871),(155,450639494108667310295430193177),(156,18777373921610175654896431445544673314),(157,270246216292581401),(165,132504574402717),(167,1288047087694594070),(168,1288047087694594062),(169,1288047087694561294),(170,1067482319538479302),(171,91282533493061179851276302),(172,9150666024533581103135),(175,16711041113),(178,797170122212245518),(179,166031557738513),(180,299616249814161661050187145245),(181,119309226369078),(183,123155906789409),(184,7583555601),(185,16712081522),(186,517972787999858726),(187,1058470170803470504),(188,175925820104729),(189,851282596369686643),(190,3959685149),(191,129756936446140),(193,74962256289213459618463774),(195,9150666003642860707888),(197,542281209981927381692559122446),(198,8855274924974552252467),(199,123709554925713),(201,80273610948643),(205,1630431714076123171),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,1338198536491371080083545055883648822577143822),(211,14905419600110310195234),(212,99515601338502),(213,491552),(214,14698537099),(215,16321753051493542756696070),(216,901329760518984575620118863948),(219,31133529438102815655477258),(224,34758794277436860271902745),(225,1044962120432017577),(227,4243021385370123370522),(228,1040455772025569414),(233,29922832695026112912244742),(235,1121528809910419486),(236,7505377983706775189520537713655858),(239,16175161513),(241,1843289),(242,127007486197961),(243,14295646322),(247,277331515976455218006417620998),(248,247603725516224686324409581583),(252,14905446625006609326090),(253,1058472916629209118),(254,216190376380416014),(256,15772434605),(259,32342455257716895141478406),(261,490934144315301922),(262,70730425516595134570651674),(264,16175161405),(265,9150670538033914617971),(266,12986944727638216384544),(267,436892599731879950),(268,1349331213576606419231832020547063060069867543),(269,16711524466),(270,1058470170803519626),(281,1058466323184025754),(283,129207314800655),(286,265742616732360726),(289,8671010166566217269383),(290,136355616964813),(299,1058470171944542378),(303,11289920813158069854226),(304,2312442301262406305528384630046738),(305,6509953049),(306,517972787932479526),(307,1008926173902356513),(308,63228495937586),(309,124257364500594),(311,9187564043776405733558),(312,8892393622246237094026),(317,981898530502271091),(319,8006805772276635861106),(320,16711876722),(321,1657386792527863825),(323,128657893703713),(324,131951998795806),(329,11806925115755695177760),(330,981893580485443699),(331,1121523866068074712),(332,62129386946592),(333,9187523510829668040905),(334,1085480218259030048),(335,53332488683552),(336,9150409317159892467862),(337,9187564043223428407410),(338,66196436612234760943820814),(339,118761148833927),(344,63779392602162),(346,1080966175620202528),(349,9187577553474769535182),(352,131955220398112),(363,486447589735653418),(366,124807254859944),(375,1040451924338860179),(376,21475328048),(377,21475328032),(379,21475229728),(381,129207717552242),(382,1823976541990764550),(384,5866771763054372855950),(388,131953878056992),(393,58830449360938),(395,508950191420997663),(403,409860003831472142),(407,7505387888133931411227947395670043),(408,1013430327245922507),(409,960673812940915499691307376719),(410,1843224),(412,1294369),(413,136905372819570),(415,127008157278374),(416,10551893424771143295001),(418,103915124400186),(421,1085496717980942542),(425,15052948530999511834634),(427,12175328519691929477130),(430,1085496718316560583),(435,72846414748463677214154934),(442,1630361895557537869),(445,481941788937347086),(449,1414162721943052317),(450,1548320),(454,56628540162062),(455,1085496716638388302),(457,1504246261309030414),(458,15503843343),(459,1841990940500246534),(461,15032655903),(466,16617317566374689056132723329823137815),(469,1657386792527716369),(473,58830449360955),(476,104576031409769848825667615),(477,1117025214175707245),(480,1522279351851835410),(482,14295916658),(484,2170465433432160301288859185176594),(485,14698569842),(489,1103501769634365555),(490,30226576990133590396829724),(491,12987052816778052313120),(493,112443752355270242096021554),(495,16616546745664767841152857628687286278),(496,1058472919918100594),(498,767595368392434640455949836343),(505,128657559011467),(506,1085496718316396659),(510,113648177664763679797346358),(516,5030634339535196750059664454041738),(522,8080619762471717273746),(525,1824012830304206920),(526,136904298930380),(527,109412029908202684592807978),(529,8892312527214696603738),(530,136904701501644),(533,4026925088),(534,1080966175620202557),(535,175925820121117),(537,1558296054712582170),(538,1558295504352788506),(539,1035951071812124711),(541,2213875027614258954266),(544,1747451636638908488),(547,1837523629186318408),(548,15052993577442286829597),(549,416),(552,75264487762128769931346074),(553,6510051359),(554,8855419053355559501905),(555,708169410360627974136431861792),(558,1751918947952836614),(559,16711647346),(561,1585320401323098144),(563,136905372786895),(567,1085496717913694368),(570,194620672491619),(571,15503843470),(572,1062974317032202355),(573,129208120270962),(574,15705358563),(575,15436898419),(576,15705333875),(579,123709554942109),(583,8338901214297434013810),(584,1769933346462318598),(586,1121523864255914168),(589,8634062612682207576178),(592,136904768413877),(596,9150620967646654177296),(597,15033679905),(599,14698143891),(600,120407060537458),(601,15089702383366206349318),(602,13282160193960348811304),(604,891425031574052344718489354278),(610,393248),(611,8855419042361449373723),(612,1085496716504146034),(613,1445714861195280443),(614,175938035605536),(615,1441184319573041169),(624,1823976542863245327),(625,8707921659766699933834),(627,8855274878243026100282),(628,15503843417),(631,14351814606019314769930),(633,15503917263),(636,43432857034778),(639,14351832620417824284678),(642,1121528812594897041),(644,1121528264315732168),(646,129207314800754),(647,13356510121307381817403),(649,86447346507248549999083611),(650,1657386792527921200),(651,8892389116448593272946),(652,1035927979517337616),(658,132506990739505),(659,1117025214511390835),(664,134705409843314),(665,134705409581170),(666,517946396431958042),(668,134155586912370),(669,134155586650226),(672,124258908258418),(676,33853944681719847509622818),(677,1121528814138654798),(678,16712114290),(679,124259512238194),(681,16443416690),(682,16443154546),(686,1117027409843110003),(689,1085494518957637836),(690,206716307144808),(691,206716307144792),(692,972892980448223390),(694,53171148218447224378777976373722177542),(695,1630362445917470779),(699,1504245711217672223),(700,3221569574),(702,13651563455843972562967),(705,14315123814493904920648),(706,8634112177563386011744),(707,8892168412026620747834),(708,123698749366295),(709,66528037625944),(710,3691298838),(711,127243907139973097386860582),(712,508960090113040416),(713,1080990366620844054),(716,13892771975),(718,14315123789751604543522),(722,15089887040847405711394),(723,3449143),(724,428),(725,3514655),(726,3547451),(729,3186967),(732,123157785034785),(733,3383583),(734,1080987069696835665),(738,17594266632214),(739,819734299099193360),(741,38884462676264129894350790795062362126),(744,120411020255379),(746,120406120915058),(747,3318091),(748,1040445325658185842),(749,128657491878089),(752,3547439),(754,1085494518017917042),(756,3383607),(757,14698586266),(759,136905372590284),(760,3547447),(761,3383611),(762,136904365981810),(763,1035941174060408946),(764,127008761307302),(765,175929444237344),(766,247606446115881701997610811420),(770,1035914779405115415),(774,3547457),(775,3691397142),(777,3318099),(779,80273610948709),(781,136896848994336),(782,9187564043223227007144),(783,1035908187906162790),(786,3481935),(787,3514703),(791,716158662347989131),(793,86446239810705903323439126),(794,16174915772),(795,3514715),(798,1080944184179867760),(800,36574175471427284195606553),(801,3514721),(802,1080950781651451934),(804,702641815480746012),(805,549957784193497929607120731413282958934050),(807,1080990366620844071),(808,544997683829080096),(809,3449191),(811,1747458235386396716),(812,8120565792),(816,8671010155020405497970),(817,2973999),(818,8043708259925788049435),(819,86446239720617418101612558),(820,113648177664750485859344414),(823,517973337956999210),(826,1116972981198831736),(828,127007821758663),(829,9150666051479267827827),(830,62124957368334),(831,1053922586415644778),(833,1117015863494377505),(834,72543814246051163461206048),(835,74962256262181963698995232),(837,29319698112917294823981070),(838,1008919576832638991),(839,1080977170870697999),(841,98968060395688),(843,1116979575516766238),(844,1585320401054597151),(845,842271545871089778),(847,16175161532),(848,175925820129309),(849,12147990642),(851,8634112156672665083962),(852,119856431841329),(853,17594266599438),(854,420),(855,424),(856,216190376380383246),(857,124801482539046),(862,262161),(875,8634112154473641828406),(877,16712040562),(889,981903480251269235),(893,120410281820299),(896,927843788289327136),(903,15168348274),(906,14698102898),(920,819735405792378934),(922,837749804301860922),(924,124259109585010),(926,927821796849270862),(930,132505379864764),(935,1053969321029132492),(938,32438948806682),(961,335904),(977,1040451375187173491),(990,136903896277106),(995,118759537926258),(999,70730646877534465519370282),(1004,136355616759923),(1007,1121516167875862643),(1009,432),(1010,927827290380279867),(1012,175925820301344),(1014,9150621011627119288416),(1015,1117019166458298457),(1016,1035930179346415677),(1017,10551947470165694996502),(1018,53332220182560),(1019,3449209),(1020,544999333566054432),(1021,136349911810081),(1023,8264979067335235330075),(1024,270242368740130830),(1025,3383599),(1027,7785453852792479875210),(1029,3579082729847842537501),(1030,53332488618016),(1033,827014676003959742973000204302),(1034,3481959),(1036,8121024600),(1037,508966138500431886),(1039,58827899101210),(1040,8043618185727237677083),(1041,3547423),(1042,1360143716006101034),(1043,113260302041103),(1044,21475762208),(1046,27505239328229385457360910),(1047,69521277926230652866912298),(1048,10551947470165694996494),(1049,1017933924792713330),(1050,544988887132012576),(1051,544988887400448032),(1052,8338874179505261527154),(1054,166033839439910),(1057,1771076599854733148174),(1058,10551974489564368805902),(1060,58827899101234),(1062,16175161576),(1064,1058472920589369458),(1067,29058400273),(1068,3579078221848289452046),(1069,1080950781652107279),(1070,16107307040),(1071,1008886590141939808),(1073,56628540211214),(1074,15503843530),(1076,129207314800794),(1077,3481903),(1078,436899196801646618),(1079,136904365719666),(1081,8121098272),(1082,43432857034774),(1083,136905036890226),(1085,15033884705),(1086,7583793184),(1087,136905372786893),(1088,136903090692231),(1089,124256962101362),(1093,115462613950599),(1094,136904768684146),(1096,16174915760),(1097,1040455772629549224),(1098,8120893472),(1099,856725235101792191927217176635),(1102,136903694917801),(1103,136904768422002),(1104,124257364779122),(1105,925728),(1106,16174620839),(1107,413),(1108,132505715417264),(1109,3481969),(1110,15100780689),(1111,15772237997),(1112,127007485706375),(1113,21475098641),(1114,7600896314770914394139),(1115,3449203),(1118,120410684883144),(1119,5050894460773731803735194545209366),(1120,409860003831472150),(1121,8855274911783164182555),(1122,1657386792527921249),(1123,1288072926284996630),(1125,409871001766641678),(1126,124257096343666),(1127,1121520564311597170),(1128,3416435),(1129,1360145915297710094),(1130,1121525515335155826),(1131,1396179110363324454),(1133,12684501024),(1134,1117021362931564587),(1135,113648177709826069249294394),(1136,837768498281513018),(1139,129207784136843),(1141,132506923581610),(1143,29058531360),(1144,1666461612217483314),(1145,1998909),(1146,12214255649),(1147,16376537323),(1148,1504246261309030431),(1149,810742502202261534),(1151,8892384612849033011376),(1152,720662262378037309),(1153,1666395091361349714),(1154,1540213),(1155,1017933924591100018),(1156,69521278336081311319507059),(1157,3481963),(1158,1630427866859126826),(1159,1933493),(1160,11585073225236054728730),(1163,3416427),(1164,1117012560865607769),(1165,8265123232005697019962),(1166,12986944727088460570656),(1167,892989),(1168,981904029939548275),(1169,132506923630768),(1170,58827831918618),(1171,14295728242),(1173,120411019985010),(1174,65894058065284569856688170),(1175,70730646787462470421659686),(1176,517972786523103285),(1177,16711852220),(1178,16107307057),(1179,886435798775119776134854410298),(1181,517972784979566618),(1182,1035943376841785478),(1185,14563614752),(1186,13892804747),(1188,13893189833),(1189,14094508182),(1190,1117025214578606280),(1191,15101272268),(1192,851282596235452572),(1194,15100797085),(1197,127008090218519),(1198,851282596570955932),(1199,123707273224246),(1200,1121528813870317781),(1201,15033180193),(1203,487304290122605574901487157185215698616354),(1204,50033080918045),(1205,1657391190910009447),(1206,65893320177534707198853134),(1208,10670751777),(1209,7748537822453775319180),(1210,508966138500579360),(1211,6973675491067398676618),(1212,16174678121),(1214,1117025214511292585),(1217,1053962723422486732),(1218,1085462078800461854),(1219,7505387856700126030729720984199195),(1220,1855615545748684832),(1221,136905372786864),(1222,16174096433),(1223,132506923581626),(1224,7018293135022669957784852675117087),(1226,127007687565462),(1227,932353985725317264),(1228,129207784661197),(1229,129207784562893),(1232,16175161525),(1233,1085494518957400233),(1236,118761350160563),(1239,53332488683545),(1240,13893189767),(1242,1843233),(1246,2040033),(1247,8855364996965891448886),(1250,1121523315976364201),(1252,1040455772629557383),(1255,129758143275051),(1257,11585037213481465954335),(1258,12765561280205473407007),(1259,9150593983438795636807),(1263,136905372827879),(1268,132506654974096),(1272,127007687368839),(1278,1121530462130856087),(1279,14698496027),(1280,136905037021384),(1281,14698561611),(1285,14094033031),(1287,136354476007629),(1288,1639371844329496620),(1290,175928370495513),(1292,132506655146185),(1295,136904701657289),(1296,1085496717980704954),(1297,127008761110663),(1302,1085497817022742734),(1304,129207314391179),(1305,7564079388915934544008),(1306,1117015867118993558),(1307,986404880519848090),(1308,1630361895557636173),(1309,1085494517883805879),(1311,1058470171944542394),(1313,127008761258150),(1316,132506923450569),(1317,132506923507916),(1319,14698102859),(1322,127008089825415),(1323,136904701452438),(1327,1414189110893436978),(1328,16711885004),(1329,1121523315976560841),(1330,127008090022023),(1332,1121528813870399704),(1335,15772000413),(1336,1121523315305275561),(1338,1121528814138753193),(1339,16711876789),(1340,16376488141),(1341,136904970150105),(1343,16376103021),(1344,129758144315435),(1345,130306826453197),(1348,127558852821199),(1350,1058462474557808840),(1354,9187559539076260004040),(1357,1085496712611577990),(1358,129207784562827),(1360,13208413748962376736809),(1361,13892698187),(1371,175929980878865),(1376,1044962121035997319),(1379,127007485812883),(1383,1121530463137489065),(1385,113812943519879),(1387,136903694672053),(1388,16711647413),(1394,136905372672205),(1401,1116992769656299574),(1403,134156593750204),(1406,13892698247),(1407,8043600130098720235574),(1409,1747451634491203618),(1410,1639371844329545772),(1412,1819509228529131554),(1418,14698496147),(1420,71032730812578762820239498),(1423,1450157),(1426,1117005963795832910),(1427,1080992565912535083),(1429,120410215104712),(1432,1062978719843827884),(1434,927841589400092687),(1435,13892722823),(1436,1085466478256726161),(1437,15100797073),(1440,203417369329699),(1441,98967590600871),(1443,1116991675178483832),(1444,13355924648408021327914),(1446,124806650757288),(1449,1396179110363324438),(1450,1121521114201645228),(1451,16174653597),(1453,98967590600728),(1454,1053941280395296874),(1455,98967590625448),(1456,927840490828922958),(1457,1035941176207327271),(1462,8265123242997524987979),(1464,1053944579600334891),(1466,67707889381477186628796509),(1467,1008905284121591904),(1471,1035883993079472151),(1472,1035858153482477591),(1473,1035926881885814886),(1474,1117019163639873575),(1488,129207314800775),(1492,129206509478058),(1493,1085496716705767594),(1496,1693419988130340967),(1498,16175161520),(1502,950361788171845811),(1504,15101263905),(1512,132506654736553),(1513,132506654941360),(1515,16175161393),(1516,492747478663925329136632426847865212829730),(1517,136905372819687),(1518,136905372786861),(1522,10551947481162623221791),(1527,247606446115877198397983440924),(1528,136905372278929),(1530,1058470171474780360),(1537,7563885732483294199953),(1538,8080601732130087682126),(1540,132506654679185),(1542,1080962878159519856),(1544,1117025214175805640),(1549,927843788423381007),(1550,74962293200719308109021391),(1553,981883686357368922),(1562,124806851911818),(1563,708174246064032542235635736590),(1568,896339318646771018263444283420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207c22a82cd0bc9 0xec3d387ad0fea 0x100c14a8401078a 0x2bf40138a550656) (w 0x3b40b0811901f2 0x207a01dc08b0312 0x1f2c0f982d7123e 0x46401d879d0f56)) (q (w 0x2bf40c4816101f2 0x20202dc0ed0116 0xb342c0845f09ea 0x29bc00581cd006e) (w 0x2e00a80270d46 0x11fc0f48b190439 0x2e3e0800b0a6a 0x2c195829500b1))) (q (q (w 0x46401c82eb00b6 0x2bf40c4816101f2 0xba401880ed0116 0xec0b580588017) (w 0xbac005876914aa 0x2e01880ed0072 0x2fa01bc4fb0db5 0xedc3bf85a9069a)) (q (w 0xcac14a84010056 0x304201cc77701da 0x1e042c381731152 0x100c1f185910d46) (w 0xee01383ff0802 0x22c0c483c50125 0x20e202dc3230046 0xec188805b0d66)))) (q (q (q (w 0x1dd401c877d037a 0x58407c811915fa 0x1d74045818901da 0x28cc1b6403b85d6) (w 0xc44011892f043a 0x6f401d829508fe 0x1de43ba80390efa 0x3e408c800b0eba)) (q (w 0x22c0768afd02c2 0xba417581890062 0x8e601836c8017 0x148c0428c03061d) (w 0xc411d800c8063 0x8c10e8157045e 0xf1c05c87e30bc2 0xbac2fb893d08fe))) (q (q (w 0x4540c484af0012 0x3a4180808f00de 0x34480887c8047 0x2e408a8189004e) (w 0xc404c81408073 0x6241e380b90072 0x2c0748301022a 0x2ce413e813e8073)) (q (w 0xc6048803100d2 0x262c28282470c39 0xee06780d1146a 0x5ec04c80bd0a45) (w 0xc41f481430282 0xbac0c4803b018e 0xfec08a830105d2 0x228c006403181d2))))) (q (q (q (q (w 0x9c01180390062 0xf2005c00b05d2 0xf9c02e400d92e6 0x3400581890c5e) (w 0x18404380070312 0x1a342e5400b8016 0x230448e8218801b 0x2062011c8a70c7e)) (q (w 0xb34179403192f2 0x235c24684748073 0x112422285fd0166 0x1694309841b0c9a) (w 0x15f4147403b834e 0x15940e8803b04a2 0x1a543e1874d120a 0x17c422588d1114e))) (q (q (w 0x101420584030fc6 0x1f4a01dc209059a 0x159425385110a46 0xec4068905045e) (w 0x180c17b81ab059a 0xc4a01dc8a70d2a 0xd2a01ec045008e 0x8bc4c5405b88f6)) (q (w 0x1863ff87a680bb 0x196a031c11d0c79 0x654116406788ba 0xb8457b4087832e) (w 0xe2c219408b8aaa 0x5bc27c408f901a 0x4a2049c03f0292 0xc4355840500fe)))) (q (q (q (w 0x13141eb822f0432 0x24743bd87330f0a 0x18408781091042 0x16a42d580f10c86) (w 0x1d741eb82188133 0x190c48e877b0f0a 0x13bc199409d8b52 0x1f243b887d7074a)) (q (w 0x27e2d485ab01e2 0x19b424181b10f85 0x81c00e88ca814b 0x2384496834d04e6) (w 0x2f4427585030efe 0x1dec1c48521176a 0x424477822f046a 0xe2427c86331062))) (q (q (w 0x1f8c04185a90b56 0x1fe205bc0270153 0x2c0c25a8545059e 0xe5c22e865f088e) (w 0x15da05cc2350036 0x175c17e8357003a 0x234c11682b30c96 0x41c11a82310172)) (q (w 0x13e431980f50216 0x1ddc3d983d7042e 0x2dc3d487a704ce 0x18342f08083010e) (w 0x23442d586270c86 0x52422585a90fc6 0x2de1c4850b0916 0x117204ec09d0ef1)))))) (q (q (q (q (q (w 0x1dac220834d01f6 0x16a42d580f10ece 0x8c27780a4817b 0x27c22183d7017a) (w 0x66c321891d011e 0x54403f85c501e2 0x1d12047c5a90b56 0x2a204fc2cd124e)) (q (w 0xb340b240a58736 0x1b9a05ec5810a3e 0x249c30682cd142a 0x14042b7830f0cd6) (w 0x11c419080bd09d6 0x12fc4d180830386 0x2d5c3d68c2303e6 0x16e1c4805b0d46))) (q (q (w 0x249c1ff83210e89 0xc416680d50806 0x1964179822f047a 0x16c3f1860d0ec6) (w 0x52413387b30eee 0x24c05b80a50f4e 0x24e08784f880b7 0x29602d89b50151)) (q (w 0x22b4448890f12a1 0x17944a789e90a02 0x1b9a054c4690822 0x4c433340b782da) (w 0x16a42d580830d7a 0x16e02d80a5016e 0x13d42908b1f071d 0x1b046048344814b)))) (q (q (q (w 0x5a437f86bd0d3e 0x1de43bd87330f0a 0x2f61ca8326816f 0x292c23440b7816e) (w 0x29405b80bf8fb2 0x2c2426240a580b6 0x274c12e825309c2 0x1e7c3f183270b5a)) (q (w 0x16c3cd873b0eea 0x1a404d80b4816f 0x1d3c47f839f0112 0x1bfc3608345064a) (w 0x1e143bc81690d7a 0x268c0a4877b0e66 0x2f40528481016e 0x265a034c0a5016e))) (q (q (w 0x17e419288ff0136 0x2dc034846d08ee 0x1a60a480a50902 0xb440e781f707bd) (w 0x196429a88d701c6 0x1d844608327038e 0x1dd433287a50f3e 0x17c40a4879b0e76)) (q (w 0x12041b340898fc6 0x16c03480a50112 0x15fc0a5855c80d3 0x79a05aca19014b) (w 0x2d3205bc3c51352 0x179a063cb570d46 0x1792067c25f09c2 0x3460d582cd124e))))) (q (q (q (q (w 0xa744a7406980d2 0x70a069c4690806 0x202c32440e9897e 0x234117885f16ea) (w 0x2541cf88ff13d2 0x13cc20183250e9e 0x31c0ce85f881db 0xe7c07689e9011a)) (q (w 0x145c054874f012a 0xc9407484f30bb2 0x31e0a482ec8153 0x23fa074c13b0dc9) (w 0x7cc2f08227045e 0x1eb42fc81b30fc6 0x234a076c3f50902 0x12941cf81b300de))) (q (q (w 0x1e5c0768776822b 0x524054805b00d2 0x16c03487970eee 0x52419c405b818e) (w 0x24c160405b80b6 0x2a627c879880d3 0x1ebc3d389190b21 0x16c18480690f2e)) (q (w 0x8c20583a480d3 0x3b602d83088047 0x17ec3f288ad104d 0x5243f183270c1a) (w 0x16c07680930f42 0xeac098411780d2 0xb3401f858109d6 0x18343d785fb09f2)))) (q (q (q (w 0x1e5c45386770fc6 0x2f402d8069022e 0x228c3d7406981da 0x16e034805b01db) (w 0x1a609288ad10b5 0x45e36a88ad0e21 0x4663c286510ef1 0x230202dc02700b5)) (q (w 0x13e43d040238046 0x237415c4125898e 0x49e2fd86030be6 0x4a64af817d0df9) (w 0x4c63f18bd711dd 0xc2209fc4f90f49 0x228c3ed41418262 0x28c4121863c8287))) (q (q (w 0x4740a480f91186 0x228c27c813100b6 0x193423a8268828b 0xedc31e80150966) (w 0x3e4461843d1462 0x4743a884d30292 0x51c0e086f0828f 0x122c02d818d0eda)) (q (w 0x50409881451146 0x1e8459286508283 0x50609881410f4a 0x5040a2c8a30f75) (w 0x1c3c01a41418262 0xd623d899910a2 0xf7a0a0c14100b6 0x8fc120807900fe))))))) (q (q (q (q (q (q (w 0x9c203cc4c50d56 0x51e0d6836309ea 0x18a0a5c14100b6 0x47a0abc1ad1742) (w 0xc240ab823b046e 0x40c02d81410296 0x524255810380b6 0x16a081c103136a)) (q (w 0x1f644c185630786 0x506081848100b6 0x48421e86fb1179 0x1c4412c83828243) (w 0x15fa0a5c7850ee2 0xb4c0934157870a 0xc5a093c78501fa 0x56e3d287db11ba))) (q (q (w 0x1f143e980b911a5 0x85c08581070476 0x21d41eb811f010e 0x1784245808309f2) (w 0xb04453863f0fc6 0x40c0ad8309028a 0x2e60a484ab0282 0x12044e482ef0ce9)) (q (w 0x576081805b035a 0x57454484bf1125 0x22520aec1030902 0xbbc0ce416189d2) (w 0x5964e481ad0bf2 0x19ec05c816102b9 0x12ac05c81030902 0x275c15240b98292)))) (q (q (q (w 0xf2c51d8083019a 0x237452784da819b 0x13e422580f9122e 0x1a0c3d287d708e2) (w 0x57602d81030292 0x3f45a38b570e21 0x5744d184f9119a 0x1e140a486830172)) (q (w 0x524341815b0f4a 0x30d44ca415b8206 0x5760d683cb02ca 0x136c037866311a5) (w 0x128c1a3839f0366 0x5a618e84bd03ca 0x13ac24c8525023d 0xe742b7839900de))) (q (q (w 0xc4c2258347122e 0x1f5c3c2847111ba 0x272433a416d8206 0x136a0b7c1ad120e) (w 0x19ac08584b306a6 0x206c27688ef1086 0x2b0425388b100de 0x8ec2588675002a)) (q (w 0x1f6c093871111ba 0x6b40b7847102da 0x16c210815b0712 0x52434187590172) (w 0x49e08187d70f0a 0x56e4538603085d 0x8bc1e58a2d0a41 0x1a0c05c805b098a))))) (q (q (q (q (w 0x354495416d8292 0x1f6c34380790806 0x2e402d87a502da 0x52434187590f92) (w 0x1e609387710f0a 0x12c433a85d51161 0x1e40ad8711035a 0x1e602d80b90f0a)) (q (w 0x2e4093c0cd00b5 0x3ba0b6c1030eea 0x1dd40a483cb1836 0x1de40b68781074e) (w 0x5b602d80b90eea 0x49e05c8103024d 0x1e7c45a87e5103d 0x5b40818149024e))) (q (q (w 0x3346028714824f 0xf2c4f88103024e 0x1052066c0b900b6 0x20c07783a7023a) (w 0x8ec21d41278292 0x22d43f287a103e6 0x49e0a481270f3e 0xfcc0d081a30a9d)) (q (w 0x49c0b7c3cb0962 0x40c02d83cb13e2 0x514066816d0172 0x31c0a484ab019a) (w 0x49e238853a819b 0x2e4066815d00b5 0x65441e875082db 0x265406a807282f7)))) (q (q (q (w 0x13cc06483cb0806 0x33403c805b0172 0x16640d1407382da 0x250c2344079958e) (w 0x3360f180728173 0x3d404384ff1605 0x33444a40f582a2 0xa82066c1410286)) (q (w 0x25dc17280eb0936 0x5bc4878581082a 0x260c4f883f31506 0x33408183cb0e2a) (w 0x1ca066c14900b6 0x1ce066816308da 0x40c240816500b5 0x16c039815d00e6))) (q (q (w 0x1de202dc14905da 0x1ce3bb87751322 0x1ee2066c20d0f4d 0x19b2075c7ad112e) (w 0x6c407d801508ba 0x24741a680f100aa 0x1de43bf875d0d4e 0x1ddc39987750f0a)) (q (w 0x16a42d588a70c7e 0x1eb45f2879e8283 0x24220aec5a90b56 0x114a000c0010186) (w 0xf4c061c57f059a 0x5961fd80010012 0x5943d383b90f31 0x16a431b83fb076e)))))) (q (q (q (q (q (w 0x6000893c82cb 0x2534275882f0f9d 0x24490894b03e6 0x1fc0f740018002) (w 0xc9c5a480fb09aa 0x2db43cc80cd1472 0x42c287a700c2 0x57431980d502ca)) (q (w 0xd2c2d485ab0a16 0x16c225891708fe 0x1d84410808e8003 0x50400087630eca) (w 0x16a42258637122e 0x142c02d847f0696 0x2623f898e8003 0x27fc27c407f80b6))) (q (q (w 0x1d7402a800706de 0x3363ba87850ef2 0x1f243eb89311605 0x1c00e805508ba) (w 0x10fc1a3836f0aee 0x3e40858107023e 0x189c43a84f90106 0x1ab445b8b410b52)) (q (w 0x11cc481866e8283 0x5043cf879d03e6 0x260c1db86ad116e 0x234c0df80f48283) (w 0x1ed43db868d1262 0x260c1db81410f72 0x16ac45386030292 0x3343f185e10b52)))) (q (q (q (w 0x16c00087d900fe 0x14a42a180c2819b 0x1d9436b8983076e 0x1fc35688b7019a) (w 0x602d80010fb2 0x65c38187070045 0x244429a815b0fca 0xfc03982930296)) (q (w 0x18dc45386030516 0x8e3f185ad0b52 0x2a84307820317dd 0x27432c82f3083e) (w 0x1e143bf877d0d4e 0x1ddc3bd87330eea 0x194c45386030516 0x16c22589170d5a))) (q (q (w 0x23a011c0230266 0x1ce2d48637021e 0xdea044c0890f2d 0x1cc3d587ad0106) (w 0x8c04484570516 0x245c2d485ab0516 0x8e02d81490896 0x169420d84490429)) (q (w 0x14aa039c2d5034e 0x2262fe854704ea 0x2a84104840500e6 0x196417983d7112a) (w 0x1e143bc877d0d4e 0x180c3bd87330eea 0x22dc32988a70c7e 0x150c0ab408f8d5a))))) (q (q (q (q (w 0x22dc4c183b70a5a 0x1f6404782590d5a 0x16c00081310046 0x2cdc36040018a16) (w 0x8e3c280550d7a 0x1dec48d80ff0dfd 0x23e3bb87790e66 0x102c04781330111)) (q (w 0x8bc1048031080a 0x1d7432c8aa105e6 0x1ccc3bd80010046 0x1a9c3be877f0ef2) (w 0x194c3c287e30c1a 0x16c03f86ad116e 0x2264a48b2a8047 0x13ac26a808f868e))) (q (q (w 0x1f6417982cd0b02 0x112c30689170046 0x16c3bf86a70fc6 0x7ba011c07f0002) (w 0x5c18984d501f6 0x2a8c04ec8c1064e 0x112c436806f122e 0x43c19384730187)) (q (w 0x16c3d987d10fae 0x2b4c20440cd8a16 0x1aa408f4007800e 0x1c037808d1062) (w 0x33402a85a90b56 0x8c03f800100b6 0x27541bf809c81ff 0x1bc48b8aa309aa)))) (q (q (q (w 0x16a4193844b0c6e 0x142c2c287a70f72 0x1b5c061896c813b 0x3fc3b188210ed6) (w 0x142c02d8149013a 0x276011807f0002 0x1f8c2d6825913a5 0x11cc2b081d88187)) (q (w 0xec06187ab0202 0x8bc06a80310806 0x196411e8653116e 0x16c06682590d5a) (w 0x8c04e807f0002 0x18449d87b88187 0x8c03f809d0186 0x1f5c46e8312813b))) (q (q (w 0x1f443eb8473011e 0x1b3a047c7d900b6 0x1dac02a86bd166e 0xa9c20189888187) (w 0xedc4c340cd80aa 0x3340b586d707f2 0xe7c037815301aa 0x229c07c85eb146e)) (q (w 0x1ab445b85a90b56 0x3fe57e8054819b 0x13ac2bd890f0ab9 0x1bc07f86d709aa) (w 0x3342e2815101aa 0x30e06185a90b56 0x26c458a80550e61 0x30e0d680c3068e)))))))) (q (q (q (q (q (q (q (w 0x135426c81f703a5 0x3842758089068e 0x6c0e785810076 0xb3c1688895047a) (w 0x1964179828d059a 0x169c48b80c304b2 0x229c356844b0c06 0x27404787d900b6)) (q (w 0x23e000807f0046 0x22604483470765 0x1ee2061c0f9065d 0x1f6404785850112) (w 0x403f8023013a 0x151c09c400180b6 0x196417988df080a 0x229c30186950232))) (q (q (w 0x1e143bc87810eee 0x402d877b0e66 0x22645184c68047 0x224047c4f90581) (w 0x9ec02a40898002 0x336451876c813b 0x43c27f87a90b39 0x40411181508203)) (q (w 0xb440ca801b039e 0xbcc146823d059e 0x27406682590cb2 0x16ac45386030286) (w 0x16c35685a70b52 0x21f448f896a813b 0x1edc3dd88a70cee 0x16c044809d0f7e)))) (q (q (q (w 0x1b82011c0230002 0x1df43ba83a70c82 0x16c00081430f02 0x16c011847f147e) (w 0x1a3c3f480f48113 0x180c0a48055002a 0x17842d485ab114e 0x16c04087c50fc6)) (q (w 0x22400081431146 0x16c011847f147e 0x22400081448113 0x24c410584c48113) (w 0xd1c1bc8439076e 0x2c9c239831309ae 0x245c3a887cd0fa6 0x16c18488a30896))) (q (q (w 0x4664518158813b 0x8c00080890139 0x8e0db83c88003 0xab426b8a110625) (w 0x1694339869107b6 0x1ab445b82cf05a2 0x7440e781748113 0x11cc0d584c50112)) (q (w 0x5062258917013b 0x428580bf0fae 0x16c3e887590f92 0x1a8408b40bf8f0a) (w 0x229c301878502e2 0x10e02182fc822f 0x405f81170fb5 0x5d410f866e817f))))) (q (q (q (q (w 0x148c29084a709d6 0x1df43bf84c5045e 0x2f6208bc05b00fe 0x1c1c0a5c47303e6) (w 0x54e38587090df2 0x1b3435d86cb0295 0x8d40a988ad0d9e 0xb3c16884c50472)) (q (w 0x1fc285800105a6 0x45c02d844b122e 0x241446f407f8356 0x10b208bc1ab059a) (w 0x63c49a414b9052 0x180c0a588950806 0x2fc0d584c5114e 0x24d2000c00100fe))) (q (q (w 0x229c301814b115a 0x19c203fc1ab098a 0xcdc58284050836 0x2fe406829f06ea) (w 0x45c0a5c97d0991 0xfc3518a6f11c2 0x39a08bc8a70d2a 0x12441cb86330b6a)) (q (w 0x16ac1458055002a 0x1dec3ba80990b52 0x42408687850e66 0x26622d805b0eee) (w 0x18d449385db061d 0x404c82f3059a 0x4e204cc8a70c06 0x196417988df04f2)))) (q (q (q (w 0x264263858b080a 0x1df43c287330ef6 0x229c34a86030eee 0x26602d8001022e) (w 0x2643bc80b90f09 0x1b1c21185208133 0xfc27a808b0d7a 0x3d416780c08117)) (q (w 0x178402a80150106 0x101410b8440802b 0x8f444a814d09de 0x42c1eb80151042) (w 0x180c3f187a90e7e 0x16a42d588a70c7e 0x2343634015821e 0x1ecc02a80070d7a))) (q (q (w 0x4040dc828c800f 0x82416782af01c6 0x1cfc32c82f3047a 0x169c4538603021e) (w 0x1c33240b98d5a 0x20840a4808b002a 0x43c3d987ab0172 0x1ebc48c858a800f)) (q (w 0x43c3d987ab000e 0x22b435e86c6800f 0x264087800700c2 0x1e000805b007e) (w 0x1b5200ac0010e29 0x133423e403f8d7a 0x3e400a408b9066 0x14c45104007800e)))))) (q (q (q (q (q (w 0x5627a88f70b02 0x141ec862d0781 0xd1c07d8433086a 0x52460d8077073a) (w 0x5c03786370e66 0x17142d485ab02a2 0x26600380010eee 0x5405cca491299)) (q (w 0x1c3c60e401589ea 0x4fc00a80c188fa 0x1c000805b0286 0xb44056802281cf) (w 0x207c4928077059e 0x1e6c39d815103e6 0x13e42d5879d0f3e 0x5600a85a90b8a))) (q (q (w 0x2dc54d8049061d 0x14452587c7054e 0xcf44a640238182 0x12627a884d073e) (w 0x406380230029 0x264047801580b6 0x1bc07f4023800e 0x8c2d485ab02a2)) (q (w 0x8e003805b01ce 0x54445180690f75 0x8c0a485a90b56 0x4640038099002a) (w 0x5604c8007002a 0x8e2a98ad31821 0x2532034c4f50171 0x3541e5894b145a)))) (q (q (q (w 0x6842a740998b8a 0x241c0d683cb1116 0x14e401181a0816f 0x11f405b40238a82) (w 0x2da04cc099028e 0x15c047888b0346 0xf2c38a80bb0872 0x1c000805b0132)) (q (w 0x5fc0484057802a 0x10e4166835f09ba 0x20cc49582f308fa 0x180c00080150796) (w 0x15c2e280d5114e 0x2a32000c00700b6 0x1e1ce839f0636 0x200ac3cb00d1))) (q (q (w 0x600089b50736 0x248c11782110855 0xc3a02bc0010976 0x287c43f8a6112c2) (w 0x2294124405b8002 0x16a047cbdd1316 0x9fa02bc0570902 0x21fc04781db067e)) (q (w 0x227c4468bdd1316 0x16e00080570976 0x302430e82a305d9 0x402b814917ba) (w 0x8ec0fe405780b6 0x1840a4868d00b7 0x16c3dd408f8f76 0x118a02dc68d00c2))))) (q (q (q (q (w 0x35c050845d0b06 0x1f42dd86430fe6 0x7f4301860b00ee 0x1dd439d86650dca) (w 0xebc11d88290f36 0x2461d68149074e 0x52402d8455024a 0x6942c8405b80ae)) (q (w 0x20c3bd87810dc2 0xffc2ab89fc8133 0x18941c983110de6 0x157c04c8be50b82) (w 0x1eba04cc0830916 0x1e8204cc0990532 0x30da04cc0990532 0x18a430688231052))) (q (q (w 0x1a6205bc08311f2 0x16ec32186330142 0x180c305807700fa 0x1b9411d882903fa) (w 0x2dc3d0873b0cca 0x1bcc187831106e6 0x121425385710aae 0x1f63d181490132)) (q (w 0x13f41a38a811059 0x2ddc00680b10476 0x1e643d380610f76 0x2b5c03e868d0ef2) (w 0x1a2a03ec14914e2 0x20a40a484c70d1e 0x100c34c86470c1a 0x20b427d89ce8133)))) (q (q (q (w 0x298400680b10476 0x1e9c03087bb0d1a 0x1f404c87790f32 0x15c02d80c70292) (w 0x90417b400d8002 0x1f6273877480b7 0x298400180370fa5 0x1e84145848b0502)) (q (w 0x115403e80910007 0x1bfc1a2845e8123 0x5243bb8c1b10b2 0x228c00187ae8133) (w 0x2b3c04780910132 0xb3407440038a9a 0x43c04b83a708be 0x1f64df845500fa))) (q (q (w 0x117c166813b0dd1 0x1fd2047c0610eca 0x23c03e82810806 0x402b800d0006) (w 0x117418a85768007 0x247407881b10cda 0x18fc2d58627122e 0x16a41a6844b01f6)) (q (w 0x1dd4353877f114e 0x1e7a006c7330efa 0x1e743cd873b0282 0x13e402bc0010abe) (w 0x142c1a5800d021e 0x4001817308fe 0xd2c04e87ac801b 0x1cfc3bb850b0abe))))))) (q (q (q (q (q (q (w 0x245c3d5847f0f52 0x3400180010896 0x42c08381b68007 0x40018172801b) (w 0x1f604983088007 0x35c3c182d103e1 0x180c37285fb0fd2 0x1cec45388c1064e)) (q (w 0xc2403e879b0f42 0xe00180ed0006 0xde01b8a610501 0xe00180610151) (w 0x2982030c15f0b21 0xfbc534407d86be 0x120424e8311054a 0x86c567861c811f))) (q (q (w 0x4ba048c2a30a9a 0x23e434c83110806 0x23a049c6290c8e 0x12ec041808f909a) (w 0x1b204bc0010006 0x25e00080970226 0x22ba04ccb1f0495 0x18f460680a186d2)) (q (w 0x2a608e8a6515ae 0x2b5c0d180a11699 0x130c53d8a650ba2 0x2c653880a88143) (w 0x13ec1af806b070d 0x16f41d380b114c2 0x295c11940b18942 0x231c0a880d501f2)))) (q (q (q (w 0x3bc04983c31046 0x400180830162 0x3c403818a8127 0x266410080a902ee) (w 0x130c53d80a115ae 0xc04180930982 0x644053400f8002 0x26431e812100ca)) (q (w 0x16f41d3811d1446 0x13042848481138a 0x32a032c0010292 0x644027804b0146) (w 0xd84090843f1186 0xa640a48b270c7a 0x14244e28a230132 0x3bc00183cd0002))) (q (q (w 0x20c25384c100ca 0x25c00784810006 0x644010404b8002 0x1ac283858105c6) (w 0x106414d40218a12 0xe9c0108c0c809f 0xfbc14b40218b7a 0x13c01080ef093a)) (q (w 0x12044e2804b0942 0xc0a48083001e 0x2d82007c0970002 0x28453d820115ae) (w 0x12540e140218986 0x11e45b08b5509f6 0x12841b4843f115e 0x174403e8b148097))))) (q (q (q (q (w 0x12c4e28176809f 0x1284027873d06d2 0x2d82010c021026a 0x236c56c85810a0e) (w 0x12044e287a10a12 0x3c0108481143e 0x3e0018001012e 0x28ec0268a8313bd)) (q (w 0x20c0c540218796 0x27c401083f300c6 0x8600080350796 0x5dc1af88510501) (w 0xd623d89c5119e 0x86001800f0041 0x13ac25084a712e9 0x117c36d8b61059a))) (q (q (w 0x1e842a68acf0436 0x400780210122 0x135413b8548801f 0xedc1a385290a5e) (w 0x1dfc353843d087e 0x22dc399850b176a 0x8bc11a82310d5a 0x13e4477821701f2)) (q (w 0x245c3f181491836 0xc1422640218896 0x100c31d856d135e 0x741ff8397035e) (w 0x10fc1a385770622 0x35411a8231010e 0x3e407e810b020e 0x85c30186270bc2)))) (q (q (q (w 0x1f8c27c8875023e 0xa2c21088a70b52 0x3c00180830042 0x1bc406d856c8043) (w 0x8ec11a82310f8a 0x13e443a8087023e 0x1f8c30185e10106 0x860108309114e)) (q (w 0x1dd423f898f00ad 0x3c01082c10a16 0x15343de82ba8043 0x84000804b8796) (w 0x23a007c00f0006 0x12ec3cc81490d1a 0x8600780030002 0x1c141e68a3110bd))) (q (q (w 0x7f407c80fd087a 0x2802026c23b026a 0x28428a899909d6 0x1a0402684a70982) (w 0x1a12026c23b11de 0x1a3402687b903e6 0x401087bb0292 0x8600787790006)) (q (w 0x13e43dc85850185 0x22dc23f8779131e 0xc0a287990d5a 0x3c010844b122e) (w 0x7cc47988008043 0x1ee42a6868d0476 0x52404887bb006a 0x3c010804b0ef2)))))) (q (q (q (q (q (w 0x31c001c0030002 0x6cc1db88be801f 0x295c25183f701aa 0x2572010c4c10642) (w 0xfb427e8575027a 0x155c49985eb0786 0x287c01ac30f1402 0x12e4cc8a611332)) (q (w 0x1361888a4f0aed 0xfec1ff83c30cf1 0x15e0e28b42809f 0x26540d680790e29) (w 0x33c0a840658796 0x17142d580ad04ea 0x1ae2d48925103e 0x11410182fd03f1))) (q (q (w 0x38c0a6838d10c6 0x150c53f404581c2 0x109c21482b109b2 0xc4a03cc44b122e) (w 0x20cc1e584711406 0x13cc3f7407d83e6 0x2ef42fa408f8806 0x11bc4a6409190de)) (q (w 0x1ca434b858a8127 0x4390872d0e4a 0x180c25584cc812f 0xad204bc097114e) (w 0x28642e80998016 0x25e013809710e6 0x25c3df89630285 0x1bda04bc0270262)))) (q (q (q (w 0x19141698403031e 0x4c439481ab0b16 0x438c80970e4a 0x1ca427a80928147) (w 0x1c945e084030b16 0x404b80a302c6 0x28e4a184868127 0x29e05188730569)) (q (w 0x25c4538603099a 0x11b404b40938126 0x1fea049c09302c6 0x25c11d82f712aa) (w 0x180c3ed80010e5a 0x213204bc093114e 0x263c2388493094e 0x2e1435686530fa2))) (q (q (w 0x24e04b80930516 0x2a5204bc28b05d9 0x1e02054c7df14c2 0x17c414588a307ca) (w 0x120c29540b18fc6 0x2c401b40b78912 0x152a05cc0270126 0x2e2028c38900a2)) (q (w 0x2e4049833b0012 0x1ca401388a28013 0x1eec49a81868127 0x2408180930132) (w 0x24a04cc14310e6 0x2640048103014e 0x9c09880270286 0x298401080348127))))) (q (q (q (q (w 0x29da010c0090126 0x2274187403594c2 0xcc271409994c2 0xce27d835f0b02) (w 0x24c02584710041 0x20a43c040218012 0x25c01980208097 0xce00586d08043)) (q (w 0xa5c25388c50141 0x19dc27584fb14c2 0x80459840a7914e 0x8ec28a40a7814e) (w 0x2405380968173 0x29e401a40a78126 0x1e8c04c40358ab2 0x964478409994c2))) (q (q (w 0x26427d804b8096 0x180c45b8035169a 0x2404988a70d5a 0x13f4025403588e2) (w 0x1ab401a8603116e 0x840538471114e 0x240498bdb028a 0x8604989bd004e)) (q (w 0xa2c00488d50125 0x20a43e940098042 0x2c2010c8a70c06 0x65c0bd4035804e) (w 0x196400589348097 0xb4c451870d0fb6 0x13a414f40938356 0x298c22887af00f2)))) (q (q (q (w 0xca03cc0f90902 0x1c3403c87a102ce 0xb3416988a30f76 0x840f9893b1092) (w 0x9643f185e10126 0xb4c4aa870c8067 0xcc01088491146 0x96404b8009006a)) (q (w 0x2b62010c0270612 0xce437809104fa 0xc2201ac0210516 0x26d418440798b72) (w 0x284394407980f2 0x24601380011146 0x15bc275838510ed 0x112c48b861b0fa6))) (q (q (w 0xd4238802100f2 0x1c72049c0090122 0x186390872900c2 0x664127820b05e1) (w 0xde443b82cd14be 0x16b448b856f09d6 0x1f8c22583130c06 0x24c14381f3114e)) (q (w 0x24048803508e2 0x1fc010c0790042 0xd44da8020806b 0x16742d980e48043) (w 0x6c00081ab05a2 0x183c3f185f1051a 0x1a5c44a401b84b2 0x12ac00080358e5a))))))))) (q (q (q (q (q (q (q (q (w 0x1bda03cc0010e42 0x2adc35086b9115a 0x229c3018079136a 0x1e600087190e5a) (w 0x1df42fe81bd00bd 0x1462048c7330ef6 0xa2c04888d70016 0x17c40d586bd00f2)) (q (w 0x196411a82310fc6 0x2c36040918266 0x2d4c06a80b48127 0x1af403c80910126) (w 0x6ac16687e30be2 0x24600484810042 0x112410380bf0cdd 0x9442d284ad003a))) (q (q (w 0x1bfc49b892f015a 0x1ccc3bd877f0d4e 0x6f446b8291051a 0x142c004828b0fe2) (w 0x1f8c2f881ab0042 0x112c48b86ad0ca6 0x25e32c82350462 0x1ccc3bd80730dfd)) (q (w 0x1be4055801a80e7 0xb3c5a9893b0e0e 0x13a4380807305a6 0xec20784050816) (w 0x24414980970062 0x16a432181ab0012 0x1f8c2f888a70c06 0x8d4118822f0042)))) (q (q (q (w 0x20cc060401b8cb2 0x2423e80210516 0x160201dc01b0063 0x1b3c36286c70a1e) (w 0x24145800b1066 0x2423e803b00f2 0x24c166844b122e 0x6ac03c86bd0036)) (q (w 0xec5e987448077 0xb3432c822f124e 0xee00d80210356 0x9d4581807b11a5) (w 0x1cc07580ad0332 0xedc148828d090a 0x123c0de858f0e02 0x11f43f880310116))) (q (q (w 0x18dc0d586ad0012 0x17c42f085a90c86 0x196411a82310fc6 0x225420584050806) (w 0x229c301803b0526 0xc600d828b0042 0xb4c385807d1881 0x160438084eb00e6)) (q (w 0x1014205803109d2 0x6c01d8293112a 0x245c1188235059a 0x19640d586430c06) (w 0xa2c2d488a70896 0x2c01f401b8012 0x1c42018c01b00f2 0x6c3c2803102fa))))) (q (q (q (q (w 0x15bc12681268037 0x15ec16684eb1092 0x9c00d40318afe 0xee59d86c08037) (w 0x1a840518b3b0d6d 0x229c35e86030076 0x1c4201dc01b00f2 0x1e40d582d312aa)) (q (w 0x9c01d87850036 0x8d412885fc8037 0x6ac262828d0412 0x209201dc7e30be2) (w 0x259a01fc1ed0462 0x6ac262803b05aa 0x157c010850b0d4e 0x194c0de877b0e66))) (q (q (w 0x1f8c2f0803f0d5a 0x243bf877d0036 0xa2c23e8033007f 0x262a039c01b0012) (w 0x1312017c4bb005e 0x84039805d80ba 0x2c0eb40738036 0x1c24167822301ea)) (q (w 0x13140de81bb0d9a 0x235c35e86a10356 0x178445386030222 0x2dc3f185f11046) (w 0x8435688b704b2 0x11f4019801b00e6 0x17400d80090516 0x1fc202ec01b0042)))) (q (q (q (w 0x6f40d586cd115a 0x180c02e88d71166 0xfc3f185f1114e 0x24145847d0066) (w 0x107413740098036 0x17400484bb10fe 0x9c00d80210516 0x6e35086fc8013)) (q (w 0x332010c9b510f5 0xa2201fc00911ea 0x8401f82eb0002 0x22b435c403f807e) (w 0x1b6202ec0010d7a 0x1c6402e86f702f2 0x17600088a70c06 0x1ae2024c049007d))) (q (q (w 0x154024808d0d7a 0x1c5c396805d0e42 0x1362024c0010012 0x2b4c4d883470776) (w 0x1c8402a844b122e 0x1c5c396803f00ba 0x12439381f30012 0x48a039c0010e32)) (q (w 0x124039806f011a 0x178402e872100aa 0x2438b872d0fc6 0x2bcc4c440498002) (w 0x6a02ac8a70ee2 0xfc02a876512be 0x2445386030eba 0x23d200dc04905d6)))))) (q (q (q (q (q (w 0x6e004801b0042 0x228c39483f503f5 0x2432010c0010036 0xc944328115068e) (w 0x112c2f0891703e6 0x1c6401087270fc6 0x12ac000c0010036 0x332000c00100a6)) (q (w 0x1dc2010c2eb0012 0xbac00d800902c2 0x4a43ae401b8002 0x25c400d403f8012) (w 0x2a2000c0090002 0x11fc51f80011336 0x219200dc001006e 0x4024c42506b6))) (q (q (w 0x2743e9401b8036 0x12c45187c50f9a 0x112c3f189170bc2 0xc2400d80010abe) (w 0xb3c168800c80ab 0x21f40f9806b0af2 0x187c0c986170476 0x241c031867f0e6a)) (q (w 0x44408009035a 0x186c3c0400d88fa 0x131c3aa405d8002 0x21bc126861b164e) (w 0x4006805d08fa 0x3602a801b05da 0x154006861b0e51 0xe5408f400d8002)))) (q (q (q (w 0x22040d680630476 0x2f43d7401b8002 0x34184801b1146 0x12ac006c28905da) (w 0x2982006c00d136a 0x4006801115ca 0x6e010800d8712 0x132a028c0510001)) (q (w 0x1b6c04f82f309d6 0xcc238847d02d2 0x41c4806d02d6 0x243b58b710eba) (w 0x34175801b00a2 0x6004800d12e2 0x4004800f0e2d 0x6e1ee83d4801b))) (q (q (w 0x3400080030511 0x12ac001c07f0042 0x344da8002801b 0x2400188f505d6) (w 0x26f4000800e8007 0x274393400d80f2 0x157c001850b131e 0x1c9439187130e32)) (q (w 0x1e423f844b122e 0x86c0eb400f801a 0x3c03c80030043 0x2f740eb400f801a) (w 0x1e400780030067 0x1b7a006c339001a 0x180c00586fd02f2 0x34004875d114e))))) (q (q (q (q (w 0x6a007c00d05d6 0x133c41a883707ae 0xea4301863f042e 0x1afc45380750472) (w 0x1d9c3b287610ee2 0xbac00080090eba 0x3e0068421001e 0xea4166869f1025)) (q (w 0x2c35f82f300ea 0x5f430186250dfa 0x1d843b188a70d5e 0x4004875d0eca) (w 0xbac0078003001a 0xbac01f4001801a 0x244b88001001a 0x82c2154001801a))) (q (q (w 0x15bc04484db06f2 0x263c36b876b16e2 0x180c48587830fd2 0x142c23f88a70d5e) (w 0x1cbc3ae801f0abe 0xc000800d0ece 0x12ec137400b8012 0x5ac00180010016)) (q (w 0x2e00682eb0012 0xc005833b0001 0x242c2a680308007 0x4001876b0d5e) (w 0xbac004875d0016 0xe1558001801a 0x2004c2db0001 0x4b4000400b8d36)))) (q (q (q (w 0x3e0958000801b 0x200dc2cb0001 0xb9c000401f85be 0xfe17480008063) (w 0x2028c2c50001 0xaf400040558592 0x18e15f800080bb 0x2035c8a10001)) (q (w 0xb7400040738236 0x1e6135800080eb 0x112000c0250001 0xc13040258006) (w 0xe001803a808b 0x2b405786d70a5d 0x4dc3b0403b81c2 0x1964396407b81ba))) (q (q (w 0x54400b85c480fb 0x6a203fc5a90b56 0x1eca006c00f001a 0x181430740898a26) (w 0x22e35685a7051a 0x23601381190511 0x96355802502a1 0x2a2048c24d0035)) (q (w 0x94347899b10d2 0x23423f85a90b56 0x1f343b687290ea2 0x81a046c4d31146) (w 0x8d401d80e305aa 0xc26285930356 0x112c13288d10032 0x1f34327808d0fa6))))))) (q (q (q (q (q (q (w 0x1d443e287290eda 0x23619c80039146 0x23ac27a80630b01 0x1aaa049c08d08fe) (w 0x1964111809796fe 0x138204ccb85037a 0x2c2404ec28d04b6 0x1cea04fc74d0f86)) (q (w 0x12141a380190742 0x9940ba83130622 0x1bc041809f08e6 0x1abc435838d104a) (w 0x27e35685a700be 0x8d40ba8485040d 0x218c012803b01c6 0x22dc2d485ab0d56))) (q (q (w 0x65c35685a700be 0x28611084c4804b 0x27e04f8025804a 0x38c10384e10459) (w 0x734148825b1612 0x1f2c5c1828d0cb2 0x27c3a487c10fa2 0x21ac088809900be)) (q (w 0x26635685a70d5e 0x19bc27580390b01 0x23ba051c8a70c06 0x263424940a7843e) (w 0x205436b87e3014e 0x28c47787690d5e 0x1f8c04c87690ed6 0xb340f480908133)))) (q (q (q (w 0x6ac0de80a3051a 0x26439287170e4e 0x23404986ad0b4e 0x1b3c5f88b5c8123) (w 0x19bc27585208127 0x2094038822f0126 0x21ac0de8025071a 0x2fc436640258d5e)) (q (w 0x4440128b8310ae 0x117432b40258fc6 0x19bc18981bf06f2 0x1c6357886b045a) (w 0x99425c831500cd 0x8d41188071043e 0x20c26280ab007a 0x1dac03684f910ea))) (q (q (w 0x1cbc3b4816b0dae 0x20542af850b004a 0x4444c240258d5e 0x2442af8131004a) (w 0xe400d4025811a 0xa4201ccb5f0d26 0x17c32c8b0309de 0x1ab42d3879b0e76)) (q (w 0x1632033c0770106 0x9c012406d837a 0x12c3e48040804b 0x12e41487cc8083) (w 0x8a2038c1bd0af1 0x9203bc6af10d6 0x272001c0031342 0x131458480970446))))) (q (q (q (q (w 0x1ab42d3802504e6 0x23639287c10e92 0x7a400d824d0519 0x6f435685a700e2) (w 0x7410340718012 0xa34148801904b6 0x1c4c391872704ca 0x6f40388235013e)) (q (w 0x169c0128273011a 0x6da038c0030d5a 0x1aac0fa81ed0076 0x1abc43580770456) (w 0x99203bc6ad116e 0xd1c18884db014e 0x1bc59a839d073e 0x242c3f1827300ee))) (q (q (w 0x1c5c3b487670d5e 0x125a03bc76b0dae 0xf417e81b7003a 0x16ac35581510076) (w 0x22dc35788150b52 0x6424b403b8d5a 0x2c2401d82230442 0x1b5c3b580770462)) (q (w 0x1cbc3b387690e2e 0xc357881500e2 0xe013802504e6 0x9623f805511d5) (w 0x3c12b8afd033d 0x11fc473899b0152 0x8ec02d8040801f 0x5640d5805f10e6)))) (q (q (q (w 0x1fc02581bd001e 0x1abc43588a70c06 0x171407086ad0b4e 0x16a42d5815100de) (w 0x1b9400180f9004a 0x3e427c85c501ba 0x1334394400f8006 0x3c45386031052)) (q (w 0xc01280cc801f 0x64132400f801e 0x1bb40de809e8033 0x9607c85c501ba) (w 0xee0de80a10031 0xa4412d801d05f9 0xec1158b09051a 0x1f8c2f885e100be))) (q (q (w 0x6f4132801903ea 0x1c9438987230e4e 0x660078003004a 0xdc4109831f0019) (w 0x9141cf839d0012 0x1db40088099128a 0x13e43b0816b1146 0xc07c815100de)) (q (w 0x1c5c00787e31046 0x20a43d040038032 0x180c041806f08ee 0x1962004c003114e) (w 0x20c3d280670446 0xc004802f08ee 0x1bc2004c06f0902 0x37445386031052)))))) (q (q (q (q (q (w 0x9cc01c400d8d56 0x135c26c804703a6 0x12fc166858109d6 0x6cc10f849f05e6) (w 0x8d411880f90222 0x18b40d880b2801f 0xc0c182879b0cda 0x13bc00281d30912)) (q (w 0x8b402f81f5040e 0x13141188235001e 0x180c240800d0a16 0x1ab445b85f1114e) (w 0x38c070844b122e 0x208c0a885e1010e 0x1bbc01486ab0fc6 0x2424086ab01ba))) (q (q (w 0x2614480058006 0x127c25f821311f5 0x1b62007c4810366 0xa3412d820701be) (w 0x1bdc16a800f045a 0x17c42f08723014a 0x8d408887270fc6 0x2f4c0d580d5059a)) (q (w 0x1204017807d045e 0x460048003000a 0x17c4008800f0521 0x2f4c0d582cd0fc6) (w 0x1204017807d045e 0x2400180050222 0x96c02184d88013 0xa3427580171612)))) (q (q (q (w 0x8842c0829100be 0x6ac03e82cd0446 0x1c4c2408003005e 0x245c3f185f10e46) (w 0x2400287270896 0x15da002c0050512 0xffc188804d15fe 0x2635580d502d6)) (q (w 0x3e4004895b0ec1 0x1aac2d5862702a2 0x1c5c0b580030b52 0x2cd2004c0050ed6) (w 0x5ac001800909e6 0x260988005800a 0x149c027400f8512 0x3400740118fb2))) (q (q (w 0x228c347400d8012 0x12004c009001a 0x2600480030092 0x4c40048119001d) (w 0x1d42c04009800a 0x13d40178a75001b 0x5ac00288a30eda 0xd2a007c0030012)) (q (w 0x3541ff801106ba 0x5ac3b080cd10ea 0x3c00180050e2e 0x240b584f30012) (w 0x26d4001c0310006 0xe01f80030956 0xda002cb630521 0xc840e440098006))))) (q (q (q (q (w 0xc3c040800308f6 0x15fc2c0855309f6 0x1e4079400f8006 0x3a008c47b00b2) (w 0x3e2558009070a 0x24007802b0101 0x2d32007c0030956 0xd2c4d0811103be)) (q (w 0x4200ac003002a 0x3c00180150056 0xc062400f8012 0xd045b180f68023) (w 0xff453c85430cd2 0x16ec0088403129e 0x20a430387f70c06 0x3c19a8469004e))) (q (q (w 0x341a540118012 0x4400084f50296 0x3c004800305f6 0x2cd40418004801b) (w 0x8ec30186b10bd2 0x1a5c2c840059052 0xc4006400f8e42 0x1e7406e806c801b)) (q (w 0x1d8a008c6e50ec2 0x257c06486fd12d2 0xc4518000802b 0x12ac00180d1002f) (w 0x145c0867c8033 0x22c13a8206800b 0x2d6c0e681ab071a 0x38c37586ed0dde)))) (q (q (q (w 0x44443a80e101ba 0x11f403580050002 0x20c001800d0032 0x1ec35540058956) (w 0x1b7c3b280c90ec6 0x12ac0018083000a 0xd2002c0190022 0x3c000400d8066)) (q (w 0x12ac001800d00c2 0x3600287210e3a 0x98c04582310089 0x163406c87830356) (w 0xc0068725037a 0x1c8439187130956 0x1600286d90e2e 0xc00a858910e9))) (q (q (w 0x5cc06987a4801b 0xc00688a30002 0x360028053000a 0x1ca401080d30e59) (w 0x3402980031146 0x1601f8031000a 0x1edc3df87ed0b1d 0x360018765086e)) (q (w 0x3e2b38bb1011d 0xc3c2bd831b02a9 0x150c2bf80631752 0xc42868089001e) (w 0x1602008c00303ce 0x4400f801b09be 0x1bd44228770802b 0xe7c334800f00de)))))))) (q (q (q (q (w 0x2fd429d831b0a86 0xc0f3803107c2 0x4142e3814e801f 0x3e40398b370306) (w 0x40078011002a 0x24001803107c2 0xc299857e801f 0xa0c25480b88023)) (q (w 0x139400584eb166e 0x1740288011153a 0x1fdc30185bb001e 0x22ac1f08607001a) (w 0xc400482f70c12 0x1400180010476 0x253c016830e8013 0x1bc11481e91752))) (q (q (w 0x10442b44007800e 0x200c00383c503ce 0x2411d88290c06 0xc00280310002) (w 0x290c02b81c88003 0x1ce41008bf5063a 0xc018847b1106 0x1a4c1948660800f)) (q (w 0x1ac54e82010016 0x1e001847b000e 0x17bc43b80631755 0x212004c00309ea) (w 0x253442680690026 0x4003800909ea 0x1940144001800a 0x283c3a780030062)))) (q (q (w 0x5c27984670002 0x26c47f4007800a 0x11b4198837113d2 0x219404a839f000e) (w 0x1400084f3064a 0xc0b94007802e 0x8c505800a8013 0x3040d683cb0a9e)) (w 0x1c23e80790012 0x40028003002e 0x3f0672 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h76 h95 h96 h97 h104 h107 h110 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1076,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3613⟩,⟨(R u23 Z319 23),(R u82 Z1325 82),(R (R Z2539 u97 97) u114 114),Z3832⟩,⟨Z625,(R u34 Z1714 34),(R u126 Z2793 126),Z3949⟩,⟨(R u32 Z794 32),(R u98 Z1937 98),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4061⟩⟩,⟨⟨(R u65 Z115 65),(R u23 Z1132 23),Z2276,Z3670⟩,⟨(R Z402 u104 104),(R Z1391 u123 123),(R Z2644 u123 123),Z3866⟩,⟨Z653,(R u107 Z1780 107),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3972⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2010 u111 111) u119 119),Z3325,Z4110⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1200 32),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨(R u65 Z449 65),Z1478,Z2681,Z3902⟩,⟨(R Z719 u110 110),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z3998⟩,⟨Z941,(R Z2088 u43 43),Z3464,Z4141⟩⟩,⟨⟨Z275,Z1260,Z2456,Z3801⟩,⟨Z524,(R u126 Z1545 126),Z2736,(R Z3924 u76 76)⟩,⟨(R Z772 u111 111),Z1887,Z3085,Z4038⟩,⟨(R u82 Z1010 82),(R u34 Z2134 34),Z3543,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),Z2239,Z3617⟩,⟨Z330,(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z3839⟩,⟨Z631,(R u98 Z1735 98),(R Z2802 u114 114),Z3955⟩,⟨Z805,Z1958,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4083⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R u23 Z1153 23) u31 31) u55 55),Z2285,Z3688⟩,⟨Z406,(R (R Z1446 u76 76) u96 96),Z2652,Z3881⟩,⟨Z660,Z1791,(R (R Z2933 u59 59) u61 61),Z3977⟩,⟨(R u82 Z903 82),Z2020,Z3335,Z4125⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1229 u87 87) u96 96),Z2342,Z3765⟩,⟨Z460,(R u95 Z1487 95),Z2692,Z3909⟩,⟨Z724,Z1854,(R Z2990 u62 62),Z4005⟩,⟨(R Z964 u87 87),Z2096,Z3489,Z4149⟩⟩,⟨⟨Z288,Z1277,(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3808⟩,⟨(R u107 Z551 107),(R u127 (R u95 Z1595 95) 127),(R (R Z2752 u119 119) u125 125),(R Z3931 u76 76)⟩,⟨Z781,Z1898,(R (R Z3096 u28 28) u59 59),Z4044⟩,⟨Z1023,(R u98 Z2157 98),Z3572,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1107 82),(R u107 Z2250 107),Z3632⟩,⟨Z341,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z637,Z1746,Z2878,Z3959⟩,⟨(R (R Z826 u76 76) u96 96),(R Z1982 u55 55),(R u63 Z3272 63),Z4095⟩⟩,⟨⟨Z139,(R u32 (R u23 Z1184 23) 32),(R Z2299 u61 61),Z3735⟩,⟨(R u1 Z423 1),Z1455,Z2664,Z3885⟩,⟨Z670,(R u34 Z1800 34),Z2946,Z3984⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2029,Z3384,Z4130⟩⟩,⟨⟨(R u65 Z232 65),Z1239,(R u63 Z2390 63),Z3786⟩,⟨Z492,(R u32 Z1502 32),(R Z2699 u114 114),Z3914⟩,⟨(R Z748 u31 31),Z1872,Z2995,Z4009⟩,⟨(R u18 Z983 18),Z2109,Z3500,Z4156⟩⟩,⟨⟨(R u23 Z308 23),Z1286,Z2488,Z3816⟩,⟨(R u107 Z558 107),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z2778 u62 62),(R Z3936 u76 76)⟩,⟨(R u32 Z785 32),(R Z1903 u97 97),(R (R Z3118 u123 123) u128 128),Z4048⟩,⟨(R u23 Z1037 23),(R u107 Z2200 107),Z3579,(R u23 Z1037 23)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1115 82),(R u107 Z2257 107),Z3641⟩,⟨Z382,(R u95 Z1373 95),Z2623,Z3860⟩,⟨Z648,(R Z1770 u43 43),(R Z2884 u55 55),Z3965⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3318,Z4105⟩⟩,⟨⟨Z173,(R u32 (R u23 Z1190 23) 32),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3745⟩,⟨(R u65 Z441 65),(R (R Z1471 u31 31) u61 61),Z2673,Z3897⟩,⟨Z695,(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),Z3991⟩,⟨Z926,Z2070,Z3452,Z4136⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R u63 Z2402 63),Z3792⟩,⟨Z515,(R Z1525 u62 62),(R (R Z2724 u55 55) u61 61),(R Z3919 u76 76)⟩,⟨(R u95 Z758 95),Z1880,(R u126 Z3004 126),Z4013⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3536,Z4162⟩⟩,⟨⟨Z315,(R u18 Z1306 18),Z2513,Z3827⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z2783,Z3941⟩,⟨(R u32 Z789 32),(R u34 Z1911 34),(R Z3123 u128 128),Z4056⟩,⟨Z1048,(R (R u107 Z2218 107) u111 111),Z3594,Z1048⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1077 18),Z2223,Z3614⟩,⟨(R u23 Z320 23),(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z627,(R u34 Z1724 34),(R u126 Z2794 126),Z3951⟩,⟨Z795,(R u98 Z1938 98),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4062⟩⟩,⟨⟨(R u65 Z118 65),(R u23 Z1135 23),Z2278,Z3680⟩,⟨(R Z403 u104 104),Z1424,(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z654,(R u107 Z1781 107),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3973⟩,⟨(R u82 (R u65 Z866 65) 82),Z2013,Z3327,Z4111⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1202 32),Z2330,Z3762⟩,⟨(R u65 Z450 65),Z1479,Z2682,Z3904⟩,⟨(R Z720 u110 110),(R u98 Z1840 98),Z2965,Z3999⟩,⟨Z952,(R u107 Z2091 107),Z3465,Z4143⟩⟩,⟨⟨Z276,Z1265,Z2458,Z3803⟩,⟨Z529,(R u126 Z1546 126),(R (R Z2747 u119 119) u125 125),(R Z3926 u76 76)⟩,⟨Z777,Z1892,(R Z3092 u59 59),Z4040⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3553,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1089 18),Z2240,Z3618⟩,⟨Z331,Z1341,Z2594,Z3841⟩,⟨Z632,(R u98 Z1736 98),Z2859,Z3956⟩,⟨Z807,Z1962,(R u63 Z3269 63),Z4085⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2291,Z3689⟩,⟨(R u1 Z417 1),Z1447,Z2654,Z3882⟩,⟨Z663,(R u107 Z1792 107),(R (R Z2934 u59 59) u61 61),Z3978⟩,⟨(R u82 Z906 82),Z2021,Z3337,Z4127⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1230 u87 87) u96 96),Z2344,Z3773⟩,⟨Z471,(R Z1498 u125 125),(R Z2694 u114 114),Z3910⟩,⟨Z729,Z1860,(R Z2991 u62 62),Z4006⟩,⟨(R Z965 u87 87),(R u107 Z2102 107),Z3493,Z4153⟩⟩,⟨⟨Z289,Z1280,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3809⟩,⟨(R u107 Z554 107),(R u127 (R u95 Z1598 95) 127),Z2753,(R Z3932 u76 76)⟩,⟨Z782,(R Z1899 u97 97),Z3111,Z4045⟩,⟨(R u23 Z1025 23),(R u98 Z2158 98),Z3574,(R u23 Z1025 23)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1109 82),(R u107 Z2252 107),Z3633⟩,⟨Z344,(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z638,Z1752,(R Z2880 u55 55),Z3961⟩,⟨Z830,(R Z1983 u55 55),(R u63 (R u32 Z3273 32) 63),Z4097⟩⟩,⟨⟨Z146,(R u23 Z1186 23),(R Z2300 u61 61),Z3737⟩,⟨(R u1 Z426 1),Z1464,Z2665,Z3886⟩,⟨Z671,(R u34 Z1801 34),Z2947,Z3985⟩,⟨Z917,Z2031,Z3422,Z4131⟩⟩,⟨⟨(R u65 Z233 65),Z1242,(R u63 Z2392 63),Z3787⟩,⟨(R (R Z509 u66 66) u76 76),(R u32 Z1503 32),Z2700,Z3915⟩,⟨(R Z749 u31 31),Z1874,(R u126 Z2997 126),Z4010⟩,⟨(R Z995 u28 28),(R Z2115 u97 97),Z3512,Z4158⟩⟩,⟨⟨Z309,Z1288,Z2499,Z3817⟩,⟨(R Z559 u76 76),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z2779 u62 62),(R Z3937 u76 76)⟩,⟨Z786,Z1905,(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨(R u23 Z1038 23),(R u107 Z2205 107),Z3589,(R u23 Z1038 23)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1120 82),Z2261,Z3642⟩,⟨Z387,Z1375,Z2636,Z3861⟩,⟨Z650,(R u107 Z1777 107),Z2898,Z3967⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2006 u104 104) u111 111),Z3319,Z4106⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R u32 (R u23 Z1191 23) 32),(R (R Z2324 u110 110) u111 111),Z3749⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),Z2678,Z3898⟩,⟨Z700,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z3993⟩,⟨(R u23 Z934 23),Z2074,Z3460,Z4137⟩⟩,⟨⟨Z244,Z1251,Z2435,Z3793⟩,⟨Z517,(R u126 Z1533 126),(R (R Z2726 u55 55) u61 61),(R Z3920 u76 76)⟩,⟨(R u95 Z762 95),Z1881,(R u126 Z3010 126),Z4014⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3538,Z4163⟩⟩,⟨⟨(R u23 Z316 23),(R u82 Z1316 82),Z2525,Z3828⟩,⟨Z620,(R u34 (R u1 Z1666 1) 34),(R u126 Z2787 126),Z3942⟩,⟨Z790,(R u34 Z1916 34),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4057⟩,⟨Z1059,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3596,Z1059⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1081 18),Z2235,Z3615⟩,⟨Z322,(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨Z628,(R u34 Z1726 34),Z2795,Z3952⟩,⟨(R u32 Z796 32),(R u98 Z1950 98),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z125 65),(R u23 Z1141 23),Z2281,Z3684⟩,⟨(R Z404 u104 104),Z1429,(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨Z657,(R u107 Z1789 107),(R (R Z2911 u104 104) u128 128),Z3975⟩,⟨(R u18 Z887 18),Z2016,Z3328,Z4112⟩⟩,⟨⟨(R u1 Z211 1),Z1224,Z2331,Z3763⟩,⟨(R u65 Z452 65),(R u95 Z1484 95),Z2690,Z3906⟩,⟨(R Z721 u110 110),(R u98 Z1841 98),Z2968,Z4000⟩,⟨Z953,(R u107 Z2093 107),Z3467,Z4145⟩⟩,⟨⟨Z277,Z1268,Z2459,Z3805⟩,⟨(R Z534 u43 43),(R Z1547 u96 96),(R (R Z2748 u119 119) u125 125),(R Z3928 u76 76)⟩,⟨Z778,Z1893,(R (R Z3093 u28 28) u59 59),Z4041⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),Z3559,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1100,Z2241,Z3619⟩,⟨Z333,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2598,Z3847⟩,⟨Z633,(R u98 Z1739 98),Z2871,Z3957⟩,⟨Z812,Z1969,(R u63 Z3270 63),Z4091⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2294,Z3703⟩,⟨(R u1 Z420 1),Z1452,Z2655,Z3883⟩,⟨Z664,(R Z1795 u97 97),(R (R Z2935 u59 59) u61 61),Z3979⟩,⟨(R u82 Z907 82),Z2025,Z3339,Z4128⟩⟩,⟨⟨(R u65 Z227 65),Z1235,(R Z2354 u62 62),Z3774⟩,⟨Z472,Z1500,(R Z2696 u114 114),Z3912⟩,⟨Z735,Z1866,(R u126 Z2992 126),Z4007⟩,⟨Z970,(R u107 Z2103 107),Z3495,Z4154⟩⟩,⟨⟨(R Z298 u66 66),Z1282,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3810⟩,⟨(R u107 Z556 107),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2756,(R Z3934 u76 76)⟩,⟨(R u32 Z783 32),(R Z1900 u97 97),Z3112,Z4046⟩,⟨(R u23 Z1027 23),(R Z2166 u110 110),Z3575,(R u23 Z1027 23)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1113 82),(R u107 Z2254 107),Z3635⟩,⟨(R Z347 u87 87),Z1370,(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z645,Z1765,(R Z2881 u55 55),Z3962⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u55 55),(R u63 (R u32 Z3274 32) 63),Z4099⟩⟩,⟨⟨Z158,(R u32 (R u23 Z1187 23) 32),(R Z2302 u61 61),Z3738⟩,⟨(R u65 Z437 65),(R (R Z1469 u31 31) u61 61),Z2670,(R Z3895 u76 76)⟩,⟨Z690,(R u34 Z1802 34),Z2948,Z3986⟩,⟨(R u23 Z922 23),Z2034,Z3424,Z4133⟩⟩,⟨⟨(R u65 Z237 65),Z1245,(R u63 Z2396 63),Z3789⟩,⟨Z512,(R u32 Z1512 32),(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨(R u95 Z753 95),Z1875,(R u126 Z2998 126),Z4011⟩,⟨(R u82 Z997 82),Z2117,Z3524,Z4159⟩⟩,⟨⟨(R u23 Z310 23),(R u18 Z1293 18),Z2511,Z3823⟩,⟨(R Z588 u28 28),(R u32 (R Z1630 u31 31) 32),(R u126 Z2781 126),(R Z3938 u76 76)⟩,⟨(R u32 Z787 32),(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),Z4053⟩,⟨(R u23 Z1039 23),(R u107 Z2211 107),Z3591,(R u23 Z1039 23)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1121 82),Z2266,Z3644⟩,⟨Z400,(R u95 Z1379 95),(R (R Z2641 u119 119) u123 123),Z3862⟩,⟨Z651,Z1778,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3969⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3323,Z4108⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u23 Z1192 23),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3756⟩,⟨(R u65 Z446 65),(R u95 Z1474 95),Z2679,Z3899⟩,⟨Z703,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z3994⟩,⟨(R u23 Z935 23),Z2083,Z3462,Z4138⟩⟩,⟨⟨Z249,Z1254,Z2446,Z3794⟩,⟨Z518,(R u126 Z1535 126),Z2732,(R Z3921 u76 76)⟩,⟨(R u95 Z764 95),Z1882,(R Z3015 u114 114),Z4034⟩,⟨(R u82 Z1008 82),(R u34 Z2128 34),Z3539,Z4165⟩⟩,⟨⟨(R u23 Z317 23),(R u82 Z1319 82),(R (R Z2537 u97 97) u114 114),Z3829⟩,⟨Z621,(R u34 (R u1 Z1668 1) 34),(R u126 Z2788 126),Z3944⟩,⟨(R u32 Z791 32),(R u34 Z1917 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4059⟩,⟨(R Z1070 u87 87),(R (R u107 Z2220 107) u123 123),Z3602,(R Z1070 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1083 18),Z2236,Z3616⟩,⟨Z328,(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨Z630,(R u34 (R Z1729 u2 2) 34),(R u126 Z2799 126),Z3953⟩,⟨(R u32 Z797 32),(R (R Z1955 u104 104) u110 110),(R u63 Z3235 63),Z4079⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u23 Z1151 23) u31 31) u55 55),Z2283,Z3686⟩,⟨(R Z405 u104 104),(R (R Z1441 u76 76) u96 96),Z2647,Z3880⟩,⟨Z659,(R u107 Z1790 107),Z2912,Z3976⟩,⟨(R u18 (R Z900 u2 2) 18),Z2019,Z3333,Z4124⟩⟩,⟨⟨(R u1 Z212 1),Z1227,Z2333,Z3764⟩,⟨Z455,(R u95 Z1485 95),Z2691,Z3908⟩,⟨(R Z723 u110 110),Z1852,Z2969,Z4003⟩,⟨Z963,(R u107 Z2094 107),Z3488,Z4147⟩⟩,⟨⟨Z287,Z1274,Z2460,Z3806⟩,⟨(R Z536 u43 43),(R u127 (R u95 Z1592 95) 127),(R (R Z2750 u119 119) u125 125),(R Z3930 u76 76)⟩,⟨(R u32 Z780 32),Z1894,(R (R Z3094 u28 28) u59 59),Z4042⟩,⟨Z1021,(R u98 Z2152 98),Z3560,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1103 82),Z2242,Z3620⟩,⟨Z335,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2610,Z3848⟩,⟨Z634,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2872,Z3958⟩,⟨Z818,(R Z1979 u55 55),(R u63 (R u32 Z3271 32) 63),Z4093⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R Z2297 u61 61),Z3704⟩,⟨(R u1 Z421 1),Z1453,Z2656,Z3884⟩,⟨Z665,Z1799,(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨(R u82 Z910 82),Z2028,Z3341,Z4129⟩⟩,⟨⟨(R u65 Z231 65),Z1236,(R u63 Z2385 63),Z3784⟩,⟨Z491,(R u32 Z1501 32),(R Z2697 u114 114),Z3913⟩,⟨(R Z747 u31 31),Z1867,Z2994,Z4008⟩,⟨(R u18 Z971 18),(R u107 Z2106 107),Z3496,Z4155⟩⟩,⟨⟨Z300,Z1283,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3813⟩,⟨(R u107 Z557 107),(R u32 Z1620 32),Z2757,(R Z3935 u76 76)⟩,⟨Z784,(R Z1901 u97 97),Z3117,Z4047⟩,⟨Z1032,(R u107 Z2198 107),Z3577,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1114 82),(R u107 Z2255 107),Z3639⟩,⟨(R Z349 u87 87),(R u95 Z1372 95),(R (R Z2620 u55 55) u59 59),Z3859⟩,⟨Z646,(R Z1768 u43 43),(R Z2883 u55 55),Z3964⟩,⟨(R u18 (R u1 Z836 1) 18),Z1997,Z3317,Z4104⟩⟩,⟨⟨Z159,(R u23 Z1189 23),Z2320,Z3739⟩,⟨(R u65 Z440 65),(R (R Z1470 u31 31) u61 61),Z2671,Z3896⟩,⟨Z694,(R u34 Z1810 34),Z2958,Z3989⟩,⟨(R u23 Z924 23),Z2064,Z3434,Z4135⟩⟩,⟨⟨(R u65 Z238 65),Z1247,(R u63 Z2398 63),Z3791⟩,⟨Z513,(R u32 Z1514 32),(R (R Z2722 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨(R u95 Z756 95),Z1877,(R u126 Z3003 126),Z4012⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3528,Z4160⟩⟩,⟨⟨(R u23 Z314 23),(R u18 Z1297 18),Z2512,Z3826⟩,⟨(R Z590 u28 28),(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2782,Z3940⟩,⟨Z788,(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),Z4055⟩,⟨Z1043,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3593,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u23 Z1130 23),(R Z2275 u76 76),Z3668⟩,⟨(R Z401 u104 104),(R u95 Z1384 95),(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨Z652,Z1779,(R (R Z2907 u119 119) u128 128),Z3971⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3324,Z4109⟩⟩,⟨⟨Z194,(R u32 Z1197 32),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3758⟩,⟨(R u65 Z447 65),(R u95 Z1475 95),Z2680,Z3901⟩,⟨Z718,(R u98 Z1829 98),(R Z2963 u125 125),Z3997⟩,⟨(R u23 Z936 23),(R Z2086 u43 43),Z3463,Z4139⟩⟩,⟨⟨Z261,Z1259,Z2450,Z3800⟩,⟨Z520,(R u126 Z1536 126),Z2733,(R Z3923 u76 76)⟩,⟨(R u95 Z767 95),Z1886,Z3071,Z4036⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),Z3540,(R u82 Z1009 82)⟩⟩,⟨⟨Z318,(R u82 Z1323 82),(R (R Z2538 u97 97) u114 114),Z3830⟩,⟨Z622,(R u34 (R u1 Z1669 1) 34),Z2789,Z3945⟩,⟨(R u32 Z793 32),(R u34 Z1922 34),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4060⟩,⟨(R Z1071 u87 87),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3604,(R Z1071 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
