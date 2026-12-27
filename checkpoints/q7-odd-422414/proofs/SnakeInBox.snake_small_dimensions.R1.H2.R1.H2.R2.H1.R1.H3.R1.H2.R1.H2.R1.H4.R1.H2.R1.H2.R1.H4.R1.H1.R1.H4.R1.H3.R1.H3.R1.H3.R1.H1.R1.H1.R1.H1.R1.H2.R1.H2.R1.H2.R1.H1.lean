import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2521636 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123159127523406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 132506252353681) (lf 8658034785)) (node (lf 11745239183) (lf 7852236853) (lf 136903762043033) (lf 3359055)) (node (lf 7896026202252887867526) (lf 1548349) (lf 7181492323) (lf 3383707)) (node (lf 352291) (lf 7047094345) (lf 1892527) (lf 737315))) (node (node (node (lf 10134610055) (lf 138552827412566) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 7852466261) (lf 3522833)) (node (lf 936828446616682632) (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3473755)) (node (lf 972878684850651272) (lf 139100906021021) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 1876141) (lf 58829174300683) (lf 8389599349) (lf 102266258800686))) (node (node (node (lf 900812294652502150) (lf 15435874405) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745452175) (lf 12617996333166656897046) (lf 3359023)) (node (lf 14161207443) (lf 66524279136281) (lf 68725987057693) (lf 3228009)) (node (lf 51129237069845) (lf 614467) (lf 8855486620552901755048) (lf 15369175064)) (node (lf 100617059360903) (lf 14027432077) (lf 13872528070710125199416) (lf 117659958689846))) (node (node (node (lf 95117487743115) (lf 16913399932) (lf 95117487743115) (lf 95117487743115)) (lf 32439284424723) (lf 48934106505241) (lf 3277117)) (node (lf 10256632912558071889926) (lf 1531963) (lf 6376087631) (lf 3473779)) (node (lf 1261718) (lf 56630151012359) (lf 139104127639757) (lf 10469810204)) (node (lf 12416589993) (lf 53331750412365) (lf 14020102025498824900700) (lf 15369453626)))) (node (node (node (node (lf 1204363) (lf 128656685744206) (lf 1204363) (lf 1204363)) (lf 102816082649227) (lf 5839167571) (lf 3187075)) (node (lf 11745222791) (lf 16443154611) (lf 136904298930377) (lf 3490127)) (node (lf 84628054252200188107210772) (lf 8389107771) (lf 1876069) (lf 3506559)) (node (lf 1400995) (lf 13490512009) (lf 16175177905) (lf 1876003))) (node (node (node (lf 13355901063) (lf 15435874394) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 14832804051) (lf 3375389)) (node (lf 936845489248239752) (lf 100617327796375) (lf 1810525) (lf 3375457)) (node (lf 50031738707987) (lf 1135011022429913260) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 30239724216359) (lf 1679437) (lf 112434676557187076642734132) (lf 11677679662))) (node (node (node (lf 5033287691) (lf 1966181) (lf 5033287691) (lf 5033287691)) (lf 3288719401) (lf 118761685926086) (lf 3522863)) (node (lf 86321931657363) (lf 8120639529) (lf 139103322218701) (lf 3441003)) (node (lf 121506572230805) (lf 1679561) (lf 59930564976683) (lf 136349643374616)) (node (lf 8486285992611741450374) (lf 1695823) (lf 136905641238713) (lf 15369420854))) (node (node (lf 95118293082253) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3440961)) (node (lf 10268893319) (lf 32439015923739) (lf 53332555800609) (lf 3309941)) (node (lf 18143888220177) (lf 118210990497927) (lf 139104127393965) (lf 16107405340)) (node (lf 15637881001) (lf 53331750412305) (lf 139104664527069) (lf 136351925076026)))) (node (node (node (node (lf 1105927) (lf 14362034262) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 6107586579) (lf 3350935)) (node (lf 44532435656719) (lf 12685058197) (lf 9150593986187843240136) (lf 3424599)) (node (lf 119309428007063) (lf 8389107765) (lf 958565) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 1085497268139327664) (lf 15436374118))) (node (node (node (lf 92918464454791) (lf 16912449626) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 16443449557) (lf 3227941)) (node (lf 5570224147) (lf 101167352037526) (lf 53332555816989) (lf 3162467)) (node (lf 12550643867) (lf 4094042145) (lf 13282128667113555558440) (lf 95667712540696)) (node (lf 56628540203047) (lf 6241787981) (lf 1117027413064843444) (lf 126455514972206))) (node (node (node (lf 10403029131) (lf 128658296356966) (lf 10403029131) (lf 10403029131)) (lf 132503030800529) (lf 118211594469526) (lf 3424567)) (node (lf 954862087519248530) (lf 101717107875993) (lf 139103053652125) (lf 3178861)) (node (lf 990878240020267148) (lf 1876173) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 136905574121656) (lf 136351656640566))) (node (node (lf 918828892453707914) (lf 819754100241744018) (lf 123709622509781) (lf 3547567)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 106390194929471084095471648) (lf 3424633)) (node (lf 53328528777233) (lf 963883583378350214) (lf 1974507) (lf 12214255651)) (node (lf 32438747504683) (lf 132506252353743) (lf 139104060407996) (lf 15033172035)))) (node (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 117661972979858) (lf 3514795)) (node (lf 114908697059469) (lf 31339772796967) (lf 51133398278219) (lf 3178841)) (node (lf 972861642219094152) (lf 103916399665309) (lf 2007269) (lf 117657408552976)) (node (lf 1417385) (lf 1663051) (lf 203417436569650) (lf 1966243))) (node (node (node (lf 110512261243017) (lf 128657893703776) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899417126) (lf 16443416725) (lf 3162407)) (node (lf 10403094675) (lf 3825655849) (lf 68725987057749) (lf 3457383)) (node (lf 837755303000948874) (lf 1441222253529727008) (lf 136904835915945) (lf 117657945423896)) (node (lf 100617059377319) (lf 14027432139) (lf 66528306077785) (lf 138550143057966))) (node (node (node (lf 13624270987) (lf 16108044394) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 48934106603545) (lf 3359035)) (node (lf 47830433718279) (lf 136901614182553) (lf 6510338139) (lf 3285391)) (node (lf 990895282651824268) (lf 47834058006599) (lf 68726792478797) (lf 113260167282716)) (node (lf 11879653543) (lf 14027448519) (lf 2072701) (lf 117660227125306))) (node (node (lf 43433863536647) (lf 7852171315) (lf 136904298930391) (lf 3293509)) (node (lf 12282159239) (lf 103366643826858) (lf 15101296856) (lf 3375485)) (node (lf 6509830169) (lf 1646665) (lf 1925351) (lf 13825064995)) (node (lf 58827831894059) (lf 132505178579089) (lf 25636634718) (lf 1966147))))) (node (node (node (node (node (lf 1138823) (lf 13825253454) (lf 1138823) (lf 1138823)) (lf 102816082665643) (lf 8265082710607389065360) (lf 1056889)) (node (lf 13892722831) (lf 12416622771) (lf 136904298930389) (lf 3408207)) (node (lf 1253401) (lf 4094124085) (lf 106993846205060452603936802) (lf 3408255)) (node (lf 417827) (lf 14027399367) (lf 1695919) (lf 1335386))) (node (node (node (lf 11208351879) (lf 15033172058) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 5973385237) (lf 3162391)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3490139)) (node (lf 1269787) (lf 139100905971869) (lf 1612345298024710182) (lf 128652524994576)) (node (lf 1876149) (lf 129206509478091) (lf 8121131093) (lf 11677491246))) (node (node (node (lf 1138699) (lf 15436914790) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 12617996333166656798742) (lf 3408175)) (node (lf 12013756563) (lf 3825639449) (lf 105181121517887267174711324) (lf 3309929)) (node (lf 85837127663781805736280084) (lf 680003) (lf 9150634525732254580904) (lf 126454038577176)) (node (lf 127005875364007) (lf 15906611405) (lf 13872528070710125068344) (lf 12214550582))) (node (node (node (lf 112709673787531) (lf 138555109113976) (lf 112709673787531) (lf 112709673787531)) (lf 3959873587) (lf 66526426882073) (lf 3350935)) (node (lf 10256777027746147745798) (lf 33539064487979) (lf 6376054863) (lf 3506547)) (node (lf 1261710) (lf 98531217785703672605851654) (lf 139104127639725) (lf 15369207836)) (node (lf 11879653513) (lf 44535523155985) (lf 14020102025498824900668) (lf 126456320278586)))) (node (node (node (node (lf 1335435) (lf 16107814990) (lf 1335435) (lf 1335435)) (lf 129205167022219) (lf 6107603027) (lf 3195139)) (node (lf 13892706439) (lf 12685090997) (lf 123709622395033) (lf 3539279)) (node (lf 119307280507029) (lf 68723570860085) (lf 827491) (lf 3539327)) (node (lf 1466531) (lf 14564335817) (lf 16175145169) (lf 1335397))) (node (node (node (lf 13356032135) (lf 15704342618) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 16443416787) (lf 3490077)) (node (lf 1204243) (lf 828762948696850582) (lf 53332555817045) (lf 3490145)) (node (lf 50031738707979) (lf 1135011022027194524) (lf 1908841) (lf 85772107743256)) (node (lf 56628003282983) (lf 5436448843) (lf 139104933028053) (lf 123156980039726))) (node (node (node (lf 2885902347) (lf 1966309) (lf 2885902347) (lf 2885902347)) (lf 3288719377) (lf 972895731106496662) (lf 3326259)) (node (lf 99516339658901) (lf 8120639513) (lf 123709890863261) (lf 3457387)) (node (lf 103914386186381) (lf 1745097) (lf 58830516477995) (lf 138548666662936)) (node (lf 1384489) (lf 44535523139655) (lf 136905641107641) (lf 126456051843126))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 53332287234073) (lf 3473729)) (node (lf 12282175639) (lf 1414163272303001642) (lf 53332287299617) (lf 3342709)) (node (lf 2214830105) (lf 127008023109831) (lf 9298240007368016167116) (lf 136349911810076)) (node (lf 15637749897) (lf 53331750363153) (lf 139104597410012) (lf 138550948364346)))) (node (node (node (node (lf 1543626759) (lf 123159664394326) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 102157552558725185994768402) (lf 3416479)) (node (lf 44533509398543) (lf 16443220149) (lf 8265118743802991411352) (lf 3473751)) (node (lf 119309428007061) (lf 8389107757) (lf 1876195) (lf 100065222246416)) (node (lf 1384611) (lf 14564270217) (lf 7852548179) (lf 15704342563))) (node (node (node (lf 110511187370119) (lf 15033213024) (lf 110511187370119) (lf 110511187370119)) (lf 26941189349415) (lf 14564368533) (lf 3260709)) (node (lf 3422773267) (lf 100617260679318) (lf 68725718605909) (lf 3309923)) (node (lf 102814874558603) (lf 3825606689) (lf 13282196222757233557544) (lf 100065759117336)) (node (lf 56628003266567) (lf 7315529805) (lf 1135041811574325428) (lf 128654538260526))) (node (node (node (lf 11476770955) (lf 16108011622) (lf 11476770955) (lf 11476770955)) (lf 797232803100295312) (lf 1777753) (lf 3473719)) (node (lf 1237015) (lf 136901614297257) (lf 1135030266232471756) (lf 3244397)) (node (lf 990895282651873428) (lf 1876181) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 3825606697) (lf 12322848423588720623630) (lf 136905573990584) (lf 138550679928886))) (node (node (lf 1171471) (lf 837768498751226002) (lf 136903762043093) (lf 3178821)) (node (lf 12282159251) (lf 103916399648923) (lf 106390194929471083827036192) (lf 3449251)) (node (lf 6509830173) (lf 1035941177416278150) (lf 1974503) (lf 12215148598)) (node (lf 58827026571307) (lf 123709085573265) (lf 1139544861982818492) (lf 1876035)))) (node (node (node (node (lf 9597689991) (lf 128657222615126) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 14228807826) (lf 3547567)) (node (lf 114908697059465) (lf 30239992635415) (lf 51133398278171) (lf 3359067)) (node (lf 972878684850667668) (lf 139100906021045) (lf 1892455) (lf 9664413712)) (node (lf 1482921) (lf 50033081294923) (lf 203417436438578) (lf 16644333688))) (node (node (node (lf 756688309946753158) (lf 16107962464) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360113478899417102) (lf 1761367) (lf 3326247)) (node (lf 12013707411) (lf 3825655833) (lf 53332555767837) (lf 3506535)) (node (lf 1286173) (lf 1441222253529661472) (lf 136905372803273) (lf 10201284632)) (node (lf 96218610196615) (lf 14832738507) (lf 66528306077753) (lf 102266795671606))) (node (node (node (lf 11476885643) (lf 136355146301546) (lf 11476885643) (lf 11476885643)) (lf 3691421747) (lf 53332287348809) (lf 3391803)) (node (lf 47832447000599) (lf 833265998702641304) (lf 6510338135) (lf 3482023)) (node (lf 10403111055) (lf 56630151028807) (lf 68726792478765) (lf 117658213859356)) (node (lf 12416524455) (lf 114912858267791) (lf 70926889558125) (lf 12482986042))) (node (node (lf 9961593089371192508422) (lf 4094107701) (lf 123709622509721) (lf 3342661)) (node (lf 14429642887) (lf 103366643826842) (lf 15101296848) (lf 3391869)) (node (lf 6509830161) (lf 5436416071) (lf 1925327) (lf 13825761358)) (node (lf 58827026554891) (lf 132506252353737) (lf 8658067577) (lf 16643981379))))) (node (node (node (node (node (lf 1204359) (lf 15369617486) (lf 1204359) (lf 1204359)) (lf 102815948431499) (lf 8855378520966094717072) (lf 1056865)) (node (lf 11745222795) (lf 12685058227) (lf 123709622493337) (lf 3440975)) (node (lf 48930482233367) (lf 4094124077) (lf 126459139874978) (lf 3441023)) (node (lf 811043) (lf 14564270279) (lf 1080992568866095278) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 827482) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 7852499029) (lf 3293463)) (node (lf 936845489248256140) (lf 101717107957911) (lf 12765570287955624935450) (lf 3244381)) (node (lf 50029725442067) (lf 139100905906333) (lf 128108608413863) (lf 16107307024)) (node (lf 1026919682631073954) (lf 113263389532298) (lf 8121131061) (lf 113261375242286))) (node (node (node (lf 1812062219) (lf 15704342629) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 12617996332616565440534) (lf 3457327)) (node (lf 14161240211) (lf 8120639541) (lf 139103322218709) (lf 3342697)) (node (lf 85837127663781805736280076) (lf 811075) (lf 1925227) (lf 128653061865496)) (node (lf 127005875298439) (lf 14832738445) (lf 13872528070709319761976) (lf 123157516910646))) (node (node (lf 95118293049483) (lf 3691405331) (lf 66526963769429) (lf 3375425)) (node (lf 10268893331) (lf 33539064487963) (lf 1843297) (lf 3539315)) (node (lf 1228942) (lf 98531217821732469624815622) (lf 139104396091597) (lf 126454307012636)) (node (lf 15637815465) (lf 53331750412361) (lf 14020102025498824769596) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 136353267253326) (lf 1335443) (lf 1335443)) (lf 8633859947400709554314) (lf 5704933395) (lf 3293443)) (node (lf 13892968591) (lf 12416622741) (lf 136904298930329) (lf 3293523)) (node (lf 101715094462601) (lf 68723570860061) (lf 860261) (lf 83572547584016)) (node (lf 1859747) (lf 15638077641) (lf 16175145137) (lf 1876131))) (node (node (node (lf 1122313) (lf 1966170) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 14295916693) (lf 3178789)) (node (lf 1812127763) (lf 101167352135846) (lf 53332555817037) (lf 3514795)) (node (lf 10537361555) (lf 4094107697) (lf 66527500755017) (lf 10200834072)) (node (lf 56628540153895) (lf 6241755211) (lf 139104933028021) (lf 11677769774))) (node (node (node (lf 5033385995) (lf 16644874360) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 118761685926038) (lf 3359031)) (node (lf 117108525703317) (lf 101717107974297) (lf 139103322218653) (lf 3506539)) (node (lf 121506572230797) (lf 1876169) (lf 1630362445917470794) (lf 10469269532)) (node (lf 3288670247) (lf 44535523106831) (lf 136904835801273) (lf 128655075131446))) (node (node (lf 112711552868493) (lf 100617462112403) (lf 66526963769369) (lf 3506497)) (node (lf 14429659287) (lf 1414163272303001626) (lf 106390194929471084095537232) (lf 3252619)) (node (lf 53328528777241) (lf 118211393151111) (lf 8855504637150434525356) (lf 138548935098396)) (node (lf 8560118009301034123400) (lf 123709085573325) (lf 139104597409980) (lf 14362001475)))) (node (node (node (node (lf 2617368583) (lf 14362124374) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 118211795902611) (lf 3449251)) (node (lf 44533509398541) (lf 16443154581) (lf 9150562459341049888920) (lf 3490135)) (node (lf 119309428007049) (lf 8389107741) (lf 1908965) (lf 102264245534736)) (node (lf 1417379) (lf 15638012041) (lf 7852417075) (lf 15704809578))) (node (node (node (lf 92919001391241) (lf 15369764960) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349391) (lf 16443482325) (lf 3309861)) (node (lf 5570453523) (lf 1515577) (lf 68725718605901) (lf 3408231)) (node (lf 12550627475) (lf 1441184869865881632) (lf 136905372803303) (lf 102264782405656)) (node (lf 56628540137479) (lf 5436448781) (lf 2039929) (lf 16107552814))) (node (node (node (lf 10403045515) (lf 136354877866086) (lf 10403045515) (lf 10403045515)) (lf 1080961229026328744) (lf 53332287348821) (lf 3506487)) (node (lf 30238247673875) (lf 136901614297241) (lf 1008927826794610844) (lf 3309933)) (node (lf 990895282651873420) (lf 125358554317000) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 136904768684216) (lf 12482797626))) (node (node (lf 43433863553039) (lf 1482805) (lf 119311441764505) (lf 3195205)) (node (lf 14429642899) (lf 103916399583387) (lf 123709890961617) (lf 3187075)) (node (lf 2214797329) (lf 1035945575462789254) (lf 1974479) (lf 12482723875)) (node (lf 58827831877675) (lf 132506252353741) (lf 1139544861982818492) (lf 15435874371)))) (node (node (node (node (lf 11208302727) (lf 16107880534) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 1744981) (lf 3383707)) (node (lf 114910844559501) (lf 1396146674501828646) (lf 51133398212635) (lf 3391835)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 1612345848116297798) (lf 123154966773776)) (node (lf 1876137) (lf 58829979639883) (lf 203416228479026) (lf 16912769148))) (node (node (node (lf 900803498022609030) (lf 136354475212896) (lf 900803498022609030) (lf 900803498022609030)) (lf 1360113478899384334) (lf 48934106587159) (lf 3244331)) (node (lf 10403111059) (lf 8120639543) (lf 68725987057741) (lf 3539303)) (node (lf 33537319477275) (lf 1441222253261226016) (lf 136905372803241) (lf 123155503644696)) (node (lf 100616656707719) (lf 14832771277) (lf 66528305946681) (lf 12214362166))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 3959857203) (lf 66526963769431) (lf 3506491)) (node (lf 47832446984211) (lf 1116994424628740264) (lf 6510338127) (lf 3391859)) (node (lf 10335993998) (lf 56630687948871) (lf 13429788191944442740780) (lf 10469720092)) (node (lf 11342766217) (lf 936862535504150670) (lf 70926889492573) (lf 123157785346106))) (node (node (lf 9731956875) (lf 3825639445) (lf 136903762043081) (lf 3162439)) (node (lf 14429905047) (lf 103366643761306) (lf 15101264080) (lf 3416479)) (node (lf 1335331) (lf 7047028807) (lf 1925295) (lf 14362001443)) (node (lf 58827831861259) (lf 123709085524113) (lf 8658067553) (lf 117661569302606))))) (node (node (node (node (node (lf 1335431) (lf 126457662455886) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 1728595) (lf 3162371)) (node (lf 13892706443) (lf 12148170901) (lf 136903762026649) (lf 3457359)) (node (lf 48932092846103) (lf 4094124061) (lf 128658163130530) (lf 3473791)) (node (lf 1368227) (lf 15638012103) (lf 16175177937) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 1876058) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 14564368595) (lf 3522841)) (node (lf 936845489248256136) (lf 101717107859607) (lf 12765570287405265141786) (lf 3318163)) (node (lf 50031738724379) (lf 851282596235411612) (lf 15503777959) (lf 136349106503696)) (node (lf 1368103) (lf 128656552321162) (lf 68727597867093) (lf 117659421818926))) (node (node (node (lf 2885804043) (lf 15705350250) (lf 2885804043) (lf 2885804043)) (lf 3288719405) (lf 119311441649815) (lf 3506479)) (node (lf 14161436819) (lf 3825541145) (lf 123709890928797) (lf 3391851)) (node (lf 86322065875085) (lf 11953940565911115726914) (lf 59930565173323) (lf 16107372568)) (node (lf 6715398561535624495238) (lf 8707854109071898132620) (lf 136905641238745) (lf 12214640694))) (node (node (lf 112710479093899) (lf 3959840787) (lf 53332287332377) (lf 3408193)) (node (lf 100615582834835) (lf 33539064422427) (lf 53332555800657) (lf 3277173)) (node (lf 10335993998) (lf 127008023060679) (lf 139104396091565) (lf 128653330300956)) (node (lf 12416524425) (lf 44535523123217) (lf 14020102025498287898684) (lf 16107651130)))) (node (node (node (node (lf 89070240874630) (lf 138552290541646) (lf 89070240874630) (lf 89070240874630)) (lf 8633913991695749628042) (lf 6107619411) (lf 3326211)) (node (lf 7600842263877932630150) (lf 16443187381) (lf 136903761928345) (lf 3408215)) (node (lf 119307280507017) (lf 4094074909) (lf 893029) (lf 85771570872336)) (node (lf 368681) (lf 14027399305) (lf 132506789224625) (lf 15435874339))) (node (node (node (lf 84122371432583) (lf 16643981402) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488486540) (lf 14832836821) (lf 3195173)) (node (lf 3422740499) (lf 101167352135830) (lf 68725987057755) (lf 3539297)) (node (lf 10537361547) (lf 4094107681) (lf 66527500754985) (lf 10939990040)) (node (lf 30239724199943) (lf 7315497035) (lf 1135043461982748852) (lf 15369355310))) (node (node (node (lf 9597722763) (lf 16913309820) (lf 9597722763) (lf 9597722763)) (lf 132503030833297) (lf 118761685827734) (lf 3408183)) (node (lf 954862087250813074) (lf 136901614297269) (lf 139103053717661) (lf 3539307)) (node (lf 846763051944411276) (lf 1745101) (lf 1630362445917470762) (lf 10940022812)) (node (lf 3825541159) (lf 43435743043599) (lf 136905574121688) (lf 16107618358))) (node (node (lf 918828891648401546) (lf 102816619585683) (lf 103972048137830297449857048) (lf 3522881)) (node (lf 100615582834823) (lf 1414163272302936090) (lf 106390194929471084095537184) (lf 3375481)) (node (lf 2214830097) (lf 127008023044231) (lf 9298240007367613317292) (lf 11677319203)) (node (lf 1400875) (lf 123709085573321) (lf 139104597278908) (lf 737347)))) (node (node (node (node (lf 4764852231) (lf 15369683030) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 14363033811) (lf 3482023)) (node (lf 82209907429036952849072136) (lf 1499191) (lf 9150593986187708924056) (lf 3539287)) (node (lf 828746454143238280) (lf 95509714816837451367415836) (lf 1941733) (lf 113259361976336)) (node (lf 1482915) (lf 8560262142083443769480) (lf 203417436569682) (lf 1966115))) (node (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 25841409253391) (lf 14832803989) (lf 3326245)) (node (lf 10134659219) (lf 3825655861) (lf 68725718605853) (lf 3424615)) (node (lf 12550627467) (lf 1441222253529727024) (lf 136904835915977) (lf 113259898847256)) (node (lf 88859811120682653817520134) (lf 7315628109) (lf 70926621122665) (lf 136351119769646))) (node (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 66526426882133) (lf 3522871)) (node (lf 47830433718291) (lf 136901614280857) (lf 1135028616360984732) (lf 3342701)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1941613) (lf 10469531676)) (node (lf 7046897705) (lf 12322848423038629232654) (lf 1121530463204868280) (lf 113262180548666))) (node (node (lf 43433863536651) (lf 4094074931) (lf 123709622509769) (lf 3227973)) (node (lf 118209782145171) (lf 846779546229620890) (lf 123709823844560) (lf 3219847)) (node (lf 53328528744465) (lf 1035945575865442438) (lf 1974447) (lf 12483584058)) (node (lf 32438747488267) (lf 123709085556881) (lf 1056863) (lf 15704342595)))) (node (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 7852433491) (lf 3211535)) (node (lf 792713258540826760) (lf 1396146674501828630) (lf 50033349713947) (lf 3440987)) (node (lf 972878684850667656) (lf 139100906021037) (lf 1612345848116297766) (lf 15369109520)) (node (lf 1482925) (lf 50033081278475) (lf 2007157) (lf 100067235512366))) (node (node (node (lf 900812294115631238) (lf 138553498501216) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360112928808026126) (lf 12617996333166656897094) (lf 3309867)) (node (lf 12013723795) (lf 66524279136297) (lf 53332555702301) (lf 3211625)) (node (lf 51129505521691) (lf 581699) (lf 136904835670185) (lf 10201374744)) (node (lf 127005875314855) (lf 15906513101) (lf 13872528070710125199448) (lf 113261912113206))) (node (node (node (lf 86321394720907) (lf 16644964472) (lf 86321394720907) (lf 86321394720907)) (lf 3557187603) (lf 53332287348761) (lf 3522875)) (node (lf 47832446984199) (lf 1116994424494424216) (lf 6376087639) (lf 3424627)) (node (lf 10335993998) (lf 47834057990151) (lf 139104396091627) (lf 123155772080156)) (node (lf 15637749927) (lf 1712209) (lf 68727329366109) (lf 12483076154))) (node (node (lf 9731956871) (lf 7852204085) (lf 119311441666201) (lf 3211591)) (node (lf 118209782145159) (lf 102816283967642) (lf 123709823844560) (lf 3359103)) (node (lf 319523) (lf 5973352521) (lf 1892559) (lf 14362632278)) (node (lf 90067113590792198824411146) (lf 132505178546321) (lf 1056893) (lf 13825163342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219619f83450a39 0x219e0bf81850a3d 0x1992434c38b06a9 0x11b43a3486b8e02) (w 0x19ba436c85f1076 0x48c17d466f8c36 0x1bc637986f090df 0x11fc1aa46698cd2)) (q (w 0x21ce380864090e3 0x187630e86ff0bf1 0x1aa443ac7010dfd 0x21e627988778bf2) (w 0x1ae232cc7010cb1 0x21f6291887b8c2e 0x190243ac8750ddd 0xad4157464190d6))) (q (q (w 0x22060d8823890ff 0x220e41684b10ed1 0x1da2442c7090bf1 0x136c4084887860e) (w 0x137c411488989b2 0x8ea444c8891026 0x3f40b3488b83f2 0x223e15e829c911b)) (q (w 0x102448c309066d 0xe2c2274893803a 0xc0443748958706 0x88411185ec90df) (w 0x226624085d4912f 0x13f244dc48b09f9 0x3b40b0489d87e2 0x22860768164913f)))) (q (q (q (w 0x58407580ed0f81 0x229604681629147 0x214453c77f001d 0x1e7c04687be9153) (w 0x1aae35686aa9157 0x1b6c34348ad8cda 0x22be1fd84fc8d0f 0x191c344c6ad0d11)) (q (w 0x185630a86508c8f 0x194637d86fd0ccd 0x1aa4333c7010d35 0x186630c865c8d37) (w 0x1a8a32dc6fd0cb5 0x18143ee46198c32 0x22ce2ff883e9163 0x3a45ac6051045))) (q (q (w 0x227c44447838f06 0x199e33386f8916f 0x3a45cc79d001d 0x1ddc00747878f0e) (w 0x22ee096812f0eef 0x18dc1a386110cf5 0x13141f78354917b 0x13e445fc4fd0992)) (q (w 0x1c1638285f89183 0x1324461c3ed09f5 0x2304245848506aa 0x13242628354918b) (w 0x21c623a8870918f 0x23263d4808d0ffd 0x232e27084e31021 0x23363c180870ffd))))) (q (q (q (q (w 0x8f4467c6170c89 0x21c400466b8cd6 0xfb41aa48d18f0e 0xd543c6800e91a7) (w 0x1936380864c8f1b 0x1992334c6690b85 0x17aa46ac2a10c9a 0x1a4246bc5170a32)) (q (w 0x1dcc00746918de6 0x191436d870691b3 0x236e11e86458bf2 0x1a12324c61b0c91) (w 0xaf440f48dd8d22 0x70c15948df8f82 0x238e37e86fa91c3 0x4dc472c08702c5))) (q (q (w 0x1dcc3df800f11cf 0x205c3bf81a48ee7 0x23a633983468eff 0x23ae28b85190bd9) (w 0x1e76427879d0349 0x18460c886110c6d 0x18de1a3827d0cf6 0x23b630986dd0b35)) (q (w 0x582477c08502c5 0x23ce09a88f181ca 0xaca47ac8ad0675 0x1e0a47bc1870316) (w 0x59a47cc137026a 0x23f609b88fb810a 0x193a47fc08d02cd 0x98c17649018cb6)))) (q (q (q (w 0x2416335833a9207 0x1a0635487010d01 0x1a72380c3fb118d 0x241e347869d8dfa) (w 0x231c1aa83f509ed 0x174c2ea85ab0a76 0x242e301881e9213 0x1f243e987010f9d)) (q (w 0x207429a88188e03 0x1814301883c921b 0x24462078828921f 0x244e18483070ed9) (w 0x17e419d886b0dfd 0x1d92435c3150dff 0x217248ac7e3060e 0x3a48bc767062a))) (q (q (w 0x52406848f791ee 0x3a48cc0b9086e 0x140441c477b8ef6 0x247614380d09237) (w 0x72248fc4150899 0x1ab438441c9830e 0x145428c85d08e13 0x248e13782ae9243)) (q (w 0x11743db492581ce 0x12dc41149278f4e 0xcf2494c75f107e 0x19ac19e492b8496) (w 0x1b7a335c5f70496 0x16842f2492d8de6 0x24c60028138925f 0x1c6a129c1e104a5)))))) (q (q (q (q (q (w 0x232404181b10cd6 0x1cc26e84d90ffe 0x179432883388cd7 0x1f0c0d888288ca3) (w 0x233626c88cc9193 0x1712499c12d02c1 0x13643ff49358dde 0x1384411493789ba)) (q (w 0x1bd430349399002 0x644000862d1277 0x24fe0f981fb127b 0x1b724a0c4d90fb5) (w 0x7e411f49438dfa 0x1b7437e86b4928b 0x182430380008d6b 0x18262d0859a8c0f))) (q (q (w 0x154a4a3c26305d5 0x1bf432149498a02 0x2536131829e9297 0x253e15d82bd0e91) (w 0x25463f481f90f6d 0x24e24a9c2bd0f3d 0x186c32f4937926e 0x197e07d81648c37)) (q (w 0x148a49cc0d302cd 0x144c28249558362 0x22c0b24505831a 0x185e30b865292af) (w 0x17ba4acc2bd0679 0x25762cf895b8602 0x16c24afc05702c5 0x252c36e49618862)))) (q (q (q (w 0x12a42cf85ee8dbb 0x240648082ea9297 0x17aa365c6db0d95 0x16c236dc5f10526) (w 0x185c35c49638512 0x17ac14985b08c2f 0x1bf436346b98be2 0x1b224b3c64f12cb)) (q (w 0x153436fc6df0de6 0x186c17549698b2e 0x20dc26c882892d7 0x25be07a816092db) (w 0xf2404588cd11a1 0x25043ee48cd926e 0x1b1c4a448d1826a 0x10d42f846138c26))) (q (q (w 0x25062d0880e8d8f 0x1c924a4c3f109ed 0x25ce3da89718496 0x11344bac38506e5) (w 0x1bcc35b497788a2 0x1bce07e81608d6f 0x25e60e481db055d 0x11424bdc05b02c5)) (q (w 0xd524bec0270056 0x10a427c497f885e 0x260e21883549303 0x2616218839306a9) (w 0xd521d3c05d074d 0xd524c3c47108ee 0x261c27e49898912 0x15542bc85049317))))) (q (q (q (q (w 0x263e4c3844e931b 0x173c2ea828f0b65 0x264e06181609323 0x118c2e149958566) (w 0xf6c0b249978b42 0x26660f082da87b7 0x266e29086170541 0x17524cec59f0b9d)) (q (w 0x10a420d499f8a56 0x174c0f485409343 0x10d427c41e98b9e 0xfbc46949a38b9e) (w 0xfcc04183dc91a7 0x1e0c26f88a6934b 0x26a60ed81c8934f 0x30c4bcc9790565))) (q (q (w 0x26b607981611357 0x209a397c72f001d 0x19ca4d7c80509c2 0x19ce1a380011276) (w 0x24ee40684e1105d 0x3a4d8c9810899 0x31420d41938326 0x1e0c270877a9367)) (q (w 0x26de1fd8354936b 0x26e62e785191321 0x1efa4ddc07d02c5 0x1cea4dec7c309c2) (w 0x106a4dfc73709c2 0x270e22789c1884e 0x271e01289c588a2 0x272600280fb02ca)))) (q (q (q (w 0x272e27e83bd09f1 0x27361a4834f092a 0x232c3ff84df0ff9 0x273e15a82ac9197) (w 0x58c4e8c0bd02c9 0x22f645e819093a7 0x275627d838b09f1 0xd544ebc4310bd5)) (q (w 0x1ea24ecc3f50b0e 0x20b24edc7a709be 0xdc24eec81d09be 0x23d42774371870a) (w 0x11441c2844c91eb 0x9b613682ae93bf 0x170a4f0c3f709f5 0x168443ac5f910ea))) (q (q (w 0x279643b84ee93c7 0x12844f3c69d0e05 0xe7c33949e98bf2 0x11e4226439b8736) (w 0x17fc18a8338873f 0x180c334833893d7 0x154c174859c8cd3 0x7c1c4804093db)) (q (w 0x122c242835493df 0x2626241898893e3 0xbe24dbc3f5136d 0x1024f9c2890526) (w 0x27d605480a50036 0x12924fbc36b08a1 0x1a6c27749f9895e 0x1ab4371469b8946))))))) (q (q (q (q (q (q (w 0x5924fdc6a30b2e 0x1f40ae49fd8106 0x28061f284f293ff 0x1c262fc87090d29) (w 0x2792501c7030bf1 0xc843a84a058982 0x281e25784b10f72 0x1c0a504c4af13c9)) (q (w 0x1bee2fc86fb0dfa 0x19ec1a346fd8bc2 0x1c0e08d87308cf7 0x1a52505c0f10e61) (w 0xf7c1e846958d5a 0x283e30d870a941b 0x195a508c5f905e2 0xa7c38586578ce2))) (q (q (w 0xa42264a138bf2 0xc341764a158892 0x28661ef84fa942f 0x286e50a83730891) (w 0x13da50ec47903d1 0x9c0e44a1f88f2 0xd1a510c2ad055e 0x14d42e746778cee)) (q (w 0x289621585ce9447 0x125a0efc1df0a81 0x125e224845101e2 0x14ca33cc679068d) (w 0x74628e852303a2 0x1a8a513c4791435 0x283c2fc46a38d5a 0xb2c5054a0f85da)))) (q (q (q (w 0x17ac3dc495392a6 0x128a505c4a9095e 0x13f24f3c5f913ce 0x28ae27d8a29885e) (w 0x1122516c35d07a1 0x1540b24a2f86d6 0xf52519c1611463 0x7744494a3586ae)) (q (w 0x2ee05d891c83bb 0x71a139c18b04e5 0x14642d841c7830e 0x16ce28c85b28b63) (w 0x9c2283c18d0a0d 0x62410642718316 0x16be28c85ae841b 0x15b2107c189041d))) (q (q (w 0x14542a0456d8a2e 0x15be28b856e8a83 0x150a2b5c5170ad5 0x14644c245438a2a) (w 0x247628c89609127 0x8024b0c51912c5 0x143429842018302 0xd9619f83648a63)) (q (w 0x16a2299c50d0a65 0x60c13445a98a22 0x1576287855c84d3 0x7fa209c3430825) (w 0x5fc0db41ff8302 0xd8e19f8362836f 0x27e2281c1850a05 0x60449f496389b2))))) (q (q (q (q (w 0xd061a0839a927f 0x23d21cdc4f513b1 0x136450448f58c0a 0x1a6e26c869a930b) (w 0x21aa484c9211211 0x1834000486b8bfe 0x183e30780008c1b 0x642000c60b0001)) (q (w 0x18bc0c8460b8c5a 0x18be31881908c5b 0x642318c6330321 0x19d41a341918c6a) (w 0x18ce38585f8868f 0x18aa2fcc7070bf1 0x19c4310462b8d5a 0x189e33886268c43))) (q (q (w 0x19f231ac6f50d61 0x1bd431146718dea 0x18e637a86388c47 0x18b2000c6f70001) (w 0x1bdc1a3462d8dee 0x19d637686c0868f 0x19da317c6ed0c5d 0x1b6431846778dda)) (q (w 0x189635386248c63 0x183233ec6a70d19 0x1a9c33c460d8d4e 0x18ee331863a8cf3) (w 0x183a325c6630c95 0x61c007460f8cc6 0x65e0cb800e830f 0x3a0c6c18d001d)))) (q (q (q (w 0x624007417d82fa 0x62e0c5800e8313 0x3a0cac195001d 0x1e4400746638f16) (w 0x1a9e3cc800e8d1b 0x3a356c74f001d 0x1e5400746b18f36 0x3e388800e8d83)) (q (w 0x692003c0070349 0x340d2400b8016 0x142c1a28502801b 0x140e2898506834b) (w 0x2242283c42b12c1 0xfec1cd45138bfe 0xfee2fe89848737 0x1a0a36cc39d1459))) (q (q (w 0x1b643d246ed8d3a 0x285a37ac3df07e2 0x8c15946f7824e 0x2c003818a8e0f) (w 0x1c4618383388e17 0x22f23a7c3f50f69 0x8323c5c52d0a5e 0x26a4159405b80b6)) (q (w 0x1406089788f23 0xbec110820c8f2b 0x24062822185fe 0x1e6e30e86648f33) (w 0x21be2f2886f0945 0x187450186f90d3a 0x258646e83d69123 0x58a4c2c907094d)))))) (q (q (q (q (q (w 0xbea4ecc0730246 0xc4c30849f98262 0xd7c1ac86729413 0x58c0278150942f) (w 0x1e6c19e4a2d825e 0x2dc14880ce946f 0x28e60b0815102aa 0x83251dc4cb13c1)) (q (w 0x7543084a3d80ae 0x2906332833a947f 0x21fa49cc1231271 0x764156487f84ae) (w 0x165c49686849487 0x1ecc28086f5148b 0x286c3d3840f0ae2 0xfc43d284e10f62))) (q (q (w 0x29262088340948f 0x1684214842f148d 0x1edc3da84c50f72 0x291e3d783550f52) (w 0x28a63d78a2906a9 0x28a2333c6670945 0x1bec2f24a29948e 0x292e2b987b4948f)) (q (w 0x4d41384a299452 0x1aea526c2fd05f2 0xd7428e84a10d46 0x1e942808a4f873a) (w 0x103c2b885750f66 0x289e2ba8a2694a3 0x173c2958a510f4e 0x1ec43d484290952)))) (q (q (q (w 0x10d421787b51446 0x294651487af06aa 0x276a529c79b0671 0x1ed45118a51144e) (w 0x10d4214842f1452 0x1792513c7af06aa 0x199e18681270cce 0x12842cb85470bc1)) (q (w 0x1654251454791c6 0x166a514c5e50dee 0x280c448894304ae 0x254c16587029123) (w 0x289c27c4703856a 0x294616589e292a7 0xd0252ac0d302c9 0x29661af8a5786b2))) (q (q (w 0x2912361c6790d85 0x1ee437a85010b42 0x15cc1cd87b30f62 0x103c3d784fb0ae2) (w 0xd544a984710f4e 0x1ed43db8a270f5e 0x18b435f85308deb 0x153436586928c5b)) (q (w 0xe741ae8501087e 0x1fc0b24a5b881e 0x1bd637a87a894bb 0x276a52fc0f902c9) (w 0xd5437a84f908e2 0x199a37aca270f5e 0x35c1a04667896e 0x289e0398a5493b7))))) (q (q (q (q (w 0x48c52ac0d302c1 0x254a531c44114c3 0x1ebc1aa86f50906 0x254e2c58a248deb) (w 0x1bfa512c4070899 0x49c5144a658612 0x272c37a4a29896e 0x1e56063879494cf)) (q (w 0xbea534c2930b61 0x170a535c12304ae 0x24b434f4a6d8596 0x27ee4fd84a094df) (w 0x168433388910f41 0x199e26587510952 0x1e9c23d8a510e61 0x199e2298667081e))) (q (q (w 0x199c27d874f0de9 0x27a2333c7b70dea 0x29a42f8474f873a 0xefc27d48918bd6) (w 0x1ebc35c86f50992 0x1ee437a84c9069e 0x199e53387a90cce 0x154c2a682170ab9)) (q (w 0x29460b988f493d3 0x281e2548a070be1 0x1ec21b2c01706c9 0x15342808a678ae6) (w 0x157c3d9839d0aae 0x16fc0eb853094d3 0x1bc4280859310ea 0x1afc36989e90e0a)))) (q (q (q (w 0x1d3c20583470cee 0x14c65018965073a 0x1ecc1ce85010a99 0xce22c9c5570abe) (w 0x17c421c83010e06 0x12a43db8a0b1122 0x1c0e076844c8d7f 0x13441aa49e9880e)) (q (w 0x1cc0af4a0b899e 0x27a43a74a718246 0x29ce30886d693d3 0x22444ebc42f13ad) (w 0x29de4f684a694eb 0xf4c1e8867f06c9 0xd1e23484e7068e 0x14c21b2ca63094d))) (q (q (w 0x14c627683e507c2 0x112233fc1790671 0x30420d4a63880e 0x1ed2060c44f0892) (w 0x27a43d98a798ae2 0x114c493846d0e62 0x156c0c849e98f6e 0x17842f2827b03ae)) (q (w 0x16844f186790b7e 0x1ecc3a785310816 0x13b41f283e10ae2 0x1aac37888e313d2) (w 0x1eb444287051406 0x1ed43db876f0f46 0x1ecc1ce83468a63 0x1e8c3d6855f0b26)))))))) (q (q (q (q (q (q (q (w 0x12bc3dc84ab095a 0x1afc3dc434788ba 0x13a44938453095e 0x1a243378965068e) (w 0x1edc44286331406 0x1ee21a3c7b50a62 0x10ac50d455b94d2 0x1ae42f5834b13ae)) (q (w 0xf243d7855b0ae6 0xd74533455b8f72 0x156c3d3840f087e 0x2214501869512ca) (w 0x1ed429884af0952 0x1a942614347868e 0xd1c3d444c38cee 0xedc1d6854c868f))) (q (q (w 0x14c633a86d2876f 0x13ba2adc6110d89 0x8322c9c339115a 0x29422f0c2ff063e) (w 0xdbc2274675860e 0x1afe14282708d4b 0x249e17f88ad85fa 0xaba4f4c6650679)) (q (w 0x199c3d54a518186 0x26dc27d4a67868e 0x1eac4ea8a6694d3 0xb942f24a7b868e) (w 0x1a74471859b0946 0x12a43828a03125a 0x1e9c3d4840f14f6 0x1e843db87b90b42)))) (q (q (q (w 0x29ee1ae843e85cb 0x21ba3ccc0c70f31 0x166c12b89d50952 0x1eac53387a9081e) (w 0x24b417287a7068e 0x280c471869d0e0a 0xb963db87b90b42 0x21be534847109f1)) (q (w 0x29f61a583830181 0x29fe1a583670181 0x166a540ca7d09f9 0x2a1612b8a83880e) (w 0x299c540c4771501 0xb961a387ab05ca 0xd02333c9d50ccd 0x111422b8a6786be))) (q (q (w 0x4940b080d30882 0x1a7425184a10246 0x103c3828a030d22 0xde43db876f0f5a) (w 0x115c54087a688af 0x231c26687510f52 0xb943d786670952 0x342172c3470f56)) (q (w 0x2de08f8121016e 0xd1e43a895d0671 0x80222bc2b50671 0x1a92100c62f0c7a) (w 0x21dc278462f81f6 0x199e1b4844e8c7b 0x17aa352c07302c5 0xa0c13947518aca))))) (q (q (q (q (w 0x71443bc2b30562 0x113a540c0f912bb 0x28d21b3c36708fa 0x28d60b3844f00e6) (w 0xd52543c2b50ba1 0xd52544c47d08e6 0x2642243c48f090e 0x14d4511848f886a)) (q (w 0x10bc1de88689517 0xd2c29d899090d3 0x2a3e1848338951b 0x71a548c3090675) (w 0x14a401381db054e 0xc7c2f841c7889e 0xc6c2f742a78ac6 0xe344c84a938b5a))) (q (q (w 0x24b42cb4a958696 0x2a662808a978e0a 0x3dc54dc26f0565 0x2a7e16985d4953b) (w 0x7842ea4aa18a72 0xd2c1a786f49547 0x15040cd85b28deb 0x12c2ac8672954b)) (q (w 0x154c2a6836106b6 0x14d43d885010a3a 0x1adc4b289630f6a 0x280c20584110d46) (w 0x1eb43a788850e0a 0xe74172876f0f46 0x14ac3d484af0f66 0x2a9e2b98a1a92c7)))) (q (q (q (w 0x1e9c4c8834b0f6a 0x1ebc3a78407081e 0x12bc3d982e50792 0x1eac3dc89630f52) (w 0x14d43da496394f2 0x183a555c2e51553 0x1e8453b81fd0822 0x12b42558a070cf6)) (q (w 0x154c3b787a30f5a 0x1d3a307c54d0aae 0xd6c3d3860f14c6 0x14741ab835d06c2) (w 0x259455587b10a02 0x280c35186b7125a 0x1ecc1ce88850e0a 0x258c3d587a914f2))) (q (q (w 0x19fc398476f8a56 0xb8c131879f05aa 0x17542cf82b50b32 0x155c50387a10b9e) (w 0x1ec4280854d0aa6 0x199449689651496 0xe7430e87051406 0x1eac3d48a790f66)) (q (w 0x258e3b782e512c6 0x95c17482ff0f41 0x7bc2e7859f0b32 0x259425285530246) (w 0x1c1450186a3125a 0x292c3d88501110a 0xe74172876f12c6 0xba63d48a790f66)))))) (q (q (q (q (q (w 0xb943d78aa91321 0x1e9a3b7c2e90dea 0x1e861ab835d0182 0x1e8428e852b1371) (w 0x1ec428087050d6e 0xb9453c87b30ede 0x13e23b7c2e90dea 0x1ebc3b78963918e)) (q (w 0x281e172853705d2 0x1d3c531c4a909f1 0x1ecc3d482e9081e 0x283450f4a7794f2) (w 0x29fc0e388c706ae 0x22143448a770f4e 0x1ecc1ce85030f5e 0x17543b787a914f2))) (q (q (w 0x71e17282e9140e 0x85c0e885310ab9 0x15342a983810766 0x1adc4b283d10a3a) (w 0x22143828a030d12 0x71c3d885010f42 0xba437a876f0bb2 0x1eb453c87b3073a)) (q (w 0x71e3d482e50b6a 0x5820e8c40b1491 0x5e427742e98246 0x1bd62078a7a8a63) (w 0x1cc43d5817907f5 0x1a5437a87a70902 0x71c1728453110a 0x1dbe3d48a4b0f62)))) (q (q (q (w 0x187435485310f55 0x1bd43d384810e62 0x292c3d888850d2a 0xb940e387a908a6) (w 0xd841ad860e8a63 0x183a3d0c501073a 0xf5c29183e5002a 0x1ee429887a107a2)) (q (w 0x1ecc1ce85010ede 0x1adc496896514f2 0x1c1450186890d46 0x1eac52587b1110a) (w 0x1c2437a45318f52 0x183c2bc87b08c1f 0x114c29884790f4e 0x1dbe17287a9038e))) (q (q (w 0x221434a86a306c9 0x103c3b787b3073a 0x114c29884790f4e 0x71e17287a9038e) (w 0x17ba172c24f0b21 0x159c2f64365845a 0x1dbe1868a288a63 0x24ca3d0c08302c5)) (q (w 0x15d43da47ad81ea 0x71e0e387a5140f 0x28361a585ab03d1 0x722514c42b06a9) (w 0x16a2524c53d0a6a 0x9e62cb859d04f2 0x173a525c5630bd9 0x175a53bc5e9071a))))) (q (q (q (q (w 0x641b14a798b3e 0x22421b1c441087e 0x135253dc3550ac2 0x6b428f4aa98696) (w 0xeec4bf41ad8a5e 0xd241a784908a5f 0x17602e81628923 0x154a555c6790dd1)) (q (w 0x2f44fb41fd83fa 0x1a5437149f7818a 0xd3c2b288908dc7 0x14e416c85d4955b) (w 0x9e65558278955f 0x1102555c34f0ad9 0x4b40af4ab1881e 0x2ad6207843e9567))) (q (q (w 0xbba55bc0f302c1 0x231c27d4ab98c32 0x29ea55ec4891577 0x95c1564a7b918e) (w 0x9a4325867a957f 0x192e2d685d284d3 0x1eaa560c43506a9 0x120c4d14ac38c0a)) (q (w 0x2af655e84fc9347 0x131427c4ac58f5e 0x1b32563c7af136e 0x17744fd4ac98d12) (w 0x103c52d85010bb6 0x1edc22984790f4e 0x1ecc27e839d0bf6 0x1ed42b985710f62)))) (q (q (q (w 0x2b143dc45db838e 0x16dc4fd45dd8bb6 0xe74280840f149e 0x12a446384770f4e) (w 0x15c43d887b309f6 0x17743db87b50ae6 0x2b0c2ed87b90f5e 0x13f43d487a5038e)) (q (w 0x268a2dbc1c71586 0x1ed43db89b70b16 0x176e0e387af0bf6 0x1ed22eec61b05dd) (w 0x176c3dc87af0736 0x1ee456387b48f5f 0x2b0c2db87af0bb6 0x230a0e3ca07038e))) (q (q (w 0x16de2448989118e 0x16ca2edc3ed1311 0x3cc13947af8862 0x5923dac2ad0562) (w 0x49c25147b981d6 0x1f4c19087529187 0xbf24d1c4af0962 0x108c31b4a078412)) (q (w 0x50c0e9821b076a 0x4b446c421b828a 0x108e23d844e876b 0x1f4231bc40f0d35) (w 0x1e6c2894ac38596 0xed609783b48f37 0x1f0a562c20b05fd 0xb2c2c94ac7873a))))))) (q (q (q (q (q (q (w 0xc4419c459388da 0x9243054acb858a 0x131c1aa4acd848e 0xecc2ae4acf8996) (w 0x19d6258867495a3 0x2b4e18182c30671 0x2b5612382490321 0x2b5e17e828505fd)) (q (w 0x290630e83071481 0x1f24006800b11b1 0x2b6e1f4871295b3 0x17ba56cc00715b1) (w 0x4c40b14add850a 0xd744b086f495bf 0x103c4c286f492c3 0x129c483843e930b))) (q (q (w 0x4dc09a88d895c3 0x2b663e48ad895c7 0x27ba572c3f309f5 0x27be05080a503c6) (w 0x2b9e0aa80b902b1 0x2a40f5839513e9 0xbf406182f893eb 0x22ac0408ada95d3)) (q (w 0x123c2e748ab8f3e 0x264455281e8891f 0x1ad635a85969323 0x62a552c28904e1) (w 0x148a56dc0bf0042 0x8ea30bc2a10c2e 0xa141954aeb8c92 0xaa417f4285844a)))) (q (q (q (w 0x222407d878695db 0x5940b188d1026e 0x2fc0c54aef8fba 0xaec46a833895e3) (w 0x24f246ac5f7060e 0x160c49b4af3842a 0x2bde104892695eb 0x2be607d80f50f05)) (q (w 0xa7257dc57f126d 0x4bc3c14afd84c6 0x3b4381815f018a 0x1c6c39d875d0106) (w 0x2bfe0bd817902e6 0x1134580c0c51199 0x3b445b848102ca 0xaec15e873b105e))) (q (q (w 0x23543ae48b79112 0x23e439d812f0fb6 0x58c06980ed15f2 0x27f2335c66b02ca) (w 0x5ec57f871b088e 0x1cea1b6c36d0cd6 0x3b43358aff82f2 0x2c04228466b81f6)) (q (w 0xdb4335816502c2 0x222449b81b1116e 0x25b457a87a91046 0x22c4d5436d95f6) (w 0x3f40b28161119a 0x2bec444893715ea 0x22de0fc82388cd7 0xdb6335836d0f85))))) (q (q (q (q (w 0x6c43af816b11a9 0x1e1c39e87c5025e 0x34c07d80ed01fa 0x23340b2816315de) (w 0xdb426c87ab1112 0x19ae57d896d15ea 0x69c0d882b30f89 0xcec3328873047a)) (q (w 0x1d7c125816f060e 0x234409680c30e3a 0x5940b080730106 0x2bec4b6866b01ea) (w 0x1eac44489370bee 0xdb657a836d09b2 0x1cba2fbc3c30add 0xaba335c73901ea))) (q (q (w 0x7240cd81db04e6 0x6ac49e41db90ee 0xf0c26a41ab8366 0x166a26ac5ef0bda) (w 0x248442647ab84c6 0x2226324823890e7 0x8e2466c57f1085 0x142c49e46418c82)) (q (w 0x1d411e48d1868a 0x1134012897491ab 0x8c43b493788a2 0x2a424b6c1db127b) (w 0x3cc45349758496 0x178417d4aef81f2 0xc00481008bc3 0x29b62318a6c95eb)))) (q (q (q (w 0x8e417581a7157d 0x2bc255fc6490c36 0x2bee15882ad01f2 0xbaa580c1b1106d) (w 0x234a185c2590616 0x2c0e27c84fd098e 0x232c582c57513b9 0x2e605c8160960f)) (q (w 0xaba584c52f09f5 0x17c24c9c0f31326 0x16dc46045698ad2 0x3e407989a68b6f) (w 0x2c2e2d08830934f 0x173a586c5011055 0xe141ba4b0f8a56 0x2c46097816286eb))) (q (q (w 0xf52589c5010b31 0x2c043e24b1586ba 0x2c5e09881609603 0xf5a58cc1e10ba1) (w 0x2c6e405885306ba 0xc244b5c96b0c65 0x7fc306863e963b 0x3447987e083ff)) (q (w 0x2c00387768c7f 0x1c3c14b1f8fc2 0x2240b24b218016 0xf4a592c0e91647) (w 0x12c43e14b278dda 0x2c7e0068b1e9653 0x622595c27105ed 0x4dc17e4b2d8412)))))) (q (q (q (q (q (w 0x17b421a85b0965f 0x3ac0b04b318be2 0x2cd60618ab69667 0x293259bc28b05f1) (w 0x1b1c2d84b39863e 0x14a42bc85028d8f 0xdcc1a5841a9677 0xa0c59b4b3d889e)) (q (w 0x16be36385ae8507 0x1db2363c3e91015 0x1e1a59bc4af0962 0x2cfe3ee8137026a) (w 0x5925a0c1c110ed 0x270459e4b4381fa 0x20bc236873a967b 0x16042c18976968b))) (q (q (w 0x1f742588754968f 0x2d2e1ce83d09693 0x5625a6c39d07a5 0x2d3e26584fb0782) (w 0x3a4b7c13512dd 0x2d460448081010a 0x25f64be802b1385 0x23da4e1c08902cd)) (q (w 0x1fc47b4b5381fa 0x20c25aac0fd00fa 0x2cde59b875d0982 0x4dc0b1805705f9) (w 0x13e44e584d696af 0x58c56d82fa96b3 0xbdc05f8b2a95b7 0x2d7628087ca96b7)))) (q (q (q (w 0x15b256dcb5715b5 0xc6c17c4b5f8786 0x2d8e09b816296c3 0x5825b2caf102c1) (w 0xd2c26b41018202 0x2cdc4944b678692 0x2d9e5b389d49253 0x2d7e2f68b5f0bdd)) (q (w 0x2da6254845309f1 0x2dae1fb83fd06a9 0x17442e9839103bd 0xd2c0ef85d496db) (w 0x10c65b685b30862 0x16425b7c0370231 0x1a241e94b718a76 0x2dce270839d110a))) (q (q (w 0x150e2c885730a85 0x2dd62d6831b0bd9 0x1a5a5bbc9b709ed 0xe742524b798c92) (w 0x2df61ff835496f7 0xdca35ac6b50a39 0xdce20d80c1000a 0x8f25bfc1f90a9d)) (q (w 0x14dc1aa4b818c8e 0x22ce30288b29707 0x2e1650583250be9 0x5e430282bb146d) (w 0x140443e85f8970f 0x2e260c38afa90fb 0x2e2e22e84630e79 0x2e2c3a4845f1079))))) (q (q (q (q (w 0x204c23687389717 0x26560798994971b 0x272c27c838d1581 0xd3c2024ac189fa) (w 0x2e3440f4b8f8696 0x117c3fe4b8d9716 0xa241564b918e6e 0x11241c38a1a9727)) (q (w 0x10ae215841a972b 0xd3c262856d0be9 0x2e661c7803e972f 0x2e6e1a489f1115d) (w 0x103c55886e30b39 0x4dc09a88f6973b 0x248a5cfc0fd111a 0xd74488492381e6))) (q (q (w 0x4825d0c4410886 0x3a446c4ba38196 0x10ec5834ba581ca 0x268606289a0974f) (w 0x2bba0efc51503bd 0x3ac5d24aef81fa 0x2a462ff8a90974b 0x24ba385c00d0e15)) (q (w 0x137c5584ba98bf6 0x2eae0748a5c9563 0x29f236cc4e10db1 0x138437a4a7d8716) (w 0x2a361a68a8c8deb 0x2342565c5fb1595 0x181433f48d1830a 0x28361a98a0c8cff)))) (q (q (q (w 0x183a540c0051501 0x6040ff460f89c2 0x2b0628a8ac083ff 0x2e125b6c92116d9) (w 0x17ec4f14b858342 0x19462ff865093c7 0x164a4c2c4e11309 0x137c57045938c02)) (q (w 0x6ae0bf81aa95c3 0x293a3c5c50d0f15 0x137c55a4a4f89c6 0x19d626c8674956b) (w 0x2bda4bac5ff12e9 0x13843a74af78012 0x164e0bc85928e9f 0x29924b0c4e312c1))) (q (q (w 0x17fc58e4a658bfe 0x296e2718a5a963b 0xf525d6c2230ad9 0x136c1ae83e900ea) (w 0x2c7e3f08b1e89b7 0x147a5d7c5a10fa5 0xc4984bb18a02 0x1ca25d9c1671263)) (q (w 0x1d625dac80f07d2 0x13f25dbc70f07d2 0xd742904bb99312 0x2ef61dc83a49777) (w 0x2efe13980050391 0x2f06407835d10ad 0x2db25e1c12d156d 0x3cc0c44bc58386))))))))) (q (q (q (q (q (q (q (q (w 0x28cc04486a6978f 0x2145884bc982ca 0x2f3604081649797 0x2825e7c1bf0f69) (w 0x17425e8c9bb00a2 0x7040c34bd38a6a 0x9cc1554bd595f6 0x2f5e1868ba884e7)) (q (w 0x1c005800d0d61 0x3cc5284bd9909a 0x208c558881294a3 0x2f762d0882097b7) (w 0x1025efc39d0aa5 0x2f417d4395872a 0x2f8e2b385f097c3 0x14c25f2c40f0b2d))) (q (q (w 0x261a2d7c5670b5e 0x9ac3854be78996 0x2fae006818697d3 0x19825f6c5a110c1) (w 0x10d44c846618c62 0xc6413582f69323 0x6f45f482ae8633 0x26842f74027804e)) (q (w 0xe144bf45078a0e 0x2ac24bfc44d08a2 0xa0c5264bef88c6 0x2cc455585b08507) (w 0x841584aab96be 0x9ac2d94bf18046 0x4ce09983188b67 0x2fa218cc40f149d)))) (q (q (q (w 0x2fce15782b1037e 0x2ea25fac26b1555 0x175237dc5fb0df6 0xbea5fbc5d10f5e) (w 0x15d43a34bf98636 0x13f24dfc9bf17f7 0x3ec3354bfd88f2 0x3e4397466b8876)) (q (w 0x343974bff81e6 0x1d0400387410016 0x2c003877a9803 0x1efa601c805001a) (w 0x1662602c8070362 0x1b7e2808b7f0dbe 0x1b7411c4c0784c6 0xe7441146dd8b32))) (q (q (w 0x259c14e4c099002 0x98c28081b116fe 0xebc20f86c292cf 0x16641be81d50a66) (w 0x147c29185530b3a 0x14040fc89670472 0x194c365887b119e 0x98c14e864f1286)) (q (w 0x6c44cd464f8362 0x1eec0fc87cc8d87 0x266e300863c92cf 0x1ab43c384b10f05) (w 0x3400387869817 0x5b43864c0d8016 0x180443c4c0f82e2 0x1f345a687be9823))))) (q (q (q (q (w 0x304e005800e969b 0x1a32606c8351819 0x210c005800d000e 0x305e0d88afc982b) (w 0x191e11d864707a5 0x2152444c8890c65 0x2bca60cc7d10362 0x11e11e8239008e)) (q (w 0x2b4579c2610545 0x73c13f81909837 0x3cc5ea427f8a22 0x1eae20787aa983b) (w 0x12342e98ac10ba9 0xe3c04d803e9583 0x146428a85ce8137 0xd741ce8850983f))) (q (q (w 0x2142610c3d507a6 0x8f444587cd0362 0x1e6e2ff879a9847 0x217a12ac1e104a9) (w 0x132c4f84c258c06 0x309e23d88170eb6 0x129251bc2bd146d 0x8742f14ab99572)) (q (w 0x2b2c19c81910b7a 0x24bc25e84e90cf2 0x18cc501866f11c6 0x19e22dec46908ca) (w 0xc4450448e38972 0x282609788a6925f 0x28240b14c29964a 0x2b6e56d81609413)))) (q (q (q (w 0x12e433d4c2b8262 0x11a450044b9897a 0x238e25e88e29403 0x30b60e280ef0561) (w 0x8e411d8015036d 0x30c609887a0985f 0x30ba619c12d11e1 0x204231cc60b0c72)) (q (w 0x2040b14c2f873a 0x30de365854e986b 0x26ea61cc2b515f9 0x12342e94c3b825e) (w 0x17762ee8632987b 0x2daa61fc3f309f9 0x13f4620c4f9098e 0x311651d89f11887))) (q (q (w 0x5bc39c8c330eb5 0x21438c88a702ea 0x2aca623c0810112 0x15dc40e4c4981ca) (w 0x31361f487189897 0x313e2f385490949 0x5bc39c8c290eb5 0x5940b180bd02ea)) (q (w 0x69c1214c29988e 0x207c5c68c1098a3 0x230a629c81306da 0x107c2d44c558962) (w 0x2a0e2cf8a8298af 0x5840b180e51151 0x29a424184f89153 0x31245928a0898b3)))))) (q (q (q (q (q (w 0x21409688a69413 0x22a65928a091152 0x562504c12b1421 0x12145b54c5b8866) (w 0x283a62ec4f909f6 0x232c30e4c5f84c6 0x231c24488ae98c3 0x31962f485ce98c7)) (q (w 0x2072633c4b10c79 0x31ae40c8c698ae6 0x20543f685bd13c5 0x17fc40983090efa) (w 0x9241b688210f36 0x237c1b688210f36 0x1f6462587a7103e 0xf541f285328b7b))) (q (q (w 0x8d407180190a42 0x240c58e82a31836 0x184431186c504c6 0x91c15b82bb159a) (w 0x205453283390492 0x6c42da83090efa 0x195c33788850d12 0x1c1435b86330c36)) (q (w 0x4a45074c1b8bfe 0x182c303881104c2 0xadc0fb81f100f2 0x1e6c11c823d0572) (w 0xc243be88150fda 0x17fc31986490362 0x1e6c1998c168f37 0x306c2ff86330cae)))) (q (q (q (w 0x1e6e40c857b0ffa 0x181c03c85750ff9 0x9845668045103a 0x2c7418582ef047e) (w 0x1e6c40d81f90472 0xc243be88150fda 0x18cc30d86490362 0x14ca130c5ff1032)) (q (w 0xc2e28f852306fa 0x16f44108c6904c1 0x1f043ec836d1026 0x2072130cc4b0f4e) (w 0x190428945bd8ae2 0x179c2ac878a8c83 0x1be412c85a70b8a 0x187458e88750dde))) (q (q (w 0x232a12cc3090bfe 0x12a422982590aea 0x10045158a6909fa 0x190412582470e32) (w 0x205c3f681b1103a 0x206c0fc88210efa 0x199432c894684b3 0x15660fc83090a26)) (q (w 0x237c2de825918d5 0x9843d387c1103e 0x1ce212cc7d91896 0x169e15a82bb1582) (w 0xf142f3c9f50b21 0x13ec4c4848d0786 0x207438c840109fa 0x190640b82450496))))) (q (q (q (q (w 0x206c32085a70ab1 0x1f0413082590b7a 0x1f644108c4b0f4e 0x986480829c84b3) (w 0xafe15f81a90539 0x13b22acc1f91035 0x7e44b545a788d2 0x132c4698bb88f17)) (q (w 0x6c446a479b898e 0x13f4265898891ab 0x4a4408490189f6 0x58c4e98138928f) (w 0x20642bc881a92d7 0x18cc32b8c1693a7 0x1e2c2de881a93eb 0x204c302836d04c6))) (q (q (w 0x312c3d387d90f82 0x306e3328336982f 0x315e2cc8c570b39 0x184431a86eb034a) (w 0x31b615c82b70c16 0x28224fac60513e9 0x2c4209860d03ee 0x250c2cc859d0b46)) (q (w 0x1542209c67d1406 0x5e40268c5315a2 0x2b4071860d0206 0x104c0d281f91422) (w 0x184431286350dae 0xafc0d781910c16 0x284c4b2865715fa 0x27d41318a030c66)))) (q (q (q (w 0x1f043be88150fda 0x9642ec8c4b0f4e 0xc14409860506da 0x207c3ec8c170606) (w 0x109434d40e391be 0x166c2d488110842 0xb9c009860d0162 0x8e411e86eb03ee)) (q (w 0xcbc19681910c22 0x98c57e82a30572 0x18cc4a186490cae 0x20543f681b11406) (w 0x18141b685d90efa 0x16d418183051026 0xcb445b8c6c8027 0x2c61318305053a))) (q (q (w 0x1832173c12b1021 0x7e450882e7128e 0x18d43758c57034a 0x6a40c8860b0c22) (w 0x192432b80b1035e 0x98c50186331286 0x1df440a87ed0026 0x204c302836d0bb2)) (q (w 0x38c2da8303060a 0x1e9c3e087d9182e 0x1662009c2591896 0x1acc0c881a50b4a) (w 0x38e0f882388163 0x98c13085bd0ab1 0x157c40e41a58362 0x100427d42618be2))))))) (q (q (q (q (q (q (w 0x92c40e871905cf 0x98440d81f90472 0x98c4478653119e 0xc04183875b099a) (w 0x237c63581b1034a 0x1e9c12c8013103e 0x6963ec87c11896 0x17c2130c91d09f1)) (q (w 0x100438c4413899a 0x108640b8175157a 0x2b9c2fa85ad019d 0x120c5a783c1077e) (w 0x240427c8989091a 0xc04183875b099a 0x2e6c4b143c1902e 0x7e44e94559891a))) (q (q (w 0x196457e82eb0362 0x108419a86650c9a 0x205c40e85590e72 0x1f0413187a70c82) (w 0x156440e44218782 0x205c21082bb0e72 0x96462587c10fb2 0x229a009c1a50026)) (q (w 0x6960ae89ff00fe 0xbaa12cc3f916f9 0x93c3bf442183f2 0xa24218455984a2) (w 0x14042ce462596da 0x194e539855c8c6b 0x157232cc3af0ab9 0x154c30883af0dae)))) (q (q (q (w 0x154453467d96fe 0x2f0c45181651756 0x154a34dc0eb052e 0x1ace2808a0312ca) (w 0x1d439c869b0e31 0x1f6419e888b0596 0x1b14185469b8026 0x30bc35948b78c22)) (q (w 0x15d43fe87d903f2 0x31a440d8819103a 0xdb42de8c4b0f4e 0xbba4a3c8130c0a) (w 0xf061e0888b13b2 0x184a4e9c5751039 0x206c50181f9073a 0x15cc2b887a71032))) (q (q (w 0x1ff440885ff0aee 0x184e40e87d913a6 0x184c4e9c9d31195 0x262462046139042) (w 0x13e24faca3b1202 0x13ec1fb8a099312 0x192434d875a94e7 0x206c31986651482)) (q (w 0x15c43d387fd18c2 0x180c3ec85770aea 0xf0234dc81d103e 0x154c36786490c36) (w 0x206c1ce81f90a02 0x15cc2b887fd1032 0x204430989470aea 0xff446343c18fb2))))) (q (q (q (q (w 0x1e9c1e0881c8c27 0x1aca1e0c69b1896 0x7e43fe8819073a 0x207440d85750ae6) (w 0x180c62587a70b7a 0x16f63ec8811103e 0x16f462586410f4d 0xf064e989470782)) (q (w 0x1ce22dec6fb103d 0x1c64242864182ea 0x205c17384f914d2 0x131c4db89008d37) (w 0x4bc0b5875a8d67 0x58c62e8aef0e72 0x30a4623871902ca 0x190438c49d3902e))) (q (q (w 0x13e440b8a73091a 0x2b9e1fe889a8c83 0x1c645e1816f0eb5 0x255c02a8083114e) (w 0xa5c07588a302ca 0xc045074b6d9196 0xacc0898257169e 0x23c3ad802317e2)) (q (w 0x59409183ed02de 0x228c4f887191466 0x1f6440b8c5d01d6 0x309427c84fb052e) (w 0xf044e9869b0c82 0x229a34dc013128e 0x28b45e18aef14ba 0x5ac21987190eb6)))) (q (q (q (w 0x1a6c39c849502ea 0x4c4ea84f90c82 0x462320c3c1128e 0x52427e8355071e) (w 0x1d6c61384c70996 0x31a44d4469b902e 0x4e40028a51132a 0x594623869b0276)) (q (w 0xa5c07588a31466 0x1a6e4a383c10026 0x2dac18489010b79 0x1d6c26684c71042) (w 0x1ce40ba816b0e32 0x205c32084a90d36 0x16f61e089470fb2 0x27f43d0812f134d))) (q (q (w 0x5d40b587190eb6 0x16f45b687391196 0x8ea1e0c0130782 0xaf43a945bd80ea) (w 0x1a6e1fd87c28c83 0x2ac24a3c24b12b1 0x198418b495981a6 0x198618a8758862f)) (q (w 0x27924aac35d12a9 0x1b1c39249d388ba 0x28ce1f487208d8f 0x24aa5a7c4350b65) (w 0x1ffa5b6c61d0cca 0x13cc2578b7d87d2 0xaec3864c1789de 0x12bc5234c278e26)))))) (q (q (q (q (q (w 0x253c5618732948f 0x2b0e1f4871a929f 0x30a62d682d70ba5 0x282c1aa85650be1) (w 0x236e0d888da988f 0x314e12782510e15 0x31860d8835d10f9 0x1c4a634c31f17c5)) (q (w 0xce41258727057a 0x12bc38d4c6b8676 0xc544304c6d8e52 0x12ec33d4c6f8ed2) (w 0xc3c30844bf897e 0x31ce302881298e3 0x2c5263ac2b50ba9 0x2f8a5c0c1b11702))) (q (q (w 0x49c3ac4be3864a 0x14342df4c778ffe 0xc140c84c798a22 0x1bfc33c82c50592) (w 0xac263dc3eb1256 0x8f419e81a7056a 0x31fe29a85d498fb 0x1292640c0d10235)) (q (w 0x280c31e869d0756 0x1a40aa4c83895a 0x321e6378338990b 0x2fe60058be917f1) (w 0x304e003800d1825 0x3212644c5ab0ba5 0x32c08b4c85864a 0x32c19181529917)))) (q (q (q (w 0x25464a8885a8197 0x128a322c645047d 0x1c3a646c4a503a2 0x2152647c17302f6) (w 0xf942d34c9189b6 0x324e0d88bba8b4f 0x325621784370231 0x57264bc35d0a45)) (q (w 0x3266074815d80fe 0x326e302817b0dfd 0x1daa64ec86902a1 0xaf45ec46418c82) (w 0x343564c9f95b2 0x1a9a650c00b000e 0x2c7a651c97313fe 0x27fa58fc3250646))) (q (q (w 0x5cc5204ca5825e 0x329e0fc8bde9483 0x32a622d83e510f1 0x2c003800d0d4d) (w 0x32b60b987589957 0x32be131840f0b39 0x22f2520c6051481 0x22f63cb88490ff2)) (q (w 0x32c642e84af1055 0x32ce094812b0c19 0x154a65ac1b11761 0x216a563c501158e) (w 0x216265bc7e903f2 0x1d1a65cc7e703f2 0x345904cbb82f2 0x2c864258caa801b))))) (q (q (q (q (w 0x2032655c35d10a5 0x3265ec73708da 0x11b4386400d904e 0x13c465e83e90e4e) (w 0xb3c3254cbd89de 0x1c7e38f8c128c97 0x303c39581770e1d 0x1d2c2368862981f)) (q (w 0x13bc2578bb49827 0x12bc6094bb589e6 0x117c4104c13997a 0x304c5da4cbf8e96) (w 0x139443684ee9827 0x330e22f87429983 0x33163ff80750e35 0x331e3a3816d0ed1))) (q (q (w 0x207a664c13105f9 0x1792648c7271922 0x332e410881f17ba 0x53c0aa8437019d) (w 0x11440158976999b 0x2d1460b4ccf8562 0x32f46098c6d1062 0x304e4f18860968b)) (q (w 0x1e5443b802b03b5 0x2f3e0cd8bce982f 0x2faa65ecc1310bd 0x24d25f5c00b000e) (w 0x2d243ed49358c3a 0xa422383709693 0x9b6073826c99a3 0x2efe5108bbf0f69)))) (q (q (q (w 0x334e42c8bed1625 0x2072650c7631941 0x239266ac74708be 0x117c3ec4cd7825e) (w 0x2fc45c44cd98e6a 0x2e240e28afa99b7 0x17603e805c95f7 0x2d0a66ec0f914b9)) (q (w 0x264c66d4b4396aa 0x336e0b0816500aa 0x15404789f711ed 0x2941c7804093ef) (w 0x4bc0b04cdf813e 0x5844fb816499c3 0x1d440649f781fa 0xeec1d34ce38e4e))) (q (q (w 0x7ae0f58394874f 0x19aa04dc01b0135 0x3ac5ff439581da 0x9fe0bf827e8cd7) (w 0x2c5258fc321163d 0x13845a54b1589c6 0x2ffe26c8c549697 0x28025f0c0bf17c1)) (q (w 0x18042d34a0189ba 0x2a561a68a948b4f 0x16ba5e4c5771791 0x143c32945af833e) (w 0x308626f8c208ca7 0x3182523c5fd148d 0x248421844e389c6 0x189649086248863)))))))) (q (q (q (q (q (q (q (w 0x28025cdc34d1735 0x13742d34a018c02 0x169e2708b7a89bb 0x251a54ac38b1529) (w 0x137c5ce49478c06 0x28de3018a3689bf 0x323226cc4d9148d 0x32444064a4789c2)) (q (w 0x2e761f48b1496f7 0x214a5e3c0f9178d 0x1fb262ac85f19a6 0x229a630c33f156a) (w 0x139447c8c0b0c6e 0x202a31bc1370246 0x1d9a646c85309b6 0x3f466d4c91824e))) (q (q (w 0x1a744a1854699a7 0x336e29585908a8f 0x1e1a672c99315f5 0x140426f4ce79876) (w 0x26345ab83a499d3 0x28ac24a4ceb8af6 0x2734202849589fa 0x26342bd83a499db)) (q (w 0x33c607c895699df 0x13e2384c70917dd 0x29a262dc4c718b6 0x20a2679c4f9090a) (w 0x62a67ac765024e 0x11743ee4cf784de 0x118c3a147d98fb2 0x2e640904cf99032)))) (q (q (q (w 0x15dc0e34b9989fa 0x20fc22e882099f7 0x1ed40ec8bbe99fb 0x340607e82ae99ff) (w 0x1142681c3fb1059 0x261c4d84d058a4e 0x28924d8c3f716d6 0x12dc5eb4a2588a6)) (q (w 0x290e5218a2097af 0x217c40e845d1075 0x34263ec87e89a0f 0x304a685c4b1105d) (w 0x18da686c7470596 0x5ec5a846378262 0x343e0bc872e96a3 0x25e2688c1790e69))) (q (q (w 0x3432689c26f01ee 0x592686c4e510da 0x248c68ac0eb16a2 0x24944d48a9a9247) (w 0x30ec39240e781ce 0x340c0b9817b0ed2 0x343407386a710c2 0x24bc56a86fe81cf)) (q (w 0x24964f284b911c6 0x340c60982b51245 0x39e68680e710c2 0x3c42268a8512f1) (w 0x26a607888f69247 0x250c5f689231a0d 0x114c68684e51406 0x101c54c492381ce))))) (q (q (q (q (w 0x15f4078844d10b2 0x248c4298bed1a0e 0x343427280e708a6 0x3c65e18d1481cf) (w 0x2fb418484d91059 0x39e07388610fce 0x2fe226ccc3b0d4d 0x2fe2491c2fd063e)) (q (w 0x17ca491c923040a 0xc8461545f38aae 0x82c1028bf4950b 0x62254cc2fd05f6) (w 0x2a6e17e82fb04de 0x2fb609a81310d59 0x1c244164bf5826e 0x58406980fd103a))) (q (q (w 0xc0464d47098e8e 0x27fc65187251532 0x1c2407580e70012 0x27fe44185928e13) (w 0xc844ff88f30e8d 0x1c243538a9b0602 0x4d435340e781ce 0x39e0738709826e)) (q (w 0xf024ffcb330e5d 0x2a66229845d089a 0x2fe609780eb0e55 0x304e0bc817302ca) (w 0x30ae05e80eb0e5d 0x30ec392897118f5 0x27941d888830956 0x21243fc87971822)))) (q (q (q (w 0x31ee416861d0cca 0xa5c22e88a310d9 0x1f9c0e38c7b09ca 0x9f456a48a381ce) (w 0x29040a186790672 0x220c2328469060e 0x1e5c0978c7b0ed2 0x18a433288490ff2)) (q (w 0x48c4168c830c3a 0x39c45187e7038e 0x9f655b86a68287 0x2a644f2812d1105) (w 0x9f405e80c51147 0x39e07381430d4e 0x1da43928bc309b1 0x39e073817302f6))) (q (q (w 0xb7a0a1c9a90e5d 0x2e240c981970206 0x5e44ff41438286 0x13661908a9a84fb) (w 0x202a4d4cd151a1d 0x341c221835d0b06 0x223434a80d3103a 0x1394042888502ce)) (q (w 0x28d468349ff90a6 0x2214608868908a6 0x23fc040880b0d8e 0x27fc35380f302ce) (w 0x51247fc0e709ca 0x29046338629012a 0x2f3439283070c3a 0xc1c2c9874701d6)))))) (q (q (q (q (q (w 0x1f9c3b4882d1106 0x2560918137025e 0x2f406281351145 0x39c47f80950d4e) (w 0x5161808456812b 0x32ec0b980f10ed1 0x223204ac0e7012a 0x25442f40e7810a)) (q (w 0x4d409b86b0812b 0x115e61d86b081e3 0x1ff407581a51899 0x266c4f2845d171a) (w 0x69600484e511ca 0x117430785750eb1 0x164e25887650eb6 0x15d43ff8a551741))) (q (q (w 0x204422e88850d2a 0x55a0d2c1a50b26 0x16c402981578872 0x17bc17e82fb0512) (w 0x27945da84a90642 0x692029c61d0d52 0x30ec029809519ae 0x2540d28b33171a)) (q (w 0x2db43d4405389ca 0x1cec38d82cb0aee 0x69461d8b3300a6 0x2cf449b4053812a) (w 0x2444680fd010e 0x1672029c053034b 0x9a2314c183030a 0x1bf42cc84110766)))) (q (q (q (w 0x33f45ee83110a8e 0x1c144968a031996 0x20543f6861d0df2 0x206440d85010a8f) (w 0x18f422e846508d2 0x228e272892913ca 0x139460589d3114d 0x9bc2f088a291cb)) (q (w 0x228e170829711ca 0x9a2472cd130285 0x2a5c2ce837b0b4a 0x1404207843f0156) (w 0x32c441088571172 0x318463c84ab095a 0x1a544f28c1107f6 0x1c1449686f1110a))) (q (q (w 0x14042a3863c84d3 0x33f440c881b095e 0x9a422e846508d2 0x18d2134c4e5052e) (w 0x13641344469881e 0x14c47282e11146 0x2542bb80950ae2 0xb24296892484d3)) (q (w 0x16844f18acb0b7e 0x187433287050de2 0x20c42b885e089b3 0x2394408845d09b2) (w 0x20943f780950f52 0x1e0c414826f0f02 0x2542bb826900a6 0x9a64ac81da80a7))))) (q (q (q (q (w 0x117444286950012 0x76a2a3c0530782 0x151c00485bf81fa 0x2cf44bb454780a6) (w 0x2ac406988fa8c6b 0xf0422e88850d2a 0x151e2a3805301ce 0x294c37f82c515a9)) (q (w 0x1e542ba89769147 0x2adc13448e581ee 0x14c44286950782 0x9a455b814284d3) (w 0x305c54c42698a8e 0x11741e080fd089e 0x15dc029826908a6 0x19e44514269812a))) (q (q (w 0x1ffc20e83011952 0x155c2ba86b90be2 0xec40fc85010a9e 0x21e441589650952) (w 0x20c42b88a0313ca 0x1e0441287ef09b2 0x11743ed8829104e 0x136604a83c119f6)) (q (w 0x252134c05304d2 0x2522a3c5bf11ca 0x14c13485470aee 0x1874332834680a7) (w 0xd1e5038a9a84d3 0x16422a3c18b0bc1 0xa2456e45bf87be 0xe141c4811c8d73)))) (q (q (q (w 0xe2607e8634870b 0x14c09b81430c6d 0x229a31bc053026a 0x14c09b81438286) (w 0x14c09a863708ba 0x2542c984d88c6f 0x15d431a44d98c6e 0x2544f284d901fa)) (q (w 0x183c2ba877a89b3 0x4bc3c1868d0286 0x136604a805309b2 0xf0407e8a310285) (w 0x14c26c814388ba 0x1e4452844d98c6e 0x164e05e80c30aee 0x25231bcb7d0e35))) (q (q (w 0x14e02984d90b26 0x13660bd81790e19 0x58413e80eb1376 0x2fb213ec053156e) (w 0x304a2c9c13702e6 0x27f43bd478180aa 0x5e4307800f1856 0x50c346878302f6)) (q (w 0x1d620a1c7810b26 0x1d94387860f0106 0x5940b9817b0eba 0x50c22e80bd025a) (w 0x26ac47b414380a6 0x14c3c0814315de 0x14045ef414384fa 0x5940408c8e8f23))))))) (q (q (q (q (q (q (w 0x1e044d480bd025a 0x14e0a1805304fa 0x34c0758b8d1561 0x207c5bd808702ce) (w 0x1a4434381a509ca 0x1ac441787050bf2 0x1ac44dd80530f6e 0x2adc04a857700a6)) (q (w 0xce443f82ec8287 0x255a0d2c66d0cba 0x9f64658003134e 0x197613e80ff02c9) (w 0x1974336c005138d 0x202a13ec27d01fe 0x2c2a32ec82d09c2 0xbfa3c0c94109c2))) (q (q (w 0x9bc2f047b78412 0x228e01d83968fdf 0xb7a472c1f905dd 0x62c5c482b301d6) (w 0x23ee0cb8193030e 0x2e9c0438b630781 0x59404689ac91ff 0x9f4453827d124b)) (q (w 0x23fe5d388ff15de 0x3f413e892511ed 0x21c0b2492591fe 0x23fe47f80fd124a) (w 0x25dc31a80c5156d 0x9f447f88cb01fa 0x249627d836c91ff 0x24de41884e1101d)))) (q (q (q (w 0x232c4a0c57f11fd 0x23dc293899492b3 0x5944d0805508a2 0x256407e827d02c2) (w 0x26d2293c92511fe 0x5840b280c500aa 0x1d64270875c92b3 0xc543c0866889c3)) (q (w 0x70c4ca89b48cd3 0x5840b289f700aa 0x9f41b6847116d6 0x26bc47f80fd0a4e) (w 0x113413e89588f03 0x263a13ec0fd0f02 0x9f41f688cd06d6 0x23fc28d836d01fa))) (q (q (w 0x9f64a088cb0a4e 0x11e423b884d06a9 0x7a64c881e886d7 0x1c32293c669126d) (w 0x3ec52e466982de 0x149e0b585268f03 0x1382466c27d1379 0x231c4c384cb0a4e)) (q (w 0x24ec1608453135e 0x23341b6847b137e 0x96c44744e1924a 0x23360768bcc8a4f) (w 0x13861b684e109f9 0x232a47fc4630e6d 0x5d438744e189c2 0x31bc328492582d6))))) (q (q (q (q (w 0x20c4f746518b42 0x194249bc36d134a 0x135c1e28937124a 0x253c43089bf0952) (w 0x15d42978acf04fa 0x13f451584fb08f6 0x217a297c4e106da 0x14be270852f0aea)) (q (w 0x14bc49bc5751095 0x2aec1b6452f89c2 0x14be27089370a5e 0x218441684b70ca1) (w 0x1da4392816f0ed2 0x19a6334872a8ca3 0x24de39281750e8d 0x13862978b0509c1))) (q (q (w 0x13f2297c0e912ad 0x1384465893b88ee 0x24ec1b6494186da 0x25042ba89dd09c2) (w 0x29c113807089c3 0x5d400742278142 0x67416d89209277 0x11e458342db8346)) (q (w 0x1386270836d09fa 0x10a450d85730cb9 0x13d44d788cb06aa 0x29f427083bd06da) (w 0xdb24a0c4e11196 0x19744d788cb10de 0x194442f465d9282 0xdb432e83f307e2)))) (q (q (q (w 0x40c13e894f09c2 0xfbc1f8884b159e 0x40e32e84e106da 0x26fc07683db0845) (w 0x1974270836d0206 0x13141ec80c08207 0x13841b684f50206 0x212c4c341038cba)) (q (w 0x13841f883ed09f2 0x2c1c081836d0cba 0x10d45178a1c8207 0x13e423c8c1f0852) (w 0xfc41f78c1f11a6 0x40c23c865d09c2 0xd52081cb0706da 0x4dc4dd427d9096))) (q (q (w 0xf66045816686db 0x3ec4ab43db81f6 0x47c14689188847 0x34221ac1610232) (w 0x138608c811f051a 0x1d52328c9250cd1 0x187232ec73502d6 0x169c418461d8206)) (q (w 0x1c5a334c85d101e 0x1c6a465c80102f6 0x5ec391494182f6 0x1cec0b5875c92b3) (w 0x26460bc8744931f 0x134a4cdc8af159d 0x20e24d2c3490696 0x5d438e495992b2)))))) (q (q (q (q (q (w 0x1e1a26cc4d90e7a 0x6c432249a782f2 0x14f454f46458206 0x26ae03e878c9353) (w 0x2d0a4d7cc3b0d81 0x1d400749b59786 0xff61fe84fc937b 0x20ba4dfc6031019)) (q (w 0x264441c49c78c06 0x49c1838ab89323 0x20e43af8c0903f2 0xd2455449d38206) (w 0x199e07f866693bb 0x1d724f7c16f0e35 0x11dc46349f782e6 0x281e4a7833c93ff))) (q (q (w 0x28762ff860310c5 0x5bc397836d0e19 0x26ec4924a2f82d6 0x28bc39586ad026e) (w 0x59403f8650945f 0x28be4b78a2f01f6 0x20c2330c661101d 0x6c43894a318bfe)) (q (w 0x4c444f4a358e42 0x294e23d84fc94a3 0x286a52ec5ff10c1 0x1f3a54dc429085e) (w 0x1c9254fc8530362 0x200246ac85311aa 0x40c4f34aa9995a 0xe7459384a093cf)))) (q (q (q (w 0x2a6c1b94ab98206 0x40c21f4abb9436 0x13ce08184f2887f 0x1292277c10309dd) (w 0x40c25144a58206 0x128608184a08947 0x13b2278c10309e1 0x40c22144ed8206)) (q (w 0x111608184448887 0x129a220c1030881 0x40c1e944a78206 0xf5608183d487a7) (w 0xf5a1e8c10307a1 0x40c43543d78206 0x279608189e490d7 0x278a47ac10311e9))) (q (q (w 0x40c50949e38206 0x21d608188749427 0x1c12319c1030c65 0x40c50147058206) (w 0x221608188849407 0x27ea2fcc1030bf1 0x40c50849fb8206 0x1dbe081876e9423)) (q (w 0xd8a0e3c103038d 0x40c58d43638206 0x29960818a6495bb 0x2c7243cc10310f1) (w 0x40c4614b058206 0x21f6081887c9187 0x2e1a54bc103152d 0x40c31e4b078206))))) (q (q (q (q (w 0x2c2e0818b4c8c7b 0x1bf2323c1030c8d 0x40c37d46fd8206 0x283e0818a0e8df7) (w 0x304251bc103146d 0x40c6274b1b8206 0x1e2e081878a963b 0x222237fc1030dfd)) (q (w 0x40c46d48898206 0x2c9e0818b8091b7 0x33022eec1030bb9 0x40c5204b3d8206) (w 0x2d360818c5e9483 0x2e825b1c1031979 0x40c5a24b7b8206 0x24d60818934968b))) (q (q (w 0x14a502c1031409 0x40c5b640538206 0x256081809496db 0x50a134c10304d1) (w 0x1a8c44241038206 0x36c15d86c28287 0x2df634a84428d87 0x215a5c0c5ff1041)) (q (w 0x17fc4274b878bfe 0x2e9e2ff880e9743 0x21724ccc9990b21 0xddc4514bb58bfe) (w 0x228e07e80f906ef 0x2f76012801b072d 0x186617786191185 0x2fb61ce8c211035)))) (q (q (q (w 0x30464148b151021 0x19ea336c0210cd9 0xf52233c46708d6 0x16040e34c1386ae) (w 0x308603e809e982f 0x2e4e1678b930ba5 0x14a2615c05519c9 0xdc629c8aa106e2)) (q (w 0x17542e9853b1451 0xf8425684f09453 0x31360e782389543 0x313e002879512ed) (w 0x31f231ccc4d0c71 0xcda626c66f0c92 0x18340c882b70606 0x6a40d781f103ee))) (q (q (w 0x19bc324823d0476 0x221435584ec8353 0x2a262fc60108ba 0x282630c11910d2) (w 0x2740ac414d829a 0x13e448c8118813b 0x246609b8ac482b3 0x150a562c3bf1319)) (q (w 0x187460d4c67806a 0x31ee33786329837 0x31f602f812f02a1 0x25e2641c1f91421) (w 0xb4c15747078e0e 0x2c5446e86f49937 0xf742bd83a691bb 0x2c5620789e6874f)))))))))) (q (q (q (q (q (q (w 0x129a651c40f0941 0x8ac0544ca9881e 0x14045274cad844a 0x32f62ba8a5c9963) (w 0x103c57089d912c1 0x2f0442e8a31073a 0x29742b9857110ae 0x287423c8b8108a6)) (q (w 0x17fc65e8ba71166 0xe961dd83a49783 0x11121ddcb790889 0x1a7434884a31272) (w 0x2d2a49cc6830d0a 0x28c41ef840f148a 0x123c2e784f70b3e 0x2e9c1ae8bc11742))) (q (q (w 0x2e1c2808b81197a 0x29742b88bb50ae6 0x28c2247c8b3143a 0x162c27b84a90632) (w 0x2ed4280848f0a56 0x2e9c2b98571170e 0x22cc52e8b81197a 0x254c27b43199782)) (q (w 0x15cc50d8abb16ee 0x2a2c54d448f8aea 0x2e841f889b710de 0x2f044598319151a) (w 0x22cc27e8a5d143a 0x181460643199782 0x13de302883a87e3 0x20dc41c864f0f89)))) (q (q (q (w 0x162e30288330fe2 0x68c0ce81a107e1 0x17b418f83f08c9f 0x1862459c31916ea) (w 0x1d7c2078307024e 0x14f445946198c0a 0x2876302883692a7 0x28c640e840f1059)) (q (w 0x20e252ec4fd09ed 0x18143e24a8b8c0a 0x1eac53788c296eb 0x2e0618f82fc96f3) (w 0x1f9a52ec57514b9 0x230418c4b8784c6 0xfbc1f6827d06a6 0xfbe2ba84f714ba))) (q (q (w 0x13da16bc2d70bad 0x216a2ebcc250912 0x180c5ec48c18c06 0xfbc2ba85d694bb) (w 0xb4c16783f09743 0xfb413e4ba78b16 0xd4455e43ed89ee 0x120c1f6827d176b)) (q (w 0xc642ba8c2509ee 0x32421f6cba107de 0xbb41f7c82b0842 0x18144e94ba18842) (w 0xfb418c8a8909a2 0x12a445a864f121e 0xfb430288009783 0x3036302883297b3))))) (q (q (q (q (w 0x2f642298a5b1169 0x15945448c9198e6 0x174415a8ba6997b 0x15c42b9890f0b6a) (w 0x22c427b8577038e 0x243c58c88b2974f 0x2c661128ba69167 0x2874487847d1921)) (q (w 0x13dc2b88a8b0ae6 0x2a245e0875088fb 0x193c48783191922 0x15c45458573143a) (w 0x22c427b8577038e 0x95c5218b74974f 0x159460386df0b22 0x16ac2e385cb06aa))) (q (q (w 0xc644588ba70b3e 0x15cc50e864f121e 0x15dc0e385711516 0x19ca36fc47d09ee) (w 0x148c0fd807906b6 0x192435b8239047a 0x25a436786c90816 0x22d4280839d0a9a)) (q (w 0x60c13286050fe2 0x15c45458c0d17b2 0x28740d882450752 0x13dc2bb81c70ae6) (w 0x148c1e7854c86b7 0x192443d86cb047a 0xd6c2cc86e50dc2 0x2f645218b750362)))) (q (q (q (w 0x28742808577038e 0x13dc2b88a8b0ae6 0xe7445a435b848a 0x166437086cb0a9a) (w 0x14042c8835b04ae 0x171c2e583550aca 0x243c18c859f0b56 0x15cc50e8bd90c9e)) (q (w 0x11f427b85711516 0x16342c488b286b7 0x254c2c843cf89ee 0x32f423ec4f7121e) (w 0xc6436f835b079e 0x15cc50e864f121e 0xd6e27b85711516 0x7e45e0861918e5))) (q (q (w 0x12a426888b1116a 0xe442f5847d06aa 0x193c48785910b8e 0x15dc0e385711516) (w 0xd6c2ab89d709ee 0x2c642f6447d8632 0x13dc2c68319079e 0x6c413186dc879f)) (q (w 0x163467f8b748b1b 0x9140e388b103f2 0x1c722c6ca1d0a02 0x8ec30cc0750c0a) (w 0x314c2cc86e50c92 0x2f6432784f704ae 0x2f7c45a46cf848a 0x6c411c864312ca)))))) (q (w 0x2f643678a4316ea 0x167c1228577038e 0xf3c28085cb0b5a 0xc641ad855708fa) (w 0x2a2c2b98a1d121e 0x321c4f70ae2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,98967590600794),(7,657604719695413264),(9,117660227911766),(19,68915671629080378624761991),(35,3367548648892260790728930442054176270729756678),(41,74961887142613322904313953),(45,1053937981860438171),(46,13624287371),(74,74962256289190918019350625),(77,114910240563337),(78,66498631664601462463430801),(88,67133518578305132504567109716080394274),(91,65289816507438526236926088),(92,10067550355),(93,116560246309013),(96,118761685942470),(101,9335043392731394293913),(113,11142099159290017587238),(115,968374536943911051),(120,1116995522328051832),(128,7896026203352466604166),(129,74961887142624318423302241),(153,6899906541816393212043),(161,2842752),(162,1441255797023572000),(166,66800826086393288456257672),(171,74054823978158554413744268),(172,68010047157495888950247560),(174,84672462856327),(190,80273610948643),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,1059731987519132600452870570010),(212,589390329183402363656569190938310137233422),(213,2089335797133173826439968242941962),(214,13208413748962376736809),(219,10847144912192706764806),(227,1425454),(228,1035923583082487942),(232,247615513981987629636415406086),(237,69520097640890996886749318),(238,109962371203209),(239,1080992019110232231),(244,623997044287575777869322453192),(245,128103306305670),(254,13355924648406880313355),(255,163425616307353245215308726278),(256,2150183021712667094620374800023562),(262,1053937981860438154),(263,1053944579064422538),(269,212523165492200682788326650029407069528578917757329434),(272,8633918497494601515146),(275,62871669594184056575180936),(297,833263249520951440),(298,1080965627274182828),(300,1085492868750647441),(304,1117027412863582388),(308,76472675234545006165819424),(310,828762948898070675),(312,100067639189650),(313,56221839838157080735432850),(316,61479310120979048118855463603131711554),(318,131955624083656),(319,1819518574713471015),(321,846779546699481258),(322,1135011021960126620),(339,1139539913106481325),(351,11437526291494759424041),(363,9187577554574280925337),(365,136904567079064),(370,8892393620597372199057),(371,132506252443793),(372,1228827),(389,108816532174561988472799270),(395,2515266397298923014271456770277404),(396,2064513),(416,2028466290842674116885172300431366),(419,6936818045462168944774),(429,1008925627502305388),(433,846849518089030855946956030024),(434,1139544862049927341),(435,1121523315238314134),(437,8302012232500166361208),(438,12550545547),(440,5050891987919620723782104919621766),(441,69521204589671502350762184),(442,1035947225669755014),(443,315820256189040086022676158314906763001990),(450,7416487435122425118868),(452,8486470661088258179206),(458,118207634554904),(461,9335137994166656245969),(463,1121520016703504534),(466,121509860958346),(467,8154397743114857177230),(474,819741454247182390),(475,1630361895557636173),(477,1364638521352568854),(480,14362820694),(487,1099008066484314241),(488,1504246261309063238),(489,1504246261309063182),(490,1504246261309030414),(491,1504245711217672206),(492,113809789468807),(493,118211392782471),(502,1695873),(503,6369256018637028016050670523506715),(504,1008905284121591937),(509,563003285842886688),(510,123709555286161),(521,1139540463197847709),(528,11585037196439035723823),(529,14430101639),(533,16443400338),(536,76171514195260712118812839),(538,995414275173564552),(543,1540279456911474758),(544,1540279456911474710),(545,1540279456911376406),(546,1540278906820018198),(555,9150292205975515480184),(563,123314123386405014953541657),(564,13651072556336153288754),(574,1008925627502690433),(579,1121521666105114777),(583,75264524628598618725212360),(584,1117015867454570701),(586,9150598488137800417432),(587,614085967264501865862003212471),(592,1558296054712647754),(593,1558296054712647706),(594,1558296054712582170),(595,1558295504352788506),(604,123315045737123898500644930),(607,123314123386407213708361757),(609,2515266406971510306941989988876316),(618,9335151502765642449052),(620,123155504037921),(621,100949106403997718168330257),(622,12987052816778924777545),(623,3615971714397513334806),(624,65289816381322892860866696),(625,38689574294818503111663663),(630,12987084341976316444752),(631,12987084341976316444704),(632,12987084341976316379168),(633,12987084341976047943712),(635,16107962497),(641,1917155),(642,1884387),(643,9335169510015715664027),(649,1441220604195176496),(659,1396182408629755942),(663,13892788359),(664,1139544862318100653),(665,1621361843598065704),(672,1080992019110232232),(673,74962293209714411527602344),(675,626468388938715869480406302854),(684,8892294512816187121750),(685,13318999609771288756258),(686,1639378441399271468),(692,1139531665762648237),(693,1135039063399416012),(694,1080994218401956012),(695,1135039063399170220),(709,4746653367379123248422501046747183),(710,38219848599136861163648251707511439467),(713,842258351462817825),(723,12765628834750780792858),(724,13724936103172250435636),(727,1139547061341356205),(728,136355885252788),(729,9298262511619103187123),(731,1139547610225057999),(734,11142189231282564972561),(735,1085497268139065425),(747,131955959603329),(749,9187505493132019638479),(750,576493741612023834),(752,76473192009122789901680778),(755,72846488431829688402452620),(761,1139544860908814445),(763,1135039063399309484),(764,3473536),(771,14351864145614343323654),(772,1666400589724663858),(773,14315123789751604543522),(774,14942159955973048975366),(775,4722830403664949731407),(776,15089887040847405711394),(777,9335079445721964486801),(778,3449143),(779,31133455732197912253612054),(780,8264789934292022452239),(781,3547451),(782,3383424),(784,3547409),(785,3186967),(786,76171514195260712118804647),(787,3547417),(788,24830951459),(789,3514653),(790,259998239548003133278107533346),(791,127008090284167),(792,14794739135668052885538),(793,3539072),(794,8486470661086043586694),(795,927820694585819217),(796,411078048925822023393198867443441444667426),(797,3350823),(798,576514084792041504),(799,6641602578040591900730),(800,1116992773615460380),(801,1008925627502305322),(802,4722830383870988599310),(803,24181431311148993462222862),(804,3547439),(805,1139547609419407541),(806,3383607),(807,15369764993),(808,85772108693537),(809,37480722140563735033741346),(811,3547447),(812,1639378441399263276),(813,3416379),(814,837755302798901281),(815,14429569159),(816,1135020366264647741),(817,80273610948709),(819,972895730502393991),(820,104581381609634144050708506),(821,100615448510488),(822,14429577351),(823,3547457),(824,3187015),(825,2028448957264014187361744988487686),(826,3579078226248215167005),(827,14647165200672710262850),(828,14942313105852063088706),(829,15052993570294320398402),(830,4036603678768488501333539082732380446903304226),(831,1441205211099496473),(832,2892111),(835,3481935),(836,3514703),(838,1035908187906162790),(840,3449175),(842,3514711),(845,6715177846115918069792),(846,3416411),(849,3514715),(850,1261583),(851,131951194357894),(853,3514721),(854,702641815480746012),(856,1116972981198831736),(857,9187564041576979865757),(858,4280113056093288677446),(859,3449191),(860,139102986346675),(863,103916064104594),(864,1053922586415644778),(865,31435871731111196889571353),(867,1080977169931051089),(869,3481963),(876,100949254004974105169363023),(877,139104060407989),(881,3039575),(886,2842959),(888,3449209),(889,14429905050),(890,12618036867212637823055),(891,11585118278274758623261),(893,68727597662268),(894,576529479565672540),(895,70372771102752),(896,8302030243598127038518),(897,118761685926041),(898,3440768),(899,8486326530506415587471),(900,131953945960582),(901,1026919683100868776),(904,11806492700365767835677),(911,810742502202146832),(919,684627416971264024),(935,4722848418613416312911),(936,1139544862318362829),(951,940939013525417482114432458781),(953,6899902018972895789110),(955,837749804301860922),(957,927821796849270862),(959,963869287847886934),(960,14429593735),(961,80273610948698),(963,1008886590141939808),(965,4722848401019082522671),(966,7822338331537795268742),(968,13355924651156800397354),(970,1035943925054292115),(972,1053958323832209555),(973,9187505493132288057501),(974,1135006073687965820),(976,13892796561),(981,13651113082135461191735),(982,14429692051),(983,138554908549300),(986,837770698043064486),(987,842270998598467723),(988,12282175630),(1004,8265105217604838694970),(1015,626468388938756412872705859722),(1074,196819561537603),(1075,196819561537571),(1076,125359158403281),(1077,68722698223645),(1078,1117024664016846937),(1079,1085492869623152855),(1080,1026940026482163865),(1081,15369437304),(1082,576527280542253112),(1083,837770147146154130),(1084,576514084523606048),(1085,3481959),(1086,576519583088295974),(1087,100615380738099),(1088,11142297321521979711530),(1089,131951865110621),(1090,3506304),(1091,131951864815675),(1092,576487143736950822),(1093,11142315338119512449038),(1094,118209782169742),(1095,1396182408629731366),(1096,1139547061006074068),(1097,134704738697353),(1098,118211527385238),(1099,139104596893867),(1100,1121523864993988761),(1101,123709018415257),(1102,132506252411087),(1103,14429667481),(1104,14429659278),(1105,315820256189025230137557275438762998030480),(1106,13892968602),(1107,963850593868234838),(1108,963866538062061654),(1109,6715258910908740976686),(1110,6899902037117254189202),(1111,132506252411081),(1112,123157785616442),(1114,15033442394),(1115,59485386955573298366970991795922845730),(1116,1134987379708313724),(1117,837755852756664378),(1118,72538648572195291275821096),(1119,9335079445721964544207),(1120,136355146375274),(1121,12765561280206010277917),(1122,1139536065151492249),(1123,1139536065151606984),(1124,1035927975893524519),(1125,1008919575892967457),(1126,118209245290641),(1127,3481903),(1128,29922832695026112912244742),(1129,1026944424327389391),(1130,747788327763697399476689174575),(1131,16980418780),(1132,819735405792378934),(1133,4722830383871055749134),(1134,31133197558862717720846350),(1135,1117010367546572857),(1136,1040432131183337622),(1137,122408351372412926619615298),(1138,11585037196439035699226),(1139,13893066891),(1140,14315123807345938333762),(1141,16980418748),(1142,229255959691314),(1143,11745312907),(1144,10336018579),(1145,12550611091),(1146,3579082729847909646368),(1147,824241204979908742),(1148,102814740168794),(1149,1116993322700849286),(1150,102816082477195),(1151,7600743172038122463310),(1152,1121521666642018461),(1153,1414163272303042586),(1154,38687840053155601924227086),(1155,2842967),(1156,9335174030110500782264),(1157,136353804197974),(1158,1121524414682021974),(1159,16644833409),(1160,126450683011155),(1161,138548934582331),(1162,1035930179346415677),(1163,1135035759427665981),(1164,129205167079563),(1165,1053965465020031072),(1166,136355885293748),(1167,972895731307430035),(1168,16711983288),(1169,76472970648196653763477643),(1170,85771570913305),(1171,842273197286178962),(1172,138553498763357),(1173,11806492698715896414225),(1174,3449203),(1175,15089999657227509891106),(1176,102265051635847),(1177,10537320595),(1178,576527279736946744),(1179,131951597060129),(1180,101252776682423326230593606),(1181,5387097863744825597977),(1182,6863013036624933150855),(1183,2170465435547780508135207559380998),(1184,79171347496993),(1185,3416435),(1186,11142315338119445266446),(1187,11806461172968749006865),(1188,1085491220020134095),(1189,139100838338653),(1190,1396148323836420118),(1191,136351656902713),(1192,9150639005139001606187),(1194,108202661326189092844003375),(1195,13892763783),(1196,1053965467771551777),(1197,139104597278781),(1198,8523233532199885226119),(1199,11476877451),(1200,31133197558862717653696526),(1201,1139536065151566024),(1202,3416427),(1203,8633913996085943459883),(1204,4280131072690821414986),(1205,102265051529354),(1206,69520097640890996886749327),(1207,14429937811),(1208,131951059410991),(1209,131953073455153),(1210,11806479189566281744401),(1211,8486470663288824971398),(1212,8486326530506415587462),(1213,11476779147),(1214,968365739173101703),(1215,8412710711340798935190),(1216,123709555384531),(1217,1103507267595632840),(1218,31133197558862717653696538),(1219,1026944424662982860),(1220,1121521666642092236),(1221,1026944424528707788),(1222,129758144315562),(1223,85772108251169),(1224,1053965468308422689),(1225,12349530259),(1226,12282282131),(1227,113643749973274491781316633),(1228,596758434119136656263451410584),(1229,8892357587952935305373),(1230,136904768684149),(1231,136903694680169),(1232,14832787611),(1233,57128644878783260614418486),(1234,138553499295945),(1235,8264798946442770391065),(1236,1121528812863414441),(1237,64080595611957619311370374),(1238,1035928531287302278),(1239,8633783371911648034922),(1240,8412728725739240865937),(1241,14228807835),(1242,118209782194321),(1243,1085492869623087313),(1244,1135044010866049236),(1245,10335953035),(1246,44131105699797614385815567),(1247,136353267327054),(1248,14564352146),(1249,96217603424391),(1250,118210788769938),(1251,16644055130),(1252,1761415),(1253,15101264077),(1254,1117016417008984216),(1255,100617260679225),(1256,10403078286),(1257,4746638506657526256267359355887663),(1258,15101296841),(1259,139104060383445),(1260,221199),(1261,136128068501605072126751667825461067702278),(1262,123160135016604),(1263,118211594494102),(1264,123709823754385),(1265,68727597629496),(1266,576514084792107040),(1267,576511335945879578),(1268,1855553418979311648),(1269,1441220603993653277),(1270,916185040805901156987932467227),(1271,79170877267997),(1272,1026944424662892697),(1273,134702725243050),(1274,1121521666641600657),(1275,85768417263649),(1276,103366643826845),(1277,4280086028447740739658),(1278,13892763793),(1279,9335079445721964552407),(1280,12987052816778052313120),(1281,3408000),(1282,4722929486155286315037),(1283,96723215973969597569564704),(1284,1121521666642116812),(1285,1139536064882999453),(1286,9335174029561080512725),(1287,576493741612089370),(1288,576493191252230170),(1289,576491542320398358),(1290,118761685926023),(1291,16617114724944771795730637837180223498),(1292,15101296721),(1293,8486475169637500305608),(1294,126458870636646),(1295,1121520017039089872),(1296,8486331036855090659496),(1297,1121530463808970968),(1298,118207567044691),(1299,188431),(1300,75264524628593670587252920),(1301,15101239504),(1302,120956816359563),(1303,968376734692081697),(1304,16107880531),(1305,8486150848334338334799),(1306,8486322008206566809616),(1307,66524144861216),(1308,8117522241875204046988),(1309,123708816728209),(1310,1053937981860438159),(1311,123616539322239865447612450),(1312,53330273763357),(1313,8486331036855090684078),(1314,184175983083602),(1315,7017961338679986557122570189225990),(1316,9187564044322335940742),(1317,1139544861915447469),(1318,846779546498138282),(1319,2170475350252355925755882562535503),(1320,118210050629785),(1321,123709488234649),(1322,1261591),(1323,16617195862012337906097615151594356742),(1324,2028466291749552967052931537059858),(1325,32644945196747556865630287),(1326,1116991675178483841),(1327,12282085511),(1328,221207),(1329,15101263965),(1330,68723436552224),(1331,16617195862012337906097615703833329682),(1332,1085492869623152852),(1333,103366642786331),(1334,13872528070710125060121),(1335,3039579),(1336,10066550799),(1337,1121521666642116753),(1338,1139547061006074073),(1339,76473745636648624875774153),(1340,1121523865061097589),(1341,76473708734157127096631496),(1342,14430118089),(1343,127008090284233),(1344,127006076756103),(1345,203426094538802),(1346,16980074653),(1347,136905574121529),(1348,1121521666105204940),(1349,128657893892202),(1350,1135044011470029001),(1351,11806492736649853075488),(1352,1441220604195110944),(1353,1139547609687875765),(1354,138555176919241),(1355,70376529608786),(1356,7748470262960195641433),(1357,8486497687635838484680),(1358,968376736504135827),(1359,1080990366620311591),(1360,106390194929469433955590176),(1361,1121523865061040297),(1362,134702389682322),(1363,8892303539259110441160),(1364,1008919576698273825),(1365,76473708756678421285077164),(1366,1139547061341618381),(1367,1121523315305160857),(1368,1540281106246066198),(1369,86321730314382),(1370,1540281106246066246),(1371,12282183827),(1372,32342160285473544417697806),(1373,8486497688185728516296),(1374,1139547610225058000),(1375,1072111691360620170398830813226),(1376,136904298659993),(1377,648571678695759951),(1378,1058460825156141226),(1379,109414501771908560867213354),(1380,2974031),(1381,1441220608355901472),(1382,14315123789751940145186),(1383,1026944424931295389),(1384,1639378441399312428),(1385,11806492700365566509081),(1386,14905419600110645796898),(1387,102816485294234),(1388,819754099772031030),(1389,12617998490),(1390,100954161410918086504693774),(1391,12550643854),(1392,27506309415048039130251290),(1393,842273196279382070),(1394,123709823770769),(1395,123708548259985),(1396,103366643761299),(1397,1950085030084952078),(1398,6899906535768877908119),(1399,100615448510550),(1400,98416425255046),(1401,11437247068317056942099),(1402,963870386017198219),(1403,842273197621723275),(1404,118207634554970),(1405,1040432681274458250),(1406,1396148323836420134),(1407,83569394008097),(1408,8486511180284925698087),(1409,1026944424595808413),(1410,68723436568618),(1411,53330005327897),(1412,8412728726838685819080),(1413,827014676003959742973000204302),(1414,128649773473882),(1415,136905573990505),(1416,10537255051),(1417,1666395640982986802),(1418,576511335945920538),(1419,12550643862),(1421,544988887132012576),(1422,63145347830456800377835441619514777626),(1423,1139514620849135674),(1424,131953476337832),(1425,11745280135),(1426,11745304711),(1427,255041945181199821217651351566),(1428,819708464736944157),(1429,56826413423925238221193362),(1430,842269349062525062),(1431,103366643761291),(1432,1139547061005811892),(1433,12282183833),(1434,12282388627),(1435,138548934877277),(1436,9334894774494990540970),(1437,127558852591782),(1438,871584749912845593437014818848),(1439,1008891537675518010),(1440,6863013050369096958087),(1441,118209782104209),(1442,7140032177226189380179675566579744),(1443,968389380350853254),(1444,1008908581582118970),(1445,12322906976431257542726),(1446,576493741612130330),(1447,9298262516566905512115),(1448,788210208736026657),(1449,968374534997622918),(1450,968374534997680271),(1451,12617998475),(1452,1135030815652741276),(1453,56826413423925238221193367),(1454,1035927977034801206),(1455,9335151511563211866284),(1456,1139513522210095274),(1457,1135043461646057528),(1458,98416626581638),(1459,138553566240924),(1460,15100256345),(1461,1026944424327389329),(1462,576491541783379985),(1463,7969898747490334834833),(1464,9187564045973885362352),(1465,4722848418062922276878),(1466,123157517180982),(1467,8892357587952868196564),(1468,287229897765758639914271301661),(1469,12618608822715979259926),(1470,1932092624492609558),(1471,13355929156955920621615),(1472,1139513521673158810),(1473,9187528014429429596364),(1474,9335151509361906786461),(1475,131953878032435),(1476,828762946549137542),(1477,1117015863091470423),(1478,1117015867252736089),(1479,1080981022584717456),(1480,7896134288640320413774),(1481,1121515066753458342),(1482,8597218685024632193230),(1483,626471413208890032881357258924),(1484,557138306461838821665126088838),(1485,132506252288153),(1486,100949106403997718168084494),(1487,968376736503939206),(1488,94909310618569417463054383),(1489,7969822201690302128264),(1490,84122774093878),(1492,1711436585998450748),(1493,10268844167),(1494,1080994218401956011),(1495,1135007169776623670),(1496,1612347497450889254),(1497,837755302665371783),(1498,1139547610023592141),(1499,7600761199081552486428),(1500,1121521666642018508),(1501,13208337187767973437478),(1502,114912791191690),(1503,69520097645399546329940136),(1505,12282208403),(1506,75264635363083714307678375),(1507,100616790794378),(1508,11745280146),(1509,11745337483),(1510,11745280145),(1511,1040433780853498025),(1512,936828446616674440),(1513,1121530463808970936),(1514,828762948495360138),(1515,14020088512499241410589),(1516,15033442382),(1517,12618581870388051640342),(1518,8560262142083443318919),(1519,13355924648408021327914),(1520,103366643605651),(1521,1139543211641249949),(1522,1666395640378908759),(1523,8412728729038313152669),(1524,8412557571359201657000),(1525,1026919682631073959),(1526,6774904233079173723743311811403790),(1527,12618117932005862875158),(1528,101167351849095),(1529,69823878640316744065187990),(1530,102814740168732),(1531,1135044010865787060),(1532,6752206471942394576920),(1533,13892780056),(1534,136904298914000),(1535,12765583798204147130397),(1536,810742502202212376),(1537,927840490828922958),(1538,8486430115490425069607),(1540,1008919573410086987),(1541,8264843986837359870045),(1542,15033442405),(1543,702645114417979425),(1544,100953792403915246131601422),(1545,1504311682318065678),(1546,1035926881885814886),(1547,1892398),(1548,9150620988537844391975),(1549,70372771168304),(1550,828762948495401098),(1551,16711983320),(1552,792713258406600840),(1553,747786514375139103323181146126),(1554,16644964481),(1555,819738704729284624),(1556,1139547609419391129),(1557,1040432681274531983),(1558,1040432681274515591),(1559,963829149901381707),(1560,113812004118673),(1561,10537345171),(1562,11745312913),(1563,1914089222441812010),(1564,1396217593270296614),(1565,10537279627),(1566,1121530462734844057),(1567,123709555335313),(1568,8412728726288996737169),(1569,1026944424595398801),(1570,1026944420635943057),(1571,76473450448206100000374941),(1572,86321931640974),(1573,14362730582),(1574,1072111387911986396603986739214),(1575,69521167655635012883234963),(1576,792729753094307879),(1577,8892357563211104788625),(1578,111834936590391012962910258),(1579,112443752373287389384572978),(1580,1121528813669064924),(1581,1013427026764472460),(1582,1026944424863801489),(1583,544988887400505424),(1584,4624936612328326437093035213947016),(1585,9335174030110702182621),(1586,9335174027911947329752),(1587,5030634340138847922045896944132233),(1588,1139543211641364653),(1589,792356585258722914493660520480),(1590,1134986277444886544),(1591,138554572505149),(1592,123616354679154344234074141),(1593,123159664664662),(1594,136904768684089),(1595,927827290380263451),(1596,1693423836756484184),(1597,2629760),(1598,990878239617589387),(1599,1121528813870317752),(1600,534854176828936406932898627730),(1601,4722848400468722704410),(1602,9335043388333347782801),(1603,96723363809133164656787488),(1604,1139547609419653304),(1605,6789217056979600720008),(1606,827016490278240970144882221073),(1607,85771571437601),(1609,108202698242195238399959087),(1610,995412625906122888),(1611,13208332681419566997542),(1612,84672664182919),(1613,1121496924475957398),(1614,68916778546300497022845068),(1615,9150404814659709632569),(1616,810742502202245148),(1617,1558296054712688714),(1618,86321730297995),(1619,109411734719758510718410799),(1620,1558295504688332826),(1621,1080990360245231687),(1622,936852637952909448),(1623,13651032017342168522807),(1624,264950604278825019570458869839),(1625,122407096840672632358789126),(1626,13208350699117684908079),(1627,9150639005135377129515),(1628,1080992565912002603),(1629,131951596675105),(1631,9298122867041077305433),(1633,8486186877131357364311),(1634,927820694115704847),(1635,1080949682677227553),(1636,103366643761309),(1638,56826155056903920744022156),(1639,69521167673662056447795350),(1640,119310837670039),(1641,14429913271),(1642,1080981568514433113),(1643,13892821131),(1644,7896044216647773003834),(1645,1085497266528452713),(1646,12282110087),(1647,53198934853679317580349574),(1648,10537320587),(1649,9150512881256066572303),(1650,127005942538378),(1651,8264848490437457002592),(1652,32342566113846465032241174),(1653,8707921660866144460970),(1654,614090803336724210853124178064),(1655,1062978718367301770),(1656,13893034119),(1657,1085492869623152793),(1658,1035913683047768091),(1659,842273747645841542),(1660,8486466127797655748697),(1664,118209849516210),(1666,1040449725516800150),(1667,1117024664017354841),(1668,9150593984536695742522),(1669,1116958684795871261),(1672,837753100084658209),(1673,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521636,get4 s2521636 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521636 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e45448b2718e5 0x194c49f83a90766 0x16641a180b504b6 0x2f6432785d90b2e) (w 0x28742808245181a 0x2dd40e381f30302 0x7bc59c83f10396 0x167c2e5858d0c86)) (q (w 0x15cc2bb85711516 0x11f41e785ad09ee 0xc64487835b0aae 0x192430c823c816b) (w 0xfc412880b50dca 0x2f645ba8b390362 0x163412281c7143a 0xc6448785ad0b96))) (q (q (w 0xd6c2ab83cf0b3e 0x15dc2b88a8b08fa 0x190c0f784f70ae6 0x163630c8bd8816b) (w 0xd7415880fd18e5 0x163411e83d7034e 0x1b9437086490d0e 0x290c12b8c530b32)) (q (w 0x14043218549016a 0xf3c2cf85ad0b96 0xd6c2ab847d048a 0x15dc50e8a8b038e) (w 0x243c18c85730ae2 0x2d65ec864f09ee 0x15cc50e88dd1169 0x31cc1ef8bd909ee)))) (q (q (q (w 0x193c487825908e6 0xd6e05a84f708a6 0x7e41e98ac90aa5 0x15c45458501073a) (w 0xf3e5ec84f71162 0x194c12d8cd316e9 0x15342cc818103e6 0x1a0c4b289430aa6)) (q (w 0x2a2c280839d07a6 0x167c2e581cb0ae2 0xc6c18f85eb07e2 0x237463985f1079e) (w 0xefc2b98a1d116a 0x17641ad84030752 0x243c22983ed0632 0x21a41ef8bd909ee))) (q (q (w 0x72e05a838b0c9e 0x275c27b85870169 0xc6432780b504b2 0x2d60e5858d09ee) (w 0x2d40e5c577038d 0x262442a40b589ee 0xe6a1adc0b50c06 0xe6e05a831906a6)) (q (w 0xc621e7c9b70169 0xe6c1e7440391ae 0xe6e05a84f50806 0x12821e7c4c909f5) (w 0x155c34e8a750952 0x1bd452d840f0d1e 0xd6c48589c7073a 0x2d42298319130e))))) (q (q (q (q (w 0xd6e46083ed137e 0x68c0ce81a114b9 0x11ce2648aac8807 0x11cc2b8857306b5) (w 0xd6e05a83190806 0x1bd223ec0b51312 0x103c42184a1120e 0x209c2b984a9073a)) (q (w 0x201446b8817108e 0x114c1f6831908fa 0x2ed405a835b08f2 0x2d41ad839b0632) (w 0x103c55c435b8ae2 0x309423c881d07be 0x1c921cdc0b506b6 0xfdc1cd847d80ea))) (q (q (w 0x120c13e84c909f6 0x2d41ad85d7184a 0x1604429439b8632 0x1a7c34886f509eb) (w 0x2074229840f0942 0xd6c05a8c2508f2 0xe6e1ce839b038e 0x13ec1ef86a507a5)) (q (w 0x3094241827d0992 0xc6405a835b0bae 0x2cc0ff45498246 0x154c4f68217002a) (w 0x296c291804509be 0x214c56e850106ba 0x1b2c43d86870ff2 0x1a7425389430d26)))) (q (q (q (w 0xe7420784410d1e 0x1a742a484a68167 0x1104349868f0d0e 0x20741ce840f08a6) (w 0xd6c05a8c2508f2 0x2584538898483ff 0x114c0ff80d309ea 0x2d46128479103a)) (q (w 0x13ea0ffc39d06b6 0xb4c5f9421796d6 0xbf417f831f17d2 0xd5c2e6852889eb) (w 0x4dc57081c515f6 0x13d40918709026a 0x103c22981ef1972 0x286432341c58a06))) (q (q (w 0xc64264821712e2 0x120c2eb827d06a2 0x1d41ad80b5184a 0x85c3e78725038a) (w 0x12343a380d301b6 0x120c13e84c906a2 0xe742a283190bae 0x11e440e81ff038e)) (q (w 0x7161ad80b5184a 0x50429c8a870211 0x1da4590859f02d6 0x95c190831f0b36) (w 0x12343a382ff05fa 0x1a3c4a186970c4e 0x114c23c881d0882 0x9f42648a930246)))))) (q (q (q (q (q (w 0xd6c2eb8c250906 0x7e43f38319016a 0x7fc0e3839b03de 0x1104347869d094e) (w 0x20742078453038a 0xd6c05a8c2508f2 0x16f43924109873a 0x1924084821712e2)) (q (w 0x103c0e284410d2e 0xd4423c881d08a6 0x3094241827d0992 0xc6405a835b0bae) (w 0x2582084c1ff038e 0x214c10b872500ea 0xe740ff81c70212 0xd4423c881d08a6))) (q (q (w 0x3094241827d0992 0xc6405a835b0bae 0x202a084c35b105a 0x15f40e3414187da) (w 0x95c15687ce838b 0x8f42cd82bb034e 0x19bc3248943066a 0x214a0ffc6970d1e)) (q (w 0x1d40ff86f50af2 0x71c4b989370e4a 0x20b4207857d042e 0x17c42cf85cb0602) (w 0x114c42c85610bd6 0x12343a38479103a 0x120c13e84c906a2 0xc6405a85d7184a)))) (q (q (q (w 0x2d61ad81410212 0x1112084c4cd09f1 0x140452241ff881e 0x13da10bc40f0db2) (w 0x258a13ec0b509f2 0x1bb4250435b87fa 0xe6e1ae840f07a2 0xf5442c80750389)) (q (w 0x276425143d19696 0x1a3c343869d07aa 0x10d43a344f58d26 0x13d422280d301b6) (w 0x231c254838f1462 0x212c40e827d105a 0x10d618c80b509ee 0x1a143488a310889))) (q (q (w 0x226c3a380db07a2 0x9f441688c7086a 0x212c1ad8725103a 0x10d618c80b509ee) (w 0x216455c8075182d 0x346068811889eb 0x214c518857909e9 0x1f3c21a84f586ba)) (q (w 0x207413e882d0952 0x13dc425835b0e4a 0x13d221ac319016a 0x207413e882d0952) (w 0x14a606c834089eb 0x12842228459015e 0x28c455a87470b36 0x17542e782d50b3e))))) (q (q (q (q (w 0x12a44248797016a 0x20b442588c706f2 0x207418c84f704fa 0x4942944539984a) (w 0xe6c251844508b2 0x21243cb8a31156a 0x212c46383790952 0x9f42668769105a)) (q (w 0x1d1c40e831909ee 0xe3429b889b10a6 0x1a744a186910a72 0x13d41e886830d0a) (w 0x20b44638c25086a 0x212c1ad872504fa 0x49618c80b509ee 0xcd459083011495))) (q (q (w 0x19bc15a82cf12e6 0x216435e85d30afa 0x1ad4527851d0b3e 0x1c940b7882d0952) (w 0x13343b480b506b6 0x231c612853f0a56 0x212c27b831904fa 0x6cc22c89da866b)) (q (w 0x8f456e8ab5088a 0x1aec32486890d2a 0x6ce42487970d7a 0xe6402c893907ad) (w 0x1324254855519de 0xc6427b827d105a 0x81c2e487b48737 0x2c842b1839b112e)))) (q (q (q (w 0x6cc29081a71726 0x15f40e3897300ea 0xfb419a850110b2 0xd6c392882d06f2) (w 0x14ac2828853016a 0x9f44638c250a7e 0x6ce42584f70632 0x6cc0e386c30f9d)) (q (w 0x14ac65888590afa 0x214c13e882d0952 0x81c5ee8bb28367 0x228c1cd83771642) (w 0x20742668c2505a6 0xf7c44d80b506b6 0x28c442588c7024a 0xfb418c84f704fa))) (q (q (w 0xeec46a43358a0a 0x1d419a87cf01b6 0x1c942be81c712e6 0x17a42d685d506b6) (w 0x1d1c51881b30b9e 0x231c09283df1136 0x309440e84f71096 0xcd618c827d016a)) (q (w 0x21641ce850113f5 0x6cc2e7859f066a 0x12a461280b510a6 0x226c3a3881d105a) (w 0x212c463812507be 0xc6427b827d1462 0xf5c03a81c68367 0x128435086870b02))))))) (q (q (q (q (q (q (w 0x6cc2bc8859073a 0x1c9441684a91462 0xc6413e80b506b6 0xea0d9c4f71096) (w 0xe5c59d81e7003a 0xd7442985370baa 0xf7c44d81b306ae 0x309405a835b024a)) (q (w 0x13dc18c827d118e 0x2af200ec81d1096 0x9f4463801d14fa 0xc6461284f71096) (w 0xee2f48998803b 0xaec28081b10c2d 0x1cf45ba8a8b143a 0x2e542e741258c0a))) (q (q (w 0x22bc4b141b39446 0x243c13ec40303cf 0xcd600e80b50632 0x26dc5bb85c90075) (w 0x16b405a8c1f1212 0x79a01dc3190b56 0x2d418c8c73102e 0x29fc0924377803a)) (q (w 0x15dc0e38aa70ae2 0xec069844906ae 0x3f438183ed0366 0xddc01dc0b5089a) (w 0x101c00e840f066a 0xc6405a81e6824b 0x22d40928827003a 0x3f43834125824a)))) (q (q (q (w 0x162c3ca8419111a 0x15dc2ea81c7056a 0x2d42da85730ae2 0x8844584335921e) (w 0x31c2bb8571066a 0x10a44d0841b0012 0x1e6419a88b086ef 0x16ac20d80c7018a)) (q (w 0x243c2b885770bd6 0xcd600e83770632 0x16ac1b9c373082d 0xfb418c85eb06ef) (w 0xcd429a853b016a 0xdca1cbc90f003a 0x14ec29a83970852 0x7405a83ed066a))) (q (q (w 0xd846594335921e 0x14744338865094e 0x16a435b86a30dd2 0x15344b486c90d9a) (w 0x9d454988b10a02 0xfc450e841d0852 0x14ec29e853506aa 0x7418c85d90a56)) (q (w 0xe7448785b50c9e 0x26744b442759516 0x243c05a839d0a02 0xdcc2b98a1c86e7) (w 0x15942af8a8b04ea 0xc6419a85570ace 0x9d645a8125003a 0x1ad219ac5730039))))) (q (q (q (q (w 0xfc41ae822519b6 0x17ac36d8c730b3e 0x49418c803b0be2 0x28742b88a8b0a02) (w 0x744878275066a 0x31cc2cf8216872f 0xf7c10bc03b0bd6 0x287445a8319072e)) (q (w 0x9d419a85711516 0xc621cbc01d121e 0x2a2c50e88b5042e 0x243c13a83350ae2) (w 0x2a8c2c84217803a 0xe5c29e821707be 0x85e00e890f016a 0x31cc2cf8b0f1961))) (q (q (w 0x85c254803b13f6 0x15c4545839d0a02 0x287445a8125016a 0x744878275066a) (w 0xd740d98c728077 0x167c36486b70a3a 0xdcc4b4854d0a56 0x157c545839d0a02)) (q (w 0xcd450e803b0aae 0xc6448788b504ea 0x49400e80b507da 0x11602286068077) (w 0x48c2cd8a6f0945 0x14640f3412584ae 0xc6405a801d0076 0x79a0d9c0b50b9e)))) (q (q (q (w 0x7401d81b30a2a 0xec13e8319016a 0x7600e80b50632 0x59a01dcc650b21) (w 0x1404789790186 0x5020d9c0f30012 0x744028bd903ce 0x7618c83ed016a)) (q (w 0x248a05ac61d13d1 0x236c3dd4141826e 0x128a10bcc230fc6 0x1c443af4275881e) (w 0xce213ec01d0fba 0x5d45b6431998f6 0x1f5c09388e4866b 0xc04192831f0eb2))) (q (q (w 0x1ff407e844c86e7 0x300a1cbc407081e 0x174c2f682cf06e6 0x186c1cb8a970b3e) (w 0x1e9428087ff0c66 0x201c2b885771012 0x15dc3d243739352 0x300c2b38372872f)) (q (w 0x742b989a90c96 0x301443e43738aea 0x15dc06087a506ae 0x1ffc20787fd100e) (w 0x742cf8a970b56 0xe6e2ba83730ae6 0x14ac28f8c05072d 0x1adc403839b0b9e)))))) (q (q (q (q (q (w 0x15d42b983730e0a 0x15d44038501003a 0x15c440443738ae6 0xd8a1b9c57506e6) (w 0x1a542224363881e 0xe6e18f8568872f 0x280a1ddcbed07a5 0xfb620783d191da)) (q (w 0x17e21f8c01d0dfd 0x23cc45344038d0e 0x229a20bcbab1876 0xdb64798bab06da) (w 0x204c0bc84170e71 0x10d64f188208833 0xf040b5836d0e71 0x114c190843486db))) (q (q (w 0x229c5f0881f129e 0x310c03f8aef1312 0x2b7c4dd8b171476 0x1d6c1e08817188a) (w 0x1d6c1e0813106da 0xdb43ad841906da 0x5ec409436d8782 0xf0220cc36d0e32)) (q (w 0x2e3c51c44358262 0x2e6c5678cf28893 0x1d6c27bc81d09eb 0x10640ba816f0e72) (w 0xdb640b836d0e32 0x4a20cc81709ed 0xc0447a44f79666 0x28b4254814f0496)))) (q (q (q (w 0x1e9c1b684530216 0x105c38c84191026 0x3a4453804f1152 0x13dc0b188f302c2) (w 0xb45d18b2a8217 0xcec04b82b50602 0x92c33786211256 0x20442578820805b)) (q (w 0x25e25481550642 0x74278802d0d5d 0xfa4085809706da 0x21c02780570ffa) (w 0x1c640748073114e 0x105c599816102c6 0x22a43d384f711e6 0xb621a84191026))) (q (q (w 0x25e2e5828f05b9 0x542085c0991939 0xe2c06844178192 0xb439c40d18696) (w 0x106636585f88717 0x2d221ac61d0d51 0x7446d44f786da 0x1d6c15d838a8a0b)) (q (w 0xdb443580b50717 0x2b9c46345298f82 0x7430e453598ba 0x67c2d68b5e8a6f) (w 0xc6c4f985ec8a73 0x15160ea862c8a7f 0x21d2185c2990615 0x1ebc63f45498582))))) (q (q (q (q (w 0xc541c5456997a6 0x1f041b6833b067a 0x119c497867e8717 0x1d6c01687390576) (w 0x1df440a84bd0982 0x174a2c3c7c10fda 0x5162d585ef028a 0xb43ad8c71097d)) (q (w 0x237c5c68a010672 0x161c4108145103e 0x1df440a8249048e 0x9643d3836d0fda) (w 0x20742008813102e 0x207a016c4530952 0x14a451b8821028a 0x1aa433287c1005a))) (q (q (w 0x12a440b82590c3a 0x204c43c84530c7a 0xf7c1b6881d0802 0x1adc382402d9896) (w 0x15320a2c81b196a 0x1ff4294c557185e 0x206440d85010aea 0x15c42fc86cb0ae6)) (q (w 0x9141c54587903a 0x14ac41085870b22 0x1e9c2b98819028a 0x15c430e86650f82) (w 0x15621c5cc4b103a 0x1d40f787190a7e 0x9142c488db0472 0x20640d885750ffa)))) (q (q (q (w 0x14a42c842398ae6 0x1ff4009838b0472 0x14ac40d85010aea 0x1e9c2b98819028a) (w 0x1b2c31986490f82 0x312c40e85710bf2 0x1d461783d28027 0x4c1ef802d0e32)) (q (w 0x206c3fe88850d12 0x1e9c40e85710aea 0xbe2009c01d1896 0x1642016c2fb00b6) (w 0xe74253405b84b2 0x1efc3e68145881e 0x32e411f42398f86 0x14a655887c28717))) (q (q (w 0x14fe2fe84c10c79 0x156609383070bb9 0x161e0b7830707e1 0x16261ae8b7d1109) (w 0x5822c5c3b502c1 0x22432f458d974a 0x287c23c8aba8b2f 0x70438483468b53)) (q (w 0xc6c18f8b208b5b 0x16b60dc85ad0b9b 0x2fa4590828b055d 0x31522ebc1b91096) (w 0xad415782570c4a 0x18cc496866f0672 0x1c922f4c3010e0a 0x17a43b4816f179a)))))))) (q (q (q (q (q (q (q (w 0x175c18e801d0afa 0xd1a2d6c5ad0386 0x70438485ad0382 0x16b612280b4868f) (w 0xd1c159826f1791 0x1a9c38487b6868f 0xa941a380f301f2 0x2cc41645d7868e)) (q (w 0x3f43a3881d08c6 0x15f4405885901d6 0x34c11885830b02 0x1472059c34710be) (w 0x162435b8453133e 0x17a61ae85010e0a 0x185e2eb8c1d068d 0x248c21882931789))) (q (q (w 0x212c15481b905ee 0x1c2405985d7068e 0x185c10485810006 0x114c26f882c8373) (w 0x89459081e50baa 0x9ac42c850105fa 0xab42be824304ae 0x20742c088530372)) (q (w 0x34c07e8709010a 0xc05985d7068e 0x1d9a059c6170412 0x154a0dcc85d096e) (w 0xaf43f441e58832 0x1994326894c8413 0x246410588ac8527 0x106632b8c38868f)))) (q (q (q (w 0x228226fc2631421 0xc8466445d78106 0x12142458a7a8c2f 0x188619089f88c33) (w 0x1ca2313c20b165d 0x18b6122824b0152 0x202440384690ff9 0x246c41b46438ffe)) (q (w 0x192e22f870c8c8f 0x2832327c35d03fd 0xe6a32fc8d30bb6 0xee4562439b8992) (w 0x19fe07c8cf68773 0xf42b283f90b21 0x7b41c9810f1126 0x43e589882a807b))) (q (q (w 0x16ca0f6cb130ecd 0x33320abcb4f02ae 0x3ac137831d00ca 0x14f4385867f026e) (w 0x9ac152892117ee 0x2f6c60789e48b67 0x7449487050d22 0x33a43d446839842)) (q (w 0x1a163d387b30f62 0x1a3e39085890e31 0x1a4e2c489110881 0x1d6c1b6824b10d5) (w 0x190c34786931042 0x1a143828691125a 0x114c00e89bb0aea 0x4dc06982570b66))))) (q (q (q (q (w 0x19fc2b880fd0aee 0x16ce152826b0ad2 0x166a34bc04f02c5 0xa1417e469f9222) (w 0x1c2c33f8205026e 0x9ac4908bf70a7a 0x32fc41f4285854a 0x1a0c30e86f90bca)) (q (w 0x24a414282fd0602 0x7ac09b80d30d2e 0x7407e800301d6 0x14f4385867f040a) (w 0x167c135892117ee 0x7ae15285b30ba6 0x19618e806502ad 0x1a7c1ae81ff021d))) (q (q (w 0x2434589881a82af 0x1a44496864302ae 0x1940f589490e0a 0x16cc2e9859f169e) (w 0x14f4385801d0ae2 0x9ac12b8bf70ad2 0x3f4152892101a6 0xcea032c67f026e)) (q (w 0x1994321869306da 0x1c1430e8691125a 0x334459d8571003a 0x34c17e83010aea) (w 0x1a3a0abc45301fa 0x15d432141eb80ea 0x24b4324823b03d6 0x15cc34287050c66)))) (q (q (q (w 0x9440ab81ef0416 0x1744229803d048a 0x50429e89a9003a 0x15dc07e813700ca) (w 0xa9406982571242 0xf633f80030552 0x20ea032c01d1109 0x239c33f415799aa)) (q (w 0x166c207810e83d7 0x2ac45bd87fe821f 0x202a142c69503ff 0x214c00e88590bd2) (w 0x34c152803d03d6 0x15a64b986fe863b 0xc042cdc01d126e 0x1604385820505fa))) (q (q (w 0x140c001831d06e2 0x7ac49081371376 0x19fc01e80fd01d6 0x207413582a50552) (w 0x2ac20f5c0fd007a 0x26ec2cd42a582ae 0x15f43138301026e 0x19fc075803d03d6)) (q (w 0x7ae258863c807b 0x20ea154c4831911 0xc54387431d8d8e 0xb5424685d486e3) (w 0x2344e888a48907 0xdd62238374811b 0x77a223c127105d 0xf415841df8a4a)))))) (q (q (q (q (q (w 0x14960b580b48a07 0x216442984691059 0x16ce35c82708b37 0x15b42f4c19f1671) (w 0x1174277456d975a 0xab628182ac8cff 0x92c42c805b0e45 0x6f416882aa80b7)) (q (w 0xb4c15640ef81de 0x2f840b34503837a 0xdae238836a8d07 0x344a136c2cd04d9) (w 0x2fe43354685800a 0x17fe2ff8a8e8cd7 0x14a349c4cd09f5 0x17ec4cb40538c02))) (q (q (w 0x1a5e00487ee8c03 0x2a6a34fc0051359 0x60410046a18696 0x151628685448403) (w 0x1862068c38f01a1 0x15b42b54619891a 0x15b62fe8a048ad7 0x208a1a3c009068d)) (q (w 0x307c0f446a593a6 0x16e122805a83d3 0x9a21bbc5c706ed 0xdd461f42698c06) (w 0xf740b2857f0052 0xcea1eec3f30106 0xa41ba433b803a 0x14e2da80528053)))) (q (q (q (w 0x16a1bac0f7189d 0x3a44e1405b908e 0x2240dd82428c07 0x90e2c181c68377) (w 0x1512357c0d30881 0x143428f46b5848e 0xeee1dd8c108d77 0x179e115822d0bcd)) (q (w 0x230a35ec04f1999 0x280c20784a90d3a 0x77e1c381de8d87 0xe1e15786250561) (w 0xf444a1810f1221 0x32fc257873a821f 0x10ec27984f108be 0x1b2668887dc8c4b))) (q (q (w 0x1b3639a82cb0fd1 0x1eea1b2c3650bd5 0xaf442f42098412 0x10d459e45eb8f9e) (w 0x1b3e15e85fe886b 0x244c3aa83150fd5 0x1b7651b88628db7 0x30fa36fc35d087d)) (q (w 0x2d9c1f983dd1612 0x1b96655880a8dc3 0x11043e580db0e85 0x5bc38e46df8dbe) (w 0x462374cc8f0ebe 0xf9425c46ed805e 0x80225cc4ef09e6 0xbb4175804b0426))))) (q (q (q (q (w 0x1bfe15a8d008403 0x48210dc37f0435 0x34c5094121886e 0x4244ea8982886f) (w 0x261c6204707899a 0x30f23caca3b1316 0x227455d47a585aa 0x8942d747a788f2)) (q (w 0xe342c785408f53 0x89411485f08a83 0x13140d08b828b1f 0x13f23d7c58f0992) (w 0x15060cc87af0a82 0x48c09382fd0fc9 0x1efc2078b788f5f 0x1ec63ff87d70eb2))) (q (q (w 0x9142ea82b51835 0x1ece00e83070a82 0x1d4c207826307a1 0x163c26687b30eba) (w 0x89411485ed0b3e 0x249405a47b3803a 0x684122872b06b6 0x120c00e858f099a)) (q (w 0x15043d985d5056a 0x1496292873a8f6b 0x175415a87b50d86 0x91400e87b30906) (w 0x1492361c58f0a82 0xad400e8483048a 0x1eba241c5410baa 0x12841cc839d131a)))) (q (q (q (w 0xdcc3f345258946 0x1a74091852505fa 0x103c00e8a0313ce 0x163c254821f0906) (w 0x492241c2250452 0x1d7417e82f9081e 0x12a410f84830eaa 0x163c2f6859f099a)) (q (w 0x1d52092c2250452 0x87c2f444838bd2 0x14942db87b08f5f 0x12a40d08a030d3a) (w 0x103c3d785ed0b3e 0x163c26682290906 0x740928225043e 0x8a42f487da8453))) (q (q (w 0x49610f86c3024a 0x175415a801d09ed 0x4962a08245024a 0x304463838309f9) (w 0x163c26281a1024a 0x50e0a185a6824b 0x462114c39d07a5 0x231a146c11f051a)) (q (w 0x1d621c1c4cd0ec6 0x7e44044483860e 0x1496125858689ef 0x1cea2a0c1f90bb9) (w 0x100c1dd45878576 0x1ff41f687fe8b1f 0x20bc536873a87db 0x2822361c01d1022))))))) (q (q (q (q (q (q (w 0x20723d7c39b0342 0x1ebc130459b8b36 0x1a32130c365033e 0x1b043c188a708d2) (w 0x6840cc814119e2 0x742bf8705125a 0xc7c57482f904ae 0x3f44bf47af8446)) (q (w 0x106c1cd81a10f5e 0x88c18f8ae9098a 0x6844c447af84c2 0x68445f82608f63) (w 0x67c3d78b310f62 0x1ebe2bd839b063e 0xe6c2b1820719d5 0x2cc2c247b3863e))) (q (q (w 0x29fa3dac7af0f66 0x167c1f647b7930e 0xbf417d889704ae 0x1edc3fe8b150246) (w 0xe6c0d087ff118e 0xf421f6c4a9063e 0x1f062078b1514d6 0x167c00e84a9063e)) (q (w 0x206a3f7c81d04c2 0x48c58a801d0286 0xc7c3f7889705fa 0x1ecc3da83ed0952) (w 0x20b4130801d0f5e 0xfb43db88c687db 0x9841cd81a10f6a 0x231c4db8b7087db)))) (q (q (q (w 0x159c3d88125098a 0x68413083ed0b5e 0x30b2092c31f0736 0x14d441e426185aa) (w 0x5bc0b987490e4e 0x18da1f6c84d02d6 0x279443c8bb70962 0x1ebe165872a8c6f)) (q (w 0xae456680e30c15 0x1dc32240e3856e 0x37457947b183ee 0xeac1d9854c8f67) (w 0x75c0e7851e8757 0xece2fe86fc839f 0x147e39581730e79 0x147c0bc816b0ebd))) (q (q (w 0x1f9428087e28bfb 0x1ed65ae87cc8dfb 0x22023dbc45d10f1 0x1adc4aa47ef83f2) (w 0xf5c32287050a96 0x19ca2a5c35d0806 0x102c5ef804b06c2 0xf5c1d5837b0822)) (q (w 0x8a43a785010b4e 0x17e43658687073a 0x5521b0c8850d46 0x2402f80cf0522) (w 0xfa40bb8878819f 0x5de213811882ab 0x142c4128be51029 0x43c50142918a22))))) (q (q (q (q (w 0x1c842348722821f 0x25cc05a440b8e36 0xca665683288823 0x1102213cb0510c1) (w 0x145a046738d2a 0xb361668c8a8fe3 0x13f20bbc42d02ed 0x27c240acc1f1362)) (q (w 0x205e27e8c5d078a 0x1ab2410c1790cd5 0x1caa41fc0f301f2 0x1c0a3d7c7af0c02) (w 0x330c41b48678902 0x228e0448a5e9127 0x2002452c0f902cd 0x1daa0a1c8390286))) (q (q (w 0x15dc42f4447888e 0x1a45cb48a992a2 0x28ec5b5870718b6 0x14c2034c4cd09f6) (w 0x14c62b385910b92 0x21e425583e50cf5 0x1aac550846713ca 0xb1c05a45c9910a)) (q (w 0x18ac10d42c78492 0x22142b6853f0632 0xb04150453f8982 0x22b616a82ae8e0f) (w 0x80e10181250bd1 0x9a20f5c17303d5 0xc62458c2cb08c6 0x58a459c01d0b76)))) (q (q (q (w 0x25c444546bd8d7a 0x97c206859c916b 0x1b4436986070cee 0x8740ea855d0ca6) (w 0x22241be8049002e 0x18cc3248bb1047e 0x280c4a185f910f6 0x12628081e5075e)) (q (w 0x4f609f813d1751 0x1d1a09fcbfb0e6d 0x15cc3a3425f8ae2 0x11dc4638aac881b) (w 0x1d1c2aec479130e 0x95c37f46778e82 0x21d449685010b32 0x17ec3a287430e0a))) (q (q (w 0x21d2368c7490e96 0x1d2c2fd86d1129e 0x97c20684530e92 0x1d2c2d084790cee) (w 0x97e23c87490cee 0x1792206c5a10e91 0x21ba33bc25f14c6 0x19dc18a872b1336)) (q (w 0x97c3a0861d0df2 0x1d243a585fb081a 0x17ee12f84f8881b 0x97c2fd8a8d1575) (w 0x103612f889d081a 0x1032201c4031695 0x97c3a081e70ae6 0x249a2fdc747081b)))))) (q (q (q (q (q (w 0x58c0b0805701fa 0x1b4600e8a028cef 0x49c369c5a70d3a 0x13ec25484cd0e56) (w 0x1cdc2b887450e76 0xcc444446ff8e8e 0xd7c1ea472b8bba 0x13a4250834100f2)) (q (w 0x13ae22d84eb08aa 0x22fe25584ad11d1 0x1e0461d87ad0e5d 0x147c20787391183) (w 0x33c63e48c389b2 0x6a419885dc819f 0x234e03b81f70256 0x1a5435184eb0881))) (q (q (w 0x1cbc44280ab0d12 0x58c39c80d300fe 0x1cfc39688c102c2 0x13b2398cc350e62) (w 0x181c45f84a10796 0x110421f801906b2 0x1a2434a86a309d6 0x187444288d30d52)) (q (w 0x1cc21acc6050c66 0x1ce2275cc3b0c0a 0x13a446081650d5e 0x181444289e70d2a) (w 0x4bc096872f00fe 0x147c46184eb0246 0x279a274c4d90e7a 0xd6630283590252)))) (q (q (q (w 0xbaa09fc4e9027d 0x13a61318afd0466 0xf52275c13f0e75 0x3a406844ed8d16) (w 0x1d1c06d87ce8a3f 0x1cec231882e8c0b 0x110e2218445081e 0x187639e80db17b5)) (q (w 0x4a2aec55d03cd 0x7c01f468b881e 0x7e225811d070a 0x3201fc575100d) (w 0x20ba006cc0317be 0x184c539411d9562 0x2ac40094385957a 0x135a225c45308f2))) (q (q (w 0x1b84572835106a6 0x1afc04488a48c27 0x207a357c2fd000a 0x31c5788469168e) (w 0x24b442a86af0d62 0x20bc00e82570e0a 0x11a2063c57d10b6 0xd7441784430dc6)) (q (w 0x23f440f80d301d6 0x160c4068af701ce 0x15f442d825710aa 0x177c54b40c7818e) (w 0x17e4365854d0e9e 0xbfa073c01d073a 0x22407840c7818e 0x31c2b9885e8a9b))))) (q (q (q (q (w 0x13aa063c54d0482 0x168454b424181b6 0xf4a2a6c01d081e 0xadc10045df94b2) (w 0x6520e9c1d304c6 0x26f43bd420181d2 0x10de00e84368d5f 0x1afe51a80751809)) (q (w 0x279223ec47d1015 0x7423685491296 0xcf600e833c88db 0x13ca19bc01d066d) (w 0x7427744f3803a 0x170e00e85c289df 0x17022e2c01d0b89 0x742f145c1803a))) (q (q (w 0x13c600e84f08bc7 0xce22f2c01d0bc9 0x744f24339803a 0x1b8e00e8a128dc3) (w 0x18ca398c01d10e9 0x743824633803a 0x17e600e85f88e0b 0x1dba3a7c01d0e9d)) (q (w 0x74307476f803a 0x201e00e8ad28c1f 0x2dca43ac01d10f1 0x7443e4879803a) (w 0x221600e8a9690fb 0x283a31ec01d0c79 0x7458e48a5803a 0x1e2e00e878a9187)))) (q (q (q (w 0x31e2444c01d1111 0x7449548d3803a 0x177600e85dc91ab 0x2412271c01d09c5) (w 0x745a648db803a 0x237e00e8b4491bb 0x2db2472c01d1269 0x7404a48e9803a)) (q (w 0x69600e81a4812b 0x1912081c01d0205 0x745034645803a 0x23d600e89e691db) (w 0x2d247ec01d1629 0x7462640b5803a 0x6a600e81a8920b 0xcd210bc01d042d))) (q (q (w 0x7426f4335803a 0x1c4600e871089bf 0x1622483c01d18d5 0x740f24589803a) (w 0x19fe00e867e83cb 0x1892347c01d0d1d 0x741e84625803a 0x242e00e8c8687a3)) (q (w 0x18da2c7c01d0b1d 0x7421a4637803a 0x15a600e8568886b 0xc622acc01d0ab1) (w 0x746414319803a 0x152600e8548921b 0x1f0225cc01d0971 0x743d847c1803a))))))))) (q (q (q (q (q (q (q (q (w 0x16b600e85ac8f63 0x1502163c01d058d 0x740a14541803a 0x104600e84108287) (w 0x152a1b0c01d06c1 0x74087454b803a 0x172600e85c8821f 0x14fa0aac01d02a9)) (q (w 0x740f5453f803a 0x1ede00e87b683d7 0x100a024c01d0091 0x743954403803a) (w 0x1cae44387e6803b 0x584041812d0dd1 0x1854382490f82ca 0x246e685883c9227))) (q (q (w 0x1b4a491c4af0c79 0x5ac18c46d3896e 0x3f41ca8ae30576 0xc042c18bf50c6a) (w 0x16042cb8135026e 0x4d4596818b05f2 0x249a492c1370b2e 0x165c14b89250312)) (q (w 0xaec18c492b92de 0x24d65a988d8925f 0x24ae2cb892b12de 0x2496495892511dd) (w 0xbba489c9130545 0x49c25b830d1186 0xc361ef84f085df 0x1b8a461c94f0169)))) (q (q (q (w 0x140461b492b84c6 0x192431949398bf2 0x1d9c43e87649293 0x1f9443e87e29297) (w 0x108414083d092a3 0x1086319861b04ba 0x1f943f18cb50f75 0x258625486e092a7)) (q (w 0x1e1a09fc179027d 0x1e0467349638f02 0x1f745a486e092d3 0x25fe3738c5692e7) (w 0x162a4c1c2631219 0x5b4370458b974a 0x1f4c4a789e2930b 0x137452349978fa2))) (q (q (w 0x137603286a30d56 0x56c1d3857f0051 0x56e26484908053 0x1f121d3c12711f9) (w 0x120423c8733130a 0x12463a984530952 0x27fc3e2845312c1 0x27fc3e281730f92)) (q (w 0xc5437d49618f92 0x1f444b087d3130b 0x12463a984a90922 0x15b44a7847b0f89) (w 0x1f443a9845313c6 0x114c59486e092c3 0x227a4cdc7531333 0x1ccc389878115c6))))) (q (q (q (q (w 0x1d4c4cd816d02e2 0x5a44f087129337 0xd1c43c87cc933b 0x1f0c1ef88d90ee6) (w 0x58c27d896f00e6 0x266c3e289c915c6 0x5cc4cc44918922 0x267418c47738ea6)) (q (w 0x132423d85fb129e 0xc1c3b987c508f2 0x1f4c24887bb0ea6 0x253c0b9831890f3) (w 0x261c54488710f8a 0x1eec3a983070f92 0x5cc2b644918922 0x124443c875308a6))) (q (q (w 0x17ec0b589608adb 0x15b43e2847908f6 0x12463a9849110f2 0x1ccc2b6c5350e25) (w 0x21e63e4816b02de 0x12344f884730f9d 0x25863b987c50f92 0x23b412581cb0f9d)) (q (w 0x22124ccc5370cca 0x15c43a887b50b3e 0x26243e784c90ae6 0x21e420787c91332) (w 0x25843a987730f8a 0x1d4624880130f86 0xe9c25482e70f9d 0x58403f8ae290f3)))) (q (q (q (w 0x1c4c43c87bb02ca 0x1a5455880d30ea2 0x1f0c009845300ca 0x1d4c24887730f8a) (w 0x1a5422985288ea3 0x14a6248801300ca 0x12dc3b9c2e911f9 0x1d4c29480d30f86)) (q (w 0x124400987510fa6 0x14a627a87ce8923 0x1ba43cc7c90922 0x57c115804f0132) (w 0x1efa037c15102a6 0xed46548a5712ae 0x34c06b806f0246 0x1a8c21f84410032))) (q (q (w 0x4c032840f0d2a 0xd3c20e84710866 0x1ccc22987710f8e 0x124427d88790f86) (w 0x35e348870480df 0x29a43e741519562 0x265a037c7c900de 0x1bc43484cd1202)) (q (w 0x124422987c910f2 0xc1451f80b480df 0x169445985bb0cf6 0xf2c2a9422b8b46) (w 0x14ac0e3851d12ce 0x1f2c2bb87cd0f6a 0x1f3c2b985710b22 0x17e436587050d6e)))))) (q (q (q (q (q (w 0x1bc3e2887507be 0x5b43e2441d88a6 0x1f2450588c70ea6 0x1c4c3a883fc8b77) (w 0x1f14266875302d2 0xff639985bb02f2 0x5cc0b7856d0f89 0x16ee1fe856d8f92)) (q (w 0x1d4c266817b0f89 0x32446c467b8b76 0x2e9243ccca516de 0x282c43c88b39876) (w 0x5245b748798f92 0x282c43c8c9901d2 0x1fc0a641498f92 0x17c5d2414d9932))) (q (q (w 0x163243cc15f0142 0x5341da887900fa 0x282c01b814910d2 0x1d4c33d87130f92) (w 0x23620a4c3fd0b76 0x1f403f83b5082e 0xed204cc1630132 0x26604c814d9756)) (q (w 0x45c2f781e1012d 0x51c0a58ba50dda 0x28443c805f076a 0x162a04bc099014e) (w 0x25e04b807d00fe 0xed464280cb15b1 0x52404b802f006a 0x25c2b68752812f)))) (q (q (q (w 0x1f143a8835a812f 0x1ccc3e4875302da 0x1bc0844099812e 0x1ccc0bc80a78f8a) (w 0x29a04bc099012e 0x26604b871302f6 0x5c43e2875109f1 0x25c38980990ea6)) (q (w 0x91419b40978292 0x205c29b8c610cca 0x21a40888113022a 0x26615a87c918ba) (w 0xcdc053c5370cc9 0xc5415a82450197 0x51e3a980970fa6 0x1f404f80511375))) (q (q (w 0x2d6462e8c95174a 0x5ac39987c90132 0x1c4c04b87d3062a 0x1d4c0b987c502de) (w 0x48c47e4147828e 0x1c0c0af80130293 0x51c01a809b021a 0x26427e8b590852)) (q (w 0x1f0c62e84a9062a 0x25c0b587330fa6 0x5cc3e2816f0e26 0x58a04cc7c90ea6) (w 0x1c0c04d80130292 0x12a421784291456 0x5cc3e287c318ba 0x5bc38980350f92))))) (q (q (q (q (w 0x4363a9816b0e66 0x1f14086806f16b1 0x43604b875302e6 0x2e9446c80b9022d) (w 0x5ac399807d00fe 0x2643a9816f0e26 0x4845b540b9821a 0x205c050412190d2)) (q (w 0x26408680b90242 0x1f14399871318ba 0x1d4c0b9816b02de 0x2e9408b40998f92) (w 0x2640a681628173 0x1f403f88d8821b 0x434064c0c90243 0x43403e80b8828f))) (q (q (w 0x2e604c810d0192 0x27c050825904a9 0x42c14583288193 0x2c5c096815f029e) (w 0x25c3e481130222 0x272085c0b90132 0x2840648869044a 0x42c5e68121013e)) (q (w 0x44404c87c9069e 0x1f4204ec0b90226 0x1f2404e848713c6 0x114c15a80970fa6) (w 0x25c5d7409d8172 0x1ac24387d10e62 0xad404c87c9013a 0x26204ec0b908a6)))) (q (q (q (w 0x51c08c409f9166 0x27604c809d013e 0x26409083b511e1 0xbe086809d005e) (w 0x1f240bd85290f89 0xbe01787130132 0x1f2462181750e25 0x1bc01787330132)) (q (w 0x2640bc87c48133 0x2362017c02f0e66 0x26dc3e740999892 0x1f2427c84fd098e) (w 0x176c581409d80de 0x22a4175409f9202 0x164463a85ac8173 0x1412064c53b0ace))) (q (q (w 0x91412681c700ea 0x4361ff82e48217 0x98c3f487d90e61 0x46c06981118dc6) (w 0x66414b819f05ba 0x1bbc55886c28227 0x253432a864d0d2a 0x44c3648b8d0482)) (q (w 0x2772089c2970026 0x79c0894119864a 0x46444841138342 0x4661a585670b5e) (w 0x1ba41fc824f0a85 0x67c2d88355170a 0x4862b381a10332 0xf420a3c3ed0ed5))))))) (q (q (q (q (q (q (w 0x4443ec843d04c6 0x10e45c281470e62 0x159c08981190242 0x6840f382970026) (w 0x317c35287dc8223 0xf7c1b284a90396 0x51c12785750a86 0x159c0cc8b850dd2)) (q (w 0x6840f382970026 0x79c08c81110b3e 0xc942d741118342 0xe443d485908227) (w 0x21a4217815b06aa 0x24741b285670342 0x2cc2088c19f0222 0x44208cc19f063e))) (q (q (w 0x4462b381190ae2 0x150a090c4c906a9 0x6642f38cad006e 0x10b43814037844a) (w 0x96407688710236 0x1ba401b83f90bfa 0xb7419285670342 0x3a01bc199033e)) (q (w 0x157401b414b82de 0x17d201bc1a1052e 0xdc2d7414d8706 0x25ec11740378222) (w 0x159c127807d00c2 0xc9415e814680c3 0x1f7201bc5af006e 0xd62088c75502e6)))) (q (q (q (w 0x1d343b08757081e 0xfba0a7c9f702e6 0x98c46e85710f16 0x71c319861b0222) (w 0xc7c19283010aee 0x5b66318c5882b7 0x56e01b81a102b6 0x5c64798bab0329)) (q (w 0x53c00988711575 0xa5c25489dd0d4a 0x8bc03685f11552 0x71c0b88111041e) (w 0x15cc2fe857700c2 0x1ba412785710aea 0x1862b3815b0342 0x2f8a086c53b0219))) (q (q (w 0x159c0d0810d1416 0x43c53e8012829f 0x14ec2b985710b22 0x1c0c00941718b3e) (w 0x167c1e88407081e 0x2f8c26884870bda 0x5e4275871504c6 0x159c0d0829702f6)) (q (w 0x56c0a78941150a 0x1a2a0ccc03700c2 0x42c41b83d114fe 0xdcc2f6859f02e2) (w 0x2f8c2688a0b090e 0x208c3ee84d904c6 0x53c54281990e3a 0x56c0d0829700c2))))) (q (q (q (q (w 0xdc0b680370ace 0x159c20940378342 0x3245054061864a 0x3265f180370342) (w 0x1b641ab80c10025 0x208c41c88370806 0x15c42fc863d0d0e 0x15cc1b984cf0952)) (q (w 0xdc14b80c907be 0x1872060cbe300c2 0x4c38286e10d22 0x3042298a89090e) (w 0x1845f184a909a2 0x18601b81a1052e 0x44a060c40f07a1 0x246c3b5406180c2))) (q (q (w 0x2372064c63d0f6e 0xc2c62b410b860e 0x18c430886e70d8a 0xd82089c2b70572) (w 0x1f5c0e38bdf046a 0x17c425485750aee 0x44c05a83190602 0x1f543ba87e50fb6)) (q (w 0x159c10885d90fbe 0x1c1449686b7006e 0x22da0a7c5f90d96 0x1aec0d8815b8492) (w 0x2d42bb81c70362 0x5b638286b70422 0x5b408982990d75 0x167c2cc818304b6)))) (q (q (q (w 0x17640a7831f0bda 0x1adc01b85670422 0x20220a7c705125a 0xddc5ca416d8aea) (w 0x16c29d81718b8e 0x1f040f780131112 0x6c40b683c90bd2 0x12a42cf85ab038e)) (q (w 0xc7c2f885ed0aee 0x53c28086fd1056 0x15c42da8567052e 0x53e180831880b7) (w 0x159c2d781190412 0x16440b880128233 0x15d408682590f82 0x6842d688e90e42))) (q (q (w 0x167c2f884a91052 0xc7c2b385ed0b56 0x24444338012821b 0xfc414874f080e) (w 0x71c08682bb0e86 0xc7c2f885770952 0x15c402d87e310a2 0xdc2b382970232)) (q (w 0x33d40858764807f 0x15c4586811280b7 0xaf40938181104a 0xc1c388890305d6) (w 0x98c01b82110bb2 0x1adc319861b0cde 0xfc02d8705125a 0x14043b3410b80c2)))))) (q (q (q (q (q (w 0x167c2b881ec821b 0x44a08cc5670bda 0xc642b882bd021a 0x1d343b081190602) (w 0x1adc496805b0216 0x176401f82630e0a 0x15cc03080370422 0xae41248336806f)) (q (w 0x99417c893f0602 0xfe0f7825704b6 0x200202dc17917b5 0x48c09487a114ce) (w 0x1a8c22284a30942 0x19441987850d2a 0x1164411840f09b2 0xdb4275845f08c2))) (q (q (w 0x16a030c4cd0952 0x1334275806101ae 0x20dc2bc899080b7 0x27f4400860f0e9e) (w 0x5e4411840f09b2 0x1b2402d80d3020a 0x1334254836d09d6 0x10dc652405b950a)) (q (w 0x1843d6896280c3 0x1860bc82bb04c6 0x1b2403089b5005d 0x16c27584d9150a) (w 0xd0439b405b899a 0x14342d184a10e5a 0x1a8c06e80df01b6 0x1940a888e50e62)))) (q (q (q (w 0x1440af4061881e 0x35e11380a115ea 0xa5c06b808300c1 0x114c2da849506f2) (w 0x5ac3b1406189fa 0xe4c03040d78e82 0x13f45dc894f028e 0xdb406b86510bfa)) (q (w 0x20fc3b94061852e 0x2f44113410580fa 0x1cbc0a48ab68217 0x42c03e810502d6) (w 0xdb4030802f19ba 0x35c1ad839316d6 0xd6c4c386510bfa 0x194406b88c7131e))) (q (q (w 0x12a42fe84c50992 0x11ec381405b80b6 0x249c51e816280c3 0x41609b8af71232) (w 0x48444d851f0325 0x3282085c4c5033a 0x412086c71f02de 0x42c09b8b3304e2)) (q (w 0x434374805b11e6 0x5265c386e28233 0x240a480d301a1 0x3940ac816082db) (w 0x25c0b6810b02e3 0x2dc08c82b505a2 0x122c44d8b9b0072 0x16c086819d0242))))) (q (q (q (q (w 0x52201cc6e9098a 0xa545cc410b857a 0x51a086c19b051e 0x25c0698b9b0216) (w 0x226c1c7828d01d6 0x13140d181210916 0xb5c02d86e90072 0xe3c14680e9021a)) (q (w 0x484245889b071a 0x1ba401c84c50346 0xc6c5ab410b80b6 0x3a407281970216) (w 0x122c44d838f051a 0x16c01c81a30242 0x80201cc6e9098a 0x23cc2f480d1040a))) (q (q (w 0x42e44d819f024a 0x4360cf81710329 0x25a08cc0050a3d 0x34406980eb0292) (w 0x42c08c810d0012 0x2e6c1c780b7056a 0x684090848b1136 0x131402d8039033e)) (q (w 0x5bc3b540398dd2 0xbc34d40978e4e 0x34603787c508a6 0x1b7c37a84090985) (w 0x15cc3de87c70f96 0x4ec22983e50f9e 0xec403787c50922 0x1f245448013090e)))) (q (q (q (w 0x102421288848217 0x1efc2ba87ce821b 0x21d437080d10216 0x1bc3e28453005e) (w 0x1f3a085c7050d22 0x1ae448e41198ae6 0x12444d186210bde 0x486254806f0f8a)) (q (w 0x7d4133812905e1 0x19e4311819101c2 0x641bd87cd117e 0x1f3c0a88ab50ae2) (w 0xb2416288710026 0x1dc43e3894f0596 0x12ac43a87c90f7a 0x196c3828691095a))) (q (q (w 0x4843dd87d10da2 0x1b8408583fb0fa6 0xbc229806f0f8a 0xe0411540e18f86) (w 0x1f1c07088e50e62 0x12b443a87bd0ee2 0x1f4c09087bb0fa2 0x1f14370810b07f6)) (q (w 0x1f0c017845300de 0x134455687ce81c3 0x9e2085c0e10922 0xfac255892d0932) (w 0x21d4370870503ca 0xbc3de87c70f6a 0x1a0458541218f9a 0x1efc1f4807509e6)))))))) (q (q (q (q (q (q (w 0xbc4b381210afe 0x15c43e741218f3e 0x4862da83a90242 0xc8c56c82510839) (w 0x1f3c5f185650be2 0x38424884d1005e 0x4643da81e48293 0xe641d187cd12ce)) (q (w 0x24e208cc79f01c2 0x155c2b087cd12ce 0x4642bf83c70f96 0x1ac1ef81490f7e) (w 0x42c22981210e26 0x1f4c24884d10f86 0x1bc3e280e10f3e 0x1f14017845310ea))) (q (q (w 0x311c3e7410b80de 0xc843e48349069e 0x3843e984910216 0x42e2cb80d181a2) (w 0x42c5e587ad1269 0x262085c0d10922 0x21d45e58b251156 0xbc229810b0926)) (q (w 0xd2403787c50922 0x34411880e1069e 0x2245a8878680df 0x24b43824099810a) (w 0x3c0bd878681a3 0x42e5c8880081c3 0x23a208cc64b0e39 0xab45e741218596)))) (q (q (q (w 0xe743bd4149837e 0xce20b6cca90d82 0xe5c0324171857a 0x66625b82748307) (w 0x209a04dc09b02b1 0x1d3c402415982a2 0x211c46b85830952 0x160c40241e18afa)) (q (w 0x103c0f0879d01ce 0x211c3bf8c150a02 0x68c2be89250b02 0x78641381a1033a) (w 0x114c4bc80d302b1 0x213440289b919e2 0x11a42a680e704ae 0x14541a98c150a02))) (q (q (w 0x24b4413840f0f3a 0x68c0d0877f0e0a 0x15cc42540e7833a 0x212a0f6c1e101ce) (w 0x7b4100c8470ae2 0x83e15a8cd283db 0xd44426836b1371 0xc5437d851506a6)) (q (w 0x3f458b8763096e 0x68c0ce879d03da 0x333a0f6c8270342 0x2aec4e0847b05be) (w 0x212c2b9857506ea 0x68c0ce834d0b6a 0x3f40f688d703c2 0x21341b58c1e83c3))))) (q (q (q (q (w 0x21ca0f0c35103c2 0x16c18c82b50596 0x23f40918b330e82 0x12a418081e10efe) (w 0x14640f688d70bda 0x6840d1819d0a2e 0x1fc4d541e1904e 0x5d40b28bc30e3e)) (q (w 0x56418c80d301ae 0x6741a98351069a 0x1dfc3a081a10346 0x1e940ce81a30342) (w 0xad460f84530a32 0x53442740d79242 0xd341808309060e 0x35c0a6c5170a32))) (q (q (w 0xc9a06bc1e10fc2 0x68c2f688d7099a 0x56628b81a10a32 0x14040f6c5731085) (w 0x5643ce854d1096 0x6740d0877f104e 0x78406b884d0346 0x100438f40d78402)) (q (w 0x68c122824b0b22 0x145c28a81a1033a 0x56410780ca82b3 0x1f840a6884b0396) (w 0x212a06bc1e101ae 0x248464f415982b2 0x6840ce81a3056a 0xb6c2468c1e83c3)))) (q (q (q (w 0x2374530894c8403 0x18cc32b81e1029a 0x3202107c0d70f92 0x4143c680e9162e) (w 0x114c3a082570c7e 0x68c4f186010c12 0xd440d0819d069a 0x71a082c2e106a6)) (q (w 0xe40918211986a 0x32c18c88fd02b2 0x235c1808b1f0952 0xb84082884f11d6) (w 0x24b437882dd03c2 0x35c100884d0e0a 0x68c0d0877f081e 0x2342082c827033a))) (q (q (w 0xbac06f85a50426 0x32c094812b039a 0x98c4a687ab195e 0x1f840a688dd15fa) (w 0x784413877f020a 0x195c0d081a3033a 0x1c1449686330c36 0x35c3e48201109a)) (q (w 0x41610787e08197 0x1c7c4dd866d0f19 0x28bc0ba813115be 0x25bc20d80610e82) (w 0x24940e38159146e 0xd4c1a8834d020a 0x1f240d081a3033a 0x32c06b8201109a)))))) (q (q (q (q (q (w 0x1cc091888c8197 0x15d440283610b4e 0x1fcc3c4850901ce 0x32c41a8827095e) (w 0x68c0d0819d0f3a 0x146c368869d0aee 0x35c2b8884681af 0x15d401f800c81af)) (q (w 0x211c280887d0032 0x6c414e82a10ae2 0x1fcc28480d70f92 0x71c0d181a1033a) (w 0x259438286150aee 0x7b429b86650da2 0x327c06b81ec807f 0x67401f82b51242))) (q (q (w 0x3201fc1a30342 0x3628086d112ca 0x15d44238c1503f2 0x15dc0e385710ae6) (w 0x68c0ce803f0fc2 0x3460a403f8342 0x6740d185730aea 0x15c442381f90342)) (q (w 0x16fa006c577038e 0x14541f8863d048a 0x235c25483010a2e 0x23ac190876302e6) (w 0x20d401f800d0fc2 0x3fc3f8400d8196 0x32e16a8898807f 0x14d4006c00d1095)))) (q (q (q (w 0x1c7463684f081af 0x3fe0d8887c81cf 0x19241ea8c050479 0x41603286330d12) (w 0x2262094c00d0f29 0x1afc575412b8a7a 0xd520a6c8890c66 0x344624159801a)) (q (w 0x68600688c6833b 0x261a0d1c00d10e1 0x344db41e1801a 0x806006898883db) (w 0x2a107c00d13e1 0x34003400b801a 0x84e006886e800f 0x2af2112c00d14d1))) (q (q (w 0x343854227801a 0x8be0068b6a8457 0x2fa2120c00d16ed 0x34013424d801a) (w 0x93e006879a804f 0x27fa12ac00d1201 0x345f34259801a 0xa2e0068ace84f3)) (q (w 0x310a146c00d06b5 0x340f3428f801a 0xa56006848e83cf 0x28a20a0c00d0281) (w 0x3427a42c9801a 0xb5e006898a85a3 0x197a16dc00d17d5 0x342db42df801a))))) (q (q (w 0xc2e006861885cb 0x1a2190c00d13e9 0x3462c4069801a 0xc9600683848647) (w 0x27a193c00d0d65 0x36c383400d801a 0xca62ef83d4813f 0x67c16780270559)) (q (w 0x17fc0e98a90866f 0x21ec2fc41d38612 0x1e8a1a6c5230693 0x15c43fb857701fe) (w 0x1fe419f85730fea 0xd14068859c81ff 0x68c2570686 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,136904298848413),(7,657604719695413264),(9,14362787926),(14,2176927492972508094490),(15,4381532852081048213366829793575056),(19,6899911046515666509959),(20,8154438276061863305367),(22,8633923006042299809964),(23,12214255649),(27,139104395567159),(28,1139532212229767201),(29,626472924403049029917168238768),(30,1121499123834839191),(31,968376186748395655),(34,117570471080877648846643206),(35,3367548648892260790728930442054176270729756678),(36,168798166894700920821188868643951332343842),(41,1035928528602734689),(45,139103053217825),(46,13624287371),(48,123709488251033),(50,428),(52,76473413581746696365514897),(55,14564114486),(70,13892968595),(74,9150666050926625734753),(75,1116978479159509025),(76,1008902533597487137),(77,4564077014091612789087757596278927),(78,123707273224246),(79,11437526309087280939033),(83,321),(88,67133518578305132504567109716080394274),(89,131953946189999),(90,3758489632),(91,65289816507438526236926088),(92,777501306705948881646967545906),(93,116560246309013),(96,63777782030386),(99,1116995523670302840),(100,74961665660066904733777952),(101,1121523864993980569),(103,66498742205441671552966795),(104,1466435),(107,139103321661585),(112,8264798949741574537249),(113,7870322672225898957079418149060642),(115,106394770293986003725320208),(119,824256599686324359),(120,1116995522328051832),(127,548919),(128,7896026203352466604166),(129,9150620989089882620001),(130,569514684465960249142689521678),(132,139103322177693),(133,8265105228602035347534),(134,53882311598165),(135,1053968764427231282),(136,1008908581581832225),(137,503677388511116228506872133475945861709858),(140,8264825971336050040848),(142,12618689905101525147670),(144,544961395582771217),(146,1139534413333717165),(148,123709487816849),(149,9187564034427402395801),(153,6899906541816393212043),(158,14020088512495348850715),(159,1008889885925007393),(160,1139513522344231051),(161,70730425516595134570651674),(162,12765628834200756543514),(163,1139547055636545569),(164,1121523313157791913),(165,5387097863744825597981),(166,69520835506133846121111594),(167,12684034080),(168,50033685356566),(170,436897547668365329),(171,1080987070233772121),(172,14228750536),(173,487304289940056460222226387314046782455842),(174,84672462856327),(182,7018293141066930305647749385347098),(184,1441218405239021600),(187,959382729375531144),(190,80273610948643),(193,47834259308566),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(204,12765709898994048802842),(206,139103322103961),(208,139103322218696),(209,119311441690777),(210,129361814882669232803545114),(212,71946493676244855658828510660783128590),(213,2089335797133173826439968242941962),(214,13208413748962376736809),(217,8486430116046624153744),(219,10847144912192706764806),(220,9298212941231439978587),(221,792729753094529159),(226,1925166),(227,1425454),(228,1035923583082487942),(229,1974318),(231,1612345298024603689),(232,247615513981987629636415406086),(233,6491148537296048777568947217481760),(237,69520097640890996886749318),(238,109962371203209),(239,131957033328807),(240,123709622509772),(242,58830449360938),(243,139104395993304),(244,76171514195260714602135752),(245,53332421509149),(246,132506252378321),(254,13355924648406880313355),(255,12618608887587232473110),(256,136904298930380),(257,1139534413333651629),(260,1116994974383554617),(262,1053937981860438154),(263,123709622419609),(264,10335952942),(265,132506252443863),(267,747786514375157185341655736334),(269,25942769225122153660669548427196984680334556897306),(272,8633918497494601515146),(274,132506252443860),(275,139104932864208),(276,12322906976431257542670),(277,98968060395688),(279,123709286916241),(284,104580717400733504317603866),(288,1085491220020134100),(289,1695790),(294,842273747646120104),(295,1121520017106133149),(297,833263249520951440),(298,136904298856605),(300,1139534415615697111),(303,1013429227599626264),(304,1121523313090437255),(308,9335043359741414146080),(310,100617461899411),(312,100067639189650),(313,56221839838157080735432850),(314,1558296054712688666),(316,1013431426757615773),(318,96722330548270654896406560),(319,1819518574713471015),(321,846779546699481258),(322,15828342356412694454294),(325,123709890822301),(326,139103322177681),(327,123709554925713),(328,24832032869),(329,1445687919737495574),(330,9187564039927108395208),(338,846823530685482184692611080214),(339,1139539913106481325),(340,1139547610023633080),(342,1121499123901980838),(351,11437526291494759424041),(355,25841274978329),(356,9187564034978970435768),(358,6752323568832181616776),(360,132506251927705),(363,123709488234700),(365,98967590600871),(367,76473745650164372164190415),(370,139104932864207),(371,132506252443793),(372,1228827),(375,940939013525403961419945697309),(389,1139539913442271385),(390,1585381974309830688),(395,2515266397298923014271456770277404),(396,4026990624),(398,1080987069696835665),(400,136904298438801),(401,136905372737756),(402,139104932864145),(403,1121528813467705501),(404,55497297290311987246705503494408912910),(410,30789479899153),(411,1121499123834855559),(412,175925887434784),(413,175925887369248),(414,175925618933792),(416,2028466290842674116885172300431366),(419,1058448728984338571),(420,359),(422,56631426072614),(433,846849518089044367295929499720),(435,1121523315238314134),(438,14362001441),(440,702640715096104976),(442,8486470661088258408595),(451,76171514195260712118837398),(452,8486470661088258179206),(453,91282754872004453815599118),(458,118207634554904),(461,1139534414541709485),(463,1121520016703504534),(466,121509860958346),(467,414381199336103965),(469,1630361895557537869),(473,563013732344275036),(474,819741454247182390),(475,1630361895557636173),(476,129206643695786),(477,100953940049993599566864398),(480,14362820694),(487,139103322112205),(488,7785300018),(489,1504246261309063182),(490,1504246261309030414),(491,1504245711217672206),(492,113809789468807),(493,118211392782471),(494,123708951314577),(504,4026925088),(509,563003285842886688),(513,481935193277063238),(517,111834272426486779701772304),(518,1085491219684065304),(520,1080959577744670752),(523,8117274542246364078220),(524,1950160347436867622),(528,481930244065239087),(529,14430101639),(531,1135039051452530730),(533,16443400338),(536,76171514195260712118812839),(538,9150666008039900545056),(539,83016886444082),(543,1540279456911474758),(544,1540279456911474710),(545,12618689922693643943958),(546,1540278906820018198),(547,1116978477548396571),(548,4868323061667661309640852731199628),(549,103372345069028727178616854),(555,9150292205975515480184),(563,123314123386405014953541657),(564,13651072556336153288754),(566,76471494611385895008600089),(569,1139547061341659341),(574,1080977169930641423),(577,927827290380279867),(586,9150598488137800417432),(587,614085967264501865862003212471),(592,1558296054712647754),(594,1558296054712582170),(595,1558295504352788506),(604,8276094665860160089353458796740640),(607,123314123386407213708361757),(609,2515266406971510306941989988876316),(618,9335151502765642449052),(620,123155504037921),(621,100949106403997718168330257),(622,2454419179369554933787916356501510),(623,32439284351002),(624,65289816381322892860866696),(625,3948067150369521066031),(628,777520038636113978410867761199),(629,123155503128600),(630,1945599024791339022),(631,1585320401323098144),(632,1585320401323032608),(633,1585320401054597152),(635,8634004010904221769771),(641,1121499123834757255),(642,463901001410535438),(643,9335169510015715664027),(649,1441220604195176496),(658,32438747373585),(659,1396182408629755942),(663,13892788359),(664,626472924402940925382088851629),(665,1621361843598065704),(667,413),(668,9335174029561348718773),(671,20771215915279992792381778674554478618),(672,481918149437284378),(674,31738066224962816346259490),(675,626468388938715869480406302854),(676,544999332492271641),(677,32342566095827116572925966),(684,50031738830877),(685,13318999609771288756258),(692,1080959577744703520),(693,8855504637148823773366),(695,1135039063399170220),(707,83568923975735),(708,463919145969901590),(711,8634112172063478898702),(713,842258351462817825),(717,13651671607113934356530),(723,12765628834750780792858),(724,75264118786712700137881800),(729,1139531664219070610),(734,11142189231282564972561),(736,1693419988130267192),(737,1693419988130136120),(738,1693419987324829752),(740,1010189298781438891347935494169),(742,1139542659805175976),(747,118211392774289),(750,32989308600346),(752,76473192009122789901680778),(753,1711436585663037500),(754,1711436585662906428),(756,1139513522277163178),(757,136355549462585),(761,1139544860908814445),(763,1135039063399309484),(764,424),(765,123709487775768),(766,123155772538913),(767,1441220604195176480),(769,96217603448967),(770,1080963976328306711),(771,14351864145614343323654),(773,14315123789751604543522),(774,14942159955973048975366),(775,463920795304517711),(776,15089887040847405711394),(777,1135030815048302737),(778,3449143),(779,139100771664029),(781,3547451),(782,846818694612989590738297348151),(784,139100771729565),(786,106394769969700992501547040),(787,129205234262155),(788,24830951459),(789,3514653),(790,76170001111835024124420143),(791,127008090284167),(792,14794739135668052885538),(793,432),(794,8486470661086043586694),(795,7600761199081552543776),(796,411078048925822023393198867443441444667426),(797,3350823),(798,53332488618016),(800,1116992773615460380),(801,111834272426525270594928690),(802,463901001343385614),(803,1053968771675086944),(804,3547439),(807,12618036867212570648598),(808,85772108693537),(809,37480722140563735033741346),(811,3547447),(812,1639378441399263276),(813,3416379),(814,837755302798901281),(816,1135020366264647741),(817,80273610948709),(819,972895730502393991),(820,104581381609634144050708506),(821,824243954093621272),(822,14429577351),(823,3547457),(824,3187015),(825,1932092624492707862),(826,3579078226248215167005),(827,968376734557814923),(828,14942313105852063088706),(830,4036603678768488501333539082732380446903304226),(831,12987052816778924843040),(833,846779544618819726),(834,8486470650642897944723),(835,3481935),(836,3514703),(838,1035908187906162790),(839,69521130482871455388450832),(840,3449175),(841,139103322112157),(842,3514711),(843,76473192009125538680750227),(847,126456119541907),(848,1035949424760234190),(849,3514715),(851,131951194357894),(853,3514721),(854,702641815480746012),(855,62265066808017147323080719),(856,1116972981198831736),(858,31738066224962816346284066),(859,3449191),(862,56826155056903920744022155),(864,1053922586415644778),(865,13873068553795116367962),(867,1080977169931051089),(868,1008908581313396769),(869,3481963),(870,1116994972370288697),(871,11806479223651947700256),(872,416),(873,4612167953620597448730),(877,138550948626493),(878,9298275974030614200352),(880,53332488683552),(881,30790016974870),(882,1080990368231252039),(884,123155772473377),(888,3449209),(889,14429905050),(891,11585118278274758623261),(893,68727597662268),(894,1053968769124950074),(895,76472860062320446990147608),(896,8302030243598127038518),(897,118761685926041),(898,420),(900,131953945960582),(904,1441184320109936669),(917,131953878859837),(919,684627416971264024),(935,481935743771099215),(951,114860719424487787185266717),(955,837749804301860922),(957,927821796849270862),(960,14429593735),(961,80273610948698),(963,1008886590141939808),(965,481918149437308975),(968,13355924651156800397354),(972,1053958323832209555),(976,13892796561),(979,75264524637605818315497672),(982,14429692051),(983,113644783112542010760421404),(984,3800385095994014294027),(985,11437373171306787553299),(986,1053968768856514614),(987,544988887064903712),(988,12282175630),(1015,91277847448039477437923375),(1027,1441184319908610073),(1034,9187491977385200500881),(1040,6752206471939576045596),(1074,196819561537603),(1077,68722698223645),(1078,1117024664016846937),(1082,53332220182560),(1083,837770147146154130),(1085,3481959),(1086,58830784872486),(1087,100615380738099),(1088,11142297321521979711530),(1089,131951865110621),(1090,7785431122),(1091,131951864815675),(1092,26391433527334),(1093,11142315338119512449038),(1094,118209782169742),(1095,1396182408629731366),(1097,8486511163792654278743),(1098,118211527385238),(1099,139104596893867),(1102,132506252411087),(1103,14429667481),(1104,14429659278),(1105,12282355847),(1106,32989308665882),(1107,963850593868234838),(1110,1121496924475826326),(1111,132506252411081),(1112,9335043359741346840601),(1113,707149264271319094),(1114,91282754466637057448337422),(1115,59485386955573298366970991795922845730),(1116,1134987379708313724),(1117,837755852756664378),(1118,72538648572195291275821096),(1119,117269494288334069109948482),(1120,968360241749172248),(1121,1116992773346951200),(1124,1035927975893524519),(1125,1008919575892967457),(1126,118209245290641),(1127,3481903),(1129,206716307021912),(1130,1441182670238515217),(1132,819735405792378934),(1133,2213825487468333629454),(1134,32989308706842),(1135,871585959134056320822714048544),(1136,1040432131183337622),(1137,122408351372412926619615298),(1139,13893066891),(1140,30789479956497),(1142,11807033199947459985440),(1143,11745312907),(1144,10336018579),(1145,12550611091),(1146,50583642456090),(1147,824241204979908742),(1148,102814740168794),(1149,1116993322700849286),(1150,50583642497050),(1151,7600743172038122463310),(1154,130872972157180921396854798),(1155,96723215973965194959642656),(1156,9335174030110500782264),(1157,11807051246232075173920),(1158,481917599077490714),(1159,1008920126051999777),(1161,30239925518358),(1162,1035930179346415677),(1163,1135035759427665981),(1164,129205167079563),(1167,972895731307430035),(1169,563003285842821152),(1170,14429937839),(1171,842273197286178962),(1172,138553498763357),(1173,32439351566358),(1174,3449203),(1175,32989040082969),(1176,102265051635847),(1177,10537320595),(1178,968354193495605302),(1179,131951597060129),(1180,59380809392170),(1181,5387097863744825597977),(1182,6863013036624933150855),(1183,2170465435547780508135207559380998),(1185,3416435),(1186,11142315338119445266446),(1187,11806461172968749006865),(1188,303),(1189,8634112140176970268700),(1190,1396148323836420118),(1191,136351656902713),(1192,8634112156669644849190),(1193,886435798775119776134115835951),(1194,108202661326189092844003375),(1196,1053965467771551777),(1197,139104597278781),(1198,8523233532199885226119),(1199,11476877451),(1202,3416427),(1203,8633913996085943459883),(1204,8265109705263225643104),(1205,102265051529354),(1206,69520097640890996886749327),(1207,14429937811),(1208,131951059410991),(1209,8264979100320383057952),(1210,11806479189566281744401),(1211,8486470663288824971398),(1212,8486326530506415587462),(1214,968365739173101703),(1215,120906233110589793607516210),(1216,123709555384531),(1217,481917599413035034),(1218,68727597662237),(1222,129758144315562),(1223,85772108251169),(1224,1053965468308422689),(1225,12349530259),(1226,12282282131),(1234,138553499295945),(1235,8264798946442770391065),(1236,1121528812863414441),(1239,8633783371911648034922),(1241,14228807835),(1242,118209782194321),(1245,10335953035),(1250,118210788769938),(1252,1761415),(1253,15101264077),(1254,1117016417008984216),(1255,100617260679225),(1258,15101296841),(1263,118211594494102),(1264,123709823754385),(1265,68727597629496),(1269,1441220603993653277),(1271,79170877267997),(1278,13892763793),(1280,12987052816778052313120),(1286,9335174029561080512725),(1290,118761685926023),(1291,16617114724944771795730637837180223498),(1293,8486475169637500305608),(1296,8486331036855090659496),(1298,118207567044691),(1299,188431),(1301,15101239504),(1302,120956816359563),(1303,968376734692081697),(1305,8486150848334338334799),(1306,8486322008206566809616),(1307,66524144861216),(1308,8117522241875204046988),(1312,53330273763357),(1315,7017961338679986557122570189225990),(1316,9187564044322335940742),(1317,1139544861915447469),(1318,846779546498138282),(1320,118210050629785),(1321,123709488234649),(1322,1261591),(1323,16617195862012337906097615151594356742),(1328,221207),(1329,15101263965),(1330,68723436552224),(1338,1139547061006074073),(1339,76473745636648624875774153),(1340,1121523865061097589),(1342,14430118089),(1344,127006076756103),(1345,203426094538802),(1346,16980074653),(1350,1135044011470029001),(1354,138555176919241),(1356,7748470262960195641433),(1358,968376736504135827),(1359,1080990366620311591),(1362,134702389682322),(1364,1008919576698273825),(1365,76473708756678421285077164),(1366,1139547061341618381),(1367,1121523315305160857),(1368,1540281106246066198),(1369,86321730314382),(1370,1540281106246066246),(1371,12282183827),(1375,1072111691360620170398830813226),(1376,136904298659993),(1377,648571678695759951),(1379,109414501771908560867213354),(1381,1441220608355901472),(1382,14315123789751940145186),(1384,1639378441399312428),(1386,14905419600110645796898),(1387,102816485294234),(1389,12617998490),(1391,12550643854),(1394,123709823770769),(1396,103366643761299),(1398,6899906535768877908119),(1399,100615448510550),(1400,98416425255046),(1402,963870386017198219),(1404,118207634554970),(1405,1040432681274458250),(1406,1396148323836420134),(1407,83569394008097),(1408,8486511180284925698087),(1410,68723436568618),(1411,53330005327897),(1416,10537255051),(1419,12550643862),(1421,544988887132012576),(1425,11745280135),(1426,11745304711),(1430,842269349062525062),(1433,12282183833),(1434,12282388627),(1435,138548934877277),(1439,1008891537675518010),(1441,118209782104209),(1449,968374534997622918),(1450,968374534997680271),(1452,1135030815652741276),(1453,56826413423925238221193367),(1455,9335151511563211866284),(1456,1139513522210095274),(1457,1135043461646057528),(1458,98416626581638),(1459,138553566240924),(1460,15100256345),(1469,12618608822715979259926),(1471,13355929156955920621615),(1472,1139513521673158810),(1475,131953878032435),(1476,828762946549137542),(1477,1117015863091470423),(1478,1117015867252736089),(1479,1080981022584717456),(1482,8597218685024632193230),(1486,100949106403997718168084494),(1487,968376736503939206),(1488,94909310618569417463054383),(1492,1711436585998450748),(1493,10268844167),(1496,1612347497450889254),(1501,13208337187767973437478),(1502,114912791191690),(1503,69520097645399546329940136),(1505,12282208403),(1507,100616790794378),(1509,11745337483),(1510,11745280145),(1511,1040433780853498025),(1514,828762948495360138),(1515,14020088512499241410589),(1517,12618581870388051640342),(1527,12618117932005862875158),(1528,101167351849095),(1530,102814740168732),(1531,1135044010865787060),(1534,136904298914000),(1535,12765583798204147130397),(1536,810742502202212376),(1538,8486430115490425069607),(1540,1008919573410086987),(1541,8264843986837359870045),(1545,1504311682318065678),(1547,1892398),(1548,9150620988537844391975),(1555,819738704729284624),(1556,1139547609419391129),(1557,1040432681274531983),(1560,113812004118673),(1561,10537345171),(1565,10537279627),(1567,123709555335313),(1576,792729753094307879),(1579,112443752373287389384572978),(1587,5030634340138847922045896944132233),(1588,1139543211641364653),(1591,138554572505149),(1595,927827290380263451),(1599,1121528813870317752),(1606,827016490278240970144882221073),(1609,108202698242195238399959087),(1610,995412625906122888),(1611,13208332681419566997542),(1613,1121496924475957398),(1617,1558296054712688714),(1618,86321730297995),(1619,109411734719758510718410799),(1620,1558295504688332826),(1625,122407096840672632358789126),(1626,13208350699117684908079),(1627,9150639005135377129515),(1628,1080992565912002603),(1629,131951596675105),(1634,927820694115704847),(1635,1080949682677227553),(1641,14429913271),(1642,1080981568514433113),(1643,13892821131),(1644,7896044216647773003834),(1646,12282110087),(1647,53198934853679317580349574),(1648,10537320587),(1649,9150512881256066572303),(1650,127005942538378),(1654,614090803336724210853124178064),(1656,13893034119),(1659,842273747645841542),(1660,8486466127797655748697),(1666,1040449725516800150),(1667,1117024664017354841),(1668,9150593984536695742522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521636 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd361a2833f0699 0x1fd41a8c5730ff1 0x34415981a7069a 0x1a2403240d181fa) (w 0x1ef21a9c3d7069b 0x1fea068c0ff01a2 0x114c2dc852b0b9e 0x167c35b843f10ca)) (q (w 0x19444287050d2a 0x1fd41a18345067e 0x34606887ed06a2 0x151207fc503000d) (w 0xcfe2e285c30b4a 0xd0e10e82490ca5 0xb1c12382770c21 0x2c1c2e486e30632))) (q (q (w 0xd1606881790576 0x1c421a8c9e103c1 0x5d446a435582d6 0x1b84258882c86b3) (w 0x217c36787e686b7 0xc621b0c8610f9e 0x1dc30343658bd6 0x1f9a03bc0d100f2)) (q (w 0x8fc0f782e305f2 0x2bc13b8acd00ee 0xa8414e8a3704ae 0x1f3c54f885f0bd6) (w 0x185440588490f2e 0xc042fc88cf0e0a 0xb1c308407786ca 0x1e5c42480d10b92)))) (q (q (q (w 0xdae41d8cbb0e8e 0x222406c863b036d 0x8540a885c9160e 0x2074424818f048e) (w 0x34466a851b0e8e 0x9dc14080c081b3 0x207427280d906d6 0x3fe19b80fe81b3)) (q (w 0xf5c04880930679 0x17e4343839d0806 0x1a62048c6330cde 0x11bc1eb84a7008a) (w 0x1e3a022c0d10682 0x24e0bf8185192e 0x13ca0c2c8931031 0x34450b418f88be))) (q (q (w 0x1c1268b60836f 0xa06395831884ef 0xa6e43e829b0889 0xdae42c89491115) (w 0x2a61ef82450151 0x1d1c41d815702a9 0xdce280885882ab 0x23a149c2930e21)) (q (w 0x24002819d01ae 0x202c114885886ef 0x13bc35581a48453 0x1f9c44181731532) (w 0xe0642f872b0ed2 0x20b403083a71039 0xe0441d87690fce 0x1c2409680c3115a))))) (q (q (q (q (w 0x144788123018a 0x15f42c7438381ca 0x13e427d847b07be 0x6741bb880b11c2) (w 0xe0c25484b710c2 0xe0441d816500e6 0x48c072882d115a 0x1438480c50186)) (q (w 0xdde478812d0ed2 0xe0603286890651 0x20b21c1c72b11b9 0xe0c3e7438591fa) (w 0x1c2409687e706ee 0xdde00288f10246 0xe0e4418cc709dd 0xa4a1acc2bb06b1))) (q (q (w 0x1f3c39281690576 0x218416f822682d3 0x1da41c186f71076 0x41c160885f0f5a) (w 0x15fc54f8afd0546 0x98c1bb8747038e 0x186c32b85370d52 0x160c41687cf0c66)) (q (w 0x2342bf869e8527 0x21fc452408d8526 0x1da4395812706aa 0xa4e29b866505c2) (w 0x20b41bb87471786 0x18144fe816885bf 0xb7c046881d0ed2 0x23649983770e8e)))) (q (q (q (w 0x1e8439283590485 0x55c1c141698e8e 0xddc0b442df9076 0x1f3c29b8665017a) (w 0xa92046c08d01e6 0x207430280650d2a 0x2fbc42f40bd852e 0x1a543a380bd0642)) (q (w 0x2074302882d00ca 0x2f614b83770f5a 0x9520b4c1511059 0x116442f838107be) (w 0x58c039816908c6 0x181405e872502aa 0x1e5c05587ad103a 0x20b41bb87471092))) (q (q (w 0xa5c096808d1016 0x2f45e187ce817b 0xe0c5128bfe817b 0x1da4416883b05be) (w 0x1d1c079829282ab 0x95641680bd06ee 0xf7c27d84c916c5 0xd5c42f83d50582)) (q (w 0x11441cf845303c2 0x314039880b089a 0x194344816112d6 0xddc3a3800901ea) (w 0x1f3c05e808d05c2 0xf7c1c0429384aa 0x5a4229845909fa 0x2074302896b00e6)))))) (q (q (q (q (q (w 0x1e5c05580090526 0xb841bb87471092 0x20b405e808d1016 0x55c1ad408d84aa) (w 0x1a8c0aa42559076 0x3d429b80650d52 0x23441d8cc704aa 0x2361bb80bd0ed2)) (q (w 0x2f6046896f0fcd 0x1b8443086211105 0x20b41378cbb07f6 0x55c41d808d0fce) (w 0x5420aac377017a 0x20740ab81550c0a 0x2f61bb882d017a 0x217a04fc1b1013d))) (q (q (w 0x1f3c16580f31936 0xc042e6892f0632 0x4d41bb874705f6 0x1f3a0aac08d0fce) (w 0x554637892f156e 0x1f9c09a83770e8e 0x240028b65011a 0x5ac04687e7026a)) (q (w 0x5563b483770e8e 0xf7c12783291015 0x116442f84fd09f2 0x2ac0a88bef08a6) (w 0x1d1c41688490f2e 0x2b7c03980d306ee 0x1a2458b80f5103a 0x2f40aa80650d2a)))) (q (q (q (w 0xb5a046c08d0fce 0x34449f40bd879e 0x93e068860c82ab 0x19e212ac0d10985) (w 0x344303426f81a2 0x606880008527 0x238a0d5c0d10355 0x34402342a581a2)) (q (w 0xd6e06884be808f 0x119a1bbc0d11965 0x3440d4438181a2 0x86e068821a8353) (w 0x14fa1c6c0d10971 0x344024439181a2 0x34606888be8093 0xe4e31986570541))) (q (q (w 0x4fa1cbc16f0ed1 0xc9c191413f89ca 0xc9e30e88128647 0x216a1ccc0090d79) (w 0x21743e687e50d9e 0xe8e12585bc873f 0x19ca1a4c3491761 0x152437180650b2a)) (q (w 0xa7a160c2c101b6 0xa7e15e85c30b2a 0x218a1d3c5ff0e51 0x7f21d4c74b0596) (w 0x2c9435341fd8742 0xf043a3889f025e 0xa4c05580dd01aa 0x1f9c39583030c16))))) (q (q (q (q (w 0xbb206ac7971092 0x44a025c2eb0096 0x1404182887b125a 0xfc42fc8705016a) (w 0x212442c8a3714ca 0xcbc17542ed8f2e 0x18cc30a861b129a 0x24e21d0c2630e0a)) (q (w 0x34c32740498092 0xd0622a8340878f 0xe4618a839107e1 0x1f3a1a9c35d06a5) (w 0xad405a43cf970e 0x9a6254826887af 0xf841e983ad0c79 0x305a1d6c0650d12))) (q (q (w 0x15e436043d395aa 0xfbe3d6896887db 0x25bc59f89bb0f0d 0xd421fcc78105c2) (w 0x28e212cc28d04b2 0xa2a1a8c47104f2 0x2c0448943fd94fa 0x104e2408c2887ff)) (q (w 0x1076390817b106d 0x223a212c66d02c9 0x146c058824f035e 0x51c4698977057e) (w 0x1bbc4e484530902 0x24b431986570a6e 0x7dc36d81c70e0a 0x260c46e818103e2)))) (q (q (q (w 0x48c07684df04c6 0x71c09c80c50156 0xf54054823c8163 0x19431986890c92) (w 0x4541ab82db00da 0x1a7c24b81a7037e 0xbc13689951326 0x2f340e381110162)) (q (w 0x1204554807301da 0x1c0c23f81a308ea 0x1ba409c80c50106 0x17f407681650bfa) (w 0x1b62fe80ed02c2 0x3b4036807d02c9 0xfbc036c5fd0dd2 0x3b409f8af88153))) (q (q (w 0x4562b986a68163 0x11d438184150c6a 0x2bfa0d1c0b11392 0x2a40d181bf827e) (w 0x6fa0d1c06d1876 0x46a0f8c0a901da 0x18cc23a80cd0832 0x1e0c0e381b1027e)) (q (w 0x2acc2c1868d1176 0x7c4652857f02be 0x272405481a30106 0x2a603689b5005e) (w 0x3364fe8c3b0161 0x28405281e30081 0x28609780ce8083 0x134c4d283bd0081))))))) (q (q (q (q (q (q (w 0x1f402f80a100b6 0x17e4e480ed0162 0xfb2050c12d082d 0x26d401786351306) (w 0x329403580a10eee 0x2f340e380cd1392 0x1e2c360406b85d2 0x22e42aa82630612)) (q (w 0x1eb40c681890eee 0x1ac1d284d10786 0x27240df8bcd038e 0x17c65289b5005e) (w 0x1ae03680a9019a 0x1eb420d89df02b1 0x1ac03680a900be 0x38202fc06d07de))) (q (q (w 0x3b467089c90f5a 0x17e036805f09b2 0x1ae0f083fd09f1 0x18444a842902b1) (w 0x13e4035865101da 0x5d438a406b83c2 0x4bc033835080db 0x11ec12f893b08f6)) (q (w 0x272426587ad09fe 0x13f423d865080cf 0x28403382d68143 0x227c04d88a080cf) (w 0x5d42fd839508f6 0x272400781970326 0x84c224409b8f5a 0x132c03540a1913e)))) (q (q (q (w 0x335c588804f0142 0x19e033809b025e 0x15409c80c500c1 0x194407688a102c2) (w 0xb72030c05f00ce 0x46c01a8b43032e 0x1c0c2168177082a 0x11ec40a89c9045e)) (q (w 0xd623d84fd01da 0x5ac3b586fb0ed9 0x13ec25482790db6 0x17ec27e8479017a) (w 0x3d448f4067806a 0x10044e4822f0d4e 0x17c03383f703c2 0x5ac3b4406780c2))) (q (q (w 0x30ec2fd840100d7 0x26e02f806100ce 0x78404d89810e05 0x18402f83f7045e) (w 0x78403180408137 0x272452984fd08ee 0x184033809b00fa 0x234353404180be)) (q (w 0x2374197892a80bf 0x5d44508c0080c3 0x23c0cb8193032a 0x1044b78925001e) (w 0x4a451740639392 0x18e0318041006a 0x25bc03181370ced 0x24ec1ca40638082))))) (q (q (q (q (w 0x18c4738b171862 0x19e4e4804112de 0x28bc35680350295 0x272403188e700ce) (w 0x58201ac04112de 0x1ba407683f90b26 0xd402089c90bfa 0x13640bc83ee80c7)) (q (w 0xd40318a5109d6 0xd143c140358082 0x198c49281c70083 0x2304069896f02fa) (w 0x1dec4da88d914a2 0x2c5c07d896f1862 0xe4a031c3f91876 0x34c1ca81b10576))) (q (q (w 0x71c0b2868d00cf 0x23642c180830afe 0x1041ca409b8f02 0x5f4331816501a6) (w 0x15c436040418f5a 0x1a3432281f90d4e 0x28403980408143 0x4543d6877b0eee)) (q (w 0x30ec04d88d9038e 0x1064da87810f5a 0x195c150824518a1 0x18cc15d8b0701a6) (w 0x233404088c102ca 0x30ec46c81890082 0x26d43c087ad07de 0xaec150404180c6)))) (q (q (q (w 0x26e1b789c480c7 0x3944d740a181f6 0x4b436040a582c2 0x1d9c5d580a5025e) (w 0x13944c8895902e6 0x5400b887c814b 0x2a613783d2802f 0x1efc3e1860f0f95)) (q (w 0x2f613486e08163 0x1854348829f0881 0x19c406840c58de2 0x1a5455a837b06c6) (w 0x33603286e110ea 0x1c1406d869103fd 0x31408e40b18162 0x183c56140cf8d22))) (q (q (w 0x250c1e7859a81a3 0x19940e940f58da2 0x456368865b0a6e 0x46e0c0817f047d) (w 0xd5208ec13d0331 0x278c3f5412d8596 0x2b9209cc7e90412 0x7e431c413d899a)) (q (w 0xf8425e84f0827f 0x18441c0838c8297 0x1bea0a5c14b0586 0x1fac3aa86db0982) (w 0x57e33f885e82b3 0x32a20a1c1431045 0x20320bbc8231812 0x14c091882f028a)))))) (q (q (q (q (q (w 0x5dc41c41458206 0x21043c7813e82fb 0x19640f2413f90a2 0x1bac62b82e30a9e) (w 0xc0c18286110dae 0x153a0c6c705125a 0xd220c9c1f5043a 0x2d40c681d5039a)) (q (w 0x19f20ccc5010632 0x1d343b0850103f2 0x1d1a0d1c7670eca 0xc2c08441bf8596) (w 0x119413786d4839b 0x1b841d5837f15a2 0x143c2f141d38c7a 0x193c41741e38a22))) (q (q (w 0xe741a941f190aa 0x7de168874a83eb 0x1c5439a80d70fd5 0x6640c9811283ff) (w 0x45442e42098a02 0x2c1442b4115908a 0x82610482ec843b 0x1012117c8ff1019)) (q (w 0x20e212fc4fb13aa 0x193c3eb40a5814a 0x187a134c7e30fb6 0x17ca000c07b0002) (w 0x12741e885510b3e 0x1b444b284a90936 0x108424f82f080f7 0x976319861b04ba)))) (q (q (q (w 0x10d431e88cd0639 0x2184177876884db 0x19435187e7105a 0x14dc37c86330c36) (w 0xafe3d7876a853f 0x20ba160c4630581 0xb0e3f488630ede 0x84c13c88af0515)) (q (w 0x3a401984e08427 0x7060e081c68067 0x23a044c089038d 0x8c4106408f8462) (w 0x70e0e181c6841b 0x71a042c085038d 0x8c42c240818102 0x72611881c884f3))) (q (q (w 0x1e62129c23104a5 0x8c40ed428b8462 0xb5e118897883b7 0x25b216dc2310bc1) (w 0x2c940e342dd8462 0xbc65ea81c685df 0x71a1a8c2311491 0x8c45104353979a)) (q (w 0xd8e1188bbe86ab 0x1a7a1b7c2310d09 0x23bc0e3437b8462 0xe3611885468703) (w 0xdd2110c2310441 0x8c40d943758462 0xe4e11886968367 0x71a016c2310059))))) (q (q (q (q (w 0x6ec0e340b38166 0xe5630181c68377 0x10421d5c2310ad1 0x2f2c0e342318462) (w 0x80e10181c6877b 0x71a063c0c7038d 0x24940e343d3965a 0x26604c81c687db)) (q (w 0x71a06ac0d5038d 0x228c0e343ef9646 0x9b613681c687ef 0xdb201fc03f038d) (w 0x2da44f141c7806a 0xfe618083f086db 0x1ba21fec2bd13c5 0xbbc35344119866))) (q (q (w 0x6c45c3829c882b 0x71415e86330cae 0x15c442f857110a6 0x174c5418b94882f) (w 0x37c02344198baa 0x220415187b30302 0x1662023c2e30362 0x10620c0c5110a16)) (q (w 0x37c14942e38902 0x1d1c17180130f66 0x38c3d882b50576 0x202c1e78afd0546) (w 0x212442987e7153e 0x195c32482970f2e 0x15ec382892d0c66 0x29e2171c417038a)))) (q (q (q (w 0x101c29083d10a56 0x34c227844d06ae 0x1adc31986570546 0x10438a43cf8e0a) (w 0xf3e24083ce87a3 0xbbc38a88bb0421 0x1f74364811102f6 0x13e454a81e88423)) (q (w 0x1c5220bc47917fa 0x1d54246816f187e 0x15c417144198cba 0x9ec15c804685c7) (w 0x19241f880b51102 0x2272023c6330cae 0x25543eb441b891a 0x23a41d344218fc6))) (q (q (w 0x33622e80cc874f 0x1d22171c57905c5 0xe427c442981b6 0x1ca2216c30b01ae) (w 0x1d72217c76d02de 0x734216443593de 0xcc411b81a8839b 0x58409188a509be)) (q (w 0x37457e818102fe 0x1b8c32b892d01a6 0x98c0e386330e0a 0x186c27485128353) (w 0x10b6184866f0cae 0x10e606f81af0545 0x18220cc00d0831 0x57c00940618246)))))))) (q (q (q (q (q (q (q (w 0x64c45e426d84da 0x202c0d685a51402 0x9b41db885f05da 0x259435b85370d52) (w 0x16642ce841f0da2 0x24b414b88530a02 0x216441d82630e0a 0xede020831c84db)) (q (w 0x1adc3cb820910a5 0x98c0c086d112ca 0x2164104c705125a 0x1764121826d0b6a) (w 0x248a136c7e705c6 0x2184416829f076e 0x90c08a829701ea 0x20ec3f382e304da))) (q (q (w 0x58c0698060822b 0xc741dd406182ca 0x190c03080730102 0x1c1449680650d12) (w 0x8441218263006a 0x214a08ac2e3022a 0x5c405c426d86e6 0x18cc30d85370cca)) (q (w 0x35205cc26305c6 0x223c0fe894d036a 0x64c0d682bd02e2 0xbb4405820904da) (w 0x19942ec885310b2 0x1adc31986570a6e 0xb8c36889650e0a 0x35612187e704c6)))) (q (q (q (w 0x35407a841706c1 0xb8c29b8665052e 0xa5c07a40d5822a 0x35606a803505c6) (w 0x554318826512fd 0x456171885881eb 0x6c43f7832d15f9 0x214c0c9c2630f16)) (q (w 0x195c32487e7022a 0xe8206ac0d50c66 0x7e408ac98314c2 0x7e40c9821c835b) (w 0x305c06a41b584c6 0x26420884d883fb 0x844030c0610102 0xe7403d8ca28103))) (q (q (w 0x1c940208013105a 0x1da42bf880b0746 0x260c3c58301060e 0x192414b885903f2) (w 0x98c03286a30c66 0x1a44b88a3680f7 0xc04183876910be 0x8a204cc29706ca)) (q (w 0x1a441683df08fa 0xc1c3b48693001a 0x26442c878b0602 0x19434480d500f6) (w 0x1f9c13182e303fa 0x21640fc842680d3 0x7f43f3826300d2 0x2eac45d406985c6))))) (q (q (q (q (w 0x216465c811480f7 0x1a417181fd0fce 0x2341de841480d3 0x1c8c0b787668133) (w 0x33b426689d481ab 0x1d2a08ac0350ca2 0xe5a0fec72902ea 0x26649b87250132)) (q (w 0x1a4c12f83bf0be1 0x1ac3a34209899a 0x8760e5806880d7 0x1f8c18b81b10a4d) (w 0x137a114c7750fbe 0x2bf4069823305d2 0xc642ec8229129a 0x91c3198657057a))) (q (q (w 0x4ec10e8a370492 0x24e2114c0690ae6 0x641ad815503a6 0x2bc12d86110a5a) (w 0x1bf43aa895312a2 0x223c3ba87df0fca 0x24540d88afd0542 0xaf418c82e3052e)) (q (w 0x1c1435b86330cae 0x92412386d112ca 0x8a413e8573146e 0x14dc33282bd0bb2) (w 0x2f2057c21d00d2 0x64c42a40bd88ba 0x192410e885b0fd2 0xb8c05786330cae)))) (q (q (q (w 0x1082057c0690ae6 0x6a40aac6fd0aea 0x74e17181c700d2 0x1c54062807b14a9) (w 0x1b240888d0902f6 0x1c140e380350fba 0x2bc15e81a9015e 0x6b43f4407b843a)) (q (w 0xb8c05780a500f6 0x964009407b843a 0x1f8c0ff8715013e 0x1ec10e85d9052e) (w 0x13341738a34813f 0x176414b81a315fa 0x1b444b286330cae 0x23a404f87110606))) (q (q (w 0x14dc33282bd0632 0x92412386330cae 0x1a4171807b146e 0x27e0348573043a) (w 0x424112843302a5 0xc1c091876b099a 0x1ec05c89830602 0x27c42d87e900d2)) (q (w 0x1cd204fc21d05c6 0xb44173806d80da 0x5bc0ff40af899a 0x1764057875502d6) (w 0x2bc0d4821c815f 0x1a403d809f0173 0x6b442d40c5857a 0x1ec04f80af018a)))))) (q (q (q (q (q (w 0x1ee03482e3043a 0x14ca04fc25b062d 0x92404f40c58ab6 0xc6405a829d0432) (w 0x220204fc6330cae 0x56a0a9c1f3048e 0xc6405a809f061e 0x16d42ec86fd0226)) (q (w 0x1adc0d887df0eea 0x19240a98705125a 0x1f943f1807b0c66 0x1a410e857305c6) (w 0x68e1bb8828813f 0xc0c1198ad509be 0x2d40bf81b1035e 0x18cc32b8afd0632))) (q (q (w 0x1c1449682630302 0x12a0bfc09f043a 0x1ecc0238293065a 0x38c1e7801301be) (w 0x64c15187930e8a 0x195c32482970362 0x98c0c086330c36 0xaec15a8705125a)) (q (w 0x222400a81a2808f 0xc1419681911116 0x1e3c0fc890d0f16 0xadc15c804710a2) (w 0xb8c131818102fe 0x1c1449686330c92 0x15cc10e807b013e 0x11e4484409f80d2)))) (q (q (q (w 0x74c0a9811282ff 0x1f7c10886fd0fc6 0x2942da85d90eea 0x1adc319864905c6) (w 0x27c03d8705125a 0x1adc0e9806080f7 0x44e03d809f0e0a 0x44c197878b00c1)) (q (w 0xb8c052807b04c6 0x1a405c8061813e 0x8dc10b407b813e 0x48c52a82a3043a) (w 0xccc19788dd05d6 0x186c057826300f6 0xa5c31986490cae 0x27c034806105c6))) (q (q (w 0x562030c0690ae6 0x1f744a38d0907a2 0x18414b87e90272 0xa5c1cf821d036a) (w 0x195c32485370cca 0x1ee17180610c66 0xce405a831102b5 0x1c1435b85370cca)) (q (w 0xadc15c88b6813f 0x1fac0d88153013e 0x1f7c3f286fd0fc6 0x1adc31986490eea) (w 0x27e17180610e0a 0x11e42880470859 0x87404f81b510ba 0x192432b807b0b6a))))) (q (q (q (q (w 0x1ee17180610c66 0x71c03481550421 0xb8c38286b700f6 0x6d4040807a815f) (w 0x18cc3248657015e 0xb8c03d80a500c2 0x1c5414786da80f7 0xff44a3817108a6)) (q (w 0x199403d87eb013e 0x1ee10e80610a6e 0x6d442e8047073d 0x14dc332829700f6) (w 0x18431986570c92 0x1a2023c21d05c6 0xb8c38286b702aa 0x1ee02381c7043a))) (q (q (w 0x38c02587b30525 0x214421683090362 0x10e40da879310ba 0x71c03d82630302) (w 0x186c496821d008e 0x18cc38286490cae 0x1a42b982e300c2 0x1c8c0ba8744808f)) (q (w 0x186096875c8097 0x223416b80c303b5 0x2ac0d5406981fa 0x20602387ce80f7) (w 0x3ac4168bef0e8d 0x19434a816501a6 0x90c04080690782 0x1ec3bb406990be)))) (q (q (q (w 0x222c0fd87df0fc6 0xeac42c827b042a 0xe2c4b8823b0462 0x1a40398083010e) (w 0x90c31986490af6 0x1ec678808080f7 0x48c12b890c80f7 0x3f4446809f85ae)) (q (w 0x27e04f8166815f 0x2e603980831169 0xf72061c0eb1209 0x3cc02586c100ba) (w 0x1b02025c1650f72 0x20c04380d51786 0x1d7a025c8390096 0x17626c87871876))) (q (q (w 0x1ddc0b78bc30ea9 0x20c04380b90e2a 0x192404a804b00d2 0x15ec040807b0c66) (w 0x1a60408cf10486 0x49c0f5821b09dd 0xc1c52087110962 0x199403286ab0c56)) (q (w 0x23a4387407b8a6e 0x14dc33282cb025a 0x1c9c125823a810f 0x2f0c3b540d5996e) (w 0x38e02981730d62 0x33c43c380f3121d 0x1a62ba80688227 0x1ba42fe80eb13f9))))))) (q (q (q (q (q (q (w 0x1a62bf8068824f 0xad40c68343157d 0x6640e783af04ba 0x2164136893903ca) (w 0x2124429882d1972 0x1b4435b89650f2e 0x90c2da86330e0a 0x1a43f3857b0102)) (q (w 0x55c1fd41398bb2 0x27c075882d10c2 0x192442c80b9015e 0x33c412186331076) (w 0x4e43f3857b0102 0x241204fc5750afe 0x15643b440af8496 0x90c4168cb9001a))) (q (q (w 0x1a43f3809f0af6 0x20843d0400d8aea 0x335c070811313fa 0x33c4093813b1786) (w 0x44e16a8ac0813f 0x22e4356813d001d 0x540ba80010086 0xc1c133888b0cd6)) (q (w 0x243400e83310612 0x58c07981230a82 0x1e5c0fc80b902ca 0xf2431986490096) (w 0x10642bd84e519e2 0x34023802f013e 0x62ba824300d2 0x3f443b81c30c69)))) (q (q (q (w 0x1622006c001007e 0x5606980eb02ae 0x216443e81a710ee 0x202c42986e5038a) (w 0x23400683c10002 0x208a00ecc170102 0x13dc3eb403f8c9e 0x2414276404b8002)) (q (w 0x21dc4be809480d3 0x27e04080fd011a 0x1cc5aa89711209 0x1ec3b440b981fa) (w 0x2e4446812f105a 0x20404f8a810d4e 0x2343f388490f2e 0x2a204fc01d0c66))) (q (q (w 0xa041f884bb058a 0x25461d88870ed2 0xc741f08cdd0d4e 0x27c1e087b702be) (w 0x217c29b86a91402 0x1f9c42487970102 0x27e000880b011a 0x21dc00e897d03b5)) (q (w 0x2a6040808d01fa 0x69405186ab0619 0x221c441812300a2 0x25c45aa89b5111a) (w 0x49e07e808d048a 0x202c18e847d00d1 0x1a8c2358a4680d3 0x236c0d2867500f2))))) (q (q (q (q (w 0x221c3b488830246 0x1a45aa89b5111a 0x32c3a381dd024e 0x20b44e2835703be) (w 0x2a454083670d4e 0x7407e8877034e 0x2343f388490f2e 0x20404f80011016)) (q (w 0x5466e81da80d3 0x2344298c8d0e4a 0xf0403286891016 0x3641d540158002) (w 0x1da40978c3b1666 0x2a04353882d00f6 0x2344058069002a 0x2043cb88490fce))) (q (q (w 0x5641d8001003a 0x763ff822f1561 0xd740f88cf916f5 0x21da034c443003a) (w 0x2140b24079811a 0x34c03c81c1030e 0x20b400683c10c9e 0x202c42980650d2a)) (q (w 0x193c3bd400d811a 0x343e740798f06 0x592006c001008e 0x2d0c03e83c1078e) (w 0x202c429882d0d4e 0x40328695011a 0x21da042c08119ba 0xdd44e286350056)))) (q (q (q (w 0x822015c00101fa 0xeac430872b0602 0x2144b887e714ca 0x360068001002a) (w 0x30ac3dc4085982e 0x4b43a3409f9666 0x30ec03e87690f72 0x11f42bc836a8153)) (q (w 0x1f9c000800d12e2 0x337405486a68197 0x1f9c29b86650196 0x204042885f011a) (w 0x1445e78cde81b3 0x1f44dd8245013e 0xa0435383f1056a 0x32c1908cdd0e56))) (q (q (w 0x21404080d9011a 0x452006c00d002a 0x30ec47d4015839a 0x29c05440519786) (w 0x217c3f38cdd0d4e 0x11c006802f011a 0xf7c34988608103 0x199415a83d50a26)) (q (w 0x17e429b82730d0e 0x1a9c011801b059a 0x5bc02a883b0ed2 0x3ac59987b902f6) (w 0x24dc392847d12e2 0x71c37280810132 0x234000880b0fce 0x206023800d005e)))))) (q (q (q (q (q (w 0x1da43dc816b0e8d 0x3374353805100fa 0x2a043534085811a 0x24dc59987b900aa) (w 0xbc0468081010a 0x2e22040c047001a 0x2ccc3dc899300aa 0x5e402e408585aa)) (q (w 0x13ac2fe813b1786 0xb7202eccdd010a 0x3ac3dc82f119ca 0x2f0c599812f05aa) (w 0xbc02e86e909b2 0x2da447e405d808e 0x59409180d302a2 0x1aa04cc07d1376))) (q (q (w 0xbc66e8321010a 0x34040805d008e 0x27c0898936813f 0x34017808100ba) (w 0xa9456a400d808e 0x1f5c5dd87e28103 0x91c0a5409f8002 0x32054ca650bfe)) (q (w 0x14c3c340cb8396 0x4561f487b681b3 0x49e42d88090e46 0x15c43e68967158d) (w 0x1efc3e585f90d96 0x4e6000800d008e 0x1f943b3812d0e89 0x1c8c2928766825b)))) (q (q (q (w 0x1c5c2928758827b 0x1c4443f82ea8297 0x52c1d1870f060e 0x14dc332813d03f2) (w 0x4319861b0c92 0x467180d482a7 0x14c0a2885a81ab 0xac1e0800d0ae2)) (q (w 0x337400080650d46 0x329c41c41458272 0x200441185710c8e 0x17e4365800d0fba) (w 0xb743dc41558002 0x320abc0eb1786 0x24f43dc41598ae2 0x1c5a0adc0f9000a))) (q (q (w 0x28ca0b7c7370242 0x56c0b740d181a2 0x14c22e87b701a2 0x5540a2815901aa) (w 0xac1e086330c92 0x15cc00080cb0272 0x120c2ee4053801a 0x12e000804b18ee)) (q (w 0x1d3a068ccdd00a1 0x35c1e0812d081e 0xb9c25482590ae2 0x2ea43f5412d801a) (w 0x1f5c3ed812d0db6 0x3417384a90002 0x1bfc09680608273 0x42b880d70096))))) (q (q (q (q (w 0x1be409c84010396 0x18600685370cca 0xb2c1228c670e95 0xc641f88ba90c5a) (w 0x2d9c36d83c3078a 0x12a40e5806109ae 0x14dc06886f91456 0x100427e806f05ce)) (q (w 0x1860298047001a 0x9d416182590781 0x1fa441784470ed6 0x186c35180d100c2) (w 0x14dc31980650df2 0x100427e806f0952 0x14c00682e7008e 0x2f5c38084fc80c3))) (q (q (w 0x14dc3a984f90df2 0x2743e8806f0f86 0x2352068c0470f76 0xe9a096c7150d9a) (w 0x1c3209cc5370cca 0x4e416581f712ea 0x2dea09cc5370cca 0xf7c229858f144e)) (q (w 0x4e42b886930212 0x4168816f025a 0x14dc3328061001a 0xac1e080650d2a) (w 0x516065805301a2 0x1f8c3f2807503e9 0x43eb87150fb6 0x3ac1d1870c82ab)))) (q (q (q (w 0x4f4043815303f2 0x5142b881550296 0x34000802b0782 0x14c06880cb00c2) (w 0x28b2043c6330c92 0x42608482250866 0x23ec0968139099a 0x18400682d11786)) (q (w 0x2a0429b86650196 0x4e602980d1010e 0x4b403a824b0185 0x30e00087d70e2a) (w 0xe8c38d85590e1d 0x4f2096c6330c92 0x52c09681f90af2 0x199404381390186))) (q (q (w 0x18400085370c66 0x14e02980d10196 0x18cc324857101a9 0x32c0298061001a) (w 0x11c0ab802e80a7 0x337461d89a680c3 0x23ea043c4d909d6 0x11c029802f12ba)) (q (w 0x2ccc09780610187 0x32c5e1808701d6 0x1860238053005e 0x110c5bd835d19f1) (w 0xb740b2401d803a 0x1a5400e80d301a3 0x2f0c01a81c700ca 0x18400682d10002))))))))) (q (q (q (q (q (q (q (q (w 0x32c0238053005e 0x12cc0db873681ab 0x17945f78267096a 0x168418486c30182) (w 0x422060c4430002 0x42600682d100b6 0x19240f1811b0181 0x18cc34a86ef0df2)) (q (w 0x7f418480650a6e 0x58403980d30212 0x1b4021812f1622 0x354540805111f6) (w 0xb445e181c7006a 0x14c0178061001a 0x115a028c0cb008e 0x1d240ba872719ba))) (q (q (w 0x2f0c03082d100a2 0x11c029802f001a 0x33741bd80d880a3 0x2ccc3dc80550dd2) (w 0x186023802f0bfa 0x69c4a285710149 0x3ac00680c3132a 0x2ccc3dc805500e6)) (q (w 0x1924023802f0bfa 0x14c08880cb0c66 0x18441e406d80a2 0x1ee402a806d01c6) (w 0x1ba42fe8cdd1666 0x32c0298047005e 0x1bec418406180a2 0x35c25486db11fa)))) (q (q (q (w 0x48c02a808f05ce 0x340008b330f72 0x11c029802f038e 0x1b603080510196) (w 0x100402d8b670929 0x1944006803505ce 0x184028805300da 0x3e4498816080b7)) (q (w 0xb0a030c047005e 0x18cc37c86a30c36 0x51c3b5853700ca 0x14c028806100b6) (w 0x1c345ce874280a3 0x193c3a140538e6e 0x19202dc7370e76 0xfa4609406d850a))) (q (q (w 0x3b4389844f00ea 0x1efc3e283c10082 0x582060c0470002 0x30426d87131166) (w 0x1bc00683230f8a 0x17e434387cb076a 0x11c00087bf00a2 0xd0c1f840c38196)) (q (w 0x2dfc0c68553075e 0x15c43da87cd12ce 0x1ccc16388070152 0x199435486cb0186) (w 0x1742da85370bf2 0x1f143e387710f76 0x1efc00680510646 0x15cc06580470002))))) (q (q (q (q (w 0xd3406040a9801a 0x17c2060c04700de 0x136c63f813f0abe 0xc0418287d30952) (w 0x192434382b504f6 0x23a41f88a650c7a 0xfa406086330bf2 0x1745d587130496)) (q (w 0x14419187c50f76 0x43df806f001a 0x30605480cb008e 0x1d412583e90209) (w 0x3ec227871306ae 0x1f141e080410c5e 0x11c00087bf00de 0x117c2b980b08083))) (q (q (w 0x2a406087330082 0xc8c00080470f8a 0x1060658051001a 0x3407e857303b5) (w 0x117c2c440a99786 0x3063bd872f0d1a 0x25d41d8840904a9 0x21d4558844107d6)) (q (w 0x200c08587170dc2 0x19434a86650fae 0x30e1e080010a6e 0x14a06ac1190d1d) (w 0x35403a83e9031e 0x4ec0608c3b0186 0x17e434385370d52 0x20da029c3c10002)))) (q (q (q (w 0x1a540298801007e 0x2f0c0ed806501a6 0x15cc05483c10002 0x34191805d010a) (w 0xfe065804100a2 0x1c8408c860f0e35 0x14c03a80ae80a7 0x2a0407c80d0810b)) (q (w 0x32c0208bc3007e 0x10603d87fe807f 0x183c1ae81070121 0x1f8c13487350fca) (w 0x1a5400087150fb6 0x6643b3409180ca 0x1dc403d87c28153 0x1eec01f87530f8e))) (q (q (w 0x13f203dc047005e 0x1c4c03d87c50802 0x1d4c18383f10496 0x11c3dd802f00de) (w 0x11e065803f001a 0x20043bc80410eb1 0xd8a020c0010fae 0x26a42e983550512)) (q (w 0x2a43b2407b801a 0x14dc33287110ec2 0x252a054c5f90d96 0x1b2057c76506ba) (w 0x1ec158845301a6 0x336413e40c18002 0xad416a80a912e6 0x24c29b86650b6a)))))) (q (q (q (q (q (w 0x1c1449682910082 0x30e1e085f910f6 0xc1c15782571741 0x25cc03680af01a6) (w 0x1ec0608453034e 0x2be00086330c36 0x30c18c85d90db5 0xf0402080af056a)) (q (w 0x24b40ac802b0522 0x144065803f0e0a 0x12c3eb4041808e 0x54c048404b8002) (w 0x1b40d080d305ce 0x1042298489091a 0x12c023802b0782 0x32c000800d0ae2))) (q (q (w 0x242057c051007e 0xa3415a82d50152 0x12c04980af00f6 0x16d400685d90ae2) (w 0xf042fc887b0082 0xfc06580470056 0x33740a9404180a2 0x17442958351013e)) (q (w 0x95c2b8810f0b3e 0x69c03680d3055e 0xad403d80c108a6 0xf0402086db0632) (w 0x342fc887b0056 0x14400080cb007e 0x264356402b808e 0x16c328898f02d6)))) (q (q (q (w 0x1940ed869501a6 0x174089837b00c2 0x4023802b038e 0x15cc065803f00a2) (w 0x1540474001801a 0x19440758b3302ca 0xae1708000801b 0x201fc26b0001)) (q (w 0x81c00040418636 0x12e1058000808f 0x2028c1370001 0x4c4000405585e6) (w 0x18609a800080bb 0x203dc2f90001 0xbec000409185fa 0x27e17f80008133))) (q (q (w 0x2054c2f70001 0xc7c00040af840a 0x30e17a80008183 0x2065c8f30001) (w 0xa2c00040d191f2 0x38e153800081ab 0x2082cae90001 0x2b6c000410785b6)) (q (w 0xae0158b3e8213 0x2088cb5b0001 0x934000411392de 0x4b65cf80008233) (w 0x2013c0270001 0xdbc000412f8266 0x4ce1c680008263 0x2078c0f10001))))) (q (q (q (q (w 0x1c24000413597ea 0x4e61108000826f 0x209dca9d0001 0xa0c000413d962e) (w 0x5165268000827f 0x20a3c9190001 0x504000414b8726 0x54e30b80008283)) (q (w 0x2016c02d0001 0xd1c00040b38166 0x55e2b5800082ab 0x20acc39b0001) (w 0xab4000415b8c4e 0xf601e800082d7 0x20b7c6830001 0x17a40004171924e))) (q (q (w 0x496092800082e7 0x20bacc690001 0x2b5c00041798406 0x31e06380008303) (w 0x20c6ca850001 0xfb4000418f87a6 0x64e47380008323 0x20ccc3370001)) (q (w 0x3fc00041a399ee 0x696576800081ff 0x20d4cb810001 0xe443b4400184ee) (w 0x1e5c424883b10c2 0x36606c86b08357 0x1efa0d6caa516bd 0x6be3e587c30f22)))) (q (q (q (w 0x41608281ad00f5 0x6b62268a0d1365 0x6d6288850f0765 0x206a0e0c2570131) (w 0x4544084127824e 0x23f208ac7ff0e36 0x183c40541c38962 0x217c22e882d10a6)) (q (w 0x73e0c880130396 0xd74234840f0535 0x20dc41188391002 0x1a4449681cf0f8a) (w 0x71400982430e0a 0x12c42d341cf8322 0x344369877a83a7 0x1840288123026a))) (q (q (w 0x3e4044816683b7 0x74c3ad41dd8206 0x77e40d88110ffa 0x70e3ff81c30eb1) (w 0x14403083f701b1 0x16e444240d983ba 0x21ec207860f0a3a 0x208c41c85f90a02)) (q (w 0x776409883706ba 0x36441e8801038a 0x3660e781910486 0x2c2043c0870bf9) (w 0x1e434640b188be 0x3940c7817080f3 0x2c40b080d300b6 0x64403286950026))))))) (q (q (q (q (q (q (w 0x2c402d40e58486 0xe540b380d3039f 0x19407286950112 0x3960c880130486) (w 0x48c0688c0b04e9 0x796030805100ba 0x7c606980e9039d 0x7d618e88830c79)) (q (w 0x79434a81f107dd 0x39412180650d46 0x1c6a072c1910026 0x7c61f4873b1756) (w 0x3741bf810d0089 0x1a2435180df01b6 0x191c0c184030e9e 0x103c307883900ca))) (q (q (w 0x1e1441987c5038a 0x20dc400835d1046 0x3642da80e50486 0x2ca022c1910026) (w 0x229a022c0450396 0xc5419d40d983ca 0x37604e87530fa6 0x372072c1af0f99)) (q (w 0xc040e040a7814e 0x74065877a821b 0x1cc06380890776 0x5840b183df01a6) (w 0x4c0c8838109fa 0x19434a86890486 0x760228191038a 0x740918a6311f9)))) (q (q (q (w 0x6444168013008a 0x114c3728ab4803b 0x19434a882d003a 0x72c0c882430026) (w 0xbbc1c086a6803b 0x34c03440c78196 0x24bc0868436835f 0x59c069805b0576)) (q (w 0x7bc0c780e50112 0x19434a801302e2 0x90c0c885f90d96 0x31e063808d038a) (w 0x436330892f0e6d 0x342063c1cb018d 0x13e417784a911fa 0xe120e0c123091a))) (q (q (w 0x1b422984f90952 0x90c091816501a6 0x1140c88013018e 0x1cbc12281ba83ef) (w 0x104497833b1802 0x18cc33781050602 0x63c04481f6820b 0x1840288179020a)) (q (w 0x48c03286a30472 0x31c0e282430382 0x1140c88013003a 0x32a41ce81b88113) (w 0x161c4f5410591fa 0x43408288310eba 0x18cc33780650d46 0x4340e58088821b))))) (q (q (q (q (w 0x11400982390382 0x194351805d0246 0x740e280c70486 0xeec40540898322) (w 0x1b422984fd07be 0x34c03286890026 0x6440b0816300e6 0x31e0e28243008a)) (q (w 0x12a4069844b09f1 0x263c32888fd06a6 0x48c0c880130382 0x22402280c700ba) (w 0x72c00e80650d2a 0x1161808098803b 0xde43fe877d03a1 0x68413a84a511ea))) (q (q (w 0x22603286a30952 0x31e01f80551555 0x760e580b30039 0x2ce068816d114d) (w 0x34c07c807915dd 0x5cc0c0822a82db 0x305c00e4173813e 0x96c15b829c803b)) (q (w 0x4ae16c812a82f3 0x19140ea81f30189 0x233c11d40c58a0a 0x63e03981818bf2) (w 0x3d2024c04910f9 0x8d451b80b503ae 0x1adc65a892d002e 0x5e402481f30e0a)))) (q (q (q (w 0x5e31986570362 0xa841328019049d 0x2b5406282bd111e 0x19240bc8017047a) (w 0x1240fd86330cae 0x1c1435b8cb506fa 0x52200bc1b110fa 0xe944c6401985a6)) (q (w 0x3fc02380e30ac6 0x38e02381a8818b 0x4ea013c0270561 0x35607b80d51a0a) (w 0xfe016803f1555 0x1642020c0410a71 0x78c04040f58aca 0x1ad42e0832d0df6))) (q (q (w 0x1bbc03286ab1402 0x19bc56585370df2 0xce2040c5a10c66 0xad421581a112b6) (w 0x18d4013844d0cce 0x2fda013c12503c2 0x5ac1a881c90336 0xfe092803e81ef)) (q (w 0x295c19483b10941 0x5aa09dc35f036e 0x6240b8414985aa 0x584010808e82f3) (w 0x1f4099419182c6 0x4dc0dbc01d02c6 0x24ba0dcc1130f02 0x1d1c3e78271008a)))))) (q (q (q (q (q (w 0x3ec0ae4045811a 0x15e40dc80128377 0x35404d8b528383 0x640a08aef103a) (w 0x7042bc801d0137 0x2340dd817881ab 0xe0c41d41c182aa 0x4dc07d81ad08a6)) (q (w 0x18d20e2c0650d56 0x1840e28bab01da 0x7400982790382 0x292a0e0c18d01aa) (w 0x6b407f85cb0182 0x2d54446812d19a6 0x9e440e813101fa 0x35600e80d50382))) (q (q (w 0x1162bc80410089 0x2abc047805702e5 0x114076848102ce 0x11600980d5003a) (w 0xc0028271020d 0x10400e8045025b 0x7ac09a40458af2 0x284015c02b01a2)) (q (w 0xc74009804500c2 0x64400e404581aa 0x4c600c81410143 0x742bc809b0089) (w 0x26e0468170808b 0x71407d84810359 0x7bc0a9809b0056 0xc744b88013029a)))) (q (q (q (w 0x1442128b528057 0x207407e86f30137 0x354022802b0366 0x2340db402b803a) (w 0xb7a022c01d025a 0x4b60f280d59756 0x1a8c21d818d008a 0xeaa022c0650d56)) (q (w 0x9c404c81738602 0x23c5788166835b 0x41c00281b3803a 0x6de00e81ad0012) (w 0x5140f7847d0301 0x1144b883ab0602 0xf40ae41c1803a 0x740a581070266))) (q (q (w 0x79413082de838b 0x15e421d818d038a 0x2bea0e2c0190282 0x25c4098806107ae) (w 0x70400c8141038a 0x10403286a30d56 0x4c6015801d0af2 0x1aac21d80d502f1)) (q (w 0x7bc0c741c180ca 0x7020b7c09102de 0x6340158155011a 0xac0208044831f) (w 0x1a8c355812c808b 0x634022818f00ca 0x532022c02b0876 0x282096c17103de))))) (q (q (q (q (w 0x1040db418d82aa 0x636022818d031f 0x20ec0c6805d03e9 0xf40b34045808a) (w 0x5720c6c14700fa 0x9e40c6805f01f2 0x63600e8131008a 0x19435180c503c9)) (q (w 0x5cc0ad40c580a2 0x6de00e827900be 0x6340db80e301fd 0x4c40228279018a) (w 0x5e2015c01d0056 0x832022c9bb011a 0x5c413880c5833e 0x11400280e38272))) (q (q (w 0x4c600e85791376 0x63600e81b30271 0x634004895f02e1 0x6b20c6c5790262) (w 0xc0028171018a 0x740988579031a 0x4c603f8162818b 0x1120c6c4e31071)) (q (w 0x240d940458262 0x5340f78171013e 0x740228971018a 0x144b8812c833f) (w 0x740628045033e 0x48c02e81aa808b 0x1160158045018b 0x2e6446808d0171)))) (q (q (q (w 0x2bc08c412d8c66 0xcec18080910132 0x18cc33789bb12e2 0x7402280190d4e) (w 0xabc15a890a8133 0x67e59a80f31786 0x59c4b880731209 0x2640d6c0f902ba)) (q (w 0x74319866f033e 0xd5204cc0450056 0xf40b584310336 0x1f44858167056a) (w 0x323441d41b79876 0x6dc18e80e7103a 0x1aac344812d0d4e 0x18cc337819f00ca))) (q (q (w 0x7401580450132 0x11400e8633035a 0x1d1a015c02b018a 0x2a2022c90b0576) (w 0x1a9a04cc1890316 0x64c04c40c59376 0x7406283ab0602 0x58a062c08d0056)) (q (w 0x22e01580c50116 0x316211805d01a9 0x222408782990f9d 0x51444b81ef0b3e) (w 0xeac1188301005a 0x19435580c512e2 0x15ec020857f04e2 0x4dc211801300c2)))))))) (q (q (q (q (q (q (w 0x6ac015808b003a 0x316045805d0246 0x35641d88830709 0x302c5a988fd114d) (w 0x14402e806101a2 0x314678808b0246 0x7bc0b8402b8056 0x5ec03e87248117)) (q (w 0x58c010883b0d4e 0xac062c08d02c2 0x2eac35181e481cf 0x17437485fd00ca) (w 0xac073817b838e 0x25c40dc88608057 0x1a9c05a808102aa 0x146c41d85eb10be))) (q (q (w 0xac3cb80771016 0x26ec3634081803a 0x20ec42f86a71636 0x23401580811a0e) (w 0x6ec683833e8103 0x251c19e8725048e 0x217c3e7851b1402 0x1bbc3cb883b0bd6)) (q (w 0x1dc40586ab0cde 0x20403286330a6e 0x26203bc02b003a 0xd941808193011a) (w 0x5a2040c0770056 0x34c07480131716 0x1dc04083d907b6 0x4426e40778056)))) (q (q (q (w 0x217c353882d1106 0x1e5c40588491076 0x1b842eb886c8103 0x35444182310026) (w 0x184040883b0bd6 0x1dc091805100ba 0x4ea03bc02b003a 0xf2c25380ad079a)) (q (w 0x103c5588ab50956 0x2074683815f0f6e 0x1a5435186ab025a 0x20b403280430d12) (w 0x1e5c41d885f0d4e 0x74046880b1092 0x332021c0770056 0x20b440e80950a36))) (q (q (w 0x2e4424883b10be 0x7402183c90c66 0x18ca021c0770056 0x5744b88073120a) (w 0x7402180f902ce 0x220c26e404380ee 0x1e5c41d885f105a 0x174091880b1092)) (q (w 0x14403088fb0022 0x33c401580770086 0x10c028806111f6 0x312015c02b00ee) (w 0x21a015c02b02f6 0x18d2021cab71666 0x15cc49a868d00ce 0x20a41a2874280cf))))) (q (q (q (q (w 0x1cda03bc8410f1e 0x1d12040cc0500c6 0xa842c382bb0f22 0x39404080770362) (w 0x1b444b286330cae 0x18a03bc1550116 0x1dc3e2873d1602 0x34c07686330cae)) (q (w 0x7403385730c6a 0x138c39140638056 0x53412587170e42 0x15cc045807781ca) (w 0x25940bc81551376 0x7403180130da2 0xd0425040638056 0xf94307840f095e))) (q (q (w 0x1d0c39d874b01be 0x189439687330e6e 0x1a8c34a80b1039e 0x1d12040c0650d56) (w 0x21e399874309c6 0x2c43e280db07fd 0x1c144968643010e 0x63441b408b8026)) (q (w 0x41c04088010f8a 0x15c42b9808b04ae 0x4c382892d0522 0x2405580cb0226) (w 0x18e015801d00c6 0xaa040c15502f1 0x15c4015408b8ae6 0xc00e80e3012b)))) (q (q (q (w 0x237a031c063000a 0x12440c40ad9666 0x1b40f7877d1036 0x24b414880d3034a) (w 0x204a024c1a70e0a 0x95c0a9810f0c6e 0x59c64d807d00ae 0x5ac2e8859f0092)) (q (w 0x14f44d482d308a6 0x1262b981410bb2 0x200405cc1dd1079 0xe240248103018b) (w 0x15cc00e814b0266 0x6a410f85308093 0x30607f816b0182 0x1c8438d84690e31))) (q (q (w 0x24b4321812707d2 0xf7c06080b90e0a 0x1a2449686430776 0x8c4e280650e0a) (w 0x59c12b8073004a 0xc07c815d0272 0x740a585730092 0x2e637980628093)) (q (w 0x5b400580af013d 0x19434a80f3007a 0x21447487188017 0x95c0d1807d0c86) (w 0x2c16b82d502ce 0xb4c3198705125a 0x15cc07b82b5059e 0x18c04a8049003a)))))) (q (q (q (q (w 0x237a005c0b90056 0x2e3447d8bdb1376 0x1a5406980eb01e6 0x2c0b080650d56) (w 0x18c04a80490172 0x14c38c400b8056 0xad405a824b0e2e 0x14e2b9816b0292)) (q (w 0x31403286ab0159 0x8c4e280530ae6 0x3e40ae8167004a 0x254024800b000a) (w 0x15d4015801d00c6 0xfe40b7400b8056 0x12612583f8804b 0x14e00e800f0132))) (q (q (w 0x1b02031c24b0815 0x19435185710b4e 0x48c068877b1816 0x1f6030805d00a2) (w 0x10a2042c3910eb9 0x253c0678327017a 0x19434a8705171a 0x45441740998026)) (q (w 0x16cc25488fd0286 0x2eac4838301005a 0x18cc33780370132 0x19435180130472) (w 0x5e28080168133 0x1cfc3a287430e5a 0x16cc35084d4815b 0x24bc180802d154a)))) (q (w 0x2e62ec8037015a 0x1d4c3e181d30f99 0x104c00340bd8f7e 0x1e01b80b90256) (w 0xa7205cc0bd0f89 0xb423682571832 0x253c05683190602 0x2f62ec86330cae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9334876754598251790471),(3,1551071833293497479391836743572143823060184202264749400096),(5,15033647136),(6,62266431921125095893229601),(7,657604719695413264),(9,14362787926),(10,626472622134714151109689212961),(11,307041472308928668892035039264),(12,136904701305001),(14,46),(15,4381532852081048213366829793575056),(18,693635159941308448),(19,435603471159679278042526480722142919016480),(20,8154438276061863305367),(21,1966304),(22,1053945678844493871),(23,12214255649),(25,65289816583986525561307271),(26,1761313),(27,139104395567159),(28,1139532212229767201),(29,626472924403049029917168238768),(30,136901480046743),(31,626472622134709647508854202415),(32,1139547611030438069),(33,123157584494625),(34,96723363809133166267392032),(35,15772000427),(36,103907003203601),(37,15771984011),(40,1269899),(41,5682254779422237311008),(42,12685041819),(45,103371644007149792791822358),(46,1286299),(47,16107257990),(48,1269907),(49,916146359717779699316918984751),(50,428),(51,72845713659554899732512815),(52,846825948758482372526382702614),(53,131951865561121),(54,1035941169899167766),(55,14564114486),(59,7342811701981125757571406494031914),(60,846820507706544108997773549590),(61,12617924778),(62,1085490669324296326),(64,1058445978326155398),(66,386275074878687316316306800666),(67,579425458335485247638030639128),(68,5132006769542598706350673698701318),(69,1892576),(70,1966227),(71,7600707155339020124207),(72,12617859226),(73,1612415116274950179),(74,1925344),(75,1116978479159509025),(76,23112760260770606365816356235550891883713603567642),(77,968374535601701010),(78,123707273224246),(79,11946770586),(80,113260033605770),(82,128657893703713),(83,9298172423124954775584),(84,103366039781530),(86,579425457228554484831557517336),(87,11611234443),(88,8486430115491700465689),(89,7018293143486995630733646770520090),(90,3758489632),(91,65289816507438526236926088),(92,856725237610999792648059273242),(93,116560246309013),(94,344406966138512412102028431897385419268128),(97,12684976283),(99,626472622134709624418505949339),(100,74961665660066904733777952),(101,1253523),(104,10402971738),(107,139103321661585),(108,104580348501865987698671750),(110,96723363741593458931269664),(112,8264798949741574537249),(113,8633895966300445949999),(114,109416420787291612588195882),(119,824256599686324359),(120,136349844815992),(122,9335137996364538552496),(123,623997044324469241824934936623),(127,136901479989383),(128,7896026203352466604166),(130,856730678145897709939758587930),(132,1540250),(133,8265105228602035347534),(134,5111746638324042283702735799058458),(135,1053968764427231282),(136,6936795525814429106327),(137,1761427),(140,100617327837352),(141,166029410197518),(142,940939006552516678362864033821),(144,544961395582771217),(146,139103321907373),(148,123709487816849),(151,824258249020907659),(152,10335953031),(153,76473191860486407596326959),(154,10402971676),(155,16107397254),(156,1053940179675463727),(157,31608697267856998721824394006034754561853567909898),(158,1286294),(159,103366509641898),(160,139100503212171),(161,8634085146068742012954),(162,103366308298922),(163,15772041355),(166,69520835506133846121111594),(167,12684034080),(168,50033685356566),(170,129204831338635),(171,1080994218401956022),(172,139103322087597),(173,15772123275),(181,136901547188390),(184,100066967896210),(185,1080967824081805344),(186,139104395952301),(187,104580348465810799044780058),(189,15033655329),(190,104580717481811492354056218),(191,9335174030110500774072),(192,26391433527310),(193,47834259308566),(194,8486511197880870289497),(195,91819019944070),(196,94018043199622),(197,98416089710726),(199,5132066196407619917581390024146976),(200,927826195298467887),(201,1695883),(202,95117554827398),(203,99515601338502),(204,136901480063111),(206,139103322103961),(208,139103322218696),(209,100617327558790),(215,846825948758482372526383226967),(217,7600864787373694730374),(218,68726255525980),(223,131951596871737),(225,7600761173242358120474),(227,704545),(230,1139539913441746977),(237,927826744383086699),(239,856725237242064896876257919002),(243,139104395993304),(244,76171514195260714602135752),(246,132506252378321),(248,4981057798548893589528),(256,136904298930380),(262,1053936882281431087),(263,123709622419609),(265,132506252402845),(275,139104932864208),(280,1080943079164600352),(284,104580717400733504317603866),(288,1085491220020134100),(297,833263249386504239),(300,139103322169489),(303,8855450586256848289936),(311,1824012830304206920),(312,100067639189650),(314,1558296054712688666),(316,1080992568866095151),(319,1819518574713471015),(326,139103322177681),(328,24832032869),(330,9187564039927108395208),(340,1139547610023633080),(351,113648177331480815502811164),(352,66526292402201),(356,9187564034978970435768),(370,139104932864207),(371,132506252443793),(389,1139539913442271385),(396,4026990624),(401,136905372737693),(402,139104932864145),(410,30789479899153),(413,175925887369248),(420,58830852251686),(428,1441182120482643985),(434,1117024661197520928),(438,1013378643756032056),(440,702640715096104976),(451,76171514195260712118837398),(452,8486470661088258179206),(460,6936786505969716887691),(465,1360130521329647633),(468,1135043455740772409),(469,1080943079433035808),(470,436892599731879950),(476,129206643695786),(477,100953940049993599566864398),(491,12415533088),(492,113809789468807),(504,4026925088),(508,12683968544),(518,1085491219684065304),(525,1121528813467590809),(526,1035951069262037025),(535,1134992877669023777),(538,85771571380257),(569,1139547061341659341),(586,9150598488137800417432),(592,1558296054712647754),(620,123155504037921),(625,3948067150369521066031),(631,1585320401323098144),(632,1585320401323032608),(643,9335169510015715664027),(663,13892788359),(667,413),(677,32342566095827116572925966),(695,1135039063399170220),(723,12765628834750780792858),(724,75264118786712700137881800),(729,1139531664219070610),(757,136355549462585),(763,1135039063399309484),(765,123709487775768),(777,1135030815048302737),(788,24830951459),(791,127008090284167),(793,432),(795,7600761199081552543776),(796,411078048925822023393198867443441444667426),(800,1116992773615460380),(801,111834272426525270594928690),(804,3547439),(808,85772108693537),(811,3547447),(820,104581381609634144050708506),(823,3547457),(836,3514703),(838,1035908187906162790),(842,3514711),(849,3514715),(851,131951194357894),(853,3514721),(855,62265066808017147323080719),(859,3449191),(864,1053922586415644778),(872,416),(878,9298275974030614200352),(880,53332488683552),(884,123155772473377),(889,14429905050),(898,420),(919,684627416971264024),(957,927821796849270862),(960,14429593735),(976,13892796561),(979,75264524637605818315497672),(988,12282175630),(1077,68722698223645),(1092,26391433527334),(1094,118209782169742),(1107,963850593868234838),(1112,9335043359741346840601),(1116,1134987379708313724),(1121,1116992773346951200),(1124,1035927975893524519),(1125,1008919575892967457),(1132,819735405792378934),(1140,30789479956497),(1142,11807033199947459985440),(1146,50583642456090),(1147,824241204979908742),(1149,1116993322700849286),(1150,50583642497050),(1155,96723215973965194959642656),(1156,9335174030110500782264),(1163,1135035759427665981),(1172,138553498763357),(1174,3449203),(1179,131951597060129),(1191,136351656902713),(1202,3416427),(1208,131951059410991),(1218,68727597662237),(1222,129758144315562),(1223,85772108251169),(1245,10335953035),(1253,15101264077),(1254,1117016417008984216),(1255,100617260679225),(1278,13892763793),(1290,118761685926023),(1293,8486475169637500305608),(1306,8486322008206566809616),(1308,8117522241875204046988),(1338,1139547061006074073),(1339,76473745636648624875774153),(1342,14430118089),(1350,1135044011470029001),(1366,1139547061341618381),(1371,12282183827),(1386,14905419600110645796898),(1394,123709823770769),(1400,98416425255046),(1402,963870386017198219),(1405,1040432681274458250),(1433,12282183833),(1435,138548934877277),(1450,968374534997680271),(1452,1135030815652741276),(1459,138553566240924),(1479,1080981022584717456),(1493,10268844167),(1502,114912791191690),(1507,100616790794378),(1528,101167351849095),(1531,1135044010865787060),(1538,8486430115490425069607),(1555,819738704729284624),(1561,10537345171),(1567,123709555335313),(1591,138554572505149),(1609,108202698242195238399959087),(1610,995412625906122888),(1634,927820694115704847),(1641,14429913271),(1646,12282110087),(1656,13893034119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521636 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x141c0cd8287003d 0x114c0168145027e 0x2eac48386370602 0x18cc337805d017a) (w 0x7e028820d01f6 0x20cc41c8017106d 0x1c01b801f0f0a 0x2e403e80610bb2)) (q (w 0x48c02e80650d46 0x18a447a8084800f 0x5e0da8705125a 0x114c00b84071429) (w 0x24a433481430dc2 0x194351807d000e 0x9ba003c12300ba 0xadc56a8235075a))) (q (q (w 0x18cc33783190676 0x324c47e8828802f 0x17542d9852b0952 0x5c180802d027e) (w 0x18dc229845b08aa 0x24c0438bab00ee 0x1c1435b81c30162 0x26401b86d112ca)) (q (w 0x1c1449682910172 0x21c5d5807703de 0x4c0be81c30162 0x19435186d112ca) (w 0x19a40828084802f 0x70c04980171252 0x1c009829102fa 0x1c1435186b7125a)))) (q (q (q (w 0x1f404a808b00ca 0x174091802b003a 0x26a003c00b00c2 0x1c00580fd00c2) (w 0x18402880d8802f 0x70c22f81f0803f 0x13c427781df11fa 0x19435586a30286)) (q (w 0xc412880a280ef 0xf7c273863700fe 0x19435181df0192 0x20e40bb88128063) (w 0x2ab4038803080fb 0x5d407f820d0002 0x1dc254807d166e 0x5c03286a3003e))) (q (q (w 0xac00e8007012a 0x2c02e80510246 0x5c2003c02b0aea 0x152c20e400b80ae) (w 0x42a00bc1c71196 0x1e4065818509c6 0xd401780171376 0x8403980d3038e)) (q (w 0x1b4021816102c6 0x29403286950116 0x740b080d3012a 0x1c0bd8007038e) (w 0x136461980e0802f 0x58c01080830dd2 0x5c0bd819302c2 0x44c0404007800e))))) (q (q (q (q (w 0x1abc2a5868c802f 0x64200fc77b11b2 0x38a015c0030262 0x1bcc00b400b8016) (w 0x12a4173808c802f 0x60c026813a8063 0x116420788fd0942 0x1b4464805b180a)) (q (w 0x8fc14880310af2 0x1a8c324892d0236 0x18cc38286890d2a 0x34c00980ab00ca) (w 0x2bc4039809f03de 0x1c00e816102c6 0x5e0aa8081002e 0xc60a6857112e1))) (q (q (w 0x27c0f7801d0af2 0x5e0aa80170366 0x5840d18bc7013d 0xfe40ad40439376) (w 0x742b889710d4e 0x23c0b3404d8086 0x10c026800901e6 0x5e2bd801d002e)) (q (w 0x14ec129803b0481 0xa540bf834b14fa 0x96400e8479031e 0x28d4150403b800e) (w 0x15cc07283590087 0x195c4b288c312e2 0x253c31986d10cde 0x7bc05780d30076)))) (q (q (q (w 0x964005817102ce 0x17ec00e80170266 0xcac088403b800e 0x5840ca8189032e) (w 0x19bc022404d9376 0x16e4b88633014e 0x1ca2038c007003a 0x1de474831906e2)) (q (w 0xfd41648079856a 0x15cc54685a91436 0x74003847900e2 0x1da038c03b009a) (w 0x134038807d929e 0x1c9201dc03b003a 0x84c15d88e90252 0x1c2fd803b013a))) (q (q (w 0x11406e403b803a 0xec080404d92e2 0x58405f81388077 0x5c01d801d0012) (w 0xc042b983aa8077 0x15c5aa80910712 0x223408980fd11ee 0x273c0a780a880e3)) (q (w 0xec0d18189030e 0x7b407a82008107 0xaa4484853d03b2 0x64169827902d6) (w 0x5cc01f4019803a 0x1c640908738810b 0x18c1f84087903e 0x24404f830104ae)))))) (q (q (q (q (q (w 0x1a4069816700ae 0x24b40428573010e 0x6403287050d2a 0x1c4dd801d0282) (w 0x59c01e80a880af 0x8f4444807303de 0xc0415a816b034e 0x18cc1d580b50c92)) (q (w 0x1e407b406392e2 0x1c03183230ae6 0x7bc0974063803a 0xc4c3b486390732) (w 0x9ec180829710d6 0x146c0d7813c80e7 0x218443580730ed2 0xeac05a80871092))) (q (q (w 0x1a544dd89710f2e 0x1c4319864900ca 0x1c34165872680e7 0xafc03b886b0496) (w 0x2161d485370dde 0x1a4069813d00ee 0x1a5403980870ae6 0x26ec02b806300ca)) (q (w 0x5c01d80710106 0x5e01d8ab7003a 0x5c3d0819300a5 0x15d44b880248077) (w 0xec00b801d0f42 0x4c400180a0802f 0x74071857b002e 0xe00b80050006)))) (q (q (q (w 0xc07c83d90055 0x2a001c01d002e 0x32c0b080e90102 0xc00e8b3302c6) (w 0x1cec160882e8007 0x2bc409c40058f86 0x26ec2b8805e802f 0x4e40b081630042)) (q (w 0x8400e89bb15e2 0x28e2012c16102c6 0x19442fb856f069e 0xf42b8822d002a) (w 0x13c02c8b33131a 0x23c0aa804b028e 0x58c0108007003a 0xc084802502c2))) (q (q (w 0x9449b40158af6 0xc8c006402b8006 0x23c57a80070056 0x940b1801d0042) (w 0x36001803502c2 0x340348573126d 0x940b0803501a6 0xc0e380650d2a)) (q (w 0xc599800a8007 0x8400e808f0012 0x54012816102c6 0x58c01080168007) (w 0x54001819302c2 0xcac03d4003803a 0x62c0ca8189032e 0xc030805d00a2))))) (q (q (q (q (w 0x13e420081e88013 0x34c036845309fa 0x1fc3c081650026 0xc945b3800919ba) (w 0x1c001805d0af2 0xc2b881368017 0x114c0a88004801b 0x33743c08013051a)) (q (w 0x1c03f816501a6 0x15c46378364802b 0x1740068cdd002a 0x1aa006c00b0006) (w 0xc02e800d0ae2 0x3c024807a801b 0x14400e818b0312 0x97a00ac00300c2))) (q (q (w 0x2634100840514ee 0x89c5de85710772 0x5e0018051000e 0x7bc02380ff0061) (w 0x5e2bc801d002e 0x19bc2b886510099 0x5c00e80070c66 0xc02e8651002a)) (q (w 0x1e45f84021801a 0x5c01080f902ca 0xc02e8651002a 0x8c2010c01d001a) (w 0x964a7805d0ca2 0x15c411881bf10bd 0xc02e8651003a 0x4a006c021001a)))) (q (q (q (w 0x4dc02287810472 0x19431986a30cde 0x203a010c12300ba 0x41413a8759096e) (w 0x1ba015c1c7131e 0x1e9c27e8013021a 0x8417384010ae6 0x48c03286a30056)) (q (w 0x22e2018c05d16ce 0x337401ac6c103b6 0x14400383250062 0xc6006800300c2) (w 0x17c431780891989 0x88c100814d0302 0xb403d815903de 0x9c442483ab0602))) (q (q (w 0x25c409b80410022 0x194400380610246 0x34001805d0062 0x7c453403b803a) (w 0xa5200fc6c100ce 0x3ec23c844f06d2 0x36c021403d800e 0x8e405683590576)) (q (w 0x15cc00f803d0026 0xc432885d90076 0x18cc32b866f00ba 0x18400680650d46) (w 0x74001812300a2 0xd642068012803f 0x309c12580a7021a 0x19bc00f8077009a))))))) (q (q (q (q (q (q (w 0x3409180070c66 0x1740188651003a 0x273c19a401f8006 0x3fc0c3872f001e) (w 0x1c00c81250232 0x34001806100a2 0x6600f8031003a 0x1840288afb070d)) (q (w 0x4dc07c80790006 0xee00e800300ba 0xd603080510069 0xf600680030032) (w 0x10e40d83491031 0x41441583491051 0x95c29586430086 0x334c1578bf7034e))) (q (q (w 0x1a8c49682b502d6 0x3e4032870500ee 0x15cc02e81230332 0x7c00c803b007a) (w 0xc02e80310ca2 0x29d200cc01d001a 0x23f425482e702ae 0x164e68013000a)) (q (w 0x1a8c0028cdd0165 0x48c12c828d00ca 0x34001806100a2 0x76a009c0070032) (w 0x12a424a86690f02 0xb9c200891716ce 0x1a8c01580210632 0x174091894f00ca)))) (q (q (q (w 0x7c66e88fa803f 0x18402880070026 0x4e00c800d0006 0xdc01684a90b65) (w 0x1c6c38983010b4e 0x23a418c87230e2e 0x253c03286a3004a 0x7400680610246)) (q (w 0x17400986510032 0x273c474401f8006 0x740c58187001e 0x174328806100a2) (w 0x31c159400f8006 0x2244584021824a 0x48c38687270e36 0x1c144968291000e))) (q (q (w 0x168c41740258006 0xf9c1f1808904de 0xeec10a85ef04fe 0x1d41d1859f047a) (w 0xaac12b8643021e 0x23a419d82b50602 0x21c14880250496 0x19bc324892d004e)) (q (w 0x19431987050d12 0x6f4010857308e6 0x3c00880f90002 0x1c00f8125041a) (w 0x3403080510246 0x4c3288019003a 0x1f2006c00300ba 0x21404340118ca2))))) (q (q (q (q (w 0x194403b82b519a6 0x4c006805d0022 0x36001801d0032 0x340e680170029) (w 0x3252005c00b000e 0x4607481650036 0x13e4005800916b2 0x34001805d091a)) (q (w 0xcc202400b800e 0x272c27e8015171e 0x35c18581cd03ce 0x34001806100ba) (w 0x1b740534013800e 0x241c320832d062a 0x56319866f00ee 0x10d415e836d11f9))) (q (q (w 0x71c0178097085e 0x121405d4017802a 0x6608f81170556 0x10d408e85710ed1) (w 0x1dc0e38097085e 0x1a8c37c8019056a 0x8c00b80650a6e 0x3a45d581650036)) (q (w 0x7400580130012 0x34001805d0246 0xf5c05b4009800e 0xe44b88041071e) (w 0x13e40f384c50342 0xc02e848d044e 0x3406b801d0012 0x17ac05a400b800e)))) (q (q (q (w 0x11cc107401392e2 0x97a00bc00703ce 0x13e427d8a75077e 0xc02e80130072) (w 0x5c00380d7003a 0x2009c00d0016 0x154061808f01de 0x4c01f81250f72)) (q (w 0x7406b800b002e 0x1c006800300a2 0x76c36040018012 0x19a4008806100a2) (w 0x2d6403284a90d46 0x174091848d09f2 0x24003800d0006 0x4143ac400b8002))) (q (q (w 0x25c2178435023a 0x2eac00a8011838e 0x14dc35186f9006a 0x4e02e812300ca) (w 0x4200acbab0069 0x14dc03b86a30df2 0x8c00c82b500ca 0x1ee400a808f0036)) (q (w 0x4005801301d6 0x1c00e800d0012 0xc02e80510246 0x417280068003) (w 0x2e2bd80008013 0x48c61f82590009 0x2c00380010006 0x19444b888ec800b)))))) (q (q (q (w 0x74319866f000a 0x16001800900ba 0x27f2004c5750001 0x30fc57283f30052) (w 0x2c678800e8017 0x40018009000a 0x194402d4005800e 0x4da004c05d0c26)) (q (w 0x1400e800919e2 0x15d400180070002 0x106c09b40058002 0x400380050a5e) (w 0x12dc4c240098006 0x1440ce80611172 0x2407880d1026a 0x400380050a5e))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521636 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4105,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,Z2057,(R u63 Z3270 63)⟩,⟨(R u79 Z334 79),(R u18 Z1306 18),Z2259,Z3680⟩,⟨Z562,Z1500,(R u57 Z2499 57),Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R u127 (R u119 Z2850 119) 127),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4123,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),(R u34 Z2131 34),Z3399⟩,⟨(R Z401 u80 80),(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3738⟩,⟨(R Z617 u80 80),Z1536,(R (R Z2619 u55 55) u59 59),Z3912⟩,⟨(R u82 Z912 82),Z1868,(R u57 Z2966 57),Z4018⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4141,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u119 Z1171 119),(R Z2193 u59 59),Z3536⟩,⟨(R u65 Z447 65),Z1404,Z2345,Z3795⟩,⟨Z678,(R u34 (R u1 Z1666 1) 34),Z2696,Z3933⟩,⟨Z960,(R u98 Z1944 98),(R Z3093 u59 59),Z4039⟩⟩,⟨⟨⟨Z276,(R Z4164 u56 56),Z276,Z276⟩,Z1247,Z2232,Z3602⟩,⟨(R Z533 u15 15),Z1447,(R u63 Z2396 63),Z3839⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1765,Z2787,Z3953⟩,⟨(R u82 Z1007 82),Z2013,(R Z3198 u61 61),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4109,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1063,(R u57 Z2067 57),Z3318⟩,⟨(R u79 Z343 79),(R u82 Z1323 82),Z2266,Z3686⟩,⟨Z588,(R u32 Z1504 32),Z2541,Z3885⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R u119 Z2889 119),Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4127 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z3451⟩,⟨(R Z405 u80 80),Z1381,Z2329,Z3758⟩,⟨Z637,(R Z1548 u96 96),(R Z2644 u123 123),Z3917⟩,⟨Z922,Z1905,Z2991,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4145 u56 56),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1187 32),(R (R Z2217 u111 111) u123 123),Z3543⟩,⟨Z486,(R u32 Z1412 32),Z2369,Z3805⟩,⟨Z704,(R u98 Z1735 98),Z2710,Z3938⟩,⟨Z966,Z1958,Z3112,Z4043⟩⟩,⟨⟨Z287,Z1256,Z2240,Z3616⟩,⟨(R u79 Z543 79),Z1464,Z2448,Z3848⟩,⟨Z788,Z1781,Z2799,(R Z3957 u56 56)⟩,⟨(R u82 Z1011 82),Z2020,Z3220,Z4063⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4114 u109 109),Z88,Z88⟩,Z1076,(R u57 Z2083 57),Z3328⟩,⟨Z362,(R u82 Z1331 82),Z2270,Z3719⟩,⟨Z601,(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R Z2911 u128 128),Z4006⟩⟩,⟨⟨⟨Z173,(R Z4132 u109 109),Z173,Z173⟩,Z1129,(R u98 Z2157 98),Z3491⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),Z2333,Z3765⟩,⟨(R u79 Z647 79),(R u32 Z1620 32),(R Z2670 u56 56),Z3922⟩,⟨Z935,(R u34 Z1916 34),(R Z3015 u121 121),Z4028⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4153,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1227,(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨(R Z510 u66 66),Z1428,Z2375,Z3810⟩,⟨(R Z719 u80 80),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),(R (R Z3119 u123 123) u128 128),Z4048⟩⟩,⟨⟨(R Z298 u66 66),(R Z1285 u121 121),Z2250,Z3620⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),Z2459,Z3860⟩,⟨Z792,(R Z1794 u97 97),(R u127 (R u119 Z2834 119) 127),Z3983⟩,⟨Z1025,Z2045,(R (R Z3227 u125 125) u128 128),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),(R (R Z2114 u97 97) u121 121),Z3337⟩,⟨Z383,Z1343,Z2281,Z3725⟩,⟨(R Z613 u80 80),Z1532,(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨(R u82 Z906 82),Z1852,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4010 u56 56)⟩⟩,⟨⟨⟨Z187,Z4136,Z187,Z187⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3498⟩,⟨(R u65 Z437 65),(R u32 Z1399 32),Z2341,Z3789⟩,⟨(R Z669 u109 109),(R u32 (R Z1629 u31 31) 32),Z2682,Z3929⟩,⟨Z948,(R u98 Z1932 98),Z3085,Z4033⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4158 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,Z2227,Z3589⟩,⟨Z521,Z1440,(R u63 Z2385 63),Z3823⟩,⟨(R Z723 u80 80),Z1751,Z2761,Z3949⟩,⟨(R u82 Z997 82),(R u119 Z1990 119),Z3177,Z4054⟩⟩,⟨⟨Z319,(R u18 Z1297 18),Z2255,Z3639⟩,⟨(R u79 Z555 79),(R (R Z1495 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3873⟩,⟨(R u32 Z796 32),Z1799,(R u127 (R u119 Z2843 119) 127),Z3993⟩,⟨Z1038,Z2053,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4095 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4106,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1051,Z2059,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u79 Z335 79),(R u82 Z1316 82),Z2261,Z3682⟩,⟨Z565,(R u32 Z1501 32),Z2511,Z3882⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R u127 (R u119 Z2852 119) 127),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4124 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),(R u34 Z2132 34),Z3422⟩,⟨Z402,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3739⟩,⟨Z618,Z1545,(R (R Z2620 u55 55) u59 59),Z3913⟩,⟨(R u82 Z914 82),Z1881,(R u57 Z2968 57),Z4020⟩⟩,⟨⟨⟨Z194,Z4142,Z194,Z194⟩,(R Z1176 u95 95),(R Z2195 u59 59),Z3538⟩,⟨(R u65 Z449 65),(R u32 Z1406 32),Z2354,Z3799⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),Z2697,Z3934⟩,⟨Z961,(R u98 Z1948 98),(R Z3094 u59 59),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z277,Z4167,Z277,Z277⟩,(R u57 Z1248 57),Z2233,Z3613⟩,⟨(R Z534 u15 15),Z1452,(R u63 Z2399 63),Z3840⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1769,Z2788,Z3954⟩,⟨(R u82 Z1008 82),Z2015,(R Z3199 u61 61),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4110 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1069,(R u57 Z2070 57),Z3319⟩,⟨(R u79 Z344 79),(R u82 Z1325 82),Z2267,Z3688⟩,⟨Z595,Z1507,(R u34 (R u18 Z2551 18) 34),Z3886⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R u119 Z2891 119),Z4003⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4128 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1119 82),(R u98 Z2151 98),Z3456⟩,⟨Z406,(R Z1388 u95 95),Z2330,Z3762⟩,⟨Z638,(R Z1552 u96 96),Z2647,Z3918⟩,⟨Z924,(R u34 Z1906 34),Z3003,Z4025⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4146 u56 56),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1190 32),(R Z2218 u111 111),Z3561⟩,⟨Z497,(R u32 Z1413 32),Z2370,Z3806⟩,⟨Z705,(R u98 Z1736 98),Z2719,Z3939⟩,⟨Z970,Z1959,Z3113,Z4044⟩⟩,⟨⟨Z288,Z1262,Z2241,Z3617⟩,⟨(R u79 Z544 79),(R (R Z1469 u31 31) u61 61),Z2453,Z3849⟩,⟨(R u32 Z789 32),Z1789,Z2800,Z3959⟩,⟨(R u82 Z1012 82),Z2029,(R (R Z3224 u125 125) u128 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4115,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),Z2086,Z3331⟩,⟨Z363,(R u82 Z1332 82),Z2271,Z3721⟩,⟨Z607,(R u32 Z1515 32),(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),(R u57 Z2920 57),Z4007⟩⟩,⟨⟨⟨Z176,Z4133,Z176,Z176⟩,Z1130,(R u98 Z2158 98),Z3493⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),Z2335,Z3773⟩,⟨Z652,(R u32 Z1623 32),(R Z2673 u56 56),Z3923⟩,⟨Z936,(R u34 Z1917 34),(R Z3016 u121 121),Z4029⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4154 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1229 u96 96),Z2223,Z3577⟩,⟨Z512,Z1429,(R Z2376 u109 109),Z3813⟩,⟨(R Z720 u80 80),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R u18 Z981 18),(R Z1982 u55 55),(R (R Z3120 u123 123) u128 128),Z4049⟩⟩,⟨⟨Z300,(R Z1286 u121 121),Z2252,Z3632⟩,⟨(R u79 Z550 79),Z1479,Z2460,Z3861⟩,⟨(R u32 Z793 32),(R Z1795 u97 97),(R u127 (R u119 Z2837 119) 127),Z3984⟩,⟨Z1027,Z2046,(R Z3228 u125 125),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1088 18),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3339⟩,⟨Z386,Z1355,Z2283,Z3733⟩,⟨(R Z614 u80 80),Z1533,Z2594,(R Z3908 u109 109)⟩,⟨(R u82 Z907 82),Z1854,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4014⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4137 u56 56),(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2170,Z3506⟩,⟨(R u65 Z440 65),(R u32 Z1400 32),Z2342,Z3791⟩,⟨Z671,(R u32 (R Z1630 u31 31) 32),Z2690,(R Z3930 u109 109)⟩,⟨Z949,(R u98 Z1936 98),Z3086,Z4034⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u57 Z1239 57),Z2228,Z3591⟩,⟨Z522,(R Z1441 u96 96),(R u63 Z2388 63),Z3830⟩,⟨(R u79 Z761 79),Z1752,Z2762,Z3950⟩,⟨(R u82 Z998 82),Z1991,Z3188,(R Z4055 u109 109)⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1299 18),Z2256,Z3641⟩,⟨(R u79 Z556 79),(R (R Z1496 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3874⟩,⟨(R u32 Z797 32),(R u34 Z1800 34),(R u127 (R u119 Z2846 119) 127),Z3994⟩,⟨Z1039,Z2054,(R u63 Z3265 63),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,Z2060,(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u79 Z340 79),(R u82 Z1319 82),Z2262,Z3683⟩,⟨Z572,(R u32 Z1502 32),(R (R Z2538 u97 97) u121 121),Z3883⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R u119 Z2855 119),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4125 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1113 82),(R u34 Z2134 34),Z3428⟩,⟨(R Z403 u80 80),Z1370,(R Z2300 u61 61),Z3745⟩,⟨Z625,Z1546,Z2630,(R Z3914 u56 56)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1900 u97 97) u109 109),(R u57 Z2969 57),Z4022⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4143,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,(R Z2196 u59 59),Z3540⟩,⟨(R u65 Z450 65),(R u32 Z1407 32),Z2367,Z3800⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),Z2700,Z3935⟩,⟨Z963,(R u98 Z1949 98),(R Z3096 u59 59),Z4041⟩⟩,⟨⟨Z281,(R u57 Z1251 57),Z2235,Z3614⟩,⟨(R u79 Z539 79),Z1453,Z2435,Z3841⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1770,Z2793,Z3955⟩,⟨(R u82 Z1009 82),Z2016,(R Z3200 u61 61),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1072,(R u57 Z2074 57),Z3325⟩,⟨(R u79 Z346 79),(R u82 Z1328 82),Z2268,Z3704⟩,⟨Z599,Z1510,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R u119 Z2892 119),Z4004⟩⟩,⟨⟨⟨Z141,(R (R Z4129 u56 56) u109 109),Z141,Z141⟩,(R u82 Z1120 82),(R u98 Z2152 98),Z3488⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),Z2331,Z3763⟩,⟨(R u79 Z645 79),(R u32 Z1617 32),Z2655,Z3920⟩,⟨Z926,(R u34 Z1910 34),Z3004,Z4026⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4150,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨Z498,Z1423,Z2371,Z3808⟩,⟨Z706,(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3941⟩,⟨(R u18 Z971 18),Z1965,Z3117,Z4045⟩⟩,⟨⟨Z289,Z1264,Z2242,Z3618⟩,⟨(R u79 Z545 79),(R (R Z1470 u31 31) u61 61),Z2456,Z3854⟩,⟨Z790,Z1790,Z2802,Z3960⟩,⟨Z1021,Z2039,(R (R Z3225 u125 125) u128 128),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),Z2094,Z3333⟩,⟨Z369,(R u82 Z1334 82),Z2273,Z3722⟩,⟨Z611,(R u32 Z1516 32),(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R u57 Z2922 57),Z4008⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,Z1132,(R u98 Z2160 98),Z3495⟩,⟨(R u1 Z426 1),Z1394,Z2337,Z3786⟩,⟨(R u79 Z656 79),(R u32 (R Z1627 u31 31) 32),Z2678,Z3924⟩,⟨Z937,(R u34 Z1918 34),Z3071,(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4156,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1230 u96 96),Z2224,Z3578⟩,⟨Z515,Z1430,(R Z2377 u109 109),Z3816⟩,⟨(R Z721 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2751 u125 125),Z3945⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),(R (R Z3122 u123 123) u128 128),Z4051⟩⟩,⟨⟨Z310,Z1288,Z2253,Z3633⟩,⟨(R u79 Z551 79),Z1481,Z2472,Z3866⟩,⟨(R u32 Z794 32),(R Z1796 u97 97),(R u127 (R u119 Z2840 119) 127),Z3985⟩,⟨Z1032,Z2051,(R Z3229 u128 128),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4120 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),Z2117,Z3341⟩,⟨Z395,(R (R Z1363 u31 31) u59 59),Z2285,Z3735⟩,⟨Z615,Z1534,(R (R Z2615 u55 55) u59 59),Z3909⟩,⟨(R u82 Z909 82),Z1866,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4016⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4139,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2174,Z3521⟩,⟨(R u65 Z443 65),(R u32 Z1401 32),Z2343,Z3792⟩,⟨Z674,(R u32 (R Z1631 u31 31) 32),Z2691,Z3931⟩,⟨Z951,(R u98 Z1942 98),Z3087,Z4036⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u57 Z1242 57),Z2229,Z3595⟩,⟨Z528,(R Z1442 u96 96),(R u63 Z2390 63),Z3835⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1763,(R Z2779 u56 56),(R Z3951 u109 109)⟩,⟨(R u82 Z999 82),(R Z2006 u111 111),Z3191,Z4056⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1302 18),Z2257,Z3642⟩,⟨(R u79 Z557 79),(R (R Z1497 u95 95) u125 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3875⟩,⟨Z830,(R u34 Z1802 34),(R u127 (R u119 Z2847 119) 127),Z3995⟩,⟨Z1043,Z2055,(R u63 Z3267 63),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,Z2064,Z3317⟩,⟨(R u79 Z341 79),(R u82 Z1322 82),Z2265,Z3684⟩,⟨Z575,(R u32 Z1503 32),(R (R Z2539 u97 97) u121 121),Z3884⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),(R u119 Z2888 119),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1114 82),(R u98 Z2145 98),Z3439⟩,⟨(R Z404 u80 80),Z1375,(R Z2302 u61 61),Z3756⟩,⟨Z628,(R Z1547 u96 96),(R u119 Z2639 119),Z3916⟩,⟨Z917,(R (R Z1903 u97 97) u109 109),Z2977,Z4023⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4144,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1184 32),Z2205,Z3542⟩,⟨(R u65 Z452 65),(R u32 Z1411 32),Z2368,Z3803⟩,⟨Z702,(R u34 (R Z1729 u2 2) 34),Z2706,(R Z3936 u56 56)⟩,⟨Z964,Z1955,Z3111,Z4042⟩⟩,⟨⟨Z282,(R u57 Z1254 57),Z2236,Z3615⟩,⟨Z541,Z1455,Z2446,Z3847⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1780,Z2794,Z3956⟩,⟨(R u82 Z1010 82),Z2018,(R Z3201 u61 61),(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4113,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1075,(R u57 Z2076 57),Z3327⟩,⟨Z349,(R u82 Z1329 82),Z2269,Z3718⟩,⟨Z600,(R u32 Z1512 32),(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨(R u18 Z890 18),(R u98 Z1838 98),Z2904,Z4005⟩⟩,⟨⟨⟨Z172,(R Z4131 u109 109),Z172,Z172⟩,Z1126,(R u98 Z2154 98),Z3489⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),Z2332,Z3764⟩,⟨(R u79 Z646 79),(R u32 Z1618 32),Z2656,Z3921⟩,⟨Z934,(R u34 Z1911 34),(R Z3013 u121 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1224,(R (R Z2221 u111 111) u123 123),Z3574⟩,⟨(R Z509 u66 66),Z1424,Z2374,Z3809⟩,⟨(R Z718 u80 80),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨(R u18 Z972 18),Z1971,(R (R Z3118 u123 123) u128 128),(R Z4046 u56 56)⟩⟩,⟨⟨(R Z296 u66 66),Z1273,Z2249,Z3619⟩,⟨Z546,(R (R Z1471 u31 31) u61 61),Z2458,Z3858⟩,⟨(R u32 Z791 32),Z1792,Z2805,Z3981⟩,⟨Z1023,Z2042,(R (R Z3226 u125 125) u128 128),(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4117,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3335⟩,⟨Z378,Z1341,Z2275,Z3724⟩,⟨(R Z612 u80 80),Z1525,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨(R u82 Z903 82),Z1850,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4009 u56 56)⟩⟩,⟨⟨⟨Z185,Z4135,Z185,Z185⟩,Z1141,(R u98 Z2161 98),Z3496⟩,⟨(R u65 Z434 65),(R u32 Z1395 32),Z2339,Z3787⟩,⟨(R u79 Z658 79),(R u32 (R Z1628 u31 31) 32),Z2681,Z3928⟩,⟨Z941,(R u34 Z1922 34),Z3082,Z4032⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4157,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,Z2226,Z3579⟩,⟨Z516,Z1436,(R Z2380 u109 109),Z3817⟩,⟨Z722,Z1746,Z2753,Z3947⟩,⟨(R u18 Z985 18),(R Z1984 u55 55),(R Z3123 u128 128),Z4053⟩⟩,⟨⟨Z316,(R u18 Z1293 18),Z2254,Z3635⟩,⟨Z554,(R Z1494 u95 95),(R (R Z2482 u111 111) u128 128),Z3868⟩,⟨Z795,(R Z1798 u97 97),(R u127 (R u119 Z2841 119) 127),Z3986⟩,⟨Z1037,Z2052,(R u63 Z3235 63),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),(R u34 Z2125 34),Z3384⟩,⟨(R Z400 u80 80),(R (R Z1364 u31 31) u59 59),Z2294,Z3737⟩,⟨(R Z616 u80 80),Z1535,(R (R Z2616 u55 55) u59 59),Z3911⟩,⟨(R u82 Z910 82),Z1867,Z2965,Z4017⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4140,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R Z2191 u59 59),Z3524⟩,⟨(R u65 Z446 65),Z1403,Z2344,Z3794⟩,⟨Z675,(R u34 (R u1 Z1663 1) 34),Z2693,Z3932⟩,⟨Z952,(R u98 Z1943 98),(R Z3092 u59 59),Z4038⟩⟩,⟨⟨⟨Z275,(R Z4163 u56 56),Z275,Z275⟩,(R u57 Z1245 57),Z2230,Z3596⟩,⟨Z532,(R Z1446 u96 96),(R u63 Z2394 63),Z3837⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1764,Z2781,Z3952⟩,⟨(R u82 Z1000 82),Z2011,Z3194,Z4057⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1303 18),Z2258,Z3644⟩,⟨Z558,(R (R Z1499 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3880⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R u127 (R u119 Z2849 119) 127),Z3996⟩,⟨Z1044,Z2056,(R u63 (R u32 Z3268 32) 63),(R Z4104 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
