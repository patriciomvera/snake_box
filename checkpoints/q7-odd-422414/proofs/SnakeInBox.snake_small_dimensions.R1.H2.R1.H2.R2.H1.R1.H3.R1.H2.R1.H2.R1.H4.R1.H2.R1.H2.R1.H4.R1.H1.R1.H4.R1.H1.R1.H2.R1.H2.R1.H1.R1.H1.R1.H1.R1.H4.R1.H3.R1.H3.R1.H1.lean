import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131953610063926) (lf 90119) (lf 90119)) (lf 1384611) (lf 14564335817) (lf 1693419987324829752)) (node (lf 43433863536651) (lf 7315267629) (lf 47834460741651) (lf 3277107)) (node (lf 99516339658901) (lf 133603213598867) (lf 1802442) (lf 3244397)) (node (lf 85837127663781805736280084) (lf 12550815914) (lf 15168258218) (lf 10469531676))) (node (node (node (lf 4764852231) (lf 12885729344) (lf 4764852231) (lf 4764852231)) (lf 56628003266567) (lf 5436448843) (lf 3187075)) (node (lf 113810124955787) (lf 96218677297294) (lf 5973385237) (lf 3440961)) (node (lf 84023517438318590189256710) (lf 16443154581) (lf 193520221159456) (lf 3473785)) (node (lf 10738720918) (lf 1441187618644951072) (lf 132507057660081) (lf 117658348077086))) (node (node (node (lf 92919001325703) (lf 131955220676686) (lf 92919001325703) (lf 92919001325703)) (lf 3825606697) (lf 1504246261309063182) (lf 3391763)) (node (lf 114908697059469) (lf 132503030849709) (lf 1540279456911474710) (lf 3440975)) (node (lf 118209782145159) (lf 66524279136297) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 2214830105) (lf 1876181) (lf 16443662515) (lf 13825064995))) (node (node (node (lf 13624500363) (lf 16644874360) (lf 13624500363) (lf 13624500363)) (lf 10994520700901422022666) (lf 7583965261) (lf 3227941)) (node (lf 1812127763) (lf 8855234388183685070992) (lf 66526426882073) (lf 3490145)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 108807751488355205353373736) (lf 102264782405656)) (node (lf 106113677861009) (lf 118211393151111) (lf 2040039) (lf 113261375242286)))) (node (node (node (node (lf 1204359) (lf 12482797626) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 15638012041) (lf 16711884985)) (node (lf 43433863667727) (lf 15906218155) (lf 14430150867) (lf 3408183)) (node (lf 1237015) (lf 4094074931) (lf 6241820701) (lf 3441009)) (node (lf 990879889489035404) (lf 35738222026805) (lf 16175177933) (lf 126454307012636))) (node (node (node (lf 10134560903) (lf 133053792796736) (lf 10134560903) (lf 10134560903)) (lf 96218610196615) (lf 7315529805) (lf 3293443)) (node (lf 113811198697607) (lf 62125695688749) (lf 14564368595) (lf 3547567)) (node (lf 87421443301511) (lf 1396146674501828646) (lf 13060808269526108487714) (lf 3187075)) (node (lf 1318945) (lf 12953518240) (lf 132506990543024) (lf 131951999451166))) (node (node (node (lf 110512261243017) (lf 15369683030) (lf 110512261243017) (lf 110512261243017)) (lf 11879653543) (lf 114363102478534) (lf 3490073)) (node (lf 114910844559503) (lf 106114751783057) (lf 14564384967) (lf 3293523)) (node (lf 7896026205551422750854) (lf 35737953443865) (lf 15638257891) (lf 113259361976336)) (node (lf 2214797329) (lf 56630151028807) (lf 1099011914909499570) (lf 15435874339))) (node (node (node (lf 95118293082253) (lf 133057014022256) (lf 95118293082253) (lf 95118293082253)) (lf 12550774955) (lf 114912858316945) (lf 3211559)) (node (lf 82814444134824463330082835) (lf 63225610018867) (lf 136903762043093) (lf 3228003)) (node (lf 7969822190145161560200) (lf 9150449853405433594024) (lf 136905372803273) (lf 117657945423896)) (node (lf 864779649611399312) (lf 5436416071) (lf 1990871) (lf 126455514972206)))) (node (node (node (node (lf 1335443) (lf 15369453626) (lf 1335443) (lf 1335443)) (lf 1876149) (lf 1486229663507824650) (lf 25368084538)) (node (lf 113809185431691) (lf 1360113478899417126) (lf 16309215443) (lf 3522871)) (node (lf 47832447000599) (lf 7852204085) (lf 14832803997) (lf 3539313)) (node (lf 1302559) (lf 35738221977629) (lf 16175177933) (lf 10603487262))) (node (node (node (lf 13355835527) (lf 15435874371) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 14832738507) (lf 3482023)) (node (lf 7600842271574581174410) (lf 62126769446959) (lf 14832836821) (lf 3342661)) (node (lf 118207768879239) (lf 12282388631) (lf 860261) (lf 3342715)) (node (lf 2214846493) (lf 614467) (lf 7852679251) (lf 11678277678))) (node (node (node (lf 2885804043) (lf 136353804124246) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 113813011087502) (lf 3359007)) (node (lf 6493974569610265067656) (lf 132504104607917) (lf 14430036119) (lf 3473751)) (node (lf 84628054252200188107210760) (lf 101717107974297) (lf 15503777959) (lf 131951059927056)) (node (lf 88521357631633) (lf 98530627489893313900199942) (lf 13724904574675183108148) (lf 16241279011))) (node (node (lf 1171471) (lf 11745452171) (lf 132505178579089) (lf 3309867)) (node (lf 12013723795) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3359079)) (node (lf 32437673615379) (lf 1531963) (lf 9150634525732254580904) (lf 133051108442136)) (node (lf 417827) (lf 5436416009) (lf 1761463) (lf 102266795671606)))) (node (node (node (node (lf 2617319431) (lf 136351925076026) (lf 2617319431) (lf 2617319431)) (lf 56628003282983) (lf 1695947) (lf 1999068)) (node (lf 96217938927759) (lf 97318524510351) (lf 5973385299) (lf 3277117)) (node (lf 30238650327047) (lf 12148170901) (lf 14832803997) (lf 3252619)) (node (lf 1288047087694594062) (lf 35738222010417) (lf 1657386792527921200) (lf 102265185058846))) (node (node (node (lf 7305658333200028598407) (lf 117661569302606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322024707295297670) (lf 15906611405) (lf 3211535)) (node (lf 82209907429036952849072140) (lf 62126769446953) (lf 14832803989) (lf 3162443)) (node (lf 118209782145171) (lf 66524279136309) (lf 1908965) (lf 85771570872336)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 7718330419) (lf 12483584058))) (node (node (node (lf 9597722763) (lf 16108003440) (lf 9597722763) (lf 9597722763)) (lf 8560118009301034123400) (lf 5436465225) (lf 3490079)) (node (lf 7674638256168252833928) (lf 132503030800529) (lf 5973401673) (lf 3318163)) (node (lf 101715094462601) (lf 136901614297257) (lf 66528037642313) (lf 86871619387416)) (node (lf 106113677910161) (lf 127007486189767) (lf 16712114389) (lf 100067235512366))) (node (node (lf 43432789811215) (lf 4094009387) (lf 1080978823360086160) (lf 3457327)) (node (lf 10182981059645284720658) (lf 133602810945683) (lf 1117012018962432152) (lf 3539303)) (node (lf 51129237069837) (lf 3959840811) (lf 15235375275) (lf 95667980976156)) (node (lf 1466531) (lf 14027399367) (lf 66527500640313) (lf 117659958689846))))) (node (node (node (node (node (lf 155659) (lf 133053121708086) (lf 155659) (lf 155659)) (lf 1417379) (lf 15638077641) (lf 16712114409)) (node (lf 25840603750407) (lf 7315365933) (lf 63227757748243) (lf 3309875)) (node (lf 117108525703317) (lf 8929043885775664726162) (lf 14765670602) (lf 3342701)) (node (lf 85837127663781805736280076) (lf 1532082) (lf 1941613) (lf 113260167282716))) (node (node (node (lf 2617434119) (lf 15369502784) (lf 2617434119) (lf 2617434119)) (lf 88858040197222780681601030) (lf 6241755211) (lf 3195139)) (node (lf 113811198697611) (lf 1450033) (lf 7852499029) (lf 3473729)) (node (lf 87421443301523) (lf 1499191) (lf 193519952724000) (lf 3506553)) (node (lf 10738720910) (lf 106115288670369) (lf 132506789224625) (lf 10604027934))) (node (node (node (lf 110511187370119) (lf 133054732320846) (lf 110511187370119) (lf 110511187370119)) (lf 7046832169) (lf 1504246261309030414) (lf 3326229)) (node (lf 88520417992841) (lf 106114751783081) (lf 1540279456911376406) (lf 3457359)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 1612345848116297766) (lf 102264245534736)) (node (lf 35736342732817) (lf 125358554317000) (lf 134706483716307) (lf 13825761358))) (node (node (node (lf 86321394720907) (lf 131956831289446) (lf 86321394720907) (lf 86321394720907)) (lf 102816082665643) (lf 7583965257) (lf 3260709)) (node (lf 5570224147) (lf 8855301943827363070096) (lf 8120901717) (lf 3514795)) (node (lf 7969822190145161576596) (lf 136902151184553) (lf 132506789404873) (lf 105563317338136)) (node (lf 725166411895472272) (lf 127007486173319) (lf 2040023) (lf 117659421818926)))) (node (node (node (node (lf 1335431) (lf 113262180548666) (lf 1335431) (lf 1335431)) (lf 1876137) (lf 8560262142083443769480) (lf 136905641238745)) (node (lf 81605370651179753903570950) (lf 11879686285) (lf 118211795902611) (lf 3424567)) (node (lf 17044108140563) (lf 7852171315) (lf 6241755165) (lf 3457393)) (node (lf 120957017759892) (lf 35738222026797) (lf 16175177901) (lf 131951865233436))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 5436448781) (lf 3326211)) (node (lf 113811198828687) (lf 35737416622121) (lf 14832804051) (lf 3178821)) (node (lf 100615985504407) (lf 1396146674501828630) (lf 16309346531) (lf 3219847)) (node (lf 18144022470681) (lf 12953452704) (lf 132506722107568) (lf 133051511095326))) (node (node (node (lf 1138699) (lf 126458199326806) (lf 1138699) (lf 1138699)) (lf 12416524455) (lf 936862535504150670) (lf 3522841)) (node (lf 97316510998665) (lf 132504104607919) (lf 14430134471) (lf 3342675)) (node (lf 1253401) (lf 66524816023593) (lf 128108608643239) (lf 117657408552976)) (node (lf 4362346521) (lf 56630687948871) (lf 2007157) (lf 15436374118))) (node (node (node (lf 112710479126669) (lf 136355548954736) (lf 112710479126669) (lf 112710479126669)) (lf 11611234443) (lf 132505178595529) (lf 3309863)) (node (lf 10134659219) (lf 32439284424723) (lf 119311441764505) (lf 3260771)) (node (lf 17044376608787) (lf 9150449853405433594008) (lf 136905372803241) (lf 15369175064)) (node (lf 1335331) (lf 5973286983) (lf 1990839) (lf 131953073193006)))) (node (node (node (node (lf 89070240874630) (lf 126456320278586) (lf 89070240874630) (lf 89070240874630)) (lf 1026919682631073954) (lf 13893214411) (lf 16443613405)) (node (lf 87420906365063) (lf 1360113478899417102) (lf 14430134419) (lf 3359035)) (node (lf 30238650327059) (lf 7852236853) (lf 1810637) (lf 3277173)) (node (lf 18144022454287) (lf 35738221912093) (lf 16175177901) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 16107044931) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 14832771277) (lf 3514795)) (node (lf 7600842271574581174406) (lf 62125695688721) (lf 16443449557) (lf 3162439)) (node (lf 118209782161559) (lf 828762948696850582) (lf 893029) (lf 3416479)) (node (lf 18144022437905) (lf 680003) (lf 7852679219) (lf 12214255651))) (node (node (node (lf 5033287691) (lf 15435874405) (lf 5033287691) (lf 5033287691)) (lf 11879653513) (lf 1712209) (lf 3408159)) (node (lf 7674566190327676371080) (lf 132503030833297) (lf 972895731106496662) (lf 3490135)) (node (lf 84122774184073) (lf 106115288719529) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 16712114419) (lf 16241680498))) (node (node (lf 25839664226315) (lf 12550758539) (lf 132505178546321) (lf 3359023)) (node (lf 14161207443) (lf 102816619602099) (lf 136903761928345) (lf 3424615)) (node (lf 32437673615371) (lf 4094124083) (lf 9150666052578913616040) (lf 136349643374616)) (node (lf 811043) (lf 7047159881) (lf 1117025763931635894) (lf 105565330604086)))) (node (node (node (node (lf 4764803079) (lf 12885450816) (lf 4764803079) (lf 4764803079)) (lf 56628540153895) (lf 13893197963) (lf 1933532)) (node (lf 113810124972175) (lf 96768768688294) (lf 6241820755) (lf 3350935)) (node (lf 47830836371463) (lf 16443154611) (lf 14832738461) (lf 3375481)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 1657386792527724592) (lf 105563719991326))) (node (node (node (lf 9740205152083657170950) (lf 13825253454) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1384489) (lf 14832738445) (lf 3457297)) (node (lf 82209907429036952849072136) (lf 62126769446929) (lf 1761367) (lf 3244363)) (node (lf 100615985488007) (lf 35737953558569) (lf 1941733) (lf 86871082516496)) (node (lf 2214846481) (lf 1679561) (lf 7718199347) (lf 12885426211))) (node (node (node (lf 13624254603) (lf 16241279077) (lf 13624254603) (lf 13624254603)) (lf 1400875) (lf 7583965263) (lf 3522847)) (node (lf 1812111379) (lf 132504104607889) (lf 8120901719) (lf 3375457)) (node (lf 119307280490633) (lf 106115288703129) (lf 66528037642281) (lf 10939990040)) (node (lf 88521223381137) (lf 118210990497927) (lf 16712114357) (lf 102266258800686))) (node (node (lf 43433863553039) (lf 7315234859) (lf 1080978823225868432) (lf 3506479)) (node (lf 86321931657363) (lf 102816619585683) (lf 14832787659) (lf 3211625)) (node (lf 51131384569883) (lf 3959840795) (lf 15839543498) (lf 100066027552796)) (node (lf 1859747) (lf 14564270279) (lf 1693419988130267224) (lf 12214640694))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136351656640566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 15638143177) (lf 16712114393)) (node (lf 43432789794823) (lf 7315234829) (lf 12470512451469814947906) (lf 3326259)) (node (lf 954862087250813074) (lf 1482805) (lf 1720522) (lf 3285391)) (node (lf 121506572181645) (lf 1532074) (lf 1639370194458083372) (lf 117658213859356))) (node (node (node (lf 4764917767) (lf 126456722931776) (lf 4764917767) (lf 4764917767)) (lf 88859811084653856798556166) (lf 7315497035) (lf 3227907)) (node (lf 96217938911367) (lf 35737416622125) (lf 6241820693) (lf 3506497)) (node (lf 100615582834835) (lf 31339772796951) (lf 1585317652275527712) (lf 3539321)) (node (lf 87971601760398) (lf 106115221553312) (lf 132506990739664) (lf 15369224222))) (node (node (node (lf 92919001391241) (lf 136353267253326) (lf 92919001391241) (lf 92919001391241)) (lf 7046897705) (lf 1504245711217672206) (lf 3162391)) (node (lf 97317584773263) (lf 97318524493969) (lf 1540278906820018198) (lf 3490127)) (node (lf 7895918115861830975622) (lf 35737953542169) (lf 1612345848116068390) (lf 105562780467216)) (node (lf 2214830097) (lf 1630279) (lf 134706483585203) (lf 14362001443))) (node (node (node (lf 95118293049483) (lf 133056342933606) (lf 95118293049483) (lf 95118293049483)) (lf 11745468587) (lf 7583965201) (lf 3309861)) (node (lf 3422773267) (lf 1466419) (lf 8120901705) (lf 3539297)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 132506789404841) (lf 10201096216)) (node (lf 864779649745649816) (lf 1035945575462789254) (lf 2039991) (lf 11677769774)))) (node (node (node (node (lf 1204363) (lf 117660227125306) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 1663051) (lf 1121530463204868280)) (node (lf 87420906365067) (lf 15906250925) (lf 16309199059) (lf 3473719)) (node (lf 30238650343447) (lf 4094107701) (lf 1567303803253391388) (lf 3482023)) (node (lf 120957017759884) (lf 35738222026781) (lf 1941709) (lf 133051376877596))) (node (node (node (lf 10134610055) (lf 13825065027) (lf 10134610055) (lf 10134610055)) (lf 127004935774343) (lf 7315628109) (lf 3350935)) (node (lf 6420178585566483398790) (lf 62125695688745) (lf 16443416787) (lf 3227973)) (node (lf 118208171548823) (lf 1396146674501730326) (lf 1089997568963535010) (lf 3244411)) (node (lf 18144022470673) (lf 106115221553312) (lf 1990771) (lf 136350046027806))) (node (node (node (lf 1006739467) (lf 131955757547606) (lf 1006739467) (lf 1006739467)) (lf 11342766217) (lf 114363102478478) (lf 3244315)) (node (lf 97317584773257) (lf 132503030849681) (lf 118211661586583) (lf 3359063)) (node (lf 48929945346057) (lf 66524816023577) (lf 15638257863) (lf 15369109520)) (node (lf 4362346513) (lf 47834057990151) (lf 66528306159701) (lf 16107044899))) (node (node (node (lf 918828891648401546) (lf 136355683172466) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816082649227) (lf 114912858284177) (lf 3162411)) (node (lf 12013707411) (lf 63225878470707) (lf 136903762043081) (lf 3309923)) (node (lf 17044376608779) (lf 9150418326558640242840) (lf 136904835670185) (lf 126454038577176)) (node (lf 319523) (lf 4899528713) (lf 1892567) (lf 133052584837166)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 13893214411) (lf 16376496348)) (node (lf 96216999387271) (lf 1360113478899384334) (lf 16309182611) (lf 3391803)) (node (lf 47830836371475) (lf 7852171285) (lf 14832738461) (lf 3309941)) (node (lf 17044242358287) (lf 11658617006051033448476) (lf 1974385) (lf 95668115193886))) (node (node (node (lf 13355901063) (lf 16241279043) (lf 13355901063) (lf 13355901063)) (lf 8486322024707362447522) (lf 15906513101) (lf 3547567)) (node (lf 7600842271574514024582) (lf 62126769446957) (lf 14564368533) (lf 3211591)) (node (lf 100615985488019) (lf 1515577) (lf 958565) (lf 3383707)) (node (lf 35736342749209) (lf 811075) (lf 64329148424243) (lf 12215148598))) (node (node (node (lf 2885902347) (lf 15436914790) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 5436465229) (lf 3440927)) (node (lf 7674638247921714299016) (lf 106114751733905) (lf 1777753) (lf 3539287)) (node (lf 101715094462613) (lf 106115288719513) (lf 1908841) (lf 136349106503696)) (node (lf 88521357598865) (lf 98531217821732469624815622) (lf 16443662549) (lf 16643981347))) (node (node (lf 17043571204103) (lf 6862972516324592599178) (lf 941365585509941392) (lf 3408175)) (node (lf 14161436819) (lf 102816485367955) (lf 1117012018962530504) (lf 3457383)) (node (lf 10404224881745549475850) (lf 4094124075) (lf 15906660523) (lf 86871887822876)) (node (lf 1368227) (lf 5973286921) (lf 2039929) (lf 12214362166)))) (node (node (node (node (lf 1543626759) (lf 113262583201856) (lf 1543626759) (lf 1543626759)) (lf 30239724199943) (lf 13893197963) (lf 16376496348)) (node (lf 113811198713999) (lf 96768768688270) (lf 7852433491) (lf 3375425)) (node (lf 47832447049751) (lf 12416622741) (lf 193520221225040) (lf 3424633)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 1657386792259289136) (lf 10603749406))) (node (node (node (lf 84122371432583) (lf 15369617486) (lf 84122371432583) (lf 84122371432583)) (lf 3825541159) (lf 1695823) (lf 3490065)) (node (lf 79724190736521) (lf 106114751783085) (lf 48934106587159) (lf 3342667)) (node (lf 118208171532423) (lf 35737953558553) (lf 2007269) (lf 10939924496)) (node (lf 4362346527) (lf 1745097) (lf 16443662563) (lf 12886237248))) (node (node (node (lf 11476787339) (lf 16242221170) (lf 11476787339) (lf 11476787339)) (lf 32438747504683) (lf 5436465169) (lf 3178789)) (node (lf 3422724115) (lf 7084346957107568115856) (lf 5973401625) (lf 3440993)) (node (lf 119309428007061) (lf 136902151184565) (lf 108807456308923179341512744) (lf 95667712540696)) (node (lf 106113677893785) (lf 127007083520135) (lf 9150688575524852891828) (lf 105564793733166))) (node (node (lf 25840603750411) (lf 4094042157) (lf 1728595) (lf 3522863)) (node (lf 99516071190675) (lf 133603213631667) (lf 14765670602) (lf 3309929)) (node (lf 51131384569869) (lf 3959775259) (lf 15839543466) (lf 102265050841116)) (node (lf 434221) (lf 15638012103) (lf 1693419988130267192) (lf 15369420854))))) (node (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 14564270217) (lf 16712114361)) (node (lf 43433863536647) (lf 11879686315) (lf 12470512450370236071954) (lf 3359031)) (node (lf 954862087519248530) (lf 3825639475) (lf 1810525) (lf 3375473)) (node (lf 87971467526284) (lf 12550815914) (lf 1974509) (lf 15369207836))) (node (node (node (lf 9597689991) (lf 131954281152576) (lf 9597689991) (lf 9597689991)) (lf 100617059377319) (lf 6241787981) (lf 3285391)) (node (lf 113810124955783) (lf 26941189365777) (lf 7852433429) (lf 3522881)) (node (lf 118207768879251) (lf 31339772698647) (lf 1859683) (lf 3162491)) (node (lf 10671538318) (lf 12953518256) (lf 132506990739632) (lf 126454441230366))) (node (node (node (lf 110511187435657) (lf 14362124374) (lf 110511187435657) (lf 110511187435657)) (lf 7046766601) (lf 114912858300559) (lf 3293463)) (node (lf 114909770817679) (lf 132503030849705) (lf 14564384979) (lf 3539279)) (node (lf 7896026202252887867526) (lf 66524816023605) (lf 1612345298024710182) (lf 9664225296)) (node (lf 4362346525) (lf 47834058006599) (lf 16309313747) (lf 14362632278))) (node (node (node (lf 112710479093899) (lf 136354877866086) (lf 112710479093899) (lf 112710479093899)) (lf 102815948431499) (lf 132505178595533) (lf 3326245)) (node (lf 5570453523) (lf 32439284441139) (lf 8120901657) (lf 3162467)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 136904835915977) (lf 113259898847256)) (node (lf 864779649745649808) (lf 1646665) (lf 1990887) (lf 15369355310)))) (node (node (node (node (lf 1335435) (lf 12483076154) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 43435877294091) (lf 942139)) (node (lf 96216999387275) (lf 1433647) (lf 14295916691) (lf 3506487)) (node (lf 47830836387863) (lf 3825639445) (lf 1810645) (lf 3506545)) (node (lf 120956816359564) (lf 33539064438813) (lf 1941677) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 100617059360903) (lf 14027432139) (lf 3449251)) (node (lf 7600842263877932630150) (lf 35737416622097) (lf 14295916693) (lf 3293509)) (node (lf 100615582834823) (lf 1396146124410372118) (lf 827491) (lf 3309947)) (node (lf 35736342749213) (lf 581699) (lf 7852679267) (lf 11677319203))) (node (node (node (lf 1812062219) (lf 133055269191766) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 114363102445710) (lf 3391773)) (node (lf 114910844690577) (lf 106114751766673) (lf 14430134423) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 106115288719541) (lf 15504007367) (lf 126453501706256)) (node (lf 88521357631641) (lf 56630151012359) (lf 66528306159669) (lf 16107462768))) (node (node (lf 918828892453707914) (lf 12550791339) (lf 132505178595473) (lf 3244331)) (node (lf 14161191059) (lf 63225610002451) (lf 119311441666201) (lf 3342691)) (node (lf 32437673631771) (lf 9150449853405433495704) (lf 9150666052579048063144) (lf 131951596797976)) (node (lf 352291) (lf 5973352521) (lf 1892535) (lf 136351119769646)))) (node (node (node (node (lf 1543577607) (lf 133053390143546) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 1679563) (lf 1999084)) (node (lf 113809185431687) (lf 1360112928808026126) (lf 1089988771796639890) (lf 3522875)) (node (lf 47832446984211) (lf 12416622771) (lf 1810589) (lf 3342709)) (node (lf 1288047087694594070) (lf 1581121) (lf 1657386792527921232) (lf 100066161770526))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 8486322021408760414342) (lf 14027432077) (lf 3326217)) (node (lf 1187857) (lf 62125695672337) (lf 16443482325) (lf 3293511)) (node (lf 118208171532435) (lf 35737953558581) (lf 1876195) (lf 83572547584016)) (node (lf 2214846489) (lf 696397) (lf 7718330451) (lf 12482723875))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 62127843434573) (lf 3473695)) (node (lf 7674638256168252850312) (lf 132504104607913) (lf 5973401685) (lf 3244381)) (node (lf 119307280507029) (lf 136902151184567) (lf 66528037642343) (lf 85772107743256)) (node (lf 106113677910169) (lf 118211393167559) (lf 16443662517) (lf 16644333688))) (node (node (lf 25840603766799) (lf 3288703019) (lf 1080978823360118928) (lf 3440943)) (node (lf 945853788350218387) (lf 133603213615283) (lf 1117012018962530456) (lf 3506535)) (node (lf 1286173) (lf 4094124059) (lf 15906463915) (lf 10940022812)) (node (lf 1400995) (lf 7047028745) (lf 66528306077753) (lf 113261912113206)))) (node (node (node (node (lf 2617368583) (lf 117660629778496) (lf 2617368583) (lf 2617368583)) (lf 56628540203047) (lf 1663115) (lf 3162371)) (node (lf 96217938911371) (lf 96768768655502) (lf 6241853525) (lf 3408193)) (node (lf 47832446984199) (lf 16443187381) (lf 193520221224992) (lf 3449251)) (node (lf 87971601760398) (lf 1441187618913386528) (lf 132507057856689) (lf 113260301500446))) (node (node (node (lf 110510650499207) (lf 126457662455886) (lf 110510650499207) (lf 110510650499207)) (lf 2751782921) (lf 1504246261309063238) (lf 3522833)) (node (lf 97316511015053) (lf 97318524526737) (lf 1540279456911474758) (lf 3359055)) (node (lf 118209782210711) (lf 66524816023607) (lf 1892455) (lf 95667175669776)) (node (lf 35736342732825) (lf 1745101) (lf 16443662547) (lf 1335363))) (node (node (node (lf 13624270987) (lf 16643981413) (lf 13624270987) (lf 13624270987)) (lf 32438747488267) (lf 62127843434513) (lf 3195173)) (node (lf 5570207763) (lf 8855301943827497320616) (lf 66526426882121) (lf 3473761)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 108807751456828358694338600) (lf 100065759117336)) (node (lf 106113677893777) (lf 127008023109831) (lf 2040051) (lf 11677491246))) (node (node (lf 43432789794827) (lf 3288702989) (lf 63227757764691) (lf 3162419)) (node (lf 117108257235091) (lf 133602945163411) (lf 1802450) (lf 3342697)) (node (lf 85835946946058649289785356) (lf 11584825526706189451290) (lf 15839346858) (lf 105563585773596)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 1693419988130136120) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f72437c5330b09 0x1d12438c2b30576 0x21c6438873f0562 0x1502439c45b087d) (w 0x150a43ac3af076a 0xf0a43bc1ed03e6 0xfe422648798802 0x21c42ce487b88a2)) (q (w 0x21fe03b829290fb 0x1942440c7350de1 0x220e34e86518e6a 0x1c7c33b4885832e) (w 0x2226273876c910f 0x1cd434e488b8aae 0x21ac273876e911b 0x224602e80ac911f))) (q (q (w 0x1a9a449c4690899 0x22561d086a78c6a 0x225e379871f0ca9 0x1a92444c88910cd) (w 0x226632c83a10c66 0x1a8444dc71f0e39 0x227e1d085fd113b 0x228638e871f0e11)) (q (w 0x196c2ff86350e49 0x229627783c29147 0x1b72453c7350ce5 0x148c454c71d0e3e) (w 0x148a456c5ff1157 0x155c2fd48af837a 0x22ce32886da9163 0x1cd438d48b58336)))) (q (q (q (w 0x22e639a86da916f 0x1a4a45dc8810e35 0x11943a746938e6a 0x119439d48bd90c6) (w 0x1b6433248bf8f52 0xee4460c1ff0d5e 0x231631886f49187 0x1a1a339c88d0ce5)) (q (w 0x106427e488d916e 0x232639a8706918f 0x232e234846d0785 0x1c0232dc6350cb5) (w 0x161433088cd8e32 0x233435648cf83fe 0x18f22c2c3b90b0a 0x2336387863d8dc6))) (q (q (w 0xa42468c26f0541 0x170c2bd48d3843e 0x1c1a46ac4fd0b87 0xbf41c048d7914e) (w 0x236e15883a091b3 0x237633c870d0cad 0x69246fc38d0f15 0x72429148e18252)) (q (w 0x155c43e48e388ca 0x148c2fc859c90fb 0x1a7436d87070742 0x7e4180801291cb) (w 0x19fe394867e8603 0xca2473c13f034d 0x232437848e9867e 0x23740cc46f18b2e))))) (q (q (q (q (w 0x6dc086819a91d7 0x23be144861691db 0x15ea478c5870b49 0xd6c10948f38b0e) (w 0x23de09681a091eb 0x68a47cc7950fc6 0x1f1c00948fb8156 0x1f6405587f691fb)) (q (w 0x240637186e091ff 0x241629089038d4a 0x1b12361c70d0d85 0x241e33d86c58dc6) (w 0x1482484c62f0d15 0x1ccc34a490b9166 0x2436482839e8d2b 0x4a3dec7bd0025))) (q (q (w 0xf7c22447b98f72 0x186c14683aa921f 0x23d61b088f49223 0x144c489c4130a01) (w 0x13ae27588a4922b 0x19e2452c903073d 0x1a8c14a86798c62 0x246639a8686922f)) (q (w 0x2476196891b8d3a 0xcb448fc6330d1d 0x1c7c36749218cb2 0x130c491c6550d9f) (w 0x1b3639a86cc924b 0x242432a49278e36 0x167431a87109253 0x196448f832e9257)))) (q (q (q (w 0x24be3da8012925b 0xa54498c6350cf9 0x24d636786c09267 0x214249bc2bd0755) (w 0x24e640f87f9067e 0x201249dc5130785 0x1b6a49ec7f909b6 0x18cc32c493f8d9a)) (q (w 0x196605081a28c67 0x1a024a0c0ab0539 0x189e33182f10c4e 0x1a0642487c70425) (w 0xe023e3c6ab0771 0x185a4a1c1f703f2 0x23d44a2c53b0a7a 0x18b433348f59286))) (q (q (w 0xc3c460462d83fe 0x106c280430f8772 0x230604f81a28ccf 0x1b6a4a1c1230341) (w 0x250c0094947914e 0x2843de47b58f6a 0x252e137829a9293 0x15fa4a4c9491039)) (q (w 0x2ac0d3494d84de 0x254648b839e929f 0x1b6c39ac7350d7d 0x15124aac44312a7) (w 0x1b0c32b49578de6 0x18be317895692b3 0xeaa345c8870d15 0x1c7c360488785a2)))))) (q (q (q (q (q (w 0x204c1c6878892af 0x1e341c6881692b7 0x257e2ab854492bb 0x4a4b0c8990335) (w 0x1f0c00947b18f62 0x258e18c81068f87 0x259614a88dd0335 0x16a42d384030ae1)) (q (w 0x89c161829e92cf 0x1e9c0b7878892d3 0xbcc1c0496b9026 0x25be318870a92db) (w 0x25c63f184db0fdd 0xdac1b682510755 0x113a4b9c31f0c0e 0x8241b5497587c6))) (q (q (w 0x8341b6436b86de 0xabc1d0436f840e 0x25e60e781a092ef 0x94416e497b825a) (w 0x25fe125823492fb 0x260612d82e50701 0x14924c1c3e108a1 0x95c20549859152)) (q (w 0x17b42f48864930f 0x212c2f3884e9313 0xe0a4c4c9891317 0x1a2c14b498d862e) (w 0x2646394861e931f 0x264e0ff80050cba 0x1d0a2e6c5cd0bfd 0x265640587990136)))) (q (q (q (w 0x41a4cbc4e70bfd 0x178c42744b5896a 0x17a442849998bbe 0x213a4cdc99910da) (w 0x200a4cec7f90bd6 0x26764ce85f10bd2 0x267e1498673073d 0x187e310861f0009)) (q (w 0x68a310c3f907c9 0x223430049a183a6 0x188422649a3865a 0xcfc3b9462188a2) (w 0x7d411a49a5867a 0x1f6419f87dc846b 0x26a623583c2934f 0x17fa31ac6350d2d))) (q (q (w 0x178c42246978686 0x10642bd49ab9072 0x265e1a18996935b 0x69a4c2c4e7130a) (w 0x87c2a349af8212 0x7ec29b852c9363 0x26d605381a49367 0x15f24dbc6310d19)) (q (w 0x11424dcc25b0b06 0x100c23a49bb8832 0x16024dec5a70b52 0xe824dfc05d00be) (w 0x22a430049c1867e 0xacc2ce45258a4a 0x155c30049c388ca 0x271e2c3857c938b))))) (q (q (q (q (w 0x1a8a464c8c90d7d 0x172c30a46318c62 0x272e01b829e9393 0x1862318c6310e15) (w 0x11942ce470b8b96 0x161c30a49cd8aae 0x274619f879a939f 0x274e2f285e30ff1)) (q (w 0x14b24eac05d0345 0x14b24ebc5e10bbe 0x11ea4ecc5eb0bde 0x276e228844d07ae) (w 0x13f449dc50f1275 0x277e249850493bb 0x278602e80970026 0xcaa4f1c4b30bb9))) (q (q (w 0x134a4f2c39d1236 0x27224f3c4eb024e 0xf5c49d49e98b06 0xa724f5c45109fa) (w 0x132c4f549ed8492 0x1bd64db86f493df 0x14124dbc50713d1 0x172c30b49f1899e)) (q (w 0xd0c0eb876893e7 0x13f24fac3231272 0xe9a4fbc50f091a 0x11b449d49f986a6) (w 0x27f62c1861a93f7 0xa4a4ffc5630b49 0x12dc30d48d791ae 0x11942ab85249403)))) (q (q (q (w 0x280e2aa85408a4b 0x1ec235cc7290d71 0x1412502c0a70156 0x29c4704a078832) (w 0x2826151859a91c3 0xac43f582af0ea1 0xd0c4154a0b851e 0x283e2488504941b)) (q (w 0x1142508c71f0de5 0x12c41e14a1387be 0x285e055844c942b 0x252640e80a71291) (w 0x15c235fc8b70d7d 0x15c62d285a904aa 0xf0a345c68b0521 0x246438348b78956))) (q (q (w 0x151437a832c9433 0x287620f85049437 0x19f246bc8d70b35 0x1d6c009467d9256) (w 0x24ae484832a8eb7 0xee400289910d55 0xb9c17589928d57 0x287e03281869323)) (q (w 0xdb2100c2010025 0x28861d583a904a2 0x68a511c4030785 0x12cc30a4a25811a) (w 0x1a2e345832e8967 0x148a452c8a50a3d 0x1b8c3874a2788ca 0x28ae20b85009453))))))) (q (q (q (q (q (q (w 0x10642244a2d8a26 0x28c626e851e945f 0x1302313c62703fd 0x230a519c1971246) (w 0x22cc28f48c3850a 0x17a42f6852c946b 0xcac494819a8a5b 0xc6c2e285dc946f)) (q (w 0x28ee2bc83869473 0xb5c2d34a3d8a0a 0x29064a9851c947f 0x148a521c45b0882) (w 0x291e2618a45927e 0x16aa524c1dd0751 0xe8430082a30aaa 0xc6c1c04a4b869a))) (q (q (w 0x22ce4598522949b 0x5bc0cb4a4f8332 0x139c455860094a3 0x27b415048ab8aae) (w 0x294e19a85fe93db 0x105452ac58d0af5 0x29660ea81a494af 0xf0a370ca290dc1)) (q (w 0x107c2c04a298baa 0x148c4a9843e94b7 0x247e48f86d294bb 0x65c494c9290655) (w 0x1304491819a94bf 0x298e459819694c3 0x65a532c45b0b2d 0x148a492c11d124a)))) (q (q (q (w 0xd541d44a6788b2 0x1ac635883b894d3 0x1a1a535c1330eb9 0x1bc42a046879172) (w 0x4440e58a468de3 0x155c22d86f09173 0x1b4e37186d28de3 0x1a42536c1a90345)) (q (w 0xc422446918d52 0x1b8428e4a6f889a 0x23242cb4a718b2e 0x155c22d8a7390e6) (w 0x177c3f785830fd6 0x17a43f187e10796 0x29de16b83a694eb 0x103420c858714e9))) (q (q (w 0x27de2f387e913ee 0x29d639f809b0f29 0x29e62248a6f07c9 0xf0a53dc45b0b35) (w 0x1f9c4fb8a7d8b1a 0x29fe08e819693ef 0x1c52540c3ab0fb9 0xee42e886af0db2)) (q (w 0x2a162ab85409507 0x2a1e36e86cf0981 0x2772356c6ad0771 0x24fc28e4a89882e) (w 0x1abc1dc4a8b8986 0x1abe28389c88773 0x17ea4e4c2810b09 0x172c28e8a8d9152))))) (q (q (q (q (w 0x2a3e30d86170a0e 0x29d60de81cd14e9 0x12ec0d481bd11f1 0x11044a985209523) (w 0x148a54ac0791527 0x2904439495592aa 0x2a5e08e832a9483 0x1afe43986bf1161)) (q (w 0x29aa54cc50f0c29 0x29ae3ee89a7069a 0x2a6e300889d0739 0x1f62379c9570de5) (w 0x10342bd4957823a 0xa8c2aa85a6953b 0x269c0e683a10c02 0x116c5204a9f8fba))) (q (q (w 0x106428387e10796 0x290628284ff081a 0x2a22550c9f71531 0x1f9c55083c30fce) (w 0x2a861e588729513 0x2a843f084151451 0x22c438e871f0d82 0x1c7620685cb0fce)) (q (w 0x1fac2b8842f1451 0x16f42bd89710e3a 0x1fa44fb87e71512 0x17a42ef87ef0fc6) (w 0x249c25f471d8bce 0x28a603c81988e3f 0x258a544c33d0741 0x7d411c496381da)))) (q (q (q (w 0x177629e85dc8473 0x9d2181c1f90605 0x7d411b427583ee 0x15be29c856e846f) (w 0x28122b9c5390ae5 0x7d44bf4a058142 0x278e29e89e292ff 0x27624ebc1fb13ad)) (q (w 0x14f451c49d983f6 0x14b60fd852c9473 0x17422aec5310ab9 0xebc1ea45d18a6a) (w 0x10461d8841087ab 0x157a130c1ef04c1 0x14c42b0455f8a62 0xbc60f882f08ac3))) (q (q (w 0x121a111c1ed0445 0xecc24244878766 0x8960f68224890b 0xf421e9c3af07a5) (w 0x7cc29443d1875e 0x27d64fa88508a53 0x22e24f0c1f713c1 0x18a400248b989ba)) (q (w 0x18ae31580048c53 0x12311c6230009 0x190407440058c4a 0x189632e81fe81d3) (w 0x7fa320c65f03fd 0x198c0ff465d8cc2 0x7fe33281fe8cbf 0x1842330c72d0c21)))))) (q (q (q (q (q (w 0x1cc430846638e5e 0x184639386108ccb 0x3a2327c7330c9d 0x1c3431d40e98e66) (w 0x192637186488c77 0x192a31fc6a90c7d 0x1ca4373464b8d52 0x1ace39486b28d53)) (q (w 0x19b2322c7290c89 0x1ca4308466d8e52 0x188e39586228c23 0x1ba2320c72b0c81) (w 0x1c6400246e38e32 0x197638c865c800b 0x1baa356c7190d59 0x1c1432f46e78e0a))) (q (q (w 0x191e36c86468cbf 0x1b2235bc6d90d6d 0x1b6431446c98db2 0xee636c83b88c53) (w 0x190a31bc69b0c6d 0x1a6c34246438d36 0x18ae34d862a8d0b 0x4a0fac1f50025)) (q (w 0x7ec0094205840a 0x7ae0f5801283f7 0x4a0fbc1f70025 0x80c00941f983f2) (w 0x1a6e3df80128407 0x4a36cc7930025 0x1f4c00946e98f96 0x1c163e780128dd7)))) (q (q (q (w 0x4a386c7770025 0x1cf400947198fae 0x2e00582128027 0x84a007c00f0425) (w 0xed429440118022 0x12b451c42138a5e 0x14be38f88b08a53 0x1c7e007800b03f1)) (q (w 0x166a393c38d0739 0x1a0a394c39f0c62 0x249c260472b8c52 0x104c53c472d8bfe) (w 0x130c49a84448827 0x662397c10900e2 0x1cce222873192b2 0x180239ec62b0ddd))) (q (q (w 0x15543bbc3a1113a 0x1e4e2d485a50546 0x3c008800b0f61 0xd841ad82d10f7f) (w 0x1f2e3f383a90756 0x13fa398c7310881 0x42426247cf88fa 0x1cb6088872c8fa7)) (q (w 0x1f9c1ae83630f7d 0x227647a83a88faf 0x15ea504c5831411 0x12b430c4a398b06) (w 0x2a9608884c09547 0x25bc30a85830b2d 0x155c1e584bf0da2 0x1cb61a1872c954f))))) (q (q (q (q (w 0x298237ec3b90df9 0x2986270810f0366 0x2aa63ec85ef0fd1 0x157632086fb0ab9) (w 0x1ec237dc0930349 0x692555c9e70262 0xa8c2ce4aad8212 0xcd42fb83ad155f)) (q (w 0x17ec383871b0c02 0x176430c45f78e36 0x2ace20685009563 0x13f255ac5d90c29) (w 0x169a55bc47d081a 0x18c42ce4ab98b16 0xd5452446318742 0x1f74534875c9577))) (q (q (w 0x1efa534c1bd036e 0x71c45247bf8fce 0x2afe01083d4957b 0x146e28c851b0785) (w 0x167454882a31501 0x2a0622d85570a42 0xe72259c4b10965 0x9042fe4ac18396)) (q (w 0x1d72561c55b0b3a 0xb6c1d54a919522 0x72c0e487dd0e7e 0x72c5484ac58352) (w 0x29a60d48a689523 0x2b1e1fe83f90b49 0x2b262d484030b4d 0x10fa565c32102c9)))) (q (q (q (w 0x174255fc441157e 0xc462fd86010622 0x2b362138423087d 0x10fc029801d0c55) (w 0x1f2c3ee4acf8886 0x2b143ae81a9038e 0x121c56786ca8f97 0x38e25f84c301c6)) (q (w 0x143635686d70a19 0x16262c484170af5 0x110c21f80530821 0x167421689c88daf) (w 0x186a4e4c5570b2e 0x2b463f58ac58b0e 0x147a37fc62d0dfd 0x134a569c39d1206))) (q (q (w 0x24ec5638aab9556 0x186a56ac7e70c36 0x107c56a8ad789f6 0x17b44d9857b082e) (w 0x141c27f4ad58b0e 0x2b6e20f850095b3 0x226c25f85b11161 0x2b7636d86dd0d9a)) (q (w 0x2b7e2b1893b0c35 0x1de448888f51491 0x22bc0d481b10fba 0x2b3c35e4ae18a46) (w 0xc6c2ee4ae38dae 0x161c56f88f095cb 0x1f9c229845b0fd6 0x2b9e18d838295bf)))))))) (q (q (q (q (q (q (q (w 0x28fc16886170f7e 0x226c239873f153e 0x1b9436e88f10d4e 0x24ec28e85631592) (w 0x1f9c2c3861b0a0e 0x68401687b08ac7 0x6a43ca89430346 0x110254fc52315c2)) (q (w 0x69c2808071081a 0x2b86084811d0f2a 0x1b3457087cf0981 0x1cb2570c6db0e6a) (w 0x2b643ae847d0e16 0x2b6c570851d153e 0x4a409187b0953f 0x10345218071034e))) (q (q (w 0x19ac1124ae18a0a 0xf343148ac3065e 0x5b40b585b10b76 0x6c453f84c10986) (w 0x2b0e3d787df023a 0x2ba570ca1d15c1 0x3cc4a181a703aa 0x2b8424b8009001a)) (q (w 0x16c42604ae1887a 0x1d74088899715d3 0x226c561879515c2 0x196c34886cd12de) (w 0x1b9436d86df0dba 0x143c28b851d0ef2 0x158c3f58a9f0a0e 0x14fc2f787d915be)))) (q (q (q (w 0x1f6c4b887e30fde 0xe0a54fc7ed0c1e 0xb6416987bf05e6 0x1fac39f85870b52) (w 0x2b0e229845b08ba 0x11f455385cb0a5d 0x1fac56e851d15b2 0xf2c4b887ef158a)) (q (w 0x17cc56187e30fd2 0x1fb430787db153e 0x10fc2c38a9c8a5f 0x2b7439a8a9d8fd6) (w 0x14bc283851d0db6 0x26cc2f983cb1586 0x183c3ed8a9f0fd2 0x25c43f187ef0fda))) (q (q (w 0x18642e283828a5f 0x2a1e543851e8b8b 0x29ca54fc5e70a5d 0x116c2ab86bf13d2) (w 0x13f42068ac50fd6 0x116c56846bf8fd2 0x29ce2ab85f693d3 0x2a7c3f483cb0d7d)) (q (w 0x1afe3f787e312e2 0x38c25f849d1161 0x1b7439a86cd1136 0xf2c22d851d0db6) (w 0x68c39781a0954f 0x2b0e1c68abc8e5f 0x1efc568c5d70c2d 0x2b0c3ee82d105ae))))) (q (q (q (q (w 0x2b762c38ac90546 0x114c4408a0311e1 0x280e28f8a5d0db6 0x6a40d8872f0f29) (w 0x198437182131406 0x1ebc55387eb0796 0x2b74282840d0fbe 0x1f9c49d85170ef2)) (q (w 0x1afc2838aa70fd6 0x14bc2d68a9f0fd2 0x1ebc3f787e312e2 0x27a421f46618fbe) (w 0x1afe1e58501081a 0x170e2c385c3139d 0x12fc36886c30d7d 0x1afe3f483cb08fa))) (q (q (w 0x1982371ca390b2d 0x1f8c54f89710d7e 0x145c3e587788d7f 0x141c553851f0fd6) (w 0x12fc36786dd0d7e 0x1fa41e5866108fa 0x1f7c29785ad153e 0x25c43f187ef0f5e)) (q (w 0x19862bb83848a5f 0x1fb430787db0a02 0x1afe29785e90c36 0x1e4a397c90b032d) (w 0x134c3ee8a6b0f96 0x23c439f840505b6 0x2b1c564845308ba 0x101447849e98b0e)))) (q (q (q (w 0x16cc1954a038802 0x134c08489850686 0x1a443e585f10fb2 0x2b1c4f4851d0dca) (w 0x1f2e3f68a030b0e 0x13ec2bd85ed1365 0x1de43f785070f96 0x2b543ae85870a2e)) (q (w 0x1f9c35f893b1406 0x2b543ae84e70a5e 0x24ec29787ef1406 0x2a3a3e5c7e70d7e) (w 0x155c2cb89858b06 0x1fac22d85ed0fd2 0x27a628e86df12de 0x2aaa535c7eb08b6))) (q (q (w 0x6a45404a8f8fce 0x1cd436f87070a42 0x141420688730d86 0x17b43f48a8f078a) (w 0x29ac26a84e70eba 0x28763f5845b143a 0x1fac22d850713d1 0x6a40d888f893d3)) (q (w 0x26cc2ab86e291f3 0x1b7c4b785ed0fd2 0x141c25d88f90a42 0x13ec4f484e70eba) (w 0x1f2c3f5845b143a 0x141c28985170ef2 0x17a43f7852f0d7e 0x9cc1c2452f8a5e)))))) (q (q (q (q (q (w 0x1f2e07d80f68d7f 0x12fa47cc3cb097d 0x3d41c149e988fa 0x29ae1348384943b) (w 0x59c0b480eb020d 0x68423e87d29503 0xb6c1d647d389fe 0x1b5c35c87c6951f)) (q (w 0x1fac2b488f0953f 0x1d72553c45308b6 0x4dc09187e309ba 0x68c016808d0f62) (w 0x12b44e74aab8342 0x2a9c3f583c315bb 0x2e256fc7e708b6 0x69c1cf807102fa))) (q (q (w 0x1f743bc873f10e2 0x75c0e781d50212 0x1d743e984c50a42 0x1a9c31f86cf0dbe) (w 0x1b1c36086c309ba 0x2b143f58aa114ba 0x2b7c280840d08fa 0x1fa41e58a2d09fe)) (q (w 0x1f4a0bec52f0bc2 0x10fc0d486c10d9e 0x178c3f183cb02fa 0x13fc280840d15be) (w 0x14bc2f087e9145a 0xf2c4f48a4082fb 0x69c09184968c7f 0x137403885050eba)))) (q (q (q (w 0x2a8431f8443081a 0x1b3439a87e30796 0x18fc1e58a9c8c7f 0x1fa439a85e30fc6) (w 0x2a9c28785e11366 0x1cfa31fc7e71276 0x14740d481c51556 0x1de431f86db0a42)) (q (w 0x141c49d8517154e 0x14bc3f3879502fa 0x120c08a84c482fb 0x13b427483c28c7f) (w 0x13c627883c289d3 0x10cc43c47d389e6 0x163c30d48798962 0x2aae20b8a54953b))) (q (q (w 0x14ba56fc5db0c31 0x22e43ec4ae18bc2 0xd9c1ac87dd0eba 0x1f3c26243598fae) (w 0x103455086c10d9e 0x17943ec811d0a02 0x1fa41e58ac50fd6 0x178c29787e315c2)) (q (w 0x165c3f54aeb8a5e 0x1efa576c5550ad2 0x163c3068359131a 0x1094576857b0c26) (w 0x21431586bd0dae 0x110c31f840d00fe 0x1ebc3ef83cb087e 0x1b3439a8ae10fd2))))) (q (q (q (q (w 0x148436f896f0db6 0x2a9c28b87790362 0x141c29787e71276 0xd642f187e286b3) (w 0x5f457089b315d6 0x14bc3f6860f0fb6 0x6dc0878a4686b3 0x13cc55584f08c7f)) (q (w 0x1fac22d863f0eba 0x1fa44d983cb158a 0x14bc3f387e315c2 0x13c629785e309aa) (w 0x18fc1e585e10fd1 0x13cc276875d0fc6 0x1354278893b154e 0x14bc3f3817d06b2))) (q (q (w 0xd662068a3882fb 0x148a276c55511e1 0x4340cb44f19206 0x2b862c18a70954f) (w 0xf0a575c9010a45 0x141c2804aed8866 0x6f40d1879495df 0x164c30b4af18352)) (q (w 0x14bc2ef817c95e7 0x14be354862482fb 0x1e5439f809b0345 0x2bd60d481b70392) (w 0x2bde22483fb14f1 0xf0a57cc4a9118d 0x11f42824afb882a 0x2bf622483c5097e)))) (q (q (q (w 0x1ec257fc28904e9 0x15ea580c0970122 0x185a581c5871366 0x12b44634b058b1e) (w 0x13745524b07896e 0x2c2655883c2954b 0x2ad649d8ab50785 0x2bc2585c0f10705)) (q (w 0xac0b24a7594ea 0x1412015c3e5006a 0x1ec413a8af1943a 0xa242268a6f00ba) (w 0x2c3620c85810af6 0x1484587c6e10b35 0xe9c0d482a31623 0x2c223ebc7d70752))) (q (q (w 0x7345884b099276 0x2c24236873f10e2 0x160c3f587d70fba 0x10d422985810512) (w 0x5f43f084190af6 0x14023ebc7e713ae 0x161c3eb4b118a36 0x1f8420c857b161a)) (q (w 0x1f5e3f389d702fa 0x10742c0805d0899 0x280c25984f4961b 0x12c457c4b138b0e) (w 0x2c561ec844895f3 0x10643f3893b0a01 0x2c1c49d89ce962f 0x29bc4ef87b0960f))))))) (q (q (q (q (q (q (w 0x14023d8c419161a 0x3fc07b4b0d8832 0x22a6454851e81ff 0x1ec42bd845315c1) (w 0x1f843f585570832 0x26b258cc7e902fa 0x1f8458c89ad8b0e 0x14b43eb87ef02fa)) (q (w 0xea258cc5ed0fce 0x2c143df4b1b83c2 0x2c6c3dfc36106b6 0xad415c862c963b) (w 0x2a4444e87dc856b 0x1c3c48085210352 0x114c2c1858f0b2e 0x1f6c20c87b10af6))) (q (q (w 0x1f843f585570c1e 0x1fa43f3852d02fa 0x2b54273875d0bda 0x2c6426a84e70eba) (w 0x1ec63eb87ef0fda 0xcaa44ec1a90751 0xd0c55285b58b6a 0x1b3437286910222)) (q (w 0x4740cd4a918db6 0x1c40eb879515ab 0x2c5c1ec84510752 0x269c44e8b198832) (w 0x17bc3ec87ef066a 0x1f743df8b18963f 0x1efe0be87e10742 0x1de4590c5170c31)))) (q (q (q (w 0x2c7658e873f038a 0x269a276c45309d9 0x2aa2591c3351636 0x2902554c9971162) (w 0x17bc50287e9143a 0x2a4453087d90f2a 0x183c3ed8aa90b62 0x1b7444d817d0fc2)) (q (w 0x2c644d34a0580e2 0xcd43f485ef0fb2 0x226c3f585ff1162 0x1b9432d87ef0dba) (w 0x19024d3c17d0fc2 0x1efc35a855b056e 0x2c7c1e987d90c02 0x1ebc3f2853f0bde))) (q (q (w 0x1b7444d86a70fd6 0x2c5c236873f07ce 0x1b6c366841915fa 0x5f43f086e50cb6) (w 0x1fb44d385cf0b96 0x2b842bd42b78fde 0xadc3f489b30aae 0x16c425f84c1004a)) (q (w 0x1144502875d134e 0x2c5c23683f90e7e 0x1f8c3f78afd08a6 0x10643eb87b112e2) (w 0x1fac0be87e10fda 0xea215bc6db0d9a 0x2c741e9c5cb14a6 0x2bd43ae8a750fba))))) (q (q (q (q (w 0x1b7444d82b70352 0x25c43f7817d0fc2 0x177215bc7d70f62 0x2c742878b1b063e) (w 0x1d743ee8b0d0e7e 0x147457a8a7508ca 0x1f843f582b70a3e 0x1f5c3d8897102fa)) (q (w 0x156e22988f0856f 0x26cc4ec85490ac6 0x106415b85870af6 0x1ec44b8860f0fb6) (w 0x1f9c3f687d70fde 0xea215bc17d0fc2 0xd5c1d4456383be 0x190628b84fe8b9f))) (q (q (w 0x12543ca81b10ef2 0x23d235acb010136 0x1de61d483ab059e 0x6943ca8a6912ad) (w 0x11323d7c1a90212 0x125428247b1883a 0x105620a88928f7f 0x104a233c4671351)) (q (w 0x39430f44138776 0x12cc1e147d78c4a 0x1b92259c5871406 0xefc27a47db912a) (w 0x159451f47e58776 0x15ec21888b68acb 0x27dc2df85c70c2a 0x1d72218c7e70e3a)))) (q (q (q (w 0x1c763ec83431646 0x113c3d783c50985 0x1b34480851f0d6a 0x1c74300871b0e46) (w 0x1f8422984650e7e 0x25c43f185eb02fa 0x1fa43f585570bd2 0x1ad62ef87ef0bce)) (q (w 0x155c35a898514e1 0x25c42f387e90fd6 0x1ad62ef87ef0bd2 0x10c4563846b145d) (w 0x175430c44318b0e 0x1f8421886b48e3b 0x1c5215bc2b702fa 0x1b8429144318772))) (q (q (w 0x148a39fc5970d6b 0x141c586475d89b6 0x5f60be87e1056e 0x13fa15bc48f09fd) (w 0x2a34291448f892a 0x1f9e2c8861a8f5f 0xf0a3f4c507118d 0xc4c2fe47eb886a)) (q (w 0x224e370859c8fdf 0x167245bc465144e 0xc041c149578aae 0x261609a81a092e3) (w 0x18624d3c10d146d 0x1a4419649a98bae 0x280e07a849693ef 0x164430a860b0b49)))))) (q (q (q (q (q (w 0x281618f86168c17 0x289a51fc2a3074d 0x84a520c465161e 0x9b41c24a538b5e) (w 0x10ac250830e94c3 0x60c0c0824104fe 0xc3e1a6880484ff 0x1dea215c2c9053d)) (q (w 0xd345694a69838a 0x19cc1494a7589ce 0x5c40b9862a8ce7 0xa941558624951b) (w 0xa9415581fe9523 0x200c2ef893c9553 0x44007892e95c3 0x11743a04af58ffa))) (q (q (w 0x2bd60058af495fb 0xe12580c095053d 0x26cc2c04b0f84de 0x2c6609181a6962f) (w 0x2c764f682370541 0x113a58fc2cd053d 0x254c2204b238156 0x13dc1de84f8964b)) (q (w 0xc46218831089ef 0x10c628b85c509fd 0x1e5a27cc7fd15e9 0xd841d645c5836e) (w 0xd6c1d44af585aa 0x2ca616783aa964f 0x139c26e89d31009 0xac42ab87769657)))) (q (q (q (w 0x2cb62a882368eef 0x22ee30088bb0a89 0x134601a84d1028d 0x22c2597c24f046d) (w 0x7641d64b319136 0x8ae115829a9667 0x1f6447f809915f9 0xd6c1b084f891ff)) (q (w 0x16fc25685dc95fb 0xc2c38a85d0895b 0x10fc21285968e2b 0x1c1c37b86c508ae) (w 0x7143ba44259102 0x2cd6056844c88af 0x2cde1f08097089d 0x112259cc93b09fd))) (q (q (w 0xc6c1814b3b88d6 0x3c401681f8967b 0x81c1608966967f 0x19f633e82949683) (w 0x69a217c42f08e9 0x24741d04b43826e 0x2d1607881f8923b 0x141428084ab15d9)) (q (w 0x6825a4c3f9168f 0x9e44c94b4b826e 0x2d3e2668504969b 0x2d460fb81f50541) (w 0xe7a48ec33d1239 0x15ea5a9c38d0386 0x1e1257fc58115fe 0x2d242264b558a2e))))) (q (q (q (q (w 0x145c0c64b4988a2 0x2d6620c858096af 0x86611082191325 0x15fa110c2b30e85) (w 0x260419749938b06 0x10cc23d4b5b8522 0x2d7e176832896bb 0xe9a544c2b11511)) (q (w 0x24641944b6185a2 0x3cc0d34b638d3a 0x2d9e28b850096cb 0x14024c9c25b1325) (w 0x12ae28284970956 0x51e003800d028d 0x2da61e1848d1671 0xef42878aa31671))) (q (q (w 0x2db603881a696d7 0x16921f2c3fd07c9 0x22439d4b6f8ad2 0x1dc3a44b7180f6) (w 0x110a5b8cb710f3e 0x116c39f4b738796 0x2c9659285228e7f 0x4742604b7588b6)) (q (w 0x1e6c0dd874496ef 0x1e7c0b7878296f3 0x5bc3c54b7b9016 0x25825bec8150f52) (w 0x162c2be4b7f821a 0x2e0608e8a368b17 0x11125c1c45b0881 0x2e1642088630796)))) (q (q (q (w 0x1b025c3c2b11039 0xf2c550862f8c5e 0x2074044879a9713 0x12fc2db85409717) (w 0x16de1e586cd1102 0x2e363a982c91051 0x2174007800b0dd5 0x2e46283861a971f)) (q (w 0x2c3dc4b938b06 0x6925cac811001e 0x2e660948b97814a 0x2c0fb81f50535) (w 0x445ca4b9b801e 0x2e6e0088b9a972b 0x1e94005800f0db1 0x17725cec7a50022))) (q (q (w 0x186c5cfc617096e 0x3c00887bc9743 0x1ef25d1c8230016 0x124c2694ba5814a) (w 0x2e9604f8ba4974f 0x207a454c8a90bfd 0x17a45d4c8250796 0x2e7c54e4bab8bce)) (q (w 0x75437d4b9f8b1e 0x2ebe4a98522975b 0xa24500ca010bb9 0x10c0b04bb191de) (w 0x2d062c98b409767 0x9945dac58f0af9 0x11742328840976f 0x2eee0e0877c9773))))))))) (q (q (q (q (q (q (q (q (w 0x7245dec4651155 0x2f0639a8440977f 0x4a5e1c5870b4d 0x2f160528099013e) (w 0xe125e3c3030705 0x26345e34bc984ce 0x2f3602e83849797 0x2cfc1c14bcf8346)) (q (w 0x174c30b4b3f8346 0x2f4e1e587f697a3 0x34406b843700dd 0x2cfe5e78b3e886f) (w 0x57a5eac07b0e81 0x4a40208167096a 0x12d613785808083 0xeb25ebc4dd1515))) (q (q (w 0x7245204bd986c6 0x8a45804bdb89ce 0x25404786d897bb 0xb4019829e97bf) (w 0xb1c1608b9c97c3 0x2bb625b8aec97c7 0x661fa80190075 0x11de23b83bb08f1)) (q (w 0x1b6223cc3bf08e9 0x14825f2c091012e 0x155c2cc4be788b6 0x2e725f5c2b117d3) (w 0x5825f6c2d305b2 0x24d421f4bef808e 0x27f42cd4935897e 0x148c36f896f13fb)))) (q (q (q (w 0x185c576861a97e3 0x2fce2ed861695db 0x9443064bf58b0e 0x15ac2d285ab0c26) (w 0x1e9443c88f097ef 0x2dc44994bf98ad6 0x176429084670dca 0x1e6c30681cd043e)) (q (w 0xb5c128873b0f2a 0x1e941518bed17c6 0x2f0c22987970ad6 0x17843d38bf917ee) (w 0x1e562b585070bca 0xe9a499c56b1785 0x168430d4be386c6 0x1e542b5893311e2))) (q (q (w 0x1eaa2d0cbf5173a 0x24ec30c47958c1e 0x2fd62c386169267 0x22525fbc4730785) (w 0x241c14a48958546 0x1cb6270872c97f3 0x1d7a5fdc4190899 0x15ca5fec80509c2)) (q (w 0x138438c45738806 0x13743b94bff8eb6 0x139c3b44c0189b6 0xb0c1a983ac9807) (w 0x30046018850980b 0x301e26e87709807 0x1e82604c2bd074d 0x17942f887ad09b6))))) (q (q (q (q (w 0xb5c1688b9c9817 0xd8c1ae8b9c981b 0x30462f387aa981f 0x93e12a824f053d) (w 0xe0a0d5c1ab154d 0xf2c5234aa785ea 0xe141368b449827 0x73439d4c158706)) (q (w 0x141c4fe4c17837a 0x200422d87f69833 0xb3c16a84f89837 0x307e0808168983b) (w 0x1dea610c0890fed 0x29bc59a4c238a2e 0xe340e3890c966b 0x1f4c1af8c1e921b))) (q (q (w 0x48c094892e984b 0x275e29b89d6984f 0x14b24ecc53713b1 0xd5457e452d8a6e) (w 0x2de660b8b7895fb 0x2bd260bc1dd164d 0xdc5964af583c2 0x6611f8018965b)) (q (w 0x309a11fc09b17c9 0x175454c4be58256 0x1c7e008871e9533 0x2dba38ac5b30e29) (w 0x4a45d64c2788d6 0x2d061078b40975b 0x18fa5cfc20d173d 0xf045b5463f89ba)))) (q (q (q (w 0x106104804096d7 0x862612c2111849 0x1c059421983da 0x2402040b18162) (w 0x2ce0e58a748083 0x2e5253ac5c115c9 0x28141d44ae59022 0x30a603889ae972b)) (q (w 0xe9a615c4191691 0x22042a24c2d869e 0x30c61e58544985f 0x169a617c555185d) (w 0x1dfa2d3c5390a76 0x116c2214c338382 0x4ac0d04c358796 0x15ec0308274986f))) (q (q (w 0x74c1d440618afa 0x157e37f855e9873 0x1bfe432855710d9 0x1c6261dc01116a1) (w 0x2184005800f0022 0x1c20e862090c3 0x30fe20d8b48987b 0x111e2d484470af5)) (q (w 0x186a4fcc2d713f1 0x28045794c418b26 0x233405d4af38b26 0x3c00881fa919b) (w 0x1c7a29bc5370016 0x117c4214c4385e6 0x197c34c4c458ea6 0x1a662aa860c8cbf)))))) (q (q (q (q (q (w 0x272e05489cb08a1 0x17f25fecbfd0ff1 0x5ac3154c478aae 0xb3414e4c4982da) (w 0xb3c16a8c429897 0x9a446c8b9e989b 0x314623288ac989f 0x2342629c4230771)) (q (w 0xacc39d4c55937e 0x2b6623e8ad898af 0x38a62cc3cb0f3d 0x4444d140e38796) (w 0xcaa62dc34309c2 0x443ad42ed85da 0x1dac005876b001e 0x4400581f698bb))) (q (q (w 0x3c00587c298bf 0x1fda630c83d0022 0x16a2631c83f043e 0x7dc4e34c6595da) (w 0x14dc008800f0016 0x29dc5fa853d0bb6 0x2b9253bc3a705a2 0x1f4c3064c678c1e)) (q (w 0x158637e856098d3 0x2fd237ec4710785 0x210a53bca770c0e 0x183c4324c6b80f6) (w 0x183c4014c6d9026 0x4343b44c6f8fe2 0x145c0f14c71823a 0x286e10f8a1a98e7)))) (q (q (q (w 0x31d60e281c10e6d 0x31c43af810f0ff1 0x31de007801298e3 0x1ba24a3c9470525) (w 0x215400780110016 0x2e3e0088b8e98f3 0x110263dc21f12c9 0x219a483c293120e)) (q (w 0x1fc263ec805043e 0x17a42f5880d023a 0x2f9c04488b498ff 0x228e45181aa9903) (w 0xf2c641c0890889 0x321e08e832c990b 0xeaa644c16f0355 0x16bc2a14c8b83b2))) (q (q (w 0x2ed2646c5fd0b5f 0x1bd42a14bb584d2 0x323e12d82908deb 0xe7a648c02d0341) (w 0xbac1974c938562 0x7da64bc0e1192b 0x259264cc1270262 0x1dc4b04c9b8112)) (q (w 0x1a1438b4c9d855e 0x1c5e59087848d0b 0x282e5058871104d 0xeaa16fc25105bd) (w 0x2646254c9f8592 0x161c16d85a89897 0x328e114829e9943 0x682652c0770f41))))) (q (q (q (q (w 0x1441304b3f967e 0x299a653c291052a 0xce43164a6789ca 0x2745fd4ca98682) (w 0x119441c874b1957 0x212a656c45308b6 0x25c4ba4caf8aae 0x32c604c81a292eb)) (q (w 0xa722c2c42d0b09 0x10645374cb384e2 0xb1c1608680996b 0x21344e6874a996f) (w 0x273615182cb0592 0x1a0265cc1dd0755 0x32e460b82c3057a 0x6dc3c287691973))) (q (q (w 0x305c3c24cbb8362 0x1a040d981ad0ed2 0xb0c16482bd0e96 0x32f66018c508367) (w 0x148265fc1190c3d 0x2404660c59b1726 0x330e35186a512de 0x61a662c5171589)) (q (w 0x155c4c44cc78516 0x332e232859a9993 0xb14351874b12de 0xa3449c86810742) (w 0x186c2e985d70b06 0x333640f82a30c32 0x25bc6568cc90b2d 0x214449c839d0d46)))) (q (q (q (w 0x2622664c81f0b5a 0x32b42cb4ccf8b5a 0x155c2fe872112de 0x2144667c583199e) (w 0x213430d85cb0ba6 0x18642e989390c32 0x1aaa668ccc50a2e 0x46402684630942)) (q (w 0x330c23088a50226 0x211c4178a510332 0x60c34e86510f8a 0x1a7c327816f0302) (w 0x136283838d073e 0x1a040c0c5d717e9 0xb0616082c70307 0xb04426804d1999))) (q (q (w 0x1e1440f87f90546 0x13640687a119a2 0xb062c185df1991 0x2b142c38ac91275) (w 0x333a664c8490943 0x172c2e988511272 0x185a666c6190c36 0x207c3c2838d0582)) (q (w 0x240465685208583 0x174c49c839d0d4a 0xe3466685070582 0x2cba160c81f0f0a) (w 0xb044264b2f805e 0x2034668804d1992 0x19541b9892a809b 0x2b1442642c1832e))))))) (q (q (q (q (q (q (w 0x3326307884e9257 0x1360268ccd901a 0x132667c5df1991 0x13640f87a1037a) (w 0x68c5cc805f11f9 0x1340e78b671286 0x734658874a99a3 0x32b44264cd38352)) (q (w 0x214460188ad0b0e 0x186430d85cb0ba6 0x33443b4833d1992 0x334c406881f0ff2) (w 0x24aa656c04d103e 0x1a8444d85fd0aae 0x174c4288939073a 0x179c30c884b0b96))) (q (q (w 0x20346568785071a 0x33464068cc9103e 0x3342669c5d30c31 0x32b43c2881f038e) (w 0x2b1c2a68570995b 0x11742d288391646 0x2c8e424890d08a6 0xe74307833f1335)) (q (w 0x71c29086e50d4e 0x1e1428385a908a6 0x33560ea81a299a3 0x119441c874b0156) (w 0x1a94480852117ce 0x24e4059839d0ed2 0x266266bc81f10a2 0x145c6564cd98c1e)))) (q (q (q (w 0x207c2c38b2299b7 0x1346568507101a 0x1e14166874b19b2 0x2c8e151880d19b6) (w 0x68c0ea8cd91805 0x2134232874b0132 0x1344868ac31646 0x336c3c28cad0a0e)) (q (w 0x2c8e151881f101a 0x335c426858719a1 0x141c02687f9038e 0x336c3c2838d195a) (w 0x136591881f101a 0x1360268cd91019 0x1a0430c85d71991 0x1132591c2bd0586))) (q (q (w 0x10645aec87b16ba 0x28a40388839195b 0x145c3c2816f0332 0x141c29086e50cb6) (w 0xb243a584651646 0x1e840d982cb109a 0x74c18e818a8367 0x27d465e41d39872)) (q (w 0x172c18f83a903ae 0x74c3c281c50c32 0x262a0e9c74b10a2 0x25bc4e6898b8c1e) (w 0x1e140e285210dbe 0x11940e985070a2e 0x1d2c15e82c30d02 0x2144165884d0592))))) (q (q (q (q (w 0x1343fc880d0366 0x74e18f86188367 0x32f24e6c2571785 0x1c2e4e6884d0e16) (w 0xdbc3a581d30d02 0xeac1d381df066a 0x13465d88511972 0x2c8e0e983a686df)) (q (w 0x228a65cc58f0d01 0x32e41b087691806 0x1fe430c861b0b96 0x1e140b78b2310a2) (w 0xe9c19a880d06de 0x26221b7c1b3009a 0x116c45548a38c1e 0x1d2c385836c997b))) (q (q (w 0x322c0d481d713ea 0x1e8459183ab074e 0x214402687f906de 0x32245aa436d8366) (w 0x300c28f86e50cb6 0xdbe28387f90ed2 0x21242c98ac918c9 0x17f42f38cae8e17)) (q (w 0x185c44d85cb1402 0x32e423285210dba 0x1a043a5870b109a 0xdbc1ad836103c2) (w 0x32ec1d583a7066a 0x141c0d9804d101a 0x262a1b7c85106da 0x15545e1884d0aae)))) (q (q (q (w 0x147c36e889b0c02 0x6a40eb89f51806 0x20341b787a10756 0x6cc428804d0ff2) (w 0x2fd2026c36d0a0e 0x336402641b38b96 0x26fc5a4404d901a 0xdbe20c8aff06db)) (q (w 0x48401282130a8d 0xbac54886a90c8a 0xca41968b5f05ce 0x90c2a14645843e) (w 0x187c37786250426 0xa5c03e80830c56 0x32fa354c21f0522 0x84c2a1470b8226))) (q (q (w 0x2a461ae83a89317 0x2c8e15180710529 0xde435482a50521 0x220447482e705d6) (w 0x183c34e88a71232 0x1aa610f81bd073a 0x2cc4cb85870d5d 0xa441588645109a)) (q (w 0x229c48c88811136 0x1aa410f869d0d42 0x2ce42387c5105e 0x161c5648a2d16d1) (w 0xe6c15182b1109a 0xde447446459092 0x191434e80b31232 0x214449c860f109e)))))) (q (q (q (q (q (w 0x333c3fc821f103e 0x2ce406804d0fc6 0x2ce05988a31019 0x87c5f58a1911d1) (w 0x160c2c3884d1312 0x183c1b985170c36 0x1343f187f910a2 0x2034059838d0f0a)) (q (w 0x174c4274645903e 0xe34322860f0e2e 0x2ce406881f0166 0x4240ca81a70f41) (w 0x1664426464580e2 0x2b2454c86fc8d53 0x21343a585870b52 0xa8c42482a9054e))) (q (q (w 0x1d2c0ec81a2854f 0x1c403e80730f42 0x21342c3896680e7 0x1cc4c8823b055a) (w 0xa4400e82a3054e 0x2124423882f052e 0x1abe10f853f0f8a 0x155c42682d71785)) (q (w 0x9439e46fd8aaa 0x1c5e2a185450426 0x155c37e81831099 0x1b9c38985d08307) (w 0x17f4300821309c6 0xb445e146e78a86 0x15542ab8183109a 0x226c50886e68307)))) (q (q (q (w 0x87c357832c8dfb 0x231438d86e68d5f 0x19dc357868d1232 0x87c42788510dfa) (w 0x27d40d142e785ce 0xa9c4c880830f42 0xa5c148807100e6 0xd043e28847105e)) (q (w 0xdbc41c46af90a2 0xea21e7c849079e 0x1cc0ce87a113ea 0x84c37683cf0c52) (w 0x18cc2a185450a4e 0x1abc33b867b1422 0xbac10f87c5105e 0xb9c192833506f6))) (q (q (w 0x183c427818306f2 0x203402687e30166 0x1d2a173c7f910a2 0x1ec3d082eb9916) (w 0x8415183d1151a 0x20bc1bf82970522 0x75c0d040218f8a 0x1c5c08987a107a3)) (q (w 0x87c3e2882f0212 0x1abe02687e30ff2 0x1abc1e780e90c51 0x1214010825f06fa) (w 0x1bb437786b70d92 0x139460184e3062a 0x180437385270426 0x1c6c2a185450bfa))))) (q (q (q (q (w 0x246433c88c50d2a 0x20bc194868d0d12 0x1f8c3fc821f0f8a 0x183c4278183009a) (w 0xb9c0598851101a 0xcbc322837e8043 0x150c37c86910c6a 0xa9c65486ef0426)) (q (w 0x1f1442382970522 0x482074c21f109e 0x1c5c37681730c8e 0x151464b80250426) (w 0x28441bf832f0a86 0x19d433b86951212 0x87c3e2882f01d2 0x2c8c1d640258686))) (q (q (w 0x1c2c3d089f50346 0x1be44988691065e 0x189437782130a86 0x9412f825d1952) (w 0x8419a83390682 0x20bc10f818305ce 0x1f8c3fc87c5108e 0x213c42880b3009a)) (q (w 0x183c4c4880d0c1e 0x1f43144021901a 0x333c01040258106 0x9741484021901a) (w 0x60c4c540e984fa 0x75c0d241218b5a 0x97608481130f42 0x145c3838ac50d51)))) (q (q (q (w 0xe3c0748785114e 0x1b9a074c27d0506 0x2464462871b0fde 0x18a212fc3290d1a) (w 0x1c4039825d003a 0x24c43488297065e 0x7fc37781210df2 0xce41a08ca90ed2)) (q (w 0x60c074825f0686 0x1f14423882f043e 0x1f8c4c4884f0ff2 0xdd41b980b3009a) (w 0x76406860f0042 0x213c00e85df10a1 0x16a200ec80d0c1e 0x31c43d040218b0e))) (q (q (w 0x1ce3858624809b 0x2fda059c8dd0525 0xb4c34040e988e2 0xb1c4e6412185b2) (w 0x2034307899c8307 0x97e00e832304bb 0x273a153c5891569 0x11cc4ff42e78a0e)) (q (w 0xe3e2388ab4862b 0x1dea1e7c33f0739 0x1cac1784485867e 0x191615789c08a8b) (w 0x5d2323c8b50a45 0xa5a0bac0050c9a 0x19d60cd864d91ba 0x1a261d783b30989)))))))) (q (q (q (q (q (q (q (w 0x1512346c29f02f9 0x2b522a2c1f101ca 0x197c1ca46958166 0x59232fc309072b) (w 0xf2c4d846a989aa 0x1ade10a88d08d5f 0xf1c26c8459148d 0x1d2422d8750878f)) (q (w 0x1a1c19546e79772 0x1bb615f829c8d0f 0x1e5a37ec06b0785 0xc3c3af47139842) (w 0x28343b1430f934a 0x4443ac4717934a 0x162a395c4bb18e2 0x2240cd458b84d2))) (q (q (w 0xa7a3f7c10f0e7b 0x317a451c2c5044e 0xd9c0b248b5801e 0x2bec2bd48dd808a) (w 0xb6438f498b94fa 0x21745c749c185a6 0xac422d8bf0939f 0x140e2bb850293ff)) (q (w 0x18641c1861b0a52 0xac453d45298a2e 0x286620f857e941b 0x29ee50686e117cd) (w 0x29f65f386e114c9 0x2f9a546c2b11715 0x236a57dc45b1126 0x1ac2481cbe71206)))) (q (q (q (w 0xe72591c50b0a12 0x141c2904b498722 0x87c5fc8b7296ab 0x136c19f8ad296bf) (w 0x2da62c3886895a7 0x14d629a85310bf5 0x148248dc91b190d 0x1ac06948939126)) (q (w 0xe82234c7d308d2 0x8248dc1bd1236 0x1a40c64b8f88de 0x2fae62183829773) (w 0x62a5f8c05502e9 0x4463b4bf781f6 0x161c2bf4bf98016 0x317e18d871e9843))) (q (q (w 0x622632c60f1085 0x57a288c5110206 0x4040c54c778202 0x325e2f3883e9913) (w 0xcba657c2fb0705 0x18c069498f931e 0x32ee022815e9973 0x32fe0e381cd0e71)) (q (w 0x38a667c1250db1 0x30c2668c7350d9a 0x136c3004c31843e 0x12e40b04cd7867e) (w 0xf2c2a34cd98962 0x337609486fa99b7 0x21e40c44cdf8e0a 0x1216242878e99c3))))) (q (q (q (q (w 0x338e3fb833f1089 0x27fe481850713fd 0x3c00580110e19 0x339e19a890299cb) (w 0x1c12674c5170c35 0x33ae007800b0022 0xcba676c1c70f05 0x1aaa677c38105ca)) (q (w 0x84413447f88fe 0x33ce0d8877e99e3 0x22d267ac60f100d 0x6c43be4cf7850e) (w 0x1e7c5b987a699f3 0x33f60b7819899f7 0x30c267fc2d515c9 0x6ec39c4d018aae))) (q (q (w 0x33ec3d04d038362 0x1b6c32d87350332 0x315c3d44cfb8dca 0x82410682e098af) (w 0x2d565aa861a9a0b 0x7845474d079202 0x340c22b873a951f 0x202c044879888af)) (q (w 0x88611088149a13 0x342e29184db1089 0x235a686c1b114a1 0x148a46bc25b0b06) (w 0x107c1004947928e 0x1eb426d88b69a1f 0x315c3d4873b0f42 0x6f40db876298af)))) (q (q (q (w 0x6f40e587589a23 0x1cdc1678c5c9a27 0x1d5a68ac1bb036e 0x1dd268bc1b70362) (w 0x345e68b87590382 0x33aa2b2c5870ac9 0x116c459485990b2 0x155c64b47ef8fde)) (q (w 0x210c51885090622 0x1184307889b0db6 0x298c32a865108c6 0x1e0c4228b7b1a1a) (w 0x1fbc405883b105a 0x5bc5274c97821e 0x1d9c3b0808908b6 0x21a2675c7570ede))) (q (q (w 0x325c686c8150c1e 0xf2c4314c9799d6 0x116c67d852299d7 0x139c4224d198112) (w 0x1e543cc4d1b8ece 0x1c7c45a83809a3b 0x348627388189a3f 0x322a691c557116d)) (q (w 0x7243a54d25859e 0x1d345fc4d278ed2 0x1d5c0e487389a53 0x7046724c7598ea) (w 0x155c4124d2b98ba 0x348669087609a5b 0x148468d845b111d 0x7243ac4d2f8a3e)))))) (q (q (q (q (q (w 0x6dc39b4d318376 0x1e0a698cd310e76 0x1e2a699c7670382 0x1e1a69ac76f0382) (w 0x34ae6958c5d0382 0x1d244208bbf107d 0x2b9269bc767108a 0xb3c1d24d39869e)) (q (w 0x191a69ec1df1a77 0x21a269fcb710dce 0x13740db88430fde 0x202c3f788149a83) (w 0x2bca3f7cd410c1e 0x161c0304af3841a 0x17bc57989b300c3 0x158c4888d389a87))) (q (q (w 0x325c0ef860f0a2e 0xa3c6a18d3f1a82 0x43c26e81b70296 0x30f264bc5eb0bca) (w 0x276420c8aff137e 0x34e625d828f0bde 0x2bcc5f54c97992e 0x2faa69fc94514ee)) (q (w 0x17ac2f28945173e 0x33c5fd4c97992e 0xea417080c51a83 0x160445a834f185a) (w 0x10642f289d9173e 0x1843f74d45928a 0x34e426e81b7051e 0x325c10385eb13b2)))) (q (q (q (w 0xe0c5b58a028fdf 0x78c501c51709fe 0x17ac1d383a905aa 0x12ec64b83530fde) (w 0xe8c66347ef8296 0x331e2b58258992f 0x243a69cc1df1651 0x11743a9490f88a6)) (q (w 0x2245ba4d479086 0x17c42f288509a93 0x191e22d86469a97 0x11745e04d4d8112) (w 0x27e469f4bc18db6 0x2764579806113f3 0x34fe53b828f0bd6 0x273a6a7c4e71a95))) (q (q (w 0x183c4364d5198ce 0xc8c2f8825c9aa7 0x35241ac873e84bb 0x212c42688390aae) (w 0x17bc4d985f11a96 0x34fc3f781b71a9e 0xb546a24d558bd6 0xe9c15188b70e96)) (q (w 0x1a026abc84d051e 0x2e7c6ab834f06a6 0x352c425884d0aae 0x353c2f785f10bca) (w 0x1fbc69f85eb1aaa 0x17ac3ca47ef836e 0x34fe3f787958f32 0x116c29185b70db5))))) (q (q (q (q (w 0x17c43d08d450f3e 0x155c45b873b05aa 0xe9c15185e50f5a 0x1ea41d481a90f56) (w 0xa3c69f85eb13f2 0x302c3f785ef0f4e 0x313c5ce45b78fde 0x16dc1a7835706a6)) (q (w 0x2fe22dbc7ef1a7e 0x6ec681874d182e 0xb8614682e08fdf 0x1dc24e1c5571385) (w 0x27e63b085eb0c1e 0x2aec4fc4bf98b6e 0x30f457f49f98b6e 0x2aee2f784190be2))) (q (q (w 0x30d2605c2b3116d 0x21a443288430112 0x202c6848c349a07 0x340c30788151026) (w 0x34fe6a988189a07 0x34626a2c5eb0bca 0x213c421816f09b6 0x346630788690f1a)) (q (w 0x116c26d8baf1a05 0x346440a880b101a 0x10644df8afe9a07 0x350c2f88d031576) (w 0x35142fa89f9051e 0x22742f585ef1366 0x27e63ca8bf906aa 0x3392475c8eb0525)))) (q (q (q (w 0x2d845f54abb8f0e 0x17945d04b61928a 0x17ac5b08d0505c2 0x2fe64fc83a7051e) (w 0x332e3aa8ccb10d5 0xa4c672c25b0709 0x1dc38889311a07 0xe9c15187551996)) (q (w 0x346626d884c9997 0x240438385230b36 0x2dc4149867b114e 0x114c5754d458dce) (w 0x1c141498a6f0cf6 0x2134578807709b6 0x136c3a54aeb8ea2 0x2404149852300ee))) (q (q (w 0x166c388870f1262 0x352c2298b349a97 0x15dc1398d4515d6 0x160c665838504b6) (w 0x17ac2f885e51742 0xa3c5fc820905ae 0xea40d483a70546 0x31341c14aeb93f2)) (q (w 0x27e44a283a715d6 0x31741ab8c4e95d7 0xd544fc8353069e 0x2c6a575c5b715d6) (w 0xb5c5b04b1b86aa 0x17c462b4b35874e 0x1e9c2f287ad0aae 0x115c59a87a90bde))))))) (q (q (q (q (q (q (w 0x1d641aa8b1b1492 0x16de2db89f915d6 0x27e6229844f0dcd 0x2bae3b084dd1019) (w 0x1bea4eac9d504e9 0x1ec4224b1b8276 0x31ac3a94b358eaa 0x2fe605081a696c3)) (q (w 0x1caa505c28f1415 0x744512472b8646 0x315e68a8d10989b 0x157a4b3c5a712cd) (w 0x14cc2c2455f8a62 0x31ae0dc8c9c8b0b 0xc424c8c1f11321 0x117422043118a6a))) (q (q (w 0xe0429d871e8a6b 0x11e238fc96d0afa 0x4d40fb4479877a 0x7e41c341358276) (w 0x1c340e0875a92db 0x1c645ed8704993b 0x251a665c75b0026 0x1c466580a70dce)) (q (w 0xb5c2c18331034e 0xbec6218ba104e6 0xe0c12d828705e6 0x7640d48945070a) (w 0x16dc0eb8c030546 0x22d2198c5e5074e 0x2e841c282898512 0xcc41a9834f06ae)))) (q (q (q (w 0x313c68f4331928a 0xea42e78353069e 0x348a198c9450662 0x204c40c87430566) (w 0x270c4324357902a 0x25bc3a9886910da 0x147c2e7c6df0c1e 0x1b9c2e78522928f)) (q (w 0x251c28385010832 0xa3c6a185ef06ae 0x300c0ec81a90662 0xd5e1d485b703ae) (w 0x16de1a9834f1aa1 0x17941988b9f06ae 0xd5e1a783a88663 0xcc62f885eb0661))) (q (q (w 0x173e2ce88c916e5 0x26ea4a3cc590f4d 0x183c3a14c4f878a 0x1d82665c75318b3) (w 0x350e3b88d158c1e 0x22c26a2c689105d 0x252a450cbe91142 0x9bc38f494b844e)) (q (w 0x203626d880c8e3f 0xeaa598c4db1661 0x353e0be8d4b8596 0x354e43182b30e9d) (w 0x355627384650e6d 0x252a6abc33102f9 0x26cc5cf871f0586 0x204a38fc5eb1aae))))) (q (q (q (q (w 0x252e40c88151a46 0x183c43486ff116d 0x3194405494b9296 0x332c51f894a98cb) (w 0x7640eb8c031297 0x35426acc71f0352 0x35641ab83ad0586 0x17ac6ab8c090e3e)) (q (w 0x31e45de874c9813 0x317442c88611736 0xd3c19a8d57173e 0x7640d4835306aa) (w 0xe8e2f58c090746 0x2b9430785eb139d 0xd4c1d189370e9b 0x355c38f8c09069e))) (q (q (w 0x1a0426d8860869f 0xe8e307881286a7 0xd3c0f182c9074d 0x158c4a541e39aae) (w 0x1c7c60181a903c6 0xd3e03889ba83c7 0x2e7c38f85b703c5 0x1eb4691873a83c7)) (q (w 0x216630788148b6f 0x78c0f083551295 0x21aa0f1c71f0352 0x183c40c43559a32) (w 0x136c664880c9297 0x1c7c0f18c099a7e 0x3176406881883c7 0xeb20f1c5eb03c5)))) (q (q (q (w 0x1c7c6a84cc98586 0xd5c6ab8937180a 0x78e2f885eb03c6 0x15ec56480c7085d) (w 0x25a42c38021088e 0x17ac5cd8d4f1366 0xb2c5a085a7185a 0x17bc0f18d57051e)) (q (w 0xd5e0dd8a2683c7 0x22d2217c2d50749 0x23c659426384c6 0x169e1a68776888f) (w 0x1ba43de87050eb6 0x3444689879a8e3f 0x2d060e4874492d3 0x2a361488a8d052d))) (q (q (w 0x226c46d8d2d0c01 0x148c37286dd0d4e 0x2e940e68bc4980b 0x25a40d481a3185b) (w 0x32ce0d48969130a 0x6a40958c2d0349 0x348e0ea89429a33 0x34660d489431a31)) (q (w 0x30f2696c09914b1 0x32bc3de4d4f8122 0x2640f44caf94c2 0x346668c8cb29aaf) (w 0x133449d846d0895 0x24420d85050a02 0xe141338bea8897 0xbec35f81f884cf)))))) (q (q (q (q (q (w 0xd3439b44cd8706 0x2fae2ab87771816 0x1db445e834d1809 0xd346354c0597d6) (w 0x2fac3b6874f0f4e 0x31ae328819a97d7 0xac422d808911ca 0x356422587669ab3)) (q (w 0x1ddc1a6876b0eb2 0x112c41f4d5b8212 0x356c42a87a71ab2 0x1dc635485597d6) (w 0xac46aa873711ca 0x1dac2254beb89ce 0x1d645f58d591a36 0xf5c48a83c28ed7))) (q (q (w 0x6a459f8968922b 0xe0c17d81f697d7 0x107c2554c6b870a 0x333a6acc00d1aab) (w 0x2ea45234ccf8256 0x23461e881d08b6 0x20942ab8c0b0e8a 0x4fc12f810902fa)) (q (w 0x35762838ada9ab7 0x1d843ab8d5f9586 0x35861588777069a 0x35844098d5f0f11) (w 0x356c1588c05189a 0x5f40f1813f1806 0x2e2c323413f899a 0x302c3a2844b103a)))) (q (q (q (w 0x1d8c3cd855709ce 0x112e0848823104a 0x215408484e70ed5 0x78c09f81450896) (w 0x4fe084800d02fa 0x141c28b8ac30e71 0x1d0c3a4841b0a02 0x11f42838a86828b)) (q (w 0x107c225c5050a02 0x4cc12f84db0c8f 0x4ce2668109027e 0x21f4412895b073d) (w 0x1b9436f86a712de 0x2d9c28085070a42 0x28402f88710dce 0x4fe0f181a7011a))) (q (q (w 0x1ec235ac6b50b39 0x5bc67d476b8122 0x207428f877f08b6 0x353c28385171716) (w 0x20a420f85e90a02 0x1e6c60587450c1e 0x21c6307882890ab 0x215426d825f0bd2)) (q (w 0x215641288070aae 0x141c28b8ac30f05 0x1dac405841f0a02 0x1ad4229845b028a) (w 0x5162ab82b11816 0x51443ec4db04b9 0x256c452414582fa 0x20fa452c5070a2e))))) (q (q (q (q (w 0x1404206841b1a92 0x1e9c43e82b1114a 0x4cc09f8855028a 0x4ce266817d03c6) (w 0x4fe61b8a250e6d 0x28940a2cb410ec5 0x2b6a42ac1a9186e 0x6c43bf895b8a2e)) (q (w 0x1dd2543c8550f36 0x6f40e5813f12b6 0x6a454381c7039a 0x20a2099c1e30266) (w 0x4fe403860f0bd6 0x57a543c4cd03c6 0x1d32561c0fb03b6 0x80e1008203040a))) (q (q (w 0x26cc102c41915fd 0x17ac421474d8bd6 0x116c3a6880b0c1e 0x5f42ab82b10d6a) (w 0x21f4452474d90fa 0x183c432849509fe 0x13343a688130dd2 0x5f454382b10266)) (q (w 0x1b6466781a08e9b 0x145c24748a58eb6 0x1dd45a0c9851a3a 0x6f40e588a5130a) (w 0x2a1c3a681a9038e 0x1e6a099c4cd0266 0x17ac434474d99e6 0x4cc543c8150c1e)))) (q (q (q (w 0x191c12f4133899a 0x4240958c03182a 0x4cc04f81a711ce 0x89c29d8266899b) (w 0x89e1368c550afa 0x1bbc1118a530a85 0x188c315834b0cd2 0x21d443b88b10c02)) (q (w 0x1b6c36e88811136 0x357428f42238aae 0x46c08a822284cf 0x974133804b0c8e) (w 0x2192111c28f0646 0x976409860f0bd6 0x88e09f87950446 0x88a133c27114b5))) (q (q (w 0x78c2668a6110fa 0xbec1c342238266 0x7dc1c342fb84de 0x80e10184cd83f2) (w 0x160c665846514e1 0x18842bd8507013a 0x191e4d984190a02 0xf2c39f835914b9)) (q (w 0x183c405435988b6 0x191c1ac8c648cd3 0x97c26d85eb1366 0x9721acc55718d6) (w 0x80c2f8835905f6 0x1dd2111c2230266 0x9763a681c7037a 0x32bc53081bd1149)))))))))) (q (q (q (q (w 0xd660d48cb30296 0x191e40e81bd0f3d 0x1cfe41281bd0f4d 0x1b623a6c1cb1149) (w 0x1e5243ac7bd037a 0x341ac813f037a 0x2d040de813e86b3 0x6a41ac820318d6)) (q (w 0x78c1118d1904ba 0x26cc11342038266 0x2a1c136838705fa 0x2a1c17d87048447) (w 0x4ce10181330446 0x3552101c5170f1d 0x31ac111c00d0bd6 0x2f9c4a98aa0844f))) (q (q (w 0x141c2068419108a 0x34fc24a84ff0a0a 0x21441118719044e 0x17c4099886710d6) (w 0x261462687188447 0x6f43c787550f5a 0x88c0d481c7039a 0x4ce0f181331056)) (q (w 0x25b2111c1cf186d 0x182113c2fb04de 0x3554113426d95e6 0x3564635422785f6) (w 0xbf65d4881c85f7 0x4cc13685f105f5 0x4946a142fb9366 0x17fc190834d01ee)))) (q (q (q (w 0x172c53a8a011136 0x13ec28f86170dba 0x4fc56285070a1e 0x99c2bd8c0903ee) (w 0x17c42c389c7044e 0x4cc0f189b305f6 0x4fe233844881ef 0x1b9207bc5eb01ed)) (q (w 0x72c39b4227912a 0x4ac51282fb839a 0x1ef2095c1a910aa 0x26140d0812b0e9a) (w 0x1daa095c1a90322 0x125c320435988de 0x25a403185110be2 0x2de443a825d0352))) (q (q (w 0xe1e0f180f70256 0x201a288c00d18d5 0xe1c288874d90e2 0x6f468e479583c6) (w 0x4ac1c385110f2a 0x13fa1c3c1e301ee 0x97428b841f0b86 0xbfc09287ca8a23)) (q (w 0xe1c2888875092a 0x4ac12e89690266 0x1d1207bc1e301ee 0x49665f877f038a) (w 0x28ba095c48308fd 0x98a17fc419168e 0x98e14f82a104a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1188999232510689289),(14,117660227911766),(16,16174940336),(18,122406174417886809864421391),(21,569517707961641409315949715604),(32,55616823422433217888854151),(38,7896026205551489368087),(48,1085491767493902508),(57,16616688722534411402086030355577626634),(88,927837191354318991),(89,1292559484488859662),(113,465561775529117575319551556915063255744546),(116,1085492868750647441),(123,1117019163707097209),(127,7859258829188820549779),(144,8892294512816187121750),(146,105563586428961),(149,19109680895795185690677187267669344262),(153,1117024664419754118),(154,824252750724522122),(159,8892357580805170086086),(162,864774701003046945),(163,963870386017198219),(186,163425615864559321056148537350),(190,1425454),(192,16309428405),(193,132503567720617),(213,10551785325185745502233),(217,1974389),(233,14765465781),(241,16644579511),(245,80273610948643),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,14905419600110310195234),(256,92918531571846),(257,136354273886236),(258,1017927327722881162),(265,23757471843),(268,2089335797133173826439968242941962),(272,8855274904080005603375),(273,100615985537177),(274,10847144907794660253702),(275,1589867979603378208),(277,1040428282691272873),(282,1035927981531660455),(283,1035927981128999046),(284,1035927981531652230),(287,932325396946477086),(295,128104850071694),(302,105563720744993),(303,14362820694),(304,1342104577746755594),(305,68915671633582329186009230),(307,15168037003),(310,9150675064176080535726),(314,837765199746654346),(319,212523165492200682788326650029407069528578917757329434),(324,1067478468093370536),(339,9187564045975227744456),(346,123616834470152191827386402),(347,14765695123),(352,151046518514938761147261861910),(367,8855301948225745174700),(368,8855504605810728960144),(371,16376537181),(373,7896075755043464855568),(374,11437499272096421175318),(376,11289920815357093109778),(381,83572547919905),(382,8486466157489234174016),(383,125358218739910),(384,1094477525801844870),(385,1089971177462849682),(391,1116992773347090489),(392,7626485626920758319577906935300162),(394,1085497268072161425),(408,12953509935),(423,13893156879),(425,9150548929847785488473),(426,1117024663345430617),(427,1585329197147217937),(428,132505043869835),(437,1116998273120780440),(438,1026944973747601547),(439,1026944973747470510),(455,75264524664629064541733009),(458,247606446115881701997610811420),(465,126456320385126),(476,14942313105852063088706),(483,391856603189739542),(487,11806461178467179749408),(488,106113543643286),(489,13873055031451899076696),(490,12027736550504451858438),(498,1049465171377447046),(520,181424519471114),(521,1035945575999725773),(522,113813211979918),(530,13245271208861257801798),(533,869290946491195534),(535,869295894494970001),(536,16308986013),(539,435806883542358030672054009992),(547,96768768483467),(549,909775509079195670),(555,86871888756769),(563,1085492868750647503),(564,41376846295523683989673003941455052936),(571,131955422773392),(572,117112015798416),(578,9150404801458388541468),(579,1522279351851835410),(583,16309256339),(592,16175104176),(597,133055269912722),(598,136355885244596),(601,132506453745868),(602,124258371461295),(614,102814136221830),(616,896316391606640786),(628,1121521666105204940),(629,1026940026482163865),(630,16174096465),(632,176477522493472),(635,136354006220952),(636,819754099772031030),(641,130306893562027),(646,30226576963107594317611036),(653,125359158263965),(658,299615645461909798531929210897),(660,136351992602781),(662,1859799),(663,13097638680886774136866),(666,1504245711217238030),(667,124806650757288),(674,282270278373146871828672757766),(685,16175136849),(686,2271889873848535090615370251567138),(687,297137347494716228791800496162),(688,2434166482744992868098160277864488),(689,106115221397649),(690,132506654875817),(695,1117024664621465768),(696,74962293209726508034818248),(697,1117024664621293736),(706,4021809089018348453932),(708,16175087821),(709,132506319282349),(720,1121528809910419486),(723,299615645461891771488432029721),(727,13208395741161340067878),(730,93696068076206599713513494),(731,5030428814283527379512238442545182),(738,819741997224173593),(742,13872496542212319518776),(743,279805884750227058823260405774),(744,1675403390463148084),(750,1117027414004367540),(763,1020120928945452853645913292880),(773,9187564037178396377293),(776,26106282042),(783,14351864145614343323654),(784,8486466158039661658246),(785,14499438098204019736582),(786,14315123789751604543522),(787,2312442300355490579888528234397714),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,1508763056686546982),(792,34155991687204313848217632),(793,3514655),(794,3547451),(795,3350793),(797,3481873),(798,3514641),(799,391857152744218649),(800,1720477),(801,3350805),(802,96718529974000387191210001),(803,927847086958428193),(804,3514649),(805,3547417),(806,1292558934397468686),(807,3416349),(808,3383583),(812,113810192195723),(813,3547423),(814,14647165183078376472610),(815,247606446115877198397983440924),(816,15906463931),(817,27112915002),(818,27381350458),(819,14765645963),(820,113262180851790),(822,3186987),(825,1445681871819456526),(826,14206428078128464511811598),(828,3481903),(830,34155991687194967395319822),(831,3186995),(832,963869287847886934),(834,3055923),(835,1589801458478759958),(836,188022327369750),(837,16624574910307145563291670),(838,96768164479022),(840,3547447),(841,3383611),(842,215418191336774992334095114254),(843,13872496542762075086873),(844,1121530462130864233),(845,80273610948675),(851,3547457),(852,6789090952341407989849),(853,2028448957264014187361744988487686),(854,14647165200672710262850),(855,108202661326189092844003375),(856,15052993570294320398402),(857,3187015),(858,4169432583403485921312),(859,102816082411559),(860,3187019),(863,1532043),(865,3481935),(866,3514703),(868,3318099),(870,3383639),(871,3449175),(873,3514711),(875,12323911273100780077126),(876,711649014735487006),(880,3023201),(881,13577821562824274280528),(883,131955220938833),(884,1035908187906162790),(885,1089951383434608754),(886,788225053955334286),(888,36574175493948582075686982),(889,2941263),(890,1400676665629884454),(893,720663361621205127),(894,8412670170694258139277),(895,9150675058121249792105),(898,1080944184179867760),(901,117570471175457090184601610),(902,702641815480746012),(905,7600878300365559554063),(906,222109201236019),(907,1116998270905163831),(908,1116972981198831736),(910,16309256405),(911,326709291443578763060133405436107263696928),(915,11806208973589243494429),(916,34156139261156903793066016),(917,711652309847171095),(918,4464634531228745654297),(919,3394561215127013769238),(920,24181431311140196295327758),(921,23879015370781403396653070),(922,3383631),(926,10551893420373096783894),(927,1035933478015516705),(934,133053793386560),(941,684627416971264024),(942,1585333595127021600),(949,114363102011531),(955,299615645461891771489036132384),(956,869297543158374545),(969,596758433233301074223644999712),(983,4464634540574997348384),(984,114363101986955),(986,55012028466725677159202870),(988,837749804301860922),(990,864771402066083904),(991,16309108883),(993,927821796849270862),(995,14315123807345938333762),(999,1802323),(1001,1121521666105114777),(1003,16616688715106468934918845048620662790),(1005,1589806406348177440),(1010,136354006221005),(1011,16175038669),(1012,14094557277),(1013,1067478470241165512),(1015,58337017233056073467043871),(1030,963872582959571002),(1068,131953878524016),(1072,1116991675178483832),(1079,200118431744044),(1081,1504264403250921542),(1082,7084261373319203307553),(1084,125359158403281),(1085,113813011112078),(1087,11142049619144025038865),(1088,3383655),(1089,2629919),(1090,1445673074652561430),(1091,132504104575136),(1092,1117019161626460249),(1093,8486186887577791701081),(1094,3088695),(1095,1117024659184681049),(1096,6420237140058287759494),(1097,4169432585602509176864),(1099,2941215),(1100,1292568830941724704),(1101,3449209),(1102,12953518113),(1103,36574286156377732283760672),(1104,36574286196933771584536624),(1105,824254950418817166),(1107,3383599),(1108,4464634533977927385120),(1109,36574175471417936736157721),(1110,4464634531778367258656),(1111,1585315452715278367),(1112,13872496542763753201752),(1113,157785824821280),(1114,1026919682631098536),(1115,4169432583401338306577),(1116,3210093795282921119769),(1117,36573843430029008950460454),(1118,1080990364070625361),(1119,1080950781651853342),(1120,96218006151307),(1121,18112759891526742782501742838389424141),(1122,3481959),(1123,14765670607),(1124,3023183),(1125,1026937277300465809),(1126,111526358554691710335696904),(1127,32946918275615548856664098),(1128,102816082608270),(1129,11142297321521979711530),(1130,1103515515208040650),(1131,71635164107590728847581198),(1132,133603213631658),(1133,11806425149669892284448),(1134,75263602025642968384438417),(1135,8855139778499468304443),(1136,932333094467477639),(1137,1585329197147168785),(1138,124523824041323385426673696),(1139,118209782210702),(1140,11437526296992653131814),(1141,14508844018487257410519054),(1142,1288059732078305294),(1143,16375980203),(1144,16175136976),(1145,16175087818),(1146,869297544836251801),(1147,118208238706841),(1148,12618036865563303231567),(1149,113811198836895),(1150,963850593868234838),(1151,6715330993791546343470),(1152,3514721),(1153,34155548960842945191600160),(1154,176477790928928),(1155,24181431311148993462222862),(1156,3449143),(1157,157786093256736),(1158,3394561233270834855965),(1159,1040449725315760209),(1160,120959232483488),(1161,14765646029),(1162,1026938926769234119),(1163,1445681871819423758),(1164,3383607),(1165,26296534905579585715617823),(1166,19647073926779507122053142),(1167,2810167),(1168,1292563883072208918),(1169,2810143),(1170,26599578080272879938953242),(1171,3088727),(1172,1292563883072307222),(1173,120960641269846),(1174,1292563332980850710),(1175,819735405792378934),(1176,3547439),(1177,16376430792),(1178,26599578134329822517215302),(1179,106114617548960),(1180,9150548936445525671993),(1181,15302631624),(1182,1117010367546597430),(1183,2892119),(1184,932341891634380959),(1185,87971601784979),(1186,229),(1187,8486430102296889712670),(1188,7084265876919165763648),(1189,136351925076083),(1190,129755929600175),(1191,113811198828694),(1192,19647258394225192422604814),(1194,3246987288378477903886),(1195,13577348635934461657136),(1196,2744607),(1197,1286283),(1198,8929061886975671803965),(1199,13208413754460270542886),(1200,19647110820264355939139598),(1201,116560246309013),(1202,14508844000472858901004302),(1203,9150670557827942449320),(1204,105563720712225),(1205,8486340030308973068315),(1207,3481969),(1208,133603213262982),(1209,1103483625746464920),(1210,1040445877024596103),(1211,11806208971939372072977),(1212,87421711753366),(1213,118208171581593),(1214,7084382987553988771984),(1215,1035929631336022183),(1216,12549775403),(1217,968387732895285383),(1218,100616052662419),(1219,65289669010057027776749704),(1220,7651246166),(1221,1026944974083186888),(1222,12550873269),(1223,16624574905800796888285198),(1224,2028404386284037923462673126735878),(1225,13556883499),(1226,6862832853051513225232),(1227,1693419988129865753),(1228,16711041110),(1229,8053997654),(1230,7651115062),(1231,19647258394225192691040270),(1232,106113543676046),(1233,36573843362457421347078166),(1234,1116976274834137143),(1235,16926990841650492131713038),(1236,16309256373),(1237,113257751429198),(1238,16175087823),(1239,10671472663),(1240,13208332681418425950255),(1241,16242229475),(1242,932333094467453063),(1243,7852630109),(1244,15167496235),(1245,13893157006),(1246,8892393606303452627088),(1247,15167774859),(1248,8892357563211104788625),(1249,13577348635934461386769),(1250,13872496541113814548536),(1251,16175087786),(1252,61146942257473754413815136910865662018),(1253,932356185352691847),(1254,132503567728809),(1255,1089970077414260850),(1256,7084261359569871495198),(1257,16710811702),(1258,6862972516324592582815),(1259,2040035),(1260,1859767),(1261,72543482209186732198461582),(1262,125358420082888),(1263,14430060691),(1264,7933032307880124096655),(1265,1117027414004408500),(1266,19647258430258388293386262),(1267,68916704763853643288092819),(1268,1540347076943732806),(1269,8412683686994054299790),(1270,96218677321870),(1271,8412683685344451289230),(1272,14430060695),(1273,1933429),(1274,74961296747737513472761911),(1275,1950089428668301334),(1276,1080972771884908625),(1277,1026942225102790801),(1278,1657445616735354928),(1279,34155401386890355515187232),(1281,133055269789853),(1282,15839207605),(1283,1720527),(1284,1657454966879428688),(1285,1080969473349263407),(1286,13577312604387052888111),(1287,16309215434),(1288,3449191),(1289,1040449725315760270),(1290,1026942225639637192),(1291,936862535503962271),(1292,15839084683),(1293,31435871654542306642878486),(1294,14161502355),(1295,779210707002622091),(1296,9150454355355659141272),(1297,1049464071731683532),(1298,87971601719435),(1299,1585329197147226129),(1300,10551893412126692425745),(1301,1802445),(1302,205),(1303,13960339654),(1304,1585317652208025625),(1305,26599578134303431016529942),(1306,157786093322272),(1307,16926990841650492131688462),(1308,15168258157),(1309,124808194384050),(1310,124808664146098),(1311,12953518129),(1312,4169450597799847788561),(1313,4169378540207890579470),(1314,188572150399008),(1315,3247018814125625311254),(1316,106115221397657),(1317,7626978365443625745080110658355225),(1318,134702725243050),(1319,3246987262537337356302),(1320,10551803340134145040406),(1322,15168282826),(1323,15168299213),(1324,716156463458951310),(1326,3246987288378746650656),(1327,16926990841650492131721238),(1329,3246987262537337356310),(1330,1657386792527921231),(1331,1585333594590093344),(1332,819740897712545809),(1333,1532077),(1334,10671472673),(1335,114363102478471),(1337,1020120928945452853645846184016),(1338,136355885252787),(1339,16712081601),(1340,8486466158589753508040),(1341,34156139315207796238442528),(1342,4169450606598893985824),(1343,10551929453568162258970),(1344,534854176828936409132123234440),(1345,289712427268365160154757873716),(1346,13208413754460270772294),(1348,96718234826095207838384153),(1349,3394597274163891191830),(1350,747778050492341194612722188326),(1351,1085473625417654417),(1352,136902151151776),(1353,3394561240968422752270),(1354,27808245686013319186735121),(1355,11437373169657520209951),(1356,16309387477),(1357,36573843362462369485094944),(1358,1802413),(1359,6774572421017909044438524787998786),(1360,12322934004626561294410),(1361,14765695187),(1362,1540278906819895321),(1363,12550840467),(1364,122105197422654854925770786),(1365,1851597),(1366,87971601694743),(1367,1657421977235554384),(1368,16711909589),(1369,1802315),(1370,1121526064889823432),(1371,14764630091),(1372,132506721845421),(1373,810742502202245148),(1374,3394597262067920928797),(1375,827042477460455760500823244872),(1376,1441187618913452057),(1377,55616380669045303061651592),(1378,1974492),(1379,132506990485703),(1380,132506990485680),(1381,74054676273597726984421512),(1382,1504253408134668358),(1383,8296332496021207130562548075782162),(1384,16309387445),(1385,36573400636101000828477472),(1386,10551929453568162258958),(1387,15839420619),(1388,761939),(1389,1802379),(1390,132505916842195),(1391,16711909557),(1392,963870383466553398),(1393,6774522901905032740218755923238930),(1394,837768498281513018),(1395,16443203765),(1396,12618099930801560543254),(1397,963872585039945786),(1398,129757674610888),(1399,1654877),(1400,13557522579),(1401,136355684163757),(1402,106114214731921),(1403,8486479672687237652682),(1404,14564368591),(1405,4169432585602442068000),(1406,869296444452053046),(1407,1017924578943811722),(1408,792729752825897095),(1409,133057082081482),(1410,1999021),(1411,1085492868817739976),(1412,136904500150472),(1413,12550594707),(1414,1802447),(1415,1532079),(1416,125357883195549),(1417,136355616858326),(1418,1040445877025063113),(1419,133056343654570),(1420,87421443268750),(1421,824246703410520199),(1422,8486322025257252274310),(1423,1085463728604979342),(1424,1999005),(1425,15052993575241854238749),(1426,3246987288378746339342),(1427,106115020095641),(1428,106114483224721),(1429,100061531258905),(1430,109413622153383),(1431,1049465169229701263),(1432,15532703509397612847191),(1433,869295894964723857),(1434,9150512881256066572303),(1435,968388282986668167),(1436,15302541512),(1437,1085481323207401670),(1438,1103514961828012178),(1439,12550668447),(1441,118208171499662),(1442,98416425255046),(1444,11806208971939774726173),(1445,118208238706835),(1446,16616688737389691836617105506075492358),(1447,118211057606807),(1448,788210208669253766),(1449,11806208973588706598929),(1450,193529884835872),(1451,10738704524),(1452,15168299178),(1453,767614105155646682878458511382),(1454,8855432564711244300430),(1455,255041945181199821217651351566),(1456,8929151952371149299727),(1457,1445686270402904102),(1458,116009148244110),(1459,1654941),(1460,133056812695664),(1461,213),(1462,10671538191),(1463,1121528814205796553),(1464,927828394320977935),(1465,12322888959833724805134),(1466,4169360520861242884110),(1467,12617969311018801094687),(1468,105563720646689),(1469,7600896314770914394139),(1470,8855274911783164182555),(1471,160949132097932079029763121166),(1472,26296202859679909463449614),(1473,1504264403250921486),(1474,827016490278240978391219650574),(1475,7600923311624432263215),(1476,34155991790799201449361446),(1477,7600923336362504347663),(1478,8929021365024385925136),(1479,132505044123793),(1480,1933405),(1481,893021),(1482,129755325571232),(1483,788217906391597191),(1484,788217906391621767),(1485,8412526042313250930856),(1486,810742502202261534),(1487,16644980909),(1488,136355684122804),(1489,864790096045736000),(1490,7084337941660231131200),(1491,972895730300797075),(1492,8486466149785069477952),(1493,1094480267869478976),(1494,87421443252359),(1495,184174103887904),(1496,1117025760575856811),(1497,65289410570967669760229511),(1498,15168135341),(1499,15168037037),(1500,990887036516016273),(1501,837755296490463257),(1502,36574175471404740985954321),(1503,4464621029224211488785),(1504,1589814104137277454),(1505,16175136944),(1506,788217355763310608),(1507,1089973926376145042),(1508,12550774923),(1509,1089973926577488018),(1510,12550529163),(1511,102815075917963),(1512,16712098028),(1513,7600878270131204579382),(1514,6715263404610951700495),(1515,3394592766715301666838),(1516,1121502421899878560),(1517,4464621031972453687313),(1518,792729753027223687),(1519,6457072074813548388382),(1520,96768768532615),(1521,136902151110825),(1522,716156463526002742),(1523,1585329197416046624),(1524,13577348635934797389872),(1525,105565666869281),(1526,8892141388778314014750),(1527,65289410570967669760229521),(1528,163425616196627736531044548614),(1529,16712040629),(1530,1999089),(1531,990879889489076371),(1532,113810125013131),(1533,13960339598),(1534,9150548930945954291766),(1535,74959009283906837427200087),(1536,136349643120727),(1537,136353804386393),(1539,1089954680358510679),(1540,1117025762857664601),(1541,4169432583401271197713),(1542,8892199937224012447774),(1543,9187347845151808798750),(1544,127004197142558),(1545,31133086873890827477975062),(1547,106115020071065),(1548,1657386791521091632),(1549,1080977172481056822),(1550,7121262966551994310710),(1551,65288783476248604570755208),(1552,16174891178),(1553,121508249124892),(1554,75263159357832243644145800),(1555,1121528814205788361),(1556,10670497807),(1557,15302516878),(1558,7084337941660231131169),(1559,1860114746121437222),(1560,108202698242195238399959087),(1561,864776894657339417),(1562,12322934004626561294350),(1563,100616052662425),(1564,106115221414045),(1565,564555066033151200969620537478),(1566,1035945575932084363),(1567,125358218264715),(1568,16175038637),(1569,8412557571359201657000),(1570,8929151952371149840465),(1571,13872496542763753201720),(1572,123615100178952994481725446),(1573,1085463728873529489),(1574,87421711687819),(1575,13892698183),(1576,36574286196922773313683473),(1577,122407429003676895716900930),(1579,6641625096038660710431),(1580,102264246001680),(1581,4464580488031405129753),(1582,1117010367815032890),(1583,1103507265045233832),(1584,927840490828922958),(1585,8486430115490425069607),(1586,133054732910670),(1587,837768498281513075),(1588,75264635327079107953885337),(1589,102816619249798),(1590,133056343523430),(1591,133053390700598),(1592,963870386016215063),(1593,995384038939361424),(1594,85772108693537),(1595,55617266144289887205113992),(1596,1035926881885814886),(1597,255032272593907155633241767950),(1598,9150620988537844391975),(1599,1094476967924981783),(1600,34155548960833047976206358),(1601,12322780866295170981919),(1602,100949106358957323512569887),(1603,11437373169657520111647),(1604,990891434562527385),(1605,106114684543121),(1606,931039112868091513011654033446),(1607,1360181098931675174),(1608,87971601703047),(1609,11806425149670160719904),(1610,11437247068317056942099),(1611,7121276475701340643476),(1612,968367938397724810),(1613,23878056036510077672480790),(1614,5756068778414351368225),(1615,106114617442449),(1616,132505111371921),(1617,792729753027199111),(1618,7895918079570966880271),(1619,91284893901607603404111910),(1620,123617129618052973334986786),(1621,114363102257297),(1622,1080985420496502926),(1624,96218006151313),(1626,13960339591),(1627,8892294512816187367510),(1628,62870046285209169762017416),(1629,55616823422429918951276689),(1630,36574175471417386980343833),(1632,13578388967446840475680),(1633,1445717608162000928),(1634,1974429),(1635,75264524430413293931511944),(1636,869295894897696928),(1637,133053390389264),(1638,133055269781590),(1640,68623707732133345900019043124610875426),(1641,16712098012),(1642,87421443252366),(1643,13872496536164938293303),(1644,8154420235271450837128),(1645,13208332681419566997542),(1646,720663361822531719),(1647,594259581756520863575273717872),(1648,68916778546302146491613324),(1649,9150512902143969075257),(1650,1531947),(1651,55916988535711858478669856),(1652,1933469),(1653,8855473044873370263623),(1654,927827290380312609),(1655,11437823592292419944470),(1656,936854287421407296),(1658,105565599457344),(1659,1026919682966642856),(1660,837755296490463263),(1662,10551803340134145040398),(1663,58337533795946528882434106),(1664,886401642303803698614343491631),(1665,1360189895024697358),(1666,1080963428250927248),(1667,235861082505248),(1668,7600896314764337471503),(1669,106394622638937284675223584),(1670,133057014612080),(1671,111611772813446),(1672,105563317084191),(1673,86871619674145),(1674,102264782872600),(1675,86871888822305),(1677,1117005967486820430),(1678,133053390503966),(1679,1026923531458674856),(1680,1116994972370542650),(1681,87421443268753),(1682,106114483216529),(1683,963853892805378081),(1684,810742502202146832),(1685,6641602578040793268257),(1686,788217356233130129),(1687,106394622792125097779626016),(1688,86871620321313),(1689,927827295346475041),(1690,1080949682677350433),(1691,614090803521155593102628077624),(1692,106114483200145),(1693,869295894763405457),(1694,869295894763380881),(1695,136355683713144),(1696,932342440450465934),(1697,133053390454808),(1698,188030850195478),(1699,1089984369185931345),(1701,132504104591520),(1702,34155401386880458299793430),(1704,1089973376486047912),(1705,8855473062466562695215),(1707,58034896427094960380248207),(1708,16242098315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16921c3c00d0955 0x245a23fc5390a76 0x1ec2241c8db0562 0x124c27f45118142) (w 0x170e49882968a73 0x1a621c3c41b070d 0x1cac0264699866a 0x1cae2b7840a809b)) (q (w 0x1bea3cac2d11169 0x13843b346fb827a 0x1f2e35387268f63 0x1ba42ac38304d9) (w 0xa2e06980d70516 0x69a082c0ef0209 0x21de09e8871814e 0x41a43ec3e31375))) (q (q (w 0x22560b08167063a 0x6fe3b081bf0ef9 0x1ce238bc7170fe5 0x1d220dcc1b9035e) (w 0x1d1239cc81d039a 0xd7461c48a5859a 0x254e5e08520922f 0xcb24b6c45d00f6)) (q (w 0x4a10dc3410436 0xd846644a0180f6 0x3ec093816094a7 0x29862c38ac894b7) (w 0x29c63cf845b0f51 0x5121cdc2b10735 0x33b440e414585f6 0x237e46f8826950f)))) (q (q (q (w 0x2f625a0c30f0741 0x87c3a04b4785aa 0x117454a4bc18e9e 0x2c061198b00952b) (w 0x2a525eccc4d0eb5 0x149c57f4a958376 0x30161518c8e95ff 0x3056431821f1001)) (q (w 0x1cf262ac155030d 0x1ec33e49219242 0x209c3a28a0b08be 0x1dd40e1873a991f) (w 0x1dd60968a588387 0x1eb252cc1c70f15 0x6f43cb4caf837a 0x1e5616b87949967))) (q (q (w 0x32fe0d08d57034d 0x70a2b5c56b0b49 0x1343cb41b98372 0x87c4c7404d98e2) (w 0x31c649184c48387 0x102a664c3cb0989 0x1b52667c031004e 0xbc11b49f793ee)) (q (w 0xd8c1ae8b9a99db 0xa6c597829c99e7 0x1fe463d884a965f 0x32943a54c7b8f42) (w 0x33ee03c819a994b 0x66268ccd2d02f9 0x5bc5a98d499106 0x1484216859a9a9f))))) (q (q (q (q (w 0x355623086db0e0e 0x110a6abc1e501a1 0x119405d4d5b8112 0x357e4ac8b829abb) (w 0x1d4a6b0ccc30741 0x2cc0cd4d63813a 0x129406d86aa8167 0x8c11e8b4c894b)) (q (w 0xa5414980e100aa 0x196c498819b0332 0x15431546ab861a 0xa5414980e10046) (w 0x1944453873d0332 0x13c44bb40238112 0x157e122855e89e3 0x1a9c1d086ab073d))) (q (q (w 0x53c06d81968d57 0x23437540db8216 0x3a4069410b8126 0x35960d087aa969b) (w 0x2d326b3c1a9037a 0x1baa5a6c1530206 0x359c0918129189a 0x1eac3b8878d0ea6)) (q (w 0x6f40e581c7039a 0x4a409186ea9acf 0x42e08581a29ad3 0x1dc40e487530352) (w 0x322a6b5c95b1ad2 0x3ac0d18187017e 0x1dc40e487531ad6 0x20a40d4895b1ad2)))) (q (q (q (w 0x28946b440eb9ace 0x7040e287710ea6 0x3ae0d480eb0f1a 0x34469e82d5139d) (w 0x35ae0a981550202 0xd846b6c35b139d 0x1e326b8c3a51adf 0x1e340348d6f0ac6)) (q (w 0x35cc6b581869ae7 0x4040c34d6b8f1a 0x2fc16a89cf1ae7 0x315469e4d759ae2) (w 0x1e346b58d7500d2 0x6ec0d887710ea6 0x6a407587ab036e 0x273a075cd671052))) (q (q (w 0x10be6b78101085e 0xe9262ac1871a72 0x3154217815f0196 0x1d4c3c68d391ade) (w 0x6843d581bb0362 0x3ac6b388290352 0x58443c80d88197 0x315665d89ce885f)) (q (w 0x32c3b881b71ac9 0x32e2065c1a901d6 0xcfc40140eb8122 0x6240ad80d89973) (w 0x12a4320415b80d6 0x62c0e8806c9977 0x131c24b4d3d831e 0x190454e8d3d01de)))))) (q (q (q (q (q (w 0x32ee65d8b67082e 0x17bc40187cf16ed 0x1b6c1e586cd10ca 0x21a422d852314ba) (w 0x106420b88430966 0x103426a80cb10ba 0x1f3e4278cbb0f56 0x13fa65dc65b0335)) (q (w 0x2b6c28087cf098e 0x35962f788028f9f 0x13f42448a550785 0x110227ec85d1276) (w 0x116c4aa4a559566 0x174434282f092ab 0x1a162f688648ba3 0x359e32a8909190d))) (q (q (w 0xfee20083fb145d 0x110243fc2b310fd 0x11744a948c99192 0x4f409b87bc92a7) (w 0x35d6638819c9ad7 0x1f721c7c473071d 0x16843d648a5914a 0x35e65b284969aef)) (q (w 0x30ee007800b1875 0x35ee3b181110fe5 0x1112187c30f0e2d 0x1b3c36184c5156e) (w 0x2b5408e86550cae 0xa9e2c382a68e2f 0xade1e1893b056d 0x2ac2613cc271569)))) (q (q (q (w 0x161c6134ab19276 0x11fc2f085e30826 0x83c2c98aec984f 0x251468f4d7d88d6) (w 0x347c2ef8d509a3f 0x24ca6becc271afa 0x82c23385d908d6 0x24ca6becc271afa)) (q (w 0x11ac6be82110bb6 0x161c5764c27984e 0xa9e41e82a69afb 0x318c1488d070cf5) (w 0x202c39c826f0fc2 0x183c151845301d2 0x96c1de8a6116de 0x177c4e382a71086))) (q (q (w 0x17944eb8587107a 0x1d9a153c5e1184e 0x3b407886e711ba 0xe0c2908a31167a) (w 0x240430d8507150e 0x318c15882910cf6 0x280c12d826f0fc2 0x17944d585e30afa)) (q (w 0x210440e85f518c2 0x202c30b8bf3054e 0x29ac2ef88430c1e 0x177c421860f1016) (w 0x4340da891c907b 0x183c1c2880a9357 0x16625b7c5df1086 0x1a7438383a10d32))))) (q (q (q (q (w 0xa442f28c628d33 0x145c5438699114e 0x1f8415885010c26 0x2dbc12d857704de) (w 0x183c405883d0b06 0x210440e85df1086 0x1a662f089d7054e 0x1bb23f0cce31039)) (q (w 0x2240ce46ed84ca 0x2a1e23785a8907b 0x2dbe2f785e11271 0x8ac2a58ab90d01) (w 0x152e1378cb70536 0x23f2553caa711f9 0x2ae65d68c4d1a46 0xea2613c1c7103d))) (q (q (w 0x32de12f81a9131a 0x32dc34082d50755 0x309c65bc1a91652 0x1da455c87a0984f) (w 0x309c3c281cb037a 0x1e82613ccb7103e 0x309c3a581bb14da 0x341e1c2801c996f)) (q (w 0x32dc47e805d0446 0x1e140dd87a11286 0x309c693874b038a 0x4a41e84cb78352) (w 0x6ec40f87a1196e 0x309c3a581cd1a4e 0x30de61b801c984f 0x4a465bcbcd11f9)))) (q (q (q (w 0x30dc4a181a10346 0x9f432f4c37839e 0x349e1b08a488cbf 0x35fe426812101b1) (w 0x338244cc8990331 0x197c1ce4ce18182 0x28dc4b086510d3a 0x58419a81090336)) (q (w 0x309c3e2884702d2 0x8ec0bb83710ff2 0x1e8400e8d27103e 0x2bbc481465f80e2) (w 0x20e43f180e9109a 0x17c19a825101b2 0x59c0318091011e 0x309c42481490402))) (q (q (w 0x3ec0818d27103e 0x23e0ed80450cbe 0x36437ec40b0df9 0x6640898bf09b03) (w 0x229c14986510e7a 0x3a442682b111ca 0x95c4288d8108a6 0x20e40b3836704a2)) (q (w 0x25c01680310fc6 0x40c0478015012a 0x212441787c50cbe 0x5dc1b887f9184e) (w 0x349c40f804503b6 0x23e03887a1003a 0x1a7425180230d61 0x214449c83a10bfe))))))) (q (q (q (q (q (q (w 0x2134090815b0fa6 0x116422d84550a0e 0x1c94291851f08a6 0x1f1442386ab0dca) (w 0x76c6138849105e 0x1354693881f0412 0x57c08184f48047 0x16aa0adc257080a)) (q (w 0x56c12c815d19c2 0x331a0aec04503b6 0xac4426815d06ce 0x1f8c41c80230546) (w 0x25404b802d005e 0x349c40f80451092 0x11c406c415d80e2 0x40c074440580d6))) (q (q (w 0x1c92238c1db19c2 0x56c30081091976 0x24e423885ab0aaa 0x212420287d310a2) (w 0x349c02281db184e 0x1e8404784d500e2 0x1016137822a82b7 0x11c628f85070315)) (q (w 0x1f8c15886ab0dca 0x18042ab884b080a 0x309c41787c5108e 0x1c8c4808470880b) (w 0x3ec4288939080a 0x16403582010fa6 0x207c0ed8c271092 0x1354038801d1a4e)))) (q (q (q (w 0x21343d0808f02ba 0x21e40c6415b82b6 0x76c424815b01b2 0x6220adc08f008a) (w 0x141c100840581f6 0x1b9441c851f01d6 0x3243f186ab0046 0x56c15182c5017e)) (q (w 0x1c404784d502ba 0x309c41787c5108e 0x349c40f804503b6 0x2fdc10040238f42) (w 0x24e43bb884b12ea 0x18c03587d310a2 0x116c28380d31072 0x2124291851f08a6))) (q (q (w 0x207c02281db184e 0xb143f180231a4e 0x24e42348838811f 0x1a9c35588db0112) (w 0x1f14423808f0dca 0x76c6138849105e 0x1e84693881f008a 0xb143f182a30046)) (q (w 0x24e42ef8bc6811f 0x207c00e8c2711b6 0x114c37e80d2817f 0x2fc35289010a46) (w 0x40c07d8149006a 0x1f8c047816902ce 0x2124162825104aa 0x11410481db184e))))) (q (q (q (q (w 0x2fa047c0231a4e 0x236c19a816901f6 0x962075c81f184e 0xfe4114803902aa) (w 0x3ec1e182010806 0x16cc2a2415b8206 0xcb4027801f0626 0x298c0cd88ad0656)) (q (w 0xd9c084839d10a2 0x56c0b48161066a 0x212441780eb02fa 0x8241b887f9184e) (w 0x1b94348865b0d4e 0x349c40f8453115e 0x40c0c540eb803a 0x3ac43c84010786))) (q (q (w 0x35c068806300d6 0x1140ed8849011e 0x62a047c0230f42 0x5f2075c84910f2) (w 0x92c084873d04c6 0x196c075816902c2 0x22bc08188390dca 0x35c22980e908de)) (q (w 0x2124047884d0242 0x11410481db184e 0x1e8400e8d27103e 0xc243eb408f8046) (w 0xcac196801f009e 0x1b9432d86910336 0x62c28385210e5e 0x3ae1d0839d04fa)))) (q (q (q (w 0x7c02780e502e9 0x66c0cb832b065a 0x3ac34e86511232 0x94408480d708a6) (w 0x211c0b48161066a 0x1fe4613882f0f8a 0x8ec0ed817706e2 0x74693881f008a)) (q (w 0x23c26a80230f42 0xf0c1fc803881d7 0x344031806b0402 0x76c0aa82510496) (w 0x48607d8103008a 0x34412c806b1445 0x1a74328873c82b7 0x1f8c46580bf1072))) (q (q (w 0x524019815b058a 0x213409081670212 0x76c613884901d2 0x1e840228d270412) (w 0x40c04784d50046 0x102a05fc0eb01f6 0x59c10083c3006a 0x94412a806300d6)) (q (w 0x3ec05f80d701a6 0x23c26a80eb0206 0x1140ed88490046 0x2c3c00e4023986e) (w 0x3ec5e488fc811f 0x76c00e8069030e 0x147c11380d6817f 0x3ae28384d510f2)))))) (q (q (q (q (q (w 0x4040c38063154d 0x7401181db0d02 0x263434040bf817e 0x8c0ed818700d2) (w 0x24e40754121803a 0x48460f8a49103e 0x10ec0348681184a 0x309c424818b030e)) (q (w 0x2fc01e81db0046 0x213464088388243 0x34c5a685071196 0x4043408069031a) (w 0x212408481210206 0x8c55c87a1184e 0xf40ed808f0fc6 0x339c40f4121817e))) (q (q (w 0xb3c0b3884d1072 0x141c43c80e91196 0x1a40c680d301a2 0x212408181010d02) (w 0x207a068c1db184e 0xcd4340835b01d6 0x61c0af816100d2 0xf409080d10316)) (q (w 0x8c6138849017e 0x2fe0ed808f0fc6 0x2ae40168b0b0291 0xe52068c0bf003a) (w 0xe74300827d0486 0x1b74353889b0742 0x214440f851f0dca 0x30941ad84d5066a)))) (q (q (q (w 0x1a040b0815f060a 0x141c21d8069017a 0x1f14423818b030e 0x76c0bb8371184e) (w 0x34405f801d0046 0x114c22d8d7e817b 0x364074884c81a3 0x1b9435582a30562)) (q (w 0x1f8c41c80d10a42 0x211c01e8095012e 0x309c424882f0f8a 0x34e440f8cb700e2) (w 0x1a04034818d0a0e 0x2f408180fb0202 0x8c55c87a1017e 0x19ca011c01d03b6))) (q (q (w 0x2f615888db0112 0x2fe14e8ced0535 0x2472068c2b11355 0x1c46138769135e) (w 0x24e446d40eb8562 0x148437285df0d4e 0x23f41c386670a0e 0x1ec41c81a70252)) (q (w 0x2c6466a874b08ca 0x87c613839701d6 0x3ae03887e30ff2 0x486498869116b5) (w 0x48437287111981 0x7643a582b308ca 0x309c0d381a30212 0x87c00e80eb103e))))) (q (q (q (q (w 0x3ae03887e30ff2 0x329c19481fd05e1 0x236c34e88a71232 0x16b458b415b8562) (w 0x19c4341815b0832 0xcb412d8113004a 0x1a7445389190522 0x309c41787c511b6)) (q (w 0x22441c821f0a7e 0x12bc015415b8562 0x1f4c43d88cb13ba 0x105420c8bfb1376) (w 0x3443b4853f1092 0x207c0ad8939043e 0x329403887f906e2 0x3ac3d080891072))) (q (q (w 0xe9a015c01d0fc6 0x22441c80711a82 0x1e84652802b0752 0x1c2a015c7e301d6) (w 0x1e8463d819902da 0x1fe4613882f0f8a 0x2eb45e788fc81d7 0x189407581d51286)) (q (w 0x18cc01187850726 0xcec19b867b0ed2 0x120c14a8951067a 0x211c00e881f0562) (w 0x87c29f8c270f8a 0x31ea011c7e30ff2 0x7640f0804d147e 0x14fc61380230752)))) (q (q (q (w 0xea075c02b0fc6 0x357433e824707ee 0xa5433d863d08ca 0x18dc358403b8566) (w 0xfdc0a6849f0076 0x289c33e8521002e 0x211c2328d551aba 0x240431e8c27105e)) (q (w 0xacc14a88a70cf6 0x5e3f1821f0e96 0x91c1fb849f1185 0x19f42cd85210172) (w 0x11946aa8d5d144e 0x1c1c33d89010c7a 0xc1c1598295114e 0x242400b832d065e))) (q (q (w 0x1d2c15982950cee 0x211c10f802b01d6 0x1fe4613882f0f8a 0x2cfc00e40178fc6) (w 0x2e842c18bda8057 0x34142f0803b90a2 0xe9c3a587690546 0x179c2ca81d903ae)) (q (w 0x3ae01580171096 0x20e43a5809b17f5 0x3584229845b08ca 0xac461385e113ea) (w 0xac075881f0fc6 0x3ae00b884b0ff2 0xc0c07686a906ad 0x13433d83831202)))))))) (q (q (q (q (q (q (q (w 0x2cc43f82530212 0x34141c2825b19ee 0x1d2c65282b3074e 0x1f8c2ca8849184e) (w 0x742f380eb0f42 0x20e20a6c0171096 0x96c059808917f6 0x33c0628c27070a)) (q (w 0x1341d483a70546 0x740a683a903c2 0x33e07587a10fc6 0x536613850717cd) (w 0x340a0aec0f50605 0x24e446d869d114e 0x207c1588c270bc2 0x212c00e87e3019e))) (q (q (w 0x2c3441c41fd802e 0x1e843f181fd0112 0x232c58a41fd81d6 0x24ec0a688390832) (w 0x53642486e50a1e 0x5343538b6f11b5 0x5c4258c2703fa 0x5e3f180cf103e)) (q (w 0x141c0fec4650a41 0x1aac372874b0403 0x1e844238017194a 0xac43e2882f01d6) (w 0x33c3f18c27103e 0x89c23289fc844f 0x1d2c65286ab0e22 0x33c40f82b1002e)))) (q (q (q (w 0x1f1442380eb0f42 0x5e3f18c27105e 0xac43a584651ac1 0x309c3f18017066a) (w 0x7542f0836a819f 0x5c1cb884b0056 0x2604194402b819e 0x1fe4015821f0522)) (q (w 0x1a7448c88a70562 0x1f8c00b833511b6 0x20e2015c01d184e 0x14042c18419141a) (w 0x25bc353814d0c36 0x5c19a88db0d46 0x3ae0678c270fc6 0xdc43fc815b0045))) (q (q (w 0x5c19a8397003a 0xf8c47e40238fc6 0x8c075884a829b 0x8e067802b0f42) (w 0xae47a81e11651 0x309c067cce50165 0xacc0c88ca5003a 0xe12075c7e30e96)) (q (w 0x119433e415b9762 0x1d2c65285570566 0xae1b2802b10a2 0x66c465807117f5) (w 0x20e4347863316d6 0x1340758921065a 0x179c425821f0056 0x1f8c42487f9184e))))) (q (q (q (q (w 0x8c40f8017066a 0x532015c191003a 0x10644dd85f315e2 0x1c40448839070e) (w 0x265a075c7e3003a 0x66c2d986551136 0x309c42880eb134e 0xac42783350ff2)) (q (w 0x6440268769002e 0xd7413488b481d7 0xe1442480eb06c6 0x74011881f002e) (w 0xd6c0ad88f481d7 0x5c01580eb06ca 0xae00e8023103e 0x8c40f81d7167d))) (q (q (w 0x3ae01587a1003a 0x309c0ec8bbd0e95 0x56e4c68a20829b 0xcd42f3884b029a) (w 0x5364288769003a 0x89e15182b305d5 0xec5ed85831409 0xee4288c8b0e96)) (q (w 0xec128898d19ed 0x5c424814d070a 0x1e8411380eb0ed2 0x8c40f801d0056) (w 0x29ac00e402b8fc6 0xac1b1835d0d02 0x5e00b8023103e 0x5a011c45b0a45)))) (q (q (q (w 0x253200bc01d161e 0x15f2015c58d082e 0x30640fe403b93ae 0x160c30b40eb88ca) (w 0x89e5268616829b 0x2e82114c26f138d 0x15442284247940a 0x90e121855c8497)) (q (w 0x5c42682290039 0x9bc2c3822684a7 0x7412989b30a96 0x2982113c017109a) (w 0x94e57680e905ba 0x16941518555113d 0x24e412982638b52 0x309c34085db10a2))) (q (q (w 0x12dc2e5881f1092 0x21342c386170c36 0x17845d04253802e 0x94c4d982090b0e) (w 0x9a400b884d044e 0x2e82129c01d1a0e 0x29dc13ec61715ce 0x213400e858704a6)) (q (w 0x5c4954253802e 0x3a44b6874a8537 0x20e414d85070a1e 0x161c2bd840d0832) (w 0x5c4268849184e 0xa6e12982270fc6 0x2fcc30b831b10a9 0x23c413482550d02)))))) (q (q (q (q (q (w 0x21344e385870042 0x741298227002e 0x167c634401d8536 0x2b7c2ed8bf30872) (w 0x8460289c6844f 0xa6e2c38a0484a7 0x213416b89cd074d 0x259a175c681002e)) (q (w 0x81c2c982d10bce 0x5c4268a77003a 0xd5c0c082ea86af 0x60600e8017109a) (w 0x1912175c6371645 0x114c074874b120a 0x309c30d82630a0e 0x214449c85871092))) (q (q (w 0x1fe42e585d30baa 0x207c00e8017109a 0x7604787e30302 0x7400b8bf51099) (w 0x1d040dd8796802f 0x20144e287fe803b 0x1a7438d8a4a811f 0xea41288cf68303)) (q (w 0xd44dd43578756 0x15ca1fbc94f06d7 0x17842a985a3049e 0x2ac3fe8c2a8803) (w 0xf962a683e4882b 0x1fc221cc2c71945 0x2c3c3f8443b8c1e 0x7043af44698c1e)))) (q (q (q (w 0x1c40d144718ef6 0x2dcc2a5c1a909eb 0x130c36886c3148e 0xf2c2f485df127a) (w 0x1fdc40185e70ffe 0x1536234899d082a 0x1d0440082cd0041 0x1534229845d08b6)) (q (w 0x30ba2a6c4150fee 0xa7c2d58181042a 0x764166875f0fe6 0x1d0440081a903aa) (w 0x23fc22e845b034a 0x24f4402828f08a6 0x1ffc1e585e90bbe 0x10543fb88030bce))) (q (q (w 0x15340848469133a 0xedc2408ae28303 0x1cd43668cd1097e 0x12061e585230db6) (w 0x60424081a90341 0x1ffc49e854d0212 0x26742f485e70bbe 0x10543fb84691006)) (q (w 0x78a0c0c7b30fea 0x22141ce44158bca 0x206419f880688d3 0x1eac0658ad48a9b) (w 0x10c450145519006 0x15762e083828863 0xa422b9c5ad15e5 0xf742a9459f8562))))) (q (q (q (q (w 0x1cdc1a1875487bb 0xe7c1ba88d28b4b 0x213a2e9c6a71262 0x18de08e85d58bda) (w 0x107620e82710b01 0x119e2358b0708cd 0x11ae4758377133d 0xdd41be8d49073d)) (q (w 0x1ba235c08908d6 0x1cc0cb465f80b2 0xe2c1c4833b00fe 0xe7c1d0844106ee) (w 0x1c1c353865b0e6a 0xdb2039c59b0e22 0x23242cd436d8832 0xb4416b89ce8713))) (q (q (w 0x217451683c28717 0x43c52284c08ccf 0x2a8a087c771180e 0x199e333885d0a36) (w 0x199c42e851b09fd 0x19c602181648ccf 0xa7415180731719 0x1eac03c80890fda)) (q (w 0x1cd42208071034e 0x116c37f85970e0e 0x33142c1857710d2 0x133c2f1899d0c36) (w 0x216c41a87d10bda 0x103428b88170196 0x190425d84191086 0x2ebc29a407396ce)))) (q (q (q (w 0x73c3a98d47180e 0x35e40d0807103a2 0x3cc42788430196 0x190433383bd092e) (w 0x148c2f28c088ce7 0x1cd432d86db0aa2 0x213c06584410d8e 0x1a0e0ed8bee8d03)) (q (w 0x1a02087c0cb021e 0x1f3c087875300f2 0x11f442788430a2e 0xef424b80ef01e6) (w 0x19cc3d586410cce 0x2d9c206841900e6 0x116c662886880e7 0x2d9c20c884300e6))) (q (q (w 0x43e562886880e7 0x199e010825511e1 0x350c690834d1159 0x28ac5b583c28ce7) (w 0x1cc30788110a2e 0x3cc07781648d03 0x1f4c1b385e3092e 0x3be1de83bb0092)) (q (w 0x202c0ed845b0ce5 0x63c0c5841900da 0x34740de8d3f0a02 0x201a036c3bb1a7a) (w 0x145c54e806d182e 0x1cc3078587102a 0x17741908ce90b96 0x21ea0c7c681077a))))))) (q (q (q (q (q (q (w 0x19ce03881db8832 0x3142354c5170315 0x77c3f88ccb0686 0x1aa4036880703c6) (w 0x161c40a8d21036e 0x34fc2e580730c1e 0x17741908d3d1a3a 0xeec1de8a9d19d2)) (q (w 0x63c6a185170d02 0xf2c2f0881280db 0x116c2f18ccd0c7e 0x350c3078587102a) (w 0x1b428b8b0d1016 0x63e039860f19d2 0x347469e81050c81 0xef454e83bb031e))) (q (q (w 0x1b42ed85170d02 0x41407784fe820b 0x204403685db1aa2 0x183c28b8681153a) (w 0x2cf2036cb2100e6 0x1b92039c6170662 0x2241588be70d56 0x63e19e8b7e820b)) (q (w 0x29520efc0ab0aa1 0x1f4404486ab0d8e 0x78e065885b106a 0x9bc14e824911a1) (w 0x18fe37f859c8643 0xcc42c38d050605 0xc5c1ab407380e6 0x101c50a43318752)))) (q (q (q (w 0x620afc15f02c6 0x148429183ed05d6 0x240414a84430176 0x1a9445387350c76) (w 0x6622e869d0d46 0x2ee2d985bb0e59 0x2fcc2ed858d18d1 0x1c9464642eb86be)) (q (w 0x78406c43ed8df2 0x4746388ad48c77 0x1e9c0db876c8d03 0x1ea4158879a8d53) (w 0x1cb65c388408dfb 0x1d2e39e89591905 0x15f23b4c0890f4d 0x75c1d6478584de))) (q (q (w 0x1f3e08884c28f8b 0x17844d947d789ba 0x1fe624989e68fc7 0x28d2408c4db1339) (w 0x144c3f3484789b6 0x214626d851e9093 0x136c45848558a0e 0x2e845658616910b)) (q (w 0x2d8c46d4247848e 0x22be1de8ab0913f 0x1aaa458c2cd0b55 0x1b3457448c38112) (w 0xef42448b389193 0x1c5e1e58716877b 0x2f9a47ec4fb09a5 0x68247fc45b1392))))) (q (q (q (q (w 0x13fa482c12d03aa 0xa22495c38302ba 0x17a412f42898a76 0x24e628b825c8a77) (w 0x1d124a6cab30889 0x6e43bf879b035a 0x6e60a58d10835b 0x22ba4acc1cf1285)) (q (w 0x6d40c748af8782 0xef61e083bc831f 0x353a1e0c47f0ae1 0x14c4121447f835e) (w 0xa9e53b82a68487 0xbaa077c20b01dd 0xecc09542eb8422 0x4160de81048257))) (q (q (w 0xa7200cc07b0031 0x17d407b457184de 0x89e1af822681ef 0x2a00cc1c50031) (w 0x2b524c0c36106b6 0x5f24d5c175009e 0x15742e449af8112 0x129c06e85d0939b)) (q (w 0x1a5c0a7832b0616 0x192c27081110686 0x1b3438d86d50d22 0x109c2518a828617) (w 0x17fc28f852307d2 0x1b3444d8901097e 0x136c34e86a10d4a 0x128e2ab8c5a87d3)))) (q (q (q (w 0x136c45444a7843e 0x279e6af819a8ba3 0x90a4e8c9d10f2d 0x47466449f5854a) (w 0xabc00c8976940b 0x13c00f8544942b 0x29fc6438a970722 0x196c348839d15aa)) (q (w 0x79c0b3404f8d4e 0x15164658b3683cf 0x1132511c3431151 0x1d423f5c87b0fd6) (w 0x18bc5b94a3580f6 0x95c1b4462f8796 0x29160ee893684af 0x20aa525c265017d))) (q (q (w 0x27443d64a55995e 0x15362a687f09507 0x2004413833f10d5 0x186c50483a69547) (w 0x2a9e1a688aa9413 0x1ea439d8343177d 0x1e9c3cb87ad0eb2 0x2ae60938ac29563)) (q (w 0x169a52dc4eb14b5 0x21043b388451a36 0x2244204ac3907e 0xd0c65e4acb8f52) (w 0x15ec144858095c7 0x110c379895e8513 0x106443d89dc95cf 0x1ef2574c0ab1046)))))) (q (q (q (q (q (w 0x2ba40558b6507ee 0xfde0558823187e 0x1e9a574cceb1081 0x350a576c7ff023a) (w 0x13543e984c30222 0x1b0c4398d0c960f 0x2aac58384b30da2 0xf2c2068c6f13ae)) (q (w 0x178c00b841918ca 0x2c562f08c6d0bca 0x844105820f1aa1 0x1b3436d80228417) (w 0x183c43480cb160e 0x2bdc43c85008423 0x82c58a85e30bc2 0x291c44e880695ef))) (q (q (w 0x350c22d81111172 0x182426a88150fa6 0x15ec2c38c6f1556 0x17942f180170796) (w 0x2bdc63285e118da 0x8441058b1513ae 0x161c57b8c650796 0x31b463780170af6)) (q (w 0x275c2f18b151556 0x135410585e10bca 0x145c56d806c8423 0x19ac11e82248c13) (w 0x1a443148a97065e 0xdec0b883cb079a 0x298c52386e502e6 0x1f4441a811d0a46)))) (q (q (q (w 0x2c9c40342258c1e 0x1df40e081c71a86 0x18240d480cb0c1e 0x29f45178c64847b) (w 0xf362aa840307fa 0x205c57585bb0981 0x2b044144403999a 0xcac20182ed06e6)) (q (w 0x1b6c35386910d9a 0x350c0888a310dca 0x183419a835d06be 0x141c2c18d0d079a) (w 0x1864499861717ea 0x179463785db0416 0x8f42f18ccd0422 0x28b41058b08847b))) (q (q (w 0x180c477857c86bf 0x15b44d98d510b1e 0xd7e11e835f0ace 0x14821e6c11117ad) (w 0x1b6c14b8a8d0a96 0x2a8436387351262 0x116c2838289081a 0x31bc66683a7043e)) (q (w 0x275c2f1860718da 0x343463285e10bca 0x23bc1058cf704b6 0x163c30d826502fa) (w 0x812201c23d1aa2 0x9ac13284030fc6 0x2a82102c23d1aa2 0x1064632826b881a))))) (q (q (q (q (w 0x163c102803a8807 0x6fa102c23d1aa2 0x6fe30480cb0c1e 0x25722a5c6070c31) (w 0x2b0419584c10b76 0x1b6c35386910d9a 0x44426e8a310dca 0x152c28385e3199a)) (q (w 0xd8c6a1874d037e 0x31bc304833506ce 0x2a020dfc2050bca 0x2f9c6a181a90092) (w 0x116c1e586db079a 0x10642018c650e6a 0x182428386130af6 0x12407784fe8093))) (q (q (w 0x275c1058a2d0786 0x8f410285e518de 0x1784636860d0bb2 0xd7c0df85e3199a) (w 0x350a1b1c2111a1a 0xf2c36783630fae 0x10642018c650d82 0x33341e180490a02)) (q (w 0x275c2f185d918da 0x31bc0df860d0bc2 0x34341af82050bca 0x8f451682110416) (w 0xa1c16380608093 0x2b244eb803b19ee 0x8f40248587156a 0x1db201dc20b145a)))) (q (q (q (w 0x23e426087ff0222 0x209c22d881c8093 0x81622d8814837f 0x6a409480270349) (w 0x6a45298b788417 0x108c1d88a9e8423 0x177c01d423d887e 0xb1e1f4839c8077)) (q (w 0xd7e4208b5f10c5 0x12fc5bb8bd315d9 0xd8e25f89470982 0x116c41f8be91089) (w 0x24fc47c43678b36 0x73c0d143cd8046 0x9fe1f7827e87d3 0x34c21f7c4db0a75))) (q (q (w 0x3ec0c342118422 0x14ee2ab85ce8807 0x1d043a78b5f0e91 0x1ec1598b5e8a97) (w 0x20944ab882a8acf 0xc740b0458f904e 0x6bc1d0431d82ce 0x35e32f80d68b9f)) (q (w 0x166a2ecc4151441 0x9fc28f46038562 0x1b6c1cf839d0a42 0x194c328864f0d3a) (w 0x7343aa427f871a 0x197e08b8c948ca7 0x1b3448c85b50981 0x1f8e1f985848cd7))))))))) (q (q (q (q (q (q (q (q (w 0xfcc1fa88cd0b39 0x7f40bc80b887eb 0x1dfc0cc84650173 0x18cc31e879b104e) (w 0x240405c41799202 0x1c7205cc4650c7a 0x71c3b145198a32 0x2404100463d8eae)) (q (w 0x165c2e5870f0c32 0x8062328557188e 0xc3a38ec8490965 0x20943b18cbd0be2) (w 0x1d5e3a68beb1056 0x212657c83fb0785 0x1ade03886b7100d 0x148a45cc8f1104d))) (q (q (w 0x156e0dc84e70ab6 0x23b419682ed0d6d 0xbb6086865b0d22 0x15542ad8b0d037d) (w 0x148c28f86010a0e 0x139c17686e50e4a 0x6e418787f31056 0x1c44d342ed8ec6)) (q (w 0x23c40df85b317f6 0x1c944cb86010aaa 0x156e22981b909ce 0x7c03e83f10949) (w 0x65c0a8814f065a 0x196c325869111da 0x148c28f84270ab6 0x139c3dd881b1042)))) (q (q (q (w 0x1c5200fc10d0372 0xcac4cb85cd004a 0x1a4444d88ed01b6 0x1b9436e865b0c96) (w 0x434176817d003e 0x139c3dd881b0372 0xc3c3f9882b0ec6 0x962968580803f)) (q (w 0x6e6010866705b9 0x2144176c5df1055 0x136c17643f18db6 0x252424a8a06884f) (w 0x161c18a44a5903a 0x2e0c222882705fa 0x1cd41f8455b887a 0x12ec4a987450ab6))) (q (q (w 0x14845b3812487e3 0x2eac22187350db6 0x1d1422e850700e2 0x254c28b81248b9b) (w 0x1c43a285cd081a 0x28f44e645cd8a0e 0x96c2e146b78602 0x20942be86c7043e)) (q (w 0x17a42f386130ab6 0x170e411893b0b92 0x290c41389c114c1 0xbe42f4881f09b6) (w 0x1bcc35742f99046 0x20942f4881f0ab6 0x1fcc2e185270a56 0x20ac49d82f90bd6))))) (q (q (q (q (w 0x141420686b70076 0x2643de817d092a 0x208c2e68093011a 0xbe6252850700e2) (w 0x23e22adc5eb0fe5 0x111436086cf084e 0x11f42f388251752 0xbe428084ff081a)) (q (w 0xbe6252881f00e2 0xbe2213c5e71049 0x236401d42f98bd2 0x2b542c7825b0fe6) (w 0x24c432d896f10fe 0x209c50586e50dbe 0xbfc2838b3b0a42 0x114c3a284190a02))) (q (q (w 0x208c2f4881f145e 0x2a404b817d05ff 0x179c17c879b00e2 0x17a440f40318062) (w 0x163e340855a894b 0x1b6c0cd84bd0a3d 0x111436387350cb6 0x141427f840d0a0e)) (q (w 0x1e6c038858f08fa 0xbf440e881f05f2 0xc601885e70bd2 0x130c36886c31299) (w 0x12f408e855a897b 0x207440f82ed09b6 0x1e6c5bc809705fa 0xbe403885e70bd2)))) (q (q (q (w 0xc412e85170062 0x256c3de403185f2 0xbb60188641092a 0x5f417f83c50b1d) (w 0x1c404880a3035a 0xbb429f82f90f36 0x24602f850508fa 0x1044361842116e5)) (q (w 0x5bc67e87330cae 0x46c31586bd04ba 0x206c0b78d75022a 0x6b63bf879b0f76) (w 0x23643f9825d0d01 0x207417e81ad100e 0x17c282847d0122 0x1e6c038804b00ba))) (q (q (w 0xbb429f84bb05f2 0x24ec12e83f080bb 0x141440e8507081a 0x1ef424a8a0709fe) (w 0xc4411807100ba 0x129421382ed05f2 0x15542ab88b880bb 0x6a40d18b7880bf)) (q (w 0x226c4f985fa8123 0x6b612985870cee 0x226c50885af0bf5 0x2a344dc8a6484a7) (w 0x241412986770e12 0x6b44138c8f0eae 0x178c415852d00be 0x209410f85e91052)))))) (q (q (q (q (q (w 0x20742f887f30bda 0xbb66b581a6835b 0x9cc14b8a8d00e2 0x165c2c1857d04b6) (w 0x17b4412821f0a5a 0x17a43a685f10fe6 0x1c41768b8a85f3 0x96c139829705db)) (q (w 0x1c2417c8827138e 0x20ac29682530cee 0x17b4412821f0bc6 0x6b422985f10fe6) (w 0x94e2f488290e9a 0xa8c20682ed120d 0x2f0c12d82730af6 0x155c41389c70b0e))) (q (q (w 0x14b43a682530aaa 0x17b441285e31056 0x6b4229881d0bd2 0x94e4118c2a835b) (w 0x94c4a4841913bd 0x5e433d4253887a 0x97414b87451416 0x145c12d858713c2)) (q (w 0x10642c0857b0a02 0x17b4412821f0a5a 0x5e603885f10fe6 0x31427188ff19e1) (w 0xc3c0b381a9018e 0x20ac40d8821066a 0x3a441342ed89aa 0xbb41f6855700be)))) (q (q (q (w 0x229c49889010e0e 0xf9c12d82970cf6 0xb401383c3070a 0x26fc05a8a2d077a) (w 0x5e440e80b1035a 0xa3c414852d1046 0x1fcc038874d043e 0x20ac2f688250be2)) (q (w 0x26ea02fc5e90bc6 0x17c411841913de 0x1c1c39a8b8280bf 0x160c413855714ca) (w 0x20ac296857d138e 0x2c62f688250bc6 0x7c64c8ad709a5 0x19ec3628445078a))) (q (q (w 0x2c412d8577052e 0x207410f840d083e 0x1e6c41481ad09aa 0x17b44128b8b0bc6) (w 0x17a402f85f10fe6 0x155c3838a64803f 0x161c14b8827114e 0x16042bd825b0b06)) (q (w 0x17c40e8b8b003e 0x87c2f1882b0a5a 0x17c43f985ed104a 0x24142738762803f) (w 0x209c2ab8c8f035a 0x209410f85e31056 0x7c2f887f30bda 0x2b1c47e405f903a))))) (q (q (q (q (w 0xef46b583c3158a 0x271c2c3857b04e6 0x178c411826d0966 0x162400f828f0bd2) (w 0x7c129805f0a5a 0x15ec46b8580803f 0x2c664881a280bf 0x2d620c85eb0955)) (q (w 0x5e615780770d55 0x5820d6c1db08f5 0x2405a42538952 0xbb626d84be816b) (w 0xbe63a880770f51 0xbfe425875d10cd 0x1ea21f8ca630f55 0xd441994421837a))) (q (q (w 0x31da199ccf71886 0x12bc129435186a2 0x109e15886b484a7 0x12960b28209020d) (w 0xe1a05ac5f10169 0x17ac05a8c6b0be2 0x34fc2f780f6870f 0x17ac1c3803b016a)) (q (w 0xe1e0fd8b58816b 0x281a254c6cd097d 0x7dc1c344bd81e6 0x156e512870c870f) (w 0x163e1e280710d01 0xf422d7c08d033d 0x7442d743d1825a 0x230405287b88b5f)))) (q (q (q (w 0x2a9412f45c38346 0x17362838a088b93 0x17ee38a86c9090d 0x444552832b01ce) (w 0x1b6c36686e50d22 0x9f62c3827c81cf 0x2f0c4b380c7049d 0x9d416589bd0042)) (q (w 0x15ec20f841904fa 0x178c5cf8587138e 0x184e29685890bda 0xb2c1d6818312cd) (w 0x15ec20f827d04ea 0x178c5cf8587138e 0x60e309852d0bda 0x240413acaef03f9))) (q (q (w 0x160c2cb870f04fb 0x2722309c4650af6 0x1cd427284e30e0e 0x210c5c18b75152a) (w 0x1194309840d0832 0x184e065885b106a 0x1dc433bcd6f0751 0xa042c246b791da)) (q (w 0x167429084e509c6 0x195c4b785f70b2e 0x2fea2fbc6510db6 0x210c20c8b5913c2) (w 0x1b26296845308b6 0x32c41a85f70d6d 0x184c3a986c9133a 0x14b44cd85ed0dfe))))))) (q (q (q (q (q (q (w 0x60c43484bb1312 0x22aa2fbc5e3173e 0x17dc0f087710686 0x1bfc30987530d92) (w 0x178c065818310d2 0x266c2f68989133a 0x1fb22fbc52d0976 0x1a743c288a711a6)) (q (w 0x1ca41cf858304f6 0xcec31282b50726 0xcee42d87d1066e 0x25bc20c8a390b35) (w 0x148c1e586df1086 0x266c06584dd0fae 0x21942f2880313ae 0x312235bc86d0bc2))) (q (q (w 0x1eac2a88a7f00ea 0x1dc40f081d70ea6 0x1f4432886cd0d6e 0x200c4cd80cb106a) (w 0x148203ac86d0bca 0x1d436d87070b9a 0x20a41d383a90546 0x275c06583350676)) (q (w 0x178443285e51006 0x1e341b886110cca 0x21b42f1803b0862 0x29404f86ea80eb) (w 0x69c50380ae8677 0x574004800d01e2 0x105418b8bcb0863 0x21741c2833103b2)))) (q (q (q (w 0xe2c17a80728aa3 0xcc40ec8551074e 0x1ce3f6885d070a 0x241c33d840d04f9) (w 0x31145b082b30526 0x1fb403988690ea6 0x76467288430196 0x29c3754073967e)) (q (w 0x1cc5038c2b01ea 0x2a52039c85d0d7e 0x13fc2828507081a 0x3d43d58a071086) (w 0x35ba13ec0730ea6 0x31521c5c1e11652 0xe2e0f0838b1a76 0x15464e782d5074d))) (q (q (w 0x281c421808911d9 0x434195868f0c66 0xcd453585508b9b 0x9f41c587710b9a) (w 0x3c417a80f501da 0xb9420a88030fda 0x210a078c0730f56 0x2cc03880891856)) (q (w 0x9f642e838504b6 0xea40d483a70546 0x1eac40187ed021a 0x3c4181831700e6) (w 0x2e433d438b882a 0x1dc159887f11d6 0xa8c08e827c8173 0x21a40c183a7109e))))) (q (q (q (q (w 0x1e341c2825b0172 0x200c0f081dd0ea6 0xea406587ab082a 0x1cc3f6838b0ee2) (w 0x10540788303062e 0x3c62f0886480e7 0x4340d583431251 0x1ce03983828357)) (q (w 0x27ca085c9430215 0x141c562427d8b06 0x154616d8b8e8717 0x2f6c2e6c9930525) (w 0x21a2308c86d0566 0x14d4206861117ea 0x1b6c2e589310e6a 0xd0c29188ad0dca))) (q (q (w 0x351c5b0877109ce 0x200c0ec81d70ea6 0x32c3f6843d082a 0x1ade039803b10da) (w 0x10343088b690afd 0x1b6c49887350a6a 0x21b427385230dca 0x10f45b08d470ea6)) (q (w 0xec5cf86768c23 0x39e24e80e68cef 0x17b4366884f154a 0x8c45688650db6) (w 0x139c065845b15c6 0x15242f946c98686 0xb6c0c1826d1786 0x1dc430886c910d2)))) (q (q (q (w 0x2e7c35b89d50cee 0x1fb4065803b10da 0x152603984151006 0x21a42298ca11a8d) (w 0x21b42738d4d0a46 0x23b4328803b0db6 0x1054401810d036e 0x148a308c089087a)) (q (w 0x60c5478c091a8e 0x19de01d8b9f1ade 0x302427189c90d09 0x21a422d802317ce) (w 0x25bc36d8a670cee 0x1e3467e86570ca2 0x20d401d860910da 0x32c21e881710b6))) (q (q (w 0x1eac04486110ee2 0x15263f680730a92 0x213c08884e10895 0xdbc4eb852d10da) (w 0x1054401885d0832 0x152442180cb00e6 0x28bc06483aa8c23 0xdbc4d9854f1376)) (q (w 0x210c308877103c2 0x32642e80730a92 0x23844a186590dd5 0x290449885cc8c23) (w 0x148c43486e50566 0x28bc038845308ce 0x14b42a78c091376 0xec20c836f1366)))))) (q (q (q (q (q (w 0x32c03987ed10ba 0x3243a985491086 0x32626d85d480e7 0x141c2a4cb0d1085) (w 0x240428f854f8046 0x72c3f688db0d4a 0x139c0398829069a 0xe2c0d988a88bab)) (q (w 0x139c2ea88690cef 0x20a43b881cb069a 0xe3c01045d580e6 0x21741d082a30b0e) (w 0x1a1603988290396 0xcf435bc5e51005 0x1a1603988290d0a 0x29ec141862d0cc9))) (q (q (w 0xd1440180b51086 0x236c5448c930692 0x1b94353868510d2 0x1fb442d87d10a3e) (w 0xdc403988290396 0x301c4cc43458076 0x17544368771068a 0x2a9408889f6868b)) (q (w 0xd2627f847d1336 0x1fb41a4821f01e1 0x1cc414833d0a0e 0x179440180f190da) (w 0x1dc42ea886d068a 0xd3427384f0868b 0x2bbc29043498396 0x25dc1a6c6a51202)))) (q (q (q (w 0x1cc41481cb067a 0xf7c43244f18fda 0x1f5c14a884f043e 0x28bc5fd83c500e2) (w 0x229c36684f108a6 0x200c19e89770d3a 0x72c42180b50832 0xd143a982af0ee2)) (q (w 0xf7e3f680731052 0x1a9448080f10a41 0xd240e5833d12ee 0x1fb4039882908ba) (w 0x11741a4886d0d6e 0x1fb403988290ea6 0x3c63b8834507be 0x116c082850703c5))) (q (q (w 0xac442d88350fa2 0x78e3f680731052 0x213a1a2c85d13f5 0x281c249847d0d02) (w 0x1dac03886eb078a 0xd145fd8cb5145e 0x2d440180cb161a 0x2c320f1c1e31086)) (q (w 0x3340b143458a2e 0x273c19a80fd02ca 0x2c4c2c382d30f26 0x20a406580210cce) (w 0x213c43684db00e6 0x11bc4ba86eb0bda 0x12f42fa80f106b2 0x21a41ac8cb50dd6))))) (q (q (q (q (w 0x21a420c8b0303c6 0x102412340cd83c6 0x12cc2c388f10782 0x16242fa80f110ba) (w 0x3f60f188691366 0x271c151825b0165 0x136c26141638042 0x4240b142478796)) (q (w 0x21a406589b301fa 0x334421808903c6 0x90c2fe40fd8fda 0xe840d98309054a) (w 0x1f4419f8a37073a 0x14fc04481e310d2 0x1a7432a889b01fa 0x1cf432886db14ce))) (q (q (w 0x32c06688430fda 0x3f46b280731052 0x200c08e8988819b 0x3f429f80cd0bde) (w 0x2ce42878adc819b 0x10342838a9281fb 0x3f20b1c50509fe 0x217406680e908e6)) (q (w 0x273a066c1e310d2 0x8433382d3044e 0x21b42c3838f10ba 0x21740f18869019a) (w 0x127c62940cd81e2 0x148c290866307d6 0x1b1c37285350886 0x1f44233884302f2)))) (q (q (q (w 0x32c42e885b106a 0x1d4c03b80731052 0xdc422987ed019a 0x11fc304878c81fb) (w 0x20a415780fd102e 0x3343a9807700e6 0x1b9413a40fd8fda 0x21a423b841902f2)) (q (w 0x216c41a87d101fa 0x1d4c03988290196 0x2e207ec7ed019a 0x10b42c2850d04f6) (w 0x7f430183f5093e 0x1dc1578465144e 0x78e1c585208173 0x1b9438880b910d2))) (q (q (w 0x3343a987d102f2 0x1fb403988290196 0x3082113c83510b6 0x2fec20c8cb51122) (w 0x2e443482271a8e 0x1f440bc86e50e22 0x32c3f6885b106a 0x1d4c0c880731052)) (q (w 0x6e205cc0fd019a 0x75408540cd95e6 0x2e43d580f101fb 0x58c09684968217) (w 0x2d4a0bcc9430342 0x11e40bc41b98032 0x32c308884316c2 0x114c05c87ab01e2)))))))) (q (q (q (q (q (q (w 0x6e20bcc7ed0216 0xe4c65441b9855e 0xe7c332899b133a 0x20d43e88a150032) (w 0x3c4065814b10b6 0x20a40858753055e 0x125c25d87ed00e6 0x205c1c1816301ea)) (q (w 0x210c5b084790372 0x32c0a5885b106a 0x20a4085875308a6 0x73c3c687ed00e6) (w 0x3c405c87ab02f2 0x35a443886ea8373 0x20a44ae86bf15e2 0x2e43d580f100e6))) (q (q (w 0xd3464942278832 0x119c20c8869044e 0x114c065885d0372 0x73c3f680731052) (w 0x3c405c87ab02f2 0x24ec2b480cc8173 0x15220bccac511e2 0x127c1f9850d0032)) (q (w 0x1674513842d0a0e 0x21a4232872903fa 0x1a944b7890102f2 0x1d4c157839f0d46) (w 0x217442d88350216 0x32c078814b0fda 0x6605c80731052 0x167424f82830fc5)))) (q (q (q (w 0x1c440fe8a270c06 0x3c623282af0dca 0x200c20c85671085 0x26642f2850110ca) (w 0x11942fc886d0bc2 0x21a407886a712ee 0x6442e80b902f2 0x1cc41480cb106a)) (q (w 0x6e608587530fda 0x2904141842d119d 0x216c3e885070372 0x25dc122830d055e) (w 0x5e443480f10d4e 0x20d400c885d0172 0x1fb403988290196 0x25720dcc10b0ea6))) (q (q (w 0x19941b882278c12 0x180c13ac2830c5a 0x6e429086df12de 0x119442d87d1048a) (w 0x3c43538977061a 0x217405c817910d2 0x1cc41480cb106a 0x6408587530fda)) (q (w 0x21b432288108373 0x1cc41487530196 0x24aa169c6a70fda 0x18642f2803b0bb6) (w 0x302c449850705a6 0x21a423280f10372 0x32c42e883502f2 0x1d4c15780190172))))) (q (q (q (q (w 0x1fb403988290216 0xfcc2fc85608033 0x17c44274073848a 0x1d419f84db1006) (w 0x166c38886a70742 0x197203ac0cb1726 0xe84380830d048a 0xa0c21686a710de)) (q (w 0x289c52088b70dca 0x119442d87d100ea 0x9d203ac0cb0576 0x166c2ce830d048a) (w 0x1b7c353896f0742 0x1f4403a85210dca 0xaec23280cb10b6 0xea449b8d6c80eb))) (q (q (w 0x2e600c81d714a6 0x1d4c05c80751051 0x2572078c0fd10d2 0x32c400c406d80da) (w 0x42e587801881fb 0x285c2aa8afb1085 0x15d42bb84010aa6 0x4f401985f30542)) (q (w 0x6419d86eb09a2 0xa8c20a80cb10d2 0x213c2708a4082f3 0x1dc40658179026e) (w 0x160c28382a30ea6 0xd740d0886910da 0x25cc4e786190c2e 0xea41d5893704a2)))) (q (q (q (w 0x42c0368829082a 0x230407880fd0032 0x1d43a9406d8032 0x1b4434895d03a2) (w 0x21b203ac019161e 0xec42180fd8d92 0xa844f68b2d1376 0x200c00c80f10ee2)) (q (w 0x20a4434810b082a 0x10345ba417980ea 0x213c0888c070896 0xcec42181630926) (w 0x640bc80710156 0x200c07887710196 0x1d4c4348465082a 0x1b403a882903b2))) (q (q (w 0xe9c67980fc82f3 0x217405582991086 0x6e620a88030032 0x1dc407ec03b01f9) (w 0x2d74515847a84eb 0x210c20c8bfb03b6 0x6e420a880304ea 0x7640bc826504de)) (q (w 0x1dc403a882900da 0x1b600c886901e2 0x32c03ac4190895 0x4742f0886d0192) (w 0xddc587881681e3 0x136c22d8a6302f3 0x47407888430032 0x35942f0886d0196)))))) (w 0x3c603687ab10d2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,14362787926),(12,16241770610),(14,819742003264143393),(15,118210385412143),(16,16174940336),(17,1585329197147611168),(18,14430060714),(21,13758849199),(24,1094480272164970560),(29,2039994),(32,55616823422433217888854151),(36,846820506821127387566534443087),(38,963870386419859479),(39,589388002770738417019819339684221330645021),(46,133603548848192),(47,68311761801783068609339406),(48,1085491767493902508),(54,1090003061890236477),(57,277330306792439746886575341625),(58,932293507216048150),(71,931005871429744064899861381174),(72,105562781106209),(88,10738720903),(89,14508844018487257410486286),(90,1695927),(92,1089977223367303282),(93,4464630027627306311705),(94,279798327561762288056119066655),(95,8486322025807343861928),(100,1089998111537774681),(101,16241279009),(102,74962330125720556546670736),(103,56519053166101766787481614),(104,34154552728566677006180377),(107,4219246330294658346999938901188744),(109,708186330525489717430808944659),(113,465561775529117575319551556915063255744546),(115,874021033021951709588991959065),(116,1085492868750647441),(117,13578388967444692860945),(119,9187568535829147361433),(120,8929305122587236032573),(123,126456119214201),(126,73146874788952970252181529),(127,7859258829188820549779),(130,2292159901028704567934449036312607),(133,16241877106),(135,133055671844976),(144,130873119303291546473119766),(146,105563586428961),(149,2332724718724998253256490438705158),(153,1117024664419754118),(154,824252750724522122),(159,8892357580805170086086),(162,105563317993505),(163,963870386017198219),(166,1998957),(173,74960522101594308077682840),(174,1089987120515678387),(175,564567458592767445992035500180),(177,945799907514777614),(186,163425615864559321056148537350),(188,1089967324742000667),(190,1425454),(192,100067303481398),(193,133057081958593),(199,2398324453952106733582),(213,36572035410387666330664985),(214,8855378521515850072206),(217,1974389),(223,1080977173152145472),(225,31131869222130632009891854),(233,14765465781),(237,13893181582),(239,5801368372192018433410412634103822),(241,193530220380192),(243,4381475898980263973644066373107848),(245,80273610948643),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(254,1585329197415661585),(255,14905419600110310195234),(256,930967483718099915303398146065),(257,136354273886236),(258,1080966170586767418),(261,716156462586454049),(264,788222854126764065),(265,23757471843),(268,2089335797133173826439968242941962),(269,11437526317883373985814),(272,8855274904080005603375),(273,100615985537177),(274,40210931939964574769237237611316379679),(275,1089973372055986237),(276,132506319282351),(277,1040428282691272873),(282,1035927981531660455),(283,1035927981128999046),(284,1035927981531652230),(286,826974172819597133426425659462),(287,932325396946477086),(289,277330306866150144393750085666),(291,12618117938602933084182),(293,1040445326933418126),(295,128104850071694),(297,7859263322892843270280),(299,9150634504838647824564),(302,105563720744993),(303,14362820694),(304,1342104577746755594),(305,596758433233301089616807788576),(307,15168037003),(309,12323339334091656585295),(310,9150675064176080535726),(318,958573),(319,47688082817545139010342545629609435162),(324,124258371403944),(325,515044717463179285298995609736),(333,16174751925),(339,16712081486),(346,123616834470152191827386402),(347,125358017413267),(352,151046518514938761147261861910),(355,164715609117130538084879452894735014199328),(367,8855301948225745174700),(368,8855504605810728960144),(371,16376537181),(373,136904768397465),(374,1540297598853333062),(376,11289920815357093109778),(380,8855148803294063091727),(381,83572547919905),(382,8486466157489234174016),(383,106394622747093496196890656),(384,1094477525801844870),(385,1089971177462849682),(389,849263441162063704976221536281),(391,1116998272919207993),(392,7626485626920758319577906935300162),(394,1085497268072161425),(398,7969808679346279465096),(400,102816082632846),(408,1026926829926441120),(409,37886791143605540932545076570524688534),(418,1695901),(420,4464472389545183354897),(423,13893156879),(424,55315034689386229911437448),(425,9150548929847785488473),(426,1117024663345430617),(427,1026926829993549984),(431,39881505337821465389931389586980069390),(433,846820507706706249576388157522),(435,111230326025547615587631152),(437,113809588076679),(438,125359493865611),(439,1026944973747470510),(451,113809252499590),(452,34156139261164601313984526),(453,1974365),(455,9187564045975227605137),(458,247606446115881701997610811420),(461,11806425149670160793647),(465,126456320385126),(476,14942313105852063088706),(478,1761493),(480,9150670557827942711496),(483,391856603189739542),(486,34155954829757059821068320),(487,11806461178467179749408),(488,118210453299353),(489,13873055031451899076696),(490,12027736550504451858438),(494,8560329705973458714759),(498,128107467563142),(500,87421711753358),(502,130568453148416927244681254),(503,133603146014809),(504,599210735790252840459176198166),(507,932350687727312960),(509,14564319433),(513,720662262310920332),(514,8117288054694513631372),(520,181424519471114),(521,1035945575999725773),(522,1581239),(526,124258706907275),(528,1080950779504238625),(530,13245271208861257801798),(531,34155991723241357808361504),(533,869290946491195534),(535,37887480728195765903539943364824760456),(536,599217991780550625215546286224),(539,435806883542358030672054009992),(540,1085463728806281351),(541,102266796138550),(547,96768768483467),(549,909775509079195670),(555,86871888756769),(563,132506453680335),(564,19647258430245742634549270),(565,23878683279857277890461727),(568,819740904289386529),(571,131955422773392),(572,117112015798416),(576,18943588246027971313571336192929300503),(577,34154552733070276633559054),(578,9150404801458388541468),(579,1522279351851835410),(583,16309256339),(592,16175104176),(593,36574175471421784959795225),(594,4381525416582241217224683948228744),(595,36574175471421784959868953),(596,1860035030454779974),(597,133055269912722),(598,136355885244596),(601,132506453745868),(602,124258371461295),(606,13892771987),(614,102814136221830),(616,896316391606640786),(628,1121521666105204940),(629,1026940026482163865),(630,16174096465),(634,10738720783),(635,136354006220952),(636,819754099772031030),(638,8929242063402266329202),(641,130306893562027),(648,114363102126219),(652,16309199005),(653,125359158263965),(658,299615645461909798531929210897),(660,136351992602781),(662,1859799),(663,13097638680886774136866),(666,1504245711217238030),(667,124806650757288),(668,14765711507),(669,299615645461887276137289482254),(674,8412683688093565460615),(677,38219483505848382429570116017480400910),(678,9150449853955188408377),(679,106394400863691528966176800),(680,132505044263057),(685,48362899551842422576168988),(686,16443662523),(687,297137347494716231541116469282),(689,106115221397649),(690,132506654875817),(691,279805581928444819058503049233),(693,1121528814205796521),(695,1117024664621465768),(696,102816149790862),(697,136355616497779),(706,4021809089018348453932),(708,16175087821),(709,132506319282349),(711,60149335686491133622616095),(719,11142342363015744405542),(720,1121528809910419486),(722,9150269686871960772624),(723,299615645461891771488432029721),(727,716158662482206859),(730,93696068076206599713513494),(731,5030428814283527379512238442545182),(737,6862977013326344765498),(738,819741997224173593),(740,12618536818997675352089),(742,11142743207571903340558),(743,11806208971939439173661),(744,4464634533977860276256),(745,1072087206259336866963938205728),(748,1116998822540869784),(750,1117027414004367540),(763,8929192511705830383630),(765,4317051569790614134802),(769,13577312604387119996975),(772,16241868957),(773,9187564037178396377293),(777,40213730996680078495209610755872792590),(783,14351864145614343323654),(784,8486466158039661658246),(785,14499438098204019736582),(786,14315123789751604543522),(787,2312442300355490579888528234397714),(788,14942159955973048975366),(789,15089733908562725388294),(791,31435871731116696058249230),(792,34155991687204313848217632),(793,3514655),(794,3547451),(795,8929264525865199591447),(797,62871263855890825760309384),(798,864776900562919448),(799,911198831244116011604052148272),(800,1720477),(801,3350805),(803,927847086958428193),(804,3514649),(805,3547417),(806,1292558934397468686),(807,3416349),(808,3383583),(809,1116971880478679073),(812,113810192195723),(813,3547423),(814,14647165183078376472610),(815,11437373171306787553299),(816,15906463931),(819,16174940329),(820,113262180851790),(821,1022573837773095336522956595222),(822,3186987),(824,65289410679054060817121415),(825,13893181455),(826,14206428078128464511811598),(827,1085434036555808800),(828,3481903),(830,34155991687194967395319822),(831,3186995),(832,26297162157928485549760526),(833,65289410557456870878118033),(835,1589801458478759958),(836,188022327369750),(837,16624574910307145563291670),(838,96768164479022),(840,3547447),(841,3383611),(842,215418191336774992334095114254),(843,13872496542762075086873),(844,1121515068297052238),(845,80273610948675),(851,3547457),(852,1035914785915191329),(853,71946493676246668789299004826024402958),(854,14647165200672710262850),(855,108202661326189092844003375),(856,15052993570294320398402),(857,3187015),(858,4169432583403485921312),(860,3187019),(863,1532043),(865,3481935),(866,3514703),(870,3383639),(871,3449175),(873,3514711),(875,12323911273100780077126),(876,711649014735487006),(880,3023201),(881,13577821562824274280528),(883,131955220938833),(884,1035908187906162790),(885,1089951383434608754),(886,96218878451854),(888,36574175493948582075686982),(890,1400676665629884454),(893,968361891486376071),(894,8855301933373747224606),(898,1080944184179867760),(901,117570471175457090184601610),(902,702641815480746012),(905,7600878300365559554063),(907,544724750335511681091605094414),(908,1116972981198831736),(910,16175104217),(911,326709291443578763060133405436107263696928),(915,11806208973589243494429),(916,34156139261156903793066016),(917,5030631862445675805811126671048840),(918,8855365002462174257199),(919,3394561215127013769238),(920,24181431311140196295327758),(922,3383631),(924,927847086018904097),(926,10551893420373096783894),(927,1035933478015516705),(933,23879015370789649801011222),(941,684627416971264024),(942,1585333595127021600),(948,8486213898727913283599),(954,968361341327909006),(955,299615645461891771489036132384),(956,869297543158374545),(962,129757540212911),(969,596758433233301074223644999712),(970,8892357570357997478059),(983,4464634540574997348384),(984,7600743172038122463310),(986,55012028466725677159202870),(988,837749804301860922),(990,864771402066083904),(991,16309108883),(993,927821796849270862),(994,869295894964723865),(995,14315123807345938333762),(997,15975173134247602159645),(999,12617969311017995788313),(1001,1121521666105114777),(1003,1540278906014588953),(1005,1589806406348177440),(1008,9150512907648506642489),(1010,136354006221005),(1011,16175038669),(1012,14094557277),(1013,8744783628215493673102),(1015,58337017233056073467043871),(1020,8412683683694915035283),(1030,963872582959571002),(1054,10551893420373029634070),(1059,1292599619683541024),(1060,125358889885900),(1064,1585333595462623264),(1066,1585388572990169120),(1068,131953878524016),(1072,1116991675178483832),(1079,200118431744044),(1080,113810125013127),(1081,1504264403250921542),(1082,7084261373319203307553),(1083,118211392823431),(1084,125359158403281),(1085,113813011112078),(1086,127007485706375),(1087,11142342353119804121105),(1088,3383655),(1089,2629919),(1090,13872496542763753201751),(1091,132504104575136),(1092,1117019161626460249),(1093,8486186887577791701081),(1094,3088695),(1095,1117024659184681049),(1098,534854175943384603354314457224),(1099,2941215),(1100,19647110820264355939172366),(1101,3449209),(1102,12953518113),(1103,279794095989347741577211330592),(1104,36574286196933771584536624),(1105,824254950418817166),(1106,8892195431967533416464),(1107,3383599),(1108,4464634533977927385120),(1110,4464634531778367258656),(1111,2040021),(1112,1085495067505189009),(1113,157785824821280),(1114,1026919682631098536),(1117,36573843430029008950460454),(1118,1080990364070625361),(1119,1080950781651853342),(1121,71946493708433412669367604883407241247),(1122,3481959),(1123,14765670607),(1124,15237537589268316872726),(1125,1026937277300465809),(1127,32946918275615548856664098),(1128,102816082608270),(1129,11142297321521979711530),(1130,1103515515208040650),(1133,11806425149669892284448),(1134,75263602025642968384438417),(1135,8855301932278463569979),(1136,932333094467477639),(1137,1585329197147168785),(1138,124523824041323385426673696),(1139,118209782210702),(1140,11437526296992653131814),(1141,14508844018487257410519054),(1144,16175136976),(1145,16175087818),(1146,869297544836251801),(1147,118208238706841),(1148,12618036865563303231567),(1149,113811198836895),(1152,3514721),(1153,34155548960842945191600160),(1155,24181431311148993462222862),(1156,3449143),(1157,157786093256736),(1158,3394561233270834855965),(1159,1040449725315760209),(1160,120959232483488),(1161,14765646029),(1162,1026938926769234119),(1163,1121502422235340957),(1164,3383607),(1165,26296534905579585715617823),(1166,19647073926779507122053142),(1167,2810167),(1168,195611453197918226425913270294),(1169,2810143),(1170,26599578080272879938953242),(1171,3088727),(1174,1292563332980850710),(1175,819735405792378934),(1176,3547439),(1178,26599578134329822517215302),(1179,106114617548960),(1180,121508921065505),(1181,15302631624),(1182,1117010367546597430),(1184,932341891634380959),(1185,87971601784979),(1186,229),(1187,8486430102296889712670),(1188,7084265876919165763648),(1189,136351925076083),(1191,113811198828694),(1192,19647258394225192422604814),(1193,3394556734617197617166),(1194,4169360520860974448654),(1196,87421711753363),(1198,8929061886975671803965),(1199,13208413754460270542886),(1200,19647110820264355939139598),(1201,116560246309013),(1202,14508844000472858901004302),(1203,9150670557827942449320),(1204,105563720712225),(1205,8486340030308973068315),(1206,3394556734618204373009),(1207,3481969),(1208,133603213262982),(1211,11806208971939372072977),(1212,87421711753366),(1213,118208171581593),(1214,7084382987553988771984),(1215,1035929631336022183),(1216,8412584594056007590023),(1217,968387732895285383),(1218,100616052662419),(1219,65289669010057027776749704),(1220,7651246166),(1221,1026944974083186888),(1222,12550873269),(1223,16624574905800796888285198),(1224,2028404386284037923462673126735878),(1225,13556883499),(1226,6862832853051513225232),(1227,1693419988129865753),(1230,7651115062),(1231,19647258394225192691040270),(1232,106113543676046),(1233,36573843362457421347078166),(1234,1116976274834137143),(1236,16309256373),(1237,3189124992620875076991142087282901426303549446),(1238,16175087823),(1239,95662813470735),(1240,13208332681418425950255),(1241,16242229475),(1242,932333094467453063),(1243,7852630109),(1245,13893157006),(1246,8892393606303452627088),(1249,13577348635934461386769),(1250,13872496541113814548536),(1251,16175087786),(1252,61146942257473754413815136910865662018),(1253,932356185352691847),(1254,1094498968359362738),(1255,1089970077414260850),(1256,7084369466306188484638),(1257,16710811702),(1259,2040035),(1260,1859767),(1261,72543482209186732198461582),(1262,125358420082888),(1263,14430060691),(1265,1117027414004408500),(1266,19647258430258388293386262),(1267,34155069322960886986620942),(1268,1540347076943732806),(1269,8412683686994054299790),(1272,14430060695),(1274,2271889873847502041422045460684834),(1276,1080972771884908625),(1278,1657445616735354928),(1279,34155401386890355515187232),(1280,44131105699797614385815567),(1281,133055269789853),(1282,103366957998188231465033759),(1283,1720527),(1285,1080969473349263407),(1286,13577312604387052888111),(1287,16309215434),(1288,3449191),(1289,1040449725315760270),(1291,936862535503962271),(1292,15839084683),(1293,31435871654542306642878486),(1294,14161502355),(1295,779210707002622091),(1297,36574286102347181071794201),(1298,87971601719435),(1300,10551893412126692425745),(1301,1802445),(1302,205),(1303,13960339654),(1304,1585317652208025625),(1305,26599578134303431016529942),(1306,8855085735304879267855),(1307,16926990841650492131688462),(1309,124808194384050),(1311,12953518129),(1312,4169450597799847788561),(1313,4169378540207890579470),(1314,869290946961055897),(1315,3247018814125625311254),(1316,106115221397657),(1317,8486322025807343886504),(1318,134702725243050),(1319,3246987262537337356302),(1320,10551803340134145040406),(1321,869290946692645017),(1322,1116998271308333089),(1323,15168299213),(1324,1080949679992610849),(1325,564565645203929936007949082760),(1326,3246987288378746650656),(1327,16926990841650492131721238),(1328,16174882992),(1329,3246987262537337356310),(1330,1657386792527921231),(1331,1585333594590093344),(1332,819740897712545809),(1333,1532077),(1334,10671472673),(1335,114363102478471),(1336,1080977170870444062),(1337,1020120928945452853645846184016),(1338,136355885252787),(1339,16712081601),(1340,8486466158589753508040),(1341,34156139315207796238442528),(1342,4169450606598893985824),(1343,10551929453568162258970),(1345,9150449851754554531870),(1346,13208413754460270772294),(1347,1085497266461343889),(1348,96718234826095207838384153),(1349,3394597274163891191830),(1351,1085473625417654417),(1352,136902151151776),(1355,11437373169657520209951),(1356,16309387477),(1357,36573843362462369485094944),(1358,1802413),(1359,6774572421017909044438524787998786),(1360,12322934004626561294410),(1361,9150666030035837517881),(1362,1540278906819895321),(1363,36574175471417937340137497),(1364,122105197422654854925770786),(1365,1851597),(1366,87971601694743),(1367,1657421977235554384),(1368,614090803521047510010643480606),(1369,1802315),(1370,1121526064889823432),(1371,14764630091),(1372,64986551913254707258335368),(1373,810742502202245148),(1374,3394597262067920928797),(1375,827042477460455760500823244872),(1377,5030631862445306618660444455690272),(1378,1974492),(1379,132506990485703),(1380,132506990485680),(1381,8855364983772758269967),(1382,1504253408134668358),(1383,8296332496021207130562548075782162),(1384,16309387445),(1385,36573400636101000828477472),(1386,10551929453568162258958),(1388,761939),(1389,1802379),(1391,16711909557),(1392,963870383466553398),(1393,36574175471417386913234969),(1394,837768498281513018),(1395,299615645461855750389538013198),(1396,8855473096552094556231),(1397,963872585039945786),(1400,13557522579),(1402,106114214731921),(1405,4169432585602442068000),(1406,869296444452053046),(1407,909829390988296291),(1408,1040428282691068039),(1410,1999021),(1413,12550594707),(1414,1802447),(1415,1532079),(1416,125357883195549),(1417,136355616858326),(1420,87421443268750),(1421,824246703410520199),(1422,8486322025257252274310),(1423,1085463728604979342),(1425,15052993575241854238749),(1426,3246987288378746339342),(1427,106115020095641),(1428,106114483224721),(1429,100061531258905),(1430,109413622153383),(1431,8597218666330316988586),(1432,15532703509397612847191),(1433,869295894964723857),(1434,9150512881256066572303),(1437,1085481323207401670),(1438,1103514961828012178),(1439,12550668447),(1440,96723215973969593341706272),(1441,118208171499662),(1442,98416425255046),(1443,1121502421430042769),(1444,11806208971939774726173),(1445,118208238706835),(1447,118211057606807),(1448,788210208669253766),(1449,11806208973588706598929),(1450,193529884835872),(1451,10738704524),(1452,15168299178),(1454,8855432564711244300430),(1455,255041945181199821217651351566),(1458,116009148244110),(1459,1654941),(1461,213),(1462,10671538191),(1464,927828394320977935),(1465,12322888959833724805134),(1468,105563720646689),(1469,7600896314770914394139),(1470,8855274911783164182555),(1472,26296202859679909463449614),(1473,1504264403250921486),(1474,827016490278240978391219650574),(1476,34155991790799201449361446),(1477,7600923336362504347663),(1478,8929021365024385925136),(1480,1933405),(1482,129755325571232),(1483,788217906391597191),(1484,788217906391621767),(1485,8412526042313250930856),(1486,810742502202261534),(1487,16644980909),(1488,136355684122804),(1489,864790096045736000),(1490,7084337941660231131200),(1491,972895730300797075),(1494,87421443252359),(1497,65289410570967669760229511),(1498,15168135341),(1499,15168037037),(1500,990887036516016273),(1501,837755296490463257),(1503,4464621029224211488785),(1504,8486322008206566809616),(1505,16175136944),(1506,788217355763310608),(1508,12550774923),(1509,1089973926577488018),(1510,12550529163),(1512,16712098028),(1514,6715263404610951700495),(1516,48060594291948071934803992),(1517,4464621031972453687313),(1518,792729753027223687),(1519,6457072074813548388382),(1520,96768768532615),(1521,136902151110825),(1522,716156463526002742),(1523,1585329197416046624),(1524,13577348635934797389872),(1526,8892141388778314014750),(1529,16712040629),(1530,1999089),(1532,113810125013131),(1533,13960339598),(1534,9150548930945954291766),(1535,74959009283906837427200087),(1536,136349643120727),(1537,136353804386393),(1540,1117025762857664601),(1541,4169432583401271197713),(1542,8892199937224012447774),(1543,9187347845151808798750),(1544,127004197142558),(1545,31133086873890827477975062),(1546,8855473083357954695207),(1547,106115020071065),(1549,1080977172481056822),(1550,7121262966551994310710),(1553,121508249124892),(1555,14362001441),(1556,10670497807),(1557,15302516878),(1558,7084337941660231131169),(1560,108202698242195238399959087),(1561,864776894657339417),(1562,12322934004626561294350),(1564,106115221414045),(1565,8412526041763293757582),(1566,1035945575932084363),(1568,16175038637),(1569,8412557571359201657000),(1572,123615100178952994481725446),(1573,1085463728873529489),(1574,87421711687819),(1575,13892698183),(1579,6641625096038660710431),(1580,102264246001680),(1581,4464580488031405129753),(1582,1117010367815032890),(1583,1103507265045233832),(1584,927840490828922958),(1585,8486430115490425069607),(1586,133054732910670),(1587,837768498281513075),(1589,102816619249798),(1592,1292580927314640918),(1593,995384038939361424),(1594,85772108693537),(1596,1035926881885814886),(1598,9150620988537844391975),(1599,1094476967924981783),(1600,34155548960833047976206358),(1601,12322780866295170981919),(1602,100949106358957323512569887),(1603,11437373169657520111647),(1604,990891434562527385),(1605,106114684543121),(1607,594269252609454745176567570470),(1609,11806425149670160719904),(1611,7121276475701340643476),(1613,23878056036510077672480790),(1614,5756068778414351368225),(1615,106114617442449),(1616,132505111371921),(1620,123617129618052973334986786),(1621,114363102257297),(1622,1080985420496502926),(1624,96218006151313),(1625,819741997962543137),(1626,13960339591),(1628,8929043853335708835897),(1629,1950076232918024206),(1631,7084337941660902293654),(1633,1445717608162000928),(1634,1974429),(1639,8560262142083443318919),(1640,68623707732133345900019043124610875426),(1641,16712098012),(1643,13872496536164938293303),(1644,8154420235271450837128),(1645,13208332681419566997542),(1646,720663361822531719),(1647,594259581756520863575273717872),(1649,9150512902143969075257),(1650,1531947),(1652,1933469),(1655,11437823592292419944470),(1658,105565599457344),(1659,1026919682966642856),(1660,837755296490463263),(1661,10551893412126692392977),(1662,10551803340134145040398),(1663,58337533795946528882434106),(1664,886401642303803698614343491631),(1666,1080963428250927248),(1668,7600896314764337471503),(1669,106394622638937284675223584),(1671,111611772813446),(1673,86871619674145),(1674,102264782872600),(1675,86871888822305),(1676,716156463458951214),(1677,1117005967486820430),(1678,133053390503966),(1679,102816418201768),(1680,1116994972370542650),(1681,87421443268753),(1682,106114483216529),(1684,810742502202146832),(1685,6641602578040793268257),(1686,788217356233130129),(1687,106394622792125097779626016),(1688,86871620321313),(1689,927827295346475041),(1690,1080949682677350433),(1691,614090803521155593102628077624),(1692,106114483200145),(1698,188030850195478),(1699,1089984369185931345),(1701,132504104591520),(1702,34155401386880458299793430),(1705,8855473062466562695215),(1707,3894658446553275118810354003574920),(1708,16242098315),(1709,12322785372643577421855),(1713,8929156473015153606672),(1714,133056410042422),(1715,10588822942266880737311),(1719,8929093428119875035250),(1720,73147133322625620112515186),(1721,815239504021627020),(1723,1085462078800461854),(1725,7084369463005371957271),(1726,132506453680328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c6078853f1311 0x6e600c8b0f044d 0x1e4421841913b5 0x17dc5c682c900e2) (w 0x6ac3b88d6f074e 0xdcc3c6886d0be6 0x205c304803b06ee 0x20a420a8803161e)) (q (w 0x1b43d58aab0372 0x6407889b3176e 0x3c621488ce80db 0x20a20dcc5770c35) (w 0xb344344265873e 0xa861a1832c84eb 0x99615182cb04c9 0x2932169c4e10f9d))) (q (q (w 0x6643d5430984de 0xcee00c80710156 0x621a6c637032d 0x2174250426584ca) (w 0x114c5178d4686b3 0x24ec3c68ac7121a 0x20a456285070a2e 0xd6415182cb059a)) (q (w 0xd7600c885d0b0e 0x116c421833b17f5 0x1e3413f890d08a6 0x20d43e885070a2e) (w 0x20a41ae886910b6 0x5fc06e80f887bf 0x2c8c27382850c86 0x240453380230b0a)))) (q (q (q (w 0x142434f86a50c9e 0x24341cf872906fe 0x1a4c304878d12ba 0x21a442d883511ca) (w 0x21b4182882906ba 0x116c06ec3710076 0x21a400c8cab1086 0xb1c42740f986ba)) (q (w 0x1b423e8489067e 0x2d446588c71006 0x3e422980dd1086 0x20d401d886d07be) (w 0xd741b8885d10b6 0xb8c4e783051052 0x186a06ec2a306ba 0xa8c06e828d07be))) (q (q (w 0x330c036839e81bb 0x20a4151886908ca 0xd7400c82c50ea6 0xc9410040dd81ba) (w 0x1b4432819706fe 0x226c05c85ed0f56 0x1dc4427865b0c6a 0x2f6c26d87110e12)) (q (w 0x200c1518a410b36 0xd744348465082a 0x186c2c18397171a 0x273c30c85db10da) (w 0x6406e82c3057a 0xb2419d8cac80db 0x141c0fe86e50cb6 0x2e341ae886900da))))) (q (q (q (q (w 0x3e600c80dd072e 0x265c552834301cd 0x2e42f68771109e 0x3e44218a290f56) (w 0x200c15185f50c7e 0x1b9432d8465082a 0x1b7c4b786db0d9a 0x141c0fe86dd1136)) (q (w 0x2e341ae886900da 0x1b600c80dd072e 0xdc4036803b10d9 0x2efc6b181da80db) (w 0x21b42f984fd0686 0x219400c803b0832 0xea06ec8031366 0x5e400c40e786e2))) (q (q (w 0xfc408e8d6481f3 0xb2c3e241798322 0x8066b787c482ff 0x8be117823101ed) (w 0x119c51783e50b55 0x6442e81831396 0x1c40ef41838832 0x92c14f41df8032)) (q (w 0x1b9432d81df0be6 0x32c4278c090a46 0x77e01d84190032 0x1dc437583f90ff1) (w 0x14b406e826709fa 0x217422981df0bda 0x28b400c84191396 0x11942fb81de81bb)))) (q (q (q (w 0x285c3a980710f56 0x42c06e8cab17f6 0x6420c818310d2 0x8043d54183882a) (w 0x302407e82250ee2 0x116c40b803b173e 0x6414788690216 0x210c20a88030196)) (q (w 0x184a0efc84f0306 0x75c3a987ab00f2 0x155c3b88d7103c2 0x21b44c480fd0a5a) (w 0x77c01d84bb173e 0x210c1ac88690216 0x60e20a88030306 0xf5455f80010821))) (q (q (w 0x1f1c54f86b30d72 0x299c271850b1392 0x25bc48085230a42 0x1a7435186a50e6a) (w 0xcfc4ce400188b6 0x77e25d80cb0e4e 0x14b451783d709f9 0x210c05a841901ba)) (q (w 0x1e3443681df0002 0x20d440b86090076 0x60c41480cb10b6 0x57450340dd8976) (w 0x372100c0b503bf 0x21a206ec019161e 0x219206ec0dd06b2 0x2d42f78843079a)))))) (q (q (q (q (q (w 0x20d4163833f1006 0x32e2112c0cb10b6 0x219414f87270462 0x1b941e580710d4e) (w 0x116c0118a5d1486 0x14144218507081a 0x89423e8a0709fe 0x89c40b80190196)) (q (w 0xec43686090f1a 0x24042a78850844b 0x8941a3839d0d4a 0x21b460484a110d2) (w 0x32c42e82270076 0x37442781831052 0x9d206ec019161e 0x10f400c8d4708b6))) (q (q (w 0xf8405484508307 0x1e42fb42258832 0x37400c8829171a 0x5e42408864844f) (w 0x20d43e8816f14c6 0x18243c688170196 0x21b426d80dd0306 0x1dc20bcc10b0076)) (q (w 0x105440180fd0172 0xe7c132882910d2 0x42c06e82a30196 0x141c000810e8173) (w 0x2404291852109b6 0x3e405c80fd8d4a 0x1e34065885b106a 0x42c01d886d0c12)))) (q (q (q (w 0x3f207cc0dd0306 0x1e34065885b106a 0x42c01d886d0c12 0x1b207ec0dd0306) (w 0x32c07c80b906ea 0x3f4085881701ba 0xdd41cf82268173 0x5bc0bc806d109e)) (q (w 0x32c07e80b90f56 0x1e3440b80dd0546 0x2e3205cc10b0c12 0x1944520869d073e) (w 0x161c1a680c910d2 0x16042bf89b30b06 0x5bc036825b06ea 0x37415180190196))) (q (q (w 0x21b4304878d102e 0x200c20c810b0076 0x1b605c8843016a 0x1b43d580ab1855) (w 0x6442e80b91086 0x1b64d581968033 0x1d6a05cc5e70031 0x3134064c6fb1696)) (q (w 0x3760a385ae8197 0x3e658d898517b1 0x190207ec5df0031 0x374058875b01e6) (w 0x6a40d082fb01f2 0x32c1cb863d1a26 0xe5c17d8d130c7a 0x17a400c40dd8352))))) (q (q (q (q (w 0xc7c16a8c5681f3 0x145c2b183ab0c32 0x6a406587590352 0x2d5a065c0dd0ec6) (w 0x26843ad805980b2 0x32c69880b11696 0x32e0d480dd0ec6 0x345c63a8a250191)) (q (w 0x3aa064c1a90196 0x2112065c7070db6 0x31ca075c75500f2 0x29ac68f8be305aa) (w 0x176c4a2838506ae 0xc0c2bb8af08217 0x10542ef810f870a 0x12aa0bcc10b0c2e))) (q (q (w 0x5e417a83850aee 0xe0c08586170bbe 0x185c20a810e8217 0xea40ec82e0821f) (w 0x43c1048317074e 0x43e53b86170706 0x7641c184311679 0x43c2ed838506ae)) (q (w 0x2c3c4a284150216 0x574281410b8bbe 0x186c56f83850706 0x42e20a85df0216) (w 0x1ea43d684a70f4d 0x33ba087c7590f2e 0x19d432a825b1212 0xea20bcc21f0336)))) (q (q (q (w 0x56e085841502b6 0x21143b38c630945 0x60e42087f7107e 0x33a113c2f70705) (w 0x43c026815b0352 0x5c0858b0f02fa 0x251461540cf882a 0x60c125c0710463)) (q (w 0x5f408780cf0112 0x105400b810b161e 0x18642e085f2819f 0x2002132c4150216) (w 0x1a4444d8a97011e 0x141c28f86e50dba 0xa8c1d3833504ca 0x56c0d48c03019e))) (q (q (w 0x42c587817d021e 0xe0c1728415002e 0x6a46018074819f 0x105400b810b02b6) (w 0x7e407a8a06821f 0x7e61c18bf910e2 0x9963b781111001 0x1dcc39b89c30ed9)) (q (w 0x1ffc4e1874084eb 0xa1613a8111100a 0x33c087810903f1 0xa161428264821f) (w 0x354c34b827d06cd 0xf2c13a87ff10ce 0x226c1428a4715d2 0x148c36f86dd12de))))))) (q (q (q (q (q (q (w 0x76408781830dce 0x105400b817d019e 0x42c0ad81a91806 0xb5c25040cf961e) (w 0x10542f982271a3e 0x42c0678a6b128a 0xf2c22e8a46819f 0x56e57884aa821f)) (q (w 0x22b4291866b0db5 0x89e2bb86168307 0x2dac2bb8a750c2d 0x42c1c2838302b6) (w 0x32a067c0cf0bce 0x1a2a085c87f114e 0x179c100427d9782 0xa4c4698b710f4e))) (q (q (w 0x1cec3d480cb114e 0x96c1c184150f2e 0x179c0ef4285870a 0x4740598b7104fa) (w 0x5f420a810b0e82 0xe0c172838504b6 0x200417c86948217 0x96c0be84150216)) (q (w 0x5f46828285070a 0xc6c5fa410b8546 0xe0c085879503bf 0x6a40f081d7070a) (w 0x33c47a83a70752 0x5c4a28b0f14d6 0x90414a40cf882a 0x19544848217190e)))) (q (q (q (w 0xd7a085c6570cf2 0x10f4400875100f6 0x90629e8c5e842f 0x2e8213ec5d70031) (w 0xb6c59942858b5a 0x85e10b8840851b 0x2f52161c5bd0031 0xb1e20a87f7183a)) (q (w 0x2c8a171c45f0acd 0x2140ca8c49078e 0xbe606e876285ef 0x263a18bc1c90eb5) (w 0x7c60f781f103da 0x2dc416782d51a3d 0x1ec0ec8742859f 0xe12192c80b1a12))) (q (q (w 0x178c59a433b99ee 0x1cdc3a7875115c6 0xb5c06785ed00f6 0x229c6728290869b) (w 0x318c3a488410196 0x17b419d82d7069a 0xa8c20a81d903ae 0xb3c06781a9058e)) (q (w 0xcea065c945064a 0x33fa163c3a904a2 0x342403d87431a4a 0x251406582c71016) (w 0xb1e50087c28197 0x33a167ca351081 0x183c192833b8bc6 0xcee19d803a864b))))) (q (q (q (q (w 0xc9600c83251521 0x19da14dc29b0751 0x1d042d2873709ce 0x19da1a6c41500f6) (w 0x1fdc68d87670686 0xa6c0d481d7069a 0xa3c5b88d05166a 0xfb21a6c325082a)) (q (w 0x20fc19685570d22 0x319406785ed18c6 0x21143b3810d0686 0x105400c88410f3e) (w 0xd662f680ce86af 0x1d6457187a71a3a 0xd5c04487a90f5a 0x7640f084150e26))) (q (q (w 0xd3416d83250352 0xd362488018864b 0x621abc5eb0031 0x16b42ee435d8a56) (w 0xc06180801886bf 0xc0a1bac5c70031 0x123400c43038b5a 0xe5e2d6849686ff)) (q (w 0x17ca1cec4950031 0x16fc00c43d58b5a 0xf96507801887bf 0x278a1f5c5ad1365) (w 0x2a6400c43ed8b5a 0xfd63df801887e3 0x2f2a200c48f0031 0x16b45cf44098b5a)))) (q (q (q (w 0x10b65e880188853 0x62218cc7f0031 0x16b4501447399a6 0x9b62d6826c88f7) (w 0x302223fc5ad1a39 0x25c400c448d8b5a 0x12462d68d58891f 0x6224ac5ad1679)) (q (w 0x16b407744978aba 0x128e4e6801881df 0x62255c5ad0955 0x235400c44f19352) (w 0x140e2d6860889fb 0x621f7c3ef0031 0x17400c450d8a32 0x3362d680cc80bb))) (q (q (w 0x620aec5ad02b9 0x16b410040318062 0x56e2d6815a8403 0xc9200ccad10031) (w 0x9ec46943258b5a 0x1466450880084f7 0x1c04f82711639 0x14ae496819c813f)) (q (w 0x68229ec45b14b9 0x144c274454997ca 0x2c3c0be454f8ffa 0x1fcc18789030aa7) (w 0xcd451f8afa8abb 0x17b43ff808f0aae 0xfec40087f70aba 0x24ec28984b309de)))))) (q (q (q (q (q (w 0x141c28f86dd1136 0x23e3fe880509aa 0x1d7c3f987790e81 0x6a40e081c7038a) (w 0x23e3bd854f011e 0x23c30c830907d9 0xc2401584e88613 0x12cc28c402b8ffa)) (q (w 0xc7c2c683a70546 0x186c2e583ed0b06 0x201426a87fd0c32 0x169c25988008613) (w 0x13543fe84eb0ebe 0x1fda18fc7f3100a 0x155c35a845b1316 0xefc3f388010562))) (q (q (w 0x1fcc0e3831f0776 0x17b43ff83eb0612 0xac0be85e3100a 0x1dec26a87fd011e) (w 0x33c21d402b8876 0xac589408f8056 0xc2430584b28613 0x114c28387fd1002)) (q (w 0x2122184c4d50a46 0x8c3fb831f9226 0x141c26a87fd0612 0xe4c2ac85848613) (w 0xefe1cf859d0b36 0x116c1df82b10aa5 0x2c4c42488010fee 0x1ff43fa88050fca)))) (q (q (q (w 0xefe06787f30a12 0x8ac0388b730ffd 0xac40be826f053a 0x8ae22d89fd0546) (w 0x8ac4008a2b0965 0x2a7427c831f0fee 0x33c3f983bf15be 0x1cd4307896f0fe2)) (q (w 0x1b9436d86df0d4e 0xac00b87fd0612 0x24ba115c77b0a0e 0x1d045d68943144a) (w 0x7040e287970ebe 0x1dec11581a90362 0x254c206815a8457 0x75403887f70e82))) (q (q (w 0x28b40d081a71092 0x10ec3fe849117ca 0x1dec04787f3038e 0x154a0adc02b0456) (w 0x1fec2598801020a 0x10ec3fe87f50f66 0x1fdc115808f0fe6 0xc263fe8a2d1092)) (q (w 0x2a8423e840d0a09 0x13dc2f087ff0092 0x1cd4184879702b6 0x200428f86db0d9a) (w 0x28b442487f70966 0x1dec04787f3038e 0x135401580170456 0x704611402b8ffa))))) (q (q (q (q (w 0x2bf41d4408f8ebe 0x7143a0415b9a4a 0x1e5c04781a902b6 0x308c0e387f30362) (w 0x34c0318be4811f 0x2a7457e40d3833e 0x6a465987f30752 0x1014497422b811e)) (q (w 0x68c060808d0126 0x2342a440c181a6 0x322427c40c18182 0x8ac06080451772) (w 0x1e5a060c08f0352 0x71c0d887f302b6 0x3060d480c10ef6 0x74c60e40d388e2))) (q (q (w 0x1fca0adcc391916 0x1d7c047815b0396 0x1d7c2e280d30182 0x7600e80c18182) (w 0x7243af891115f9 0x1d0404781a91872 0x1fca00ec01d0182 0x3043a0801d039a)) (q (w 0x76060874114d2 0x23e2c982c30c2d 0x81c1068cf7138d 0x24ec2c98ac9041e) (w 0x164c30d808f041e 0xfac2c5803a811f 0x23c2b985e1011e 0x20ac0e3878e8183)))) (q (q (q (w 0x56e329882a81a7 0x72640381c70ef9 0x1e1a106c2cb0941 0x18ea107c7a50362) (w 0xb6c07483c3008e 0x34037850f0457 0x164421985a88613 0xc2468b431f85b6)) (q (w 0x30422b831f041e 0x5a2184c51704ba 0x3a1dfc981007a 0xe941f6c35b06c2) (w 0x12e41df86d907f7 0x11c06b43bf8962 0xefc07483c30456 0xb6c10783091a2e))) (q (q (w 0x3040d48457063e 0x6c438640d784ba 0x33640168436877f 0x1bc1df803d0456) (w 0x30406b8d1707f6 0x115c10782db063e 0x35e18481a904ba 0x35a107c1bb0025)) (q (w 0x294c5ce40d78a2e 0x313437d87bc8457 0x72c61943099696 0xefe28b831f85f2) (w 0x33c1fdc60f0ef9 0x2d2c38644058382 0x6a451284050df6 0x7041df85171a2e)))))))) (q (q (q (q (q (q (q (w 0x3240678d14880b 0x145c63a83bf080a 0x34a40e28aba877f 0x10ce44e8124880b) (w 0x11c63be81c50e85 0xd941ad84290809 0xefc092843306c2 0x1de40d883fa86cb)) (q (w 0x9743bc847f0352 0xd961b283bf0352 0xfee41281c70f11 0x241c206801f0955) (w 0x1c4018838504b6 0x2e943ee85951416 0x2524049874508be 0xc45e687bc8063))) (q (q (w 0x334424e88f88063 0x24f2202c6cd08b6 0x24f425444338076 0x121c5f380fd0db6) (w 0x1b2c20883b70846 0x110c56780530d7a 0x743fa87b310e6 0xede22d80f9002e)) (q (w 0x1cd436d84330045 0xede07c801d076e 0x1f62219c49b11f1 0xb6c16687f308d6) (w 0x117401087410546 0x3f449e848108a6 0xedc40080b90ffe 0x1fc400e87f50f66)))) (q (q (q (w 0xb6e07c8017022a 0xf2c1dbc0b90ffd 0xb6e07c801705b6 0xa0c122830d0729) (w 0x283446d8c93084e 0x25bc37286a708b6 0x1252122c0230dbe 0x33c1c186190a72)) (q (w 0x20043ec82450fe6 0x1fdc28b84b3161e 0x135421d860f1092 0x1ff400e87b30ff6) (w 0x2c420bbc02b02ee 0xeec01587fd082e 0x3b4181402b82ee 0x5de1c1818b0632))) (q (q (w 0x91600981cd0f79 0xc660eb89430b85 0x3cc01680a1070d 0x13044938600872b) (w 0x524016836a8777 0x3ce26780b501e6 0x1d82107c20f0db1 0x16021b5c799036e)) (q (w 0x292222fc1f703f6 0x8c2235c18702aa 0x11aa079c0f3072a 0x106c282439583ba) (w 0x7740c3446b81e6 0x55c4a284eb00ce 0x105400381430292 0x50c0ac8a4880cf))))) (q (q (q (q (w 0xfb20abc415000e 0x7740ab8169143e 0x19c20a80070286 0x1945ab4157928a) (w 0xd34320406583ba 0x16e02d839482b3 0x102a0b4c1850a01 0x63428d8477169e)) (q (w 0x2bd40a9805b02d2 0xe94080800f04aa 0x1944a281dd02aa 0x55c033846b0292) (w 0x16e20a80070286 0x16c524888707d9 0x1054003814303ba 0x25141e1405b928a))) (q (q (w 0x19e4a284ea80cb 0x27aa080c9451275 0x25140084143928a 0x3e4a2800e8023) (w 0x2ad2005c9450015 0x251443c4149928a 0x55e4a2851a82a7 0x27720b4c9450fa5)) (q (w 0x25145cd4185928a 0x9564a28c42830f 0x4fa1cac9451169 0x251448a413f928a) (w 0xe3e4a2838e8787 0x10ba074c94501d1 0x251461d442f928a 0x121e4a28d7c88d7)))) (q (q (q (w 0x33da15bc945056d 0x25140af44a9928a 0x12c64a288ca82bf 0xdb2233c94508cd) (w 0x25142a2436d928a 0x12e64a287ea8967 0xcca267c9451301 0x25141b74333928a)) (q (w 0xcc64a2833086df 0x1c7226ac9451091 0x251425044e9928a 0x8364a2820c8943) (w 0xfb2275c94514b5 0x44415043ed928a 0x147c1c588be8543 0x8aa27bc4db0a46))) (q (q (w 0x8ae0ee8a45182e 0x144e417811d1a89 0xe8428cc2a30941 0x183c05c451b867e) (w 0x146c0e387808a8b 0x12fc36a86a708f6 0x178441b83b3075e 0x17b4067881b105e)) (q (w 0x136c2a288090172 0x17b441785e1106e 0x15160d488fa88f7 0xa8c16583a11035) (w 0x180422985550b56 0x1a9c36d871b0a46 0x136c25f86d50d9a 0x20dc2a283b3075e)))))) (q (q (q (q (q (w 0x92c340454581fa 0x1d1a2a4c3b3075e 0x1524118809d0376 0x151641785450f3a) (w 0x114c2aa88b10e8d 0x111421f854100f2 0x351436886c3118a 0xed41d883af023a)) (q (w 0x152623d8831105e 0x231421f84ed0a81 0xec41d786d10d86 0x3f441b44ed876a) (w 0xecc27684bf09b6 0x20bc2a2882d075e 0x20da2a2c47b1062 0x3e42a2454f8076))) (q (q (w 0x20222acc60f0a8b 0x15141f585590452 0xfac114454588f6 0x157630788088ab3) (w 0xde4148c5190521 0xb9449883811012 0x151c37c86910652 0x1f7c10f83af076a)) (q (w 0xca623d88310a8a 0x24c4194825b0521 0x1f7c10f85470df2 0x20c41da83af0a8a) (w 0xabc3a3429188f6 0x161c1d38a871036 0x3e441743298546 0x1e7410886810ab2)))) (q (q (q (w 0x2fc4a08071013a 0xc8c1d983af0ae2 0x20da05fc26f08f6 0xb2c40d833f054e) (w 0x117421f40bf817e 0xb3437b87470d8a 0xebc2aa8b2f0a82 0x20c419183b50762)) (q (w 0x3e2108c26f08f6 0x151c1938d450ab2 0x114c21f86c11422 0xebc276821111e2) (w 0x20c414883b50762 0x2a3c3b2421188f6 0xcd419f83431036 0x7545568d4484df))) (q (q (w 0xa3440d43278eea 0x1d1c1938765067a 0x320c038807b0f3a 0x1b1419a83b1088a) (w 0x87c2a386f70da6 0x20c41d783b50fbe 0x238434d428d88f6 0x206c3b281d71286)) (q (w 0xa9c41b833f0686 0xa52193c82d0a22 0x9bc3a380770652 0x24c419a82a7106e) (w 0x20b4193879d0df2 0xed410f8547051a 0x11ec41887df075e 0x7140f140778522))))) (q (q (q (q (w 0x206c3b28a490f02 0x1d1c41b833f0686 0x1dc229846f054e 0x20b437b8901066a) (w 0xed410f8547051a 0x11ec41887df075e 0x2fc41640778522 0x1de14880770422)) (q (w 0xcfc40d82cb0041 0x119c14882a7106e 0xcfc2a740bf905a 0x15240bf879c83c7) (w 0x20dc1a180f90eca 0x78c40d803b0c1e 0x20241488335017e 0x32843a340bf80ee))) (q (q (w 0x10fc222845300f6 0xf020bfc3b1075e 0x106409f8211958e 0xfc40bf882d08ce) (w 0x183c01d881b0b0e 0x151c37b86c503c6 0x202405f87df043e 0xed41d7829100ee)) (q (w 0x20da03bc47b1062 0x3f441880bf950a 0x4fe1da83af0172 0x5fe1da83af1361) (w 0x23140bf85ed1061 0x1a7436685130d46 0x20b20f1c1bd0742 0xa4c43980710462)))) (q (q (q (w 0xe8434e88a70e6a 0xe1459f825b0352 0x9be15883b1075e 0xac413781e30f39) (w 0x20dc19f80771066 0x1c40ed882c83c7 0x47434080650e96 0x22bc2f1882f145a)) (q (w 0xecc1d883af037a 0x9be40d879d0fbe 0x24c40908c290529 0x20c410f817f0df2) (w 0xac40f1826f0bc2 0x1f7c03b88331036 0x1bdc36288728243 0x9be361887283c7))) (q (q (w 0xa361d883af10e5 0x1a6c03883e11375 0x106412d8af1052e 0x1be4498836d16b2) (w 0xfac4188a85043e 0x178c07c8359106e 0x20cc1da83af019e 0xa4609087df00ee)) (q (w 0x20c43608a1102fd 0x1dc4198359051a 0x1f7c0908291105a 0xa3630780f88243) (w 0x1572148c1211012 0xebc17643278242 0xca641782ed8766 0x20dc194826f0da1))))))) (q (q (q (q (q (q (w 0xec41d782910076 0x9be09080771066 0x20c4148c35d06dd 0x4843ef832702fe) (w 0x1b44462826f105a 0x486090803a8653 0xd3420c81db0309 0x1c1c4e187470136)) (q (w 0x2e4418817f1102 0x48441b82ed105e 0x20cc3ef83270652 0x486137882d00ee) (w 0xc9c19480f90a25 0x2fa090c1210f3a 0x1a2436888c501fa 0xed41d7894f0212))) (q (q (w 0x20bc03b88331062 0x4fa05fc12101f2 0x1e7428986d1118a 0x1dc41980f9017e) (w 0x48420c84b4817f 0x2fe05f83eb0aba 0xec41b81e31509 0x20c41da83b1075e)) (q (w 0x2fc41680771066 0x2fe587812080ef 0x2fc404407780ee 0x1de03b80b90c1e) (w 0x2fe03b83570fe9 0x48603b85f10fe9 0x4fe03b80b50fe9 0x1b0c0e884f50889)))) (q (q (q (w 0x12fc22e86d10e8e 0xecc1d883af126a 0x4fc4168121105e 0x13741118764827f) (w 0x20bc03b87f5027e 0x2b1441941218242 0x2d4283882d0a7a 0x12fc36686db0a3e)) (q (w 0x71c1d983b1075e 0x1dc3fa84151036 0x5fe2f28836827f 0x1dc3fa813f09b6) (w 0x4fc2f8882e827f 0x1dc3fa81210f02 0x20bc17688368243 0x1dc3fa85f10bca))) (q (q (w 0x20cc378817e827f 0xebc3c282290b06 0x1fd405a882d076a 0x2fc307880900ee) (w 0x1b04367813e82ff 0x20b40bf87df1906 0x1e741d883af016a 0xfac03b87f50242)) (q (w 0x1fd42f780bf1062 0x16c43d7407780ee 0x165409940bf879a 0x2fa090c03b0a7e) (w 0x68a05fc45b0aae 0x6f40e6847f178a 0x201c24680bf0352 0x97c01d894b0c1e))))) (q (q (q (q (w 0x17c420a86690012 0x16a2090cb0f0242 0x2c3c40a413f81d2 0xe8c05a860f0242) (w 0x6d419e89208243 0x147c2d9868682ff 0x4340db81b59152 0x32a438141c78686)) (q (w 0x24c0d341e390de 0x259a137c13d0453 0x1d0c1668bc3049e 0x23cc20c866900f2) (w 0x183c2c385ed0a5a 0x134a127c03b00e2 0x186c080815307f2 0x1ee4126849301aa))) (q (q (w 0x183c1628bdd053e 0x28b42818bb700de 0x2cb4269424d8a5a 0x1d841518067053e) (w 0x13ec1b28ae315f6 0x1d0c126861b0a0e 0x15ec20c866900f2 0x10ec516850300e2)) (q (w 0xe8c2ab852d0be2 0x216401d894b0bda 0x183c5b68799049e 0x141c1b28a7c849b) (w 0x260c33482ed8a02 0xa7414f8577046e 0x252c1d185570a06 0x173a14fc5830076)))) (q (q (q (w 0x33d42a687110d4e 0xa7c15182c917d2 0x1df401d894b0f32 0x160c1d1860f0a06) (w 0x11442658142853f 0x15dc17641438832 0x1d0c14f82c5053a 0x160c0a1866900f2)) (q (w 0x17b41d18557049a 0xec4a580710be2 0x1e6412788590a06 0xfaa126c60f16da) (w 0x342420c836f1426 0x93e038860f02fa 0x186a126cb6d049a 0x355a14ec24d0cc2))) (q (q (w 0x25fc11a8249074e 0x2c3c0be8b710072 0xc9468f424980e2 0xa2c06a81e505aa) (w 0x796037807116e2 0x8de4688321046d 0x101c12481e502fa 0x1c4269806702a6)) (q (w 0x4042f8841916da 0xa7428b806f09f6 0x9342f683eb176a 0x1da46314249882e) (w 0x5944b18382853f 0xa2c06a81e105be 0x8dc0be8b7103ca 0xffc1fc83fd11e2)))))) (q (q (q (q (q (w 0x1bc12484c907b6 0xa7428b81010a1e 0x17b41f585f1176a 0x105c1268b6d00e2) (w 0x8cc1f5406f8832 0x3564688b51096a 0x8d410483030705 0x1bc4ef80d50be2)) (q (w 0x7962f68071049a 0x8ce26583db0309 0xfc03284890309 0xfac55582330072) (w 0x260c5b881e50bda 0x277c06a817d16da 0x117c038824d00de 0x117a037c06f13be))) (q (q (w 0x23444d740d593be 0x1c436c81f50f86 0x1bc06a84191616 0x35409b84cc81ab) (w 0x139c0e340d580de 0x1e6468a8507038f 0x4dc09384ff0876 0x252c3dc84930272)) (q (w 0x35409cc60f0076 0x15dc4f840d580de 0xe0a0f2c06f070a 0xef42f1861714ea) (w 0xbbc0d541e583ca 0x6ae03b8c490c56 0x6ac03b8b23038d 0x28b403f806507ce)))) (q (q (q (w 0x3454334877d077a 0x203c281843b0f32 0x79401d894b0f6e 0x4f401a81311376) (w 0x1bc06a80150282 0x92037c0710c1e 0x1bc20f824f04e2 0xd0c69081b4804b)) (q (w 0x345428383bf0876 0x4b456d88e70212 0xec4a5802516da 0x1afc03780710c1e) (w 0x122c07f402580de 0x3561038a4a80df 0x7f207fc6871461 0x187a096c1cd0fb6))) (q (q (w 0x20603b80870102 0x112a0a0c1d1033d 0x336c3e441ab8212 0x3fa0dac1ed03e6) (w 0x3fe400876f04ca 0x90a0bfc10d02fd 0x209a0f2c2a50626 0x6c43d441f58842)) (q (w 0x91c42041fd8f16 0x8ce1ce8640840f 0x1e2c0fe884714a1 0xe7427f85070466) (w 0x1ea408e886b102a 0x1dba0fec0f9109a 0x2e143eb80711632 0x103450380b915d2))))) (q (q (q (q (w 0x3e4426839d0a0a 0x214436d86cd0e6a 0x21341ce84ff0a0e 0x200407c81fd10d6) (w 0x190469a42338076 0x6a40fe839d1286 0x200401d83230466 0x28ec25141fd86ae)) (q (w 0x14140fe80090602 0x17fa0fec00d073a 0x21640fe4233911a 0x14141138384846f) (w 0x28ba113c23701ea 0x216211bc2310b1e 0x90e50381fd143a 0x23743b7833d01fd))) (q (q (w 0x29644b686050ea2 0xd7c0678517104e 0x9a428384b70482 0x90c42081fd09fe) (w 0x2d1407682e51002 0x89c07a8009001a 0x1034426817d05ea 0x240068c6b0a0a)) (q (w 0x29d2076c38501ea 0x3fe29c84b70bc6 0x89c07f8b0f01d9 0x3b60fe88590706) (w 0xa8207fc1d11961 0x220c56a41fd843e 0x1dc0024227879e 0x90603b8628800b)))) (q (q (q (w 0x1ab2124c0770c55 0x1dc1dc424d80ee 0xa2e03b87c6849f 0x187a14ec0770d61) (w 0x1dc31142c580ee 0xb9603b8a9e85bf 0x862176c0770621 0x1dc624421980ee)) (q (w 0x38e03b80e285df 0x2642180c0770e15 0x1dc2c2431180ee 0xc8603b8b228627) (w 0x1aaa0bac07702e9 0x1dc082432580ee 0xc9e03b8480820b 0x230a027c077009d))) (q (q (w 0x1dc13f432980ee 0x1ce03b807284ff 0x1b2000c0770001 0x1dc17b406d80ee) (w 0x1de03b840485ef 0x1c1219ec0ed0e09 0x3402d40a38146 0x1ce298807280b7)) (q (w 0xd7608e8c7114fd 0xf942f683eb06d9 0xdd41b6435f8836 0xd7c00684ab0a0a) (w 0x114c485435f8836 0x61211bc23715aa 0xd3427f437586fe 0xcfc2da85fe869b))))))))) (q (q (q (q (q (q (q (q (w 0xebe59d8a788703 0x147a04ac095163d 0x1b3448084c115b2 0x1b21d8c69d0d4a) (w 0x54406d84c30036 0x1a3c32486330da6 0x4a00dc10d152e 0xd0c3b34013862e)) (q (w 0xb14312406d908a 0x264055874881b7 0x24dc5298d2882a3 0x48c6964317982e) (w 0x50609181408767 0x58a144c5370511 0x136c45943b588b6 0x1dbc57482d28773))) (q (q (w 0x9c61388a188783 0x8c18683f30abd 0x1a7436d839f0742 0xd0c0868a5e87c3) (w 0x3484511876087cf 0xaf45bc43f99032 0x1fbc11542bf857e 0xeac16482bf08ae)) (q (w 0xc72115c1a914a6 0x1e6215fc131007a 0x5dc28143fd99f2 0x345c0d483bf02ef) (w 0x13c42ec4405882a 0x101468b81a90a2e 0x1bec5a5855a880b 0x74c2ec440798ea)))) (q (q (q (w 0x6a41df81d39872 0x101420380f9080a 0x303a1dfc1c10352 0x345c1d48d311a72) (w 0x34945488d2a880b 0x2b92203c1a9168e 0x245c69c8395070a 0x6a41df8b47080e)) (q (w 0x4a073c3bf01ce 0x2d2c53680b100b2 0x10140d480e718ea 0x3240d481b7077e) (w 0x1660d483aa8027 0x2bd41ca83850a05 0x4c07c8c171a72 0x2aec0d88b9c8193))) (q (q (w 0x6a40648af51652 0x15941f540c98026 0xd6c44e40e780c2 0x4a064c0130192) (w 0xd6e0648457182e 0x4c093805b041d 0x62a02dc0c908ae 0xefe06484570352)) (q (w 0x101627781311765 0xeac1078c9707d9 0x5841ff84d30926 0x13bc202805b02be) (w 0x4c0d481570a2a 0x16e1df80c908ae 0xb4460681bb1a51 0x3c107415f85ae))))) (q (q (q (q (w 0xe941b0800f8016 0xd6c0af81a90182 0x115c009805b01f6 0xb84674405b8192) (w 0x6a41d483ab06c2 0x32422b822b00b6 0x4e00983d10026 0x24c00989790249)) (q (w 0x7343a7405b827a 0x16c0d240c9904a 0x51202dc13d0352 0x16c00981a90df6) (w 0x102c2f1825680b7 0x17c41ed82bf02ce 0x4c40ab803d09de 0x6a44b4825d16f2))) (q (q (w 0x6320abc05b0026 0x55c0d4806700d6 0x16c4b48b7904ba 0xf6c4c341578026) (w 0x1ac03480650016 0x9442f8836882bf 0x40c0af80d90bc6 0x55c15f816102ce)) (q (w 0x9745bc8131007a 0x16c00981a912d2 0x16c0098b7881b3 0x55c01e896882af) (w 0x19f20abc05b0026 0x7c10f82b1004a 0x155c1288bdd02fa 0x178c00e8a5506d2)))) (q (q (q (w 0xafc22985f101f2 0x4c42f6873f02ce 0x2de44b481570352 0x57e06c801300b6) (w 0x7d20b3c4350c35 0x58408180e902be 0x25a40ab81a90262 0x4c02d8b7904ba)) (q (w 0x54c0b3410381b2 0x25a408180d900ce 0x113202dc01300b6 0x312c0be40d98962) (w 0x1df40d787988207 0x54e166817c8263 0x3e4281860f0391 0x4c467a41578026))) (q (q (w 0x21d2098c5030c1e 0x6a403484031792 0x9744b4815700b6 0x55a034c01316f2) (w 0x57e0ab8273070a 0x11455c8251085d 0x3ec6b981890022 0x6a40af8875024e)) (q (w 0x2de412e896900b6 0x1ba0afc0690026 0x114032801105ea 0x13ac09380fb0d06) (w 0x18c035887500ce 0x9745bc806902be 0x16c00981a912d2 0x23dc18f404582ae)))))) (q (q (q (q (q (w 0x16e02280130352 0xbe40a281cb0611 0x4c022805b12f6 0x3e406740138352) (w 0x174446486da808b 0xbdc51b405b9462 0x71c1a1801b07ce 0x11fc3db880f0176)) (q (w 0x6e30786690876 0x291a031c4530f25 0xe042604069864e 0x1ae44d89090d9e) (w 0x1be20a82bd01a9 0x2ee0f781ed052d 0x2fd2007c011001d 0xb3409f401184fa))) (q (q (w 0x47416d87f681ab 0x2f9c4288844824f 0x11741dc8cfa82af 0x5866b38ad482bf) (w 0x59e10982490ddd 0x97a0c4c4e30539 0x6be08e818d81f2 0x2074422851b0fed)) (q (w 0xaec23288e4838f 0x8ae2f68c5c841f 0x94622d83e10b39 0x1d8a051c0a90145) (w 0x11745aa425785a6 0x9f62c3866918b2 0x9f215ec1011589 0x1fc428d86a51202)))) (q (q (q (w 0x9f630785ef1032 0x161c15ec3150579 0x1d7213ec27d057f 0x116c35280011202) (w 0x1b940428cba8003 0x5ac5f38301058a 0xc82162c17b02da 0xb6e3978a6309ca)) (q (w 0x293c20784e50311 0xb6c180807f0e62 0xae415a8625058a 0xf3c1d083930722) (w 0x140c3be800100ff 0x203c2f787f10a9a 0x202c22d88190f6e 0x9420c4c27d102a))) (q (q (w 0x183c0c442518e0e 0x10343638b828313 0x3424158805f064a 0x116c3db880f0322) (w 0x6260c480b884fb 0x40458642b5816a 0xb1608e806a8573 0x1dec67e86730201)) (q (w 0x196c16287f10a2e 0x136c42886e50dba 0x140428385ed04be 0x62415a894b0832) (w 0x62605c8cf50172 0x6260c481910261 0xad61ec846d0891 0x21aa0c4c1890171))))) (q (q (q (q (w 0x29920abc85102ae 0x66a162c5310a66 0x167c3e641198232 0x117459241ed83da) (w 0x17c43a18c5d00f2 0x1fc407b822f012a 0x1034307880b1032 0xfac2c3826d0af6)) (q (w 0x1e429a40958312 0x1cd425082cd0e86 0x202c40c851b0d3a 0x15ec206826d012a) (w 0x183c0c483eb0b0e 0x6241f589ac80f3 0x80c280407980f2 0x9f40be409582de))) (q (q (w 0x205440583eb0242 0x1fc42a6807e81ef 0x140c3be800101ee 0x203c4a5880b08b6) (w 0x62403c88150f6e 0x3de15d812c80ff 0x143c25c809d0e86 0x2d4280854d0a0e)) (q (w 0x1fc1b784190af6 0x62403c83eb102a 0x97c1aa89e880f3 0x26ec4c18185078a) (w 0x90c051870503b6 0x1e203fc41906be 0xa0c07840798c1e 0xd2c1cc8be90b3a)))) (q (q (q (w 0x33d2051c557068e 0x3c61ab807980f2 0x116c4aa8195148d 0xec428d412189b6) (w 0x97c40c811d09b6 0x19043be412d8fe2 0xeec392847d009e 0x155c08e84db19ae)) (q (w 0x1fc42a6812d102a 0x204c07c825f01e2 0x13e03c81891032 0x2dec3c583cb0241) (w 0x2792096c19112d6 0x656242877b035e 0x131436886c31541 0x106408e88450796))) (q (q (w 0x1034433886b100a 0x8be60d875c8407 0x1b3435386db079e 0x106426d83630daa) (w 0xd3423e825f0406 0x145c3208cc50a02 0xdec1bb80f1032a 0x6240c8804f02de)) (q (w 0xaec318404f80f2 0x161c108419588ca 0x84616684a08407 0x1e3a121c2c108d1) (w 0x9f6283851704fe 0x66407c825f0e2e 0x1f5442f8079009e 0x201440c818910ce))))))) (q (q (q (q (q (q (w 0x3540be427f81e2 0x9fc04480eb01ab 0x10f403c858707e2 0x49c12387fe81d7) (w 0x1954367843d0a36 0x194434e80f904be 0x63213fc18900f2 0x65c21e8079024e)) (q (w 0x3c402780eb04fe 0x119c1018a2e81d7 0x2fea0e3c189038e 0x3e412f812708ce) (w 0x65c0cc807104ff 0x3ac0e3869d0ca2 0x3ae078804f00f2 0x55c1e3845b0479))) (q (q (w 0xf2c1ae89250932 0x217c433886b100a 0x10f407580f10312 0x194436d86570d86) (w 0x218a0e3c04f032e 0xa0e26d82470046 0x194436786db038e 0x97c09381970caa)) (q (w 0x13c0c4843d01f2 0x3ae075807901e2 0x71e3ea885f04f9 0x2c3213ec071189d) (w 0x3e412f8a7f038e 0x71e40c8805108a 0x202c3f081270485 0x2c32121c0790fee)))) (q (q (q (w 0x92c0cc42c190aa 0x92e16086e50cb6 0x71c07c825f0486 0x1e4078804f01d6) (w 0x119c56383ae809f 0x106407c85870572 0xe74054871881d7 0x2a61af8a070462)) (q (w 0x201c0b78cc50efd 0x1b3c123818c838f 0x3c413f81970caa 0x624412882b038e) (w 0x13c40e807900ba 0x97c17e812081e3 0x5bc3bf8159103a 0x1e407c4121900e))) (q (q (w 0x136c1938a6282b3 0x71c0ac825e838f 0x3c441381bf0242 0x20ac3dd8079103a) (w 0x3c60278189104a 0x3c4090c05d0461 0x2bfa027c04f00f2 0x11341e28a85013a)) (q (w 0xfc407440798892 0x13a04ec5870cce 0x2745d140e9837a 0x3c628b8c4109e2) (w 0x1c1c38480771661 0x160c674415989b6 0x6fc2ab81590b2e 0x207409880f1104e))))) (q (q (q (q (w 0x624412825d0f76 0x3a4415819116f2 0x90e0278013184e 0x64412181310241) (w 0xc92027c0e9009e 0x202a05dc9310176 0x21408c40e9840a 0x110c1e4824c810b)) (q (w 0x195c20886c30d76 0x11aa08cc19b13ce 0x13a090c6ed1146 0xa1c25042058076) (w 0x82121c9c700c2 0x26f2126c587071e 0x327a13fc5871556 0x17b412f428783c2))) (q (q (w 0xa1c62c42cd823a 0x31740af801b1a2a 0x64420a85ed04be 0xafc62c401b9032) (w 0x2aca0afc0e908ba 0x148422082878a0e 0x194436186db02be 0x5f439e8d090cae)) (q (w 0x644166860f0036 0xc5a00dc0b90cd2 0x6a0eec73703ba 0x2e420a843b0076) (w 0x97c24680748037 0xec00d82cd0bda 0x6e05c84150876 0x1d620c84db0895)))) (q (q (q (w 0xff215fc7b11089 0x6c30781910a06 0xb3628b83648037 0x294c00782c9030d) (w 0x3e0d48937182e 0x64c1bd837d131d 0xb260098c27023a 0x14ac0ce83790c99)) (q (w 0x6e00d80b8833b 0xb6e15682a90621 0x3182170ca5318f1 0x12b430c42f794a6) (w 0x1dcc28b8641182e 0x11f41e643098f1e 0xc24422864109ba 0xc2605488670f1e))) (q (q (w 0x1904188c3df0c31 0x1d409683178a2e 0x97c01d801b0612 0x4b418b8b7c825b) (w 0x64407c825f023a 0x1dea096c16f0c1e 0x10540b7812d062e 0x127c172412d8c1e)) (q (w 0xf2c1e38023159a 0x217c422815708b6 0x145c18888c682df 0x219c054816e8613) (w 0xbb2054c25f0036 0x118c41f849b0aae 0xa0c4288a3308c2 0x2a426d80750eba)))))) (q (q (q (q (q (w 0x2a600d825f0076 0x218c435807f040d 0x1b3c36186db0152 0x195432b86511136) (w 0x3e412f811d14fe 0x71a03fc03b0036 0x97c12587f71836 0x1ffc3d980f9100a)) (q (w 0x183c01d812d00fe 0x234a03fc01b082a 0x7cc0b340a985b6 0x1b3c36d8282825b) (w 0x19543288867107e 0x1bd20b3cad50386 0x2114096832f0aae 0x20c565883f18c6))) (q (q (w 0x4b60c881670112 0x4b420c80750129 0xdec01d80f904be 0x5cc0b8837d035e) (w 0x183c0d740958c1e 0x20fc41d80a8825b 0x20c03e8acb06f2 0x20e0ce832f0112)) (q (w 0x20c63e828318c5 0x195436789090322 0x194436d86570cf2 0x9f40ce4083832e) (w 0x149c4338c7d0a8e 0x97c041836f00ea 0x284401d817d051a 0x25409681970caa)))) (q (q (q (w 0x6c03f817d082a 0x12c423683748107 0xb0436d888100f2 0x353203cc35f0832) (w 0x1d0403c87f7024e 0x155c12f893d1816 0x1ffc400880501f2 0x5f4307803b0106)) (q (w 0x1fe00d841500fe 0x327a041c1dd08ad 0x6ec0c880830352 0x25603f8083836e) (w 0x3224054caf518f1 0x1aa44b585171772 0x5f416481c31782 0x6c0c881bb012a))) (q (q (w 0x4c613811d0352 0x1fc0c98415003a 0x19204ac37d06f6 0x16340388b7103b6) (w 0x2f04674819d0a1a 0x47400d819108ae 0x105400e8013184e 0x183c041817d012a)) (q (w 0x2a2093c07f0376 0x1e2428b84f1153a 0x2a600d81910d52 0x2a7457a800b0f85) (w 0x145c2008adb09e2 0x22411887670f06 0x2a410f819d00e2 0x4740d881b7024e))))) (q (q (q (q (w 0x105400e8013184e 0x183c041817d012a 0x29dc1ea407f80fe 0x141c11b4095882a) (w 0x83403f40a988fa 0xb4400c8536824f 0x161c12184a105ae 0x1fe03f81270c1e)) (q (w 0x49e1b5800f07f9 0x1ee426a83d7174d 0x14041128a570202 0x4b61f5841d0832) (w 0x42408e825f01f2 0x1fc20a87f10036 0x4b4112813882cf 0xfac20e807504be))) (q (q (w 0x632096c03b1032 0x59c096813980ea 0x6c03f803b1032 0x82423b872a825b) (w 0x19c444a810703c2 0x1943dc8043099e 0x131c24984890996 0x9413383b51556)) (q (w 0x1d8403783eb0a06 0x2054096880b15c6 0x6c409803b1032 0x1fc408e825f0212) (w 0x1fc218841500fe 0x10344b786e28087 0x940cd89e70cae 0x202c20a83eb07aa)))) (q (q (q (w 0x6c4098557025a 0x41e03f803b1032 0x3e412f8c5d1825 0x202c0748043020e) (w 0x6c4098815025a 0x2252021c07f0076 0x88403281e1008e 0x19f403384930912)) (q (w 0x202c0748a2d076a 0xfac281802506de 0xec40c88150aae 0x204c021817d043e) (w 0x47412f81090036 0x10543f8810d0ec2 0x41e03f843100fe 0x4e40b3c3eb06dd))) (q (q (w 0x46209cc03b1032 0x279c24f842300ae 0x34246408d4d0cea 0x41c09c880b01d2) (w 0x87c40a880f0322 0x10543f8804302fa 0x10e00d807f1026 0x41e03f8191024d)) (q (w 0x1b4c260847d140d 0xdbc29385430dee 0x155c083817d043e 0x206400d8813102a) (w 0x309c08e803b18ba 0x10c20a87f10026 0x20c0be410780fe 0xf2c36886c31ab6)))))))) (q (q (q (q (q (q (w 0x41c40580e9048e 0xec40c801b1026 0x1fc40098c27023a 0x10e03f8043082a) (w 0x1fc20a81af0fe1 0x4e400d812d02ce 0x20e03f801b025a 0xb2c13f8af512cd)) (q (w 0xec1f5858704da 0x4343b08431020f 0x10c20a87f10036 0x2c9208cc07f0106) (w 0x94206802108a6 0x2544798d210596 0xec1f5810704da 0x83402140959016))) (q (q (w 0x98400182f0820f 0x2424336867f065e 0xce41a086550c4a 0x248439e867504ee) (w 0x5f410f8d091936 0x202c08c8095020e 0x1edc40781910106 0x10543f8801b1026)) (q (w 0x10c03f803b1032 0x39418386268007 0x86c197832d04ee 0x1a4414b8295107a) (w 0x91c36a89310cb6 0x87c2a8880b1a12 0x4743a1850302fa 0x6ec1fe836b001e)))) (q (q (q (w 0x6440018013184e 0x6c40987b7101e 0xec40c84150fe2 0x2712001c04300fe) (w 0x20fc422806d057e 0xb8c3a1400f9082 0x18e200dc8131016 0x5f2021c08b05be)) (q (w 0x12f40d0407f91f6 0x29c26889ba8107 0x20c0fd88e1136a 0x105403f828f06de) (w 0xa8c1d5408386be 0x1ea403c84db0b6e 0x3e43d380eb04be 0xc3d6847f1822))) (q (q (w 0x28ba045c0830076 0x119c15c8587158e 0x29dc6a5826c812b 0x41e001847e81cb) (w 0x2f9c1e582c50479 0x46626c84d708b6 0x3b43828b990edd 0x6c1e8825e824f)) (q (w 0x319c5298af502fa 0x10a45718d15164e 0x183c1d188591296 0x22c083803b0cd2) (w 0x10aa00dc3eb01ca 0x2e6438c412d8132 0x1a5c18c8d148273 0x68408484c10b62))))) (q (q (q (q (w 0x32c0b141678c1e 0xcd468a83ad164e 0x16ec2d8832b0d2e 0x68408484c108fa) (w 0x1b3444d816702fa 0x1b9436d86dd0d22 0x252c246815f0046 0x41c334860f10b2)) (q (w 0x6c2f6825f0bc2 0xa6c29b40cb8116 0x32c060856501ca 0x136c034401b8036) (w 0x1e4407c825f128e 0x29c460887a70f3e 0xec3d640cb8006 0xc00d808b0196))) (q (q (w 0x57e1618bf481cb 0x186047820d00c2 0xbda047c01b01ca 0x85409640e5964e) (w 0x1d9c0368c5b1a6e 0x20fc2ab806f01ca 0x3182072c841108a 0x1d9c6928af5164e)) (q (w 0x318c6058c5b0e92 0x97c26d80e502fa 0x2104422855701f2 0x22120b3c415107e) (w 0xb8203bc4db00ee 0x37c2fd416f964e 0xd0c24e814f0656 0x12406fc1110d2e)))) (q (q (q (w 0x1dc0b7814f8eda 0x1b34440889b036a 0x1b6c36e864b0d22 0x136c20a80230dca) (w 0x43c096875082e3 0x1c140888b970066 0x5c40768863024e 0x136c20a809f00de)) (q (w 0x343c0d581a08067 0x250c1b08c390082 0x31e41e98b048083 0x53c26d8b270082) (w 0x220444d81b500ee 0x1b7432586910d9a 0x105401186e50db6 0x1a440fe404189b6))) (q (q (w 0xf043b780778daa 0x1b9c5128705175a 0x1f344318ae900d2 0xcc0be804101da) (w 0x59c07c825f09b6 0xce045801b011e 0xd4a020c09f0271 0xb8c3aa8d2515ea)) (q (w 0x2c9c4a1804102fa 0x97c1e580691806 0x1f54435845b01f2 0x59c20a803310ce) (w 0x3f4045801b011e 0x18400d80b90036 0x2894382401b8036 0xce373845b175a)))))) (q (q (q (q (w 0x10ea047c4150301 0x1a2087c4150036 0x3e412f83cb15c2 0x2e420a87ff0f66) (w 0x22c3fb8c1b021e 0x13e2045c4150036 0x18404780e7172a 0xc3cb88870b0e)) (q (w 0x6e00d808b082a 0x22e57585e31a41 0xe8c2d885ed0b91 0x1b3444d8bbf0bfe) (w 0x252c36d86dd0686 0x1d0c04588e30076 0x50a045c8150ec2 0xfac1ea836f0156))) (q (q (w 0x2ac0d68a1681cf 0x75c307808a821f 0x22e00d810703b2 0x265a087c419021d) (w 0x1d9c03681110cd6 0x16dc19a8a3e80db 0x97c28384db0a4a 0x1e9c20c80f90a02)) (q (w 0x1cec3d48c110f5a 0x6c00181e103ae 0x1e412f412d8116 0x1eb43d38ab101f2) (w 0xc20a87a91822 0x160c5ae86148273 0x5f42cb85cb0156 0x1dcc13a85570f5e)))) (w 0x50e29186df12de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,97020761645101567757778973),(1,12953534495),(2,1787947744971800582),(5,98967590600839),(7,7626800101776549234997265286414391),(8,16174719090),(9,1761313),(11,14362787926),(12,15839174770),(13,106115355639840),(14,12214255649),(15,118210385412143),(16,16174940336),(17,1585329197147611168),(18,14429347855),(21,119309226369078),(24,58035339139938382456430656),(25,594273484440366945404323504207),(29,2039994),(32,5030607089136267413620159530811512),(33,193128923104871765245213884422),(34,12953542770),(36,846820506821127387566534443087),(38,963870386419859479),(39,136352328269855),(44,12953452577),(45,2454456316059428628698244158005270),(46,105562713768000),(47,68311761801783068609339406),(48,132504104681586),(49,596758430023418982762189094944),(50,14228750536),(51,119311441690777),(52,2312449737063961341988688768548896),(53,1042382087327481035551121268758),(54,562208948899739891632966947605378868297783),(55,126456790638765),(57,4132543599405718667321),(58,932311649157906454),(59,103669853607938883508887577),(60,4198919345478535525787975625138208),(63,113810192195630),(64,14351922699557398528015),(65,932351238221332639),(66,10551893424771143294983),(69,8855306452370966634528),(71,106114617434166),(72,105562781106209),(74,1974479),(78,132502493732978),(79,1035927981598695563),(81,7464226349789276661827273373458466),(84,547233275838466643116431761422),(88,10738720903),(89,14508844018487257410486286),(90,1695927),(92,1892466),(93,1072086299564922611997035716622),(94,279798327561762288056119066655),(95,299616250293804026918689431584),(96,1974445),(100,1035933477075992609),(101,594273485657973654206194532384),(102,74962293083604824123113587),(103,14362878139),(104,34154552728566677006180377),(105,1116998271174115361),(106,1085497266796634158),(107,132505983500321),(108,954876934013198478),(109,247603725516224686323537100806),(110,83567246057496),(111,511836193113302419508598090665426566774809),(113,56831271426894235268499945912483307554),(114,337599989490908801705052376460262126501943),(115,74961887250728304887718003),(116,1080977172749492282),(117,132506587881586),(118,16107331696),(119,9187428918740993122419),(120,8892195420977853513792),(121,14161666199),(123,508957339790278673),(124,1761394),(126,2039922),(127,96217939026065),(128,1810632),(129,1085460979356147758),(130,279804675418543037526971793439),(131,106115355623539),(133,86743637538542289527496718),(135,8855369512665381855376),(140,7464798344880946989628007629053984),(144,824257699600539790),(146,105563586428961),(147,72542006257966909641064472),(149,2332724718724998253256490438705158),(150,614090802672546837609134350368),(152,864793393640661025),(153,1117024664419754118),(154,824252750724522122),(156,5030631855493503693696783887515680),(159,1085497266796888209),(160,5866771764703640297614),(161,185597556991156177682668511989232620586987515346681880),(162,105563317993505),(163,963870386017198219),(164,136905037021384),(166,1998957),(168,788217355561451536),(169,132503030603822),(171,106394622792125093753053216),(172,913636323205020597602447122466),(173,1116998270368808993),(174,950359589014364275),(175,16175095922),(176,26296202859673312393682958),(177,945799907514777614),(180,136903761952921),(183,69520355859278132961026150),(186,17530678889124769464139782),(187,990891984318341235),(188,463020706561940834398324834318),(190,1425454),(191,23878683261842329021177881),(192,100067303481398),(193,2454456314850465884070271716163606),(194,14094516424),(195,810744701695393960),(196,1117019714067316767),(199,2398324453952106733582),(202,4169432570757491458065),(217,1974389),(218,1612415116274950179),(220,14765613227),(223,1080977173152145472),(228,864793393505976353),(233,74961518252782140718817432),(237,13893181582),(239,16174719155),(241,299614436425337644823962026018),(242,19442231328228242143259605249863049250),(243,4381475898980263973644066373107848),(245,80273610948643),(246,11142914320168420458531),(248,247723820377620494),(250,1080969474289303585),(251,94018043199622),(252,113812004135062),(254,93696215596118192817561625),(255,14905419600110310195234),(256,113811534536819),(257,1117025214175772871),(258,12886425631),(261,716156462586454049),(262,16174817455),(263,15200662114418351669265),(264,16174669969),(265,23757471843),(267,39881505337842623694847602782835703855),(268,255045873156951779398740230154),(273,100615985537177),(275,299607786041985620508739362830),(276,87421241925767),(277,1117019713663868986),(279,871582330806962871306274914336),(280,1695886),(281,1400686012351053880),(282,1035927981531660455),(284,1035927981531652230),(287,932325396946477086),(288,1823976541990764550),(289,132506319274158),(290,7084207329024163233825),(291,12618117938602933084182),(292,1841990940500246534),(294,136905372336273),(295,1824012830304206920),(296,68457675951880885056771376458869522464),(297,7859263322892843270280),(298,842273747646120104),(299,846809020918896792027456340023),(302,105563720744993),(303,14362820694),(304,1342104577746755594),(305,596758433233301089616807788576),(306,8855256894083166822423),(309,12323339334091656585295),(310,9150670552327431503987),(311,118208171483271),(312,15839125643),(317,91277921235013572783104045),(319,1085491768836096144),(322,136355281010803),(323,761931),(324,111062755410088),(325,1747451636638908488),(328,1040445325859733618),(334,1837523629186318408),(335,569514684466311547505743290383),(336,11437526309087280939033),(339,16712081486),(346,1040445326933696657),(347,13691846803),(350,132506990731409),(352,1585380876408774688),(355,62265066808017147323080719),(358,121506639011873),(359,8855364976076176875535),(361,12618117929805699014681),(370,826974172487537725151187107910),(371,16376537181),(373,136904768397465),(375,15089589791726120427526),(380,105563317084184),(381,83572547919905),(382,8486466157489234174016),(383,106394622747093496196890656),(384,14351814606019314769930),(385,819754100241612915),(388,13892821106),(389,849263441162063704976221536281),(391,1116998272919207993),(393,490943492311810092),(394,1085497268072161425),(398,7969808679346279465096),(402,8782530966035846037480816169443342),(404,8782530970267713599941270992846879),(408,106114885968032),(409,3793263735438554786575352534868118),(413,2040001),(414,131950657454192),(418,1695901),(420,4464472389545183354897),(423,13893156879),(424,55315034689386229911437448),(425,9150548929847785488473),(426,1117024663345430617),(427,1499250),(428,15503728827),(431,1695883),(433,846820507706706249576388157522),(435,111230326025547615587631152),(438,15168299147),(439,124258706997422),(447,14295916658),(451,113809252499590),(452,34156139261164601313984526),(453,1974365),(455,1121528814205804689),(458,98967590625448),(459,963886882650996851),(461,11806425149670160793647),(462,14161174642),(472,1445703864736284694),(473,788217356233105553),(474,945818049456635918),(475,100063209373750),(478,1761493),(480,6937178365188563638535128731017271),(481,118211728761031),(483,391856603189739542),(490,1117019165787865203),(494,8560329705973458714759),(498,14430060658),(500,87421711753358),(501,15436898419),(503,102262702489689),(504,15839436914),(506,13557194866),(507,932350687727312960),(508,614074480144493363152495763488),(509,1035933477881298977),(512,14765154418),(516,842274847358861427),(521,1035945575999725773),(522,1581239),(530,13245271208861257801798),(531,34155991723241357808361504),(532,16644415603),(534,16712040562),(537,103366958025213128301256783),(539,435806883542358030672054009992),(540,1085463728806281351),(541,102266796138550),(547,96768768483467),(549,909775509079195670),(555,86871888756769),(565,810744151738220686),(568,837755302262030369),(569,16711909490),(571,131955422773392),(572,117112015798416),(575,102265185525790),(577,34154552733070276633559054),(578,9150404801458388541468),(579,16174948552),(582,1117010367815245913),(583,102813599318130),(584,14362435699),(586,1103481976277581939),(587,16443203698),(592,1974448),(594,4381525416582241217224683948228744),(595,36574175471421784959868953),(596,98967926169768),(597,117661301358707),(598,136355885244596),(600,116562259992721),(601,968390482009923719),(604,1067469673812541582),(606,13892771987),(614,102814136221830),(618,14564319436),(628,1974489),(632,14765432946),(634,10738720783),(635,106391301945799532226019358),(636,819754099772031030),(638,1103511665843454066),(641,12483534963),(648,114363102126219),(652,1974321),(653,11807001641209125330976),(660,136351992602781),(663,13097638680886774136866),(666,1504245711217238030),(668,14765711507),(669,299615645461887276137289482254),(677,38219483505848382429570116017480400910),(678,9150449853955188408377),(681,1531950),(693,1121528814205796521),(695,1117024664621465768),(708,16175087821),(709,132506319282349),(719,11142342363015744405542),(720,1121528809910419486),(722,9150269686871960772624),(742,11142743207571903340558),(745,1072087206259336866963938205728),(769,13577312604387119996975),(784,8486466158039661658246),(786,14315123789751604543522),(791,31435871731116696058249230),(792,34155991687204313848217632),(793,3514655),(800,1720477),(803,927847086958428193),(805,3547417),(808,3383583),(812,113810192195723),(813,3547423),(814,14647165183078376472610),(815,11437373171306787553299),(819,16174940329),(820,113262180851790),(821,1022573837773095336522956595222),(826,14206428078128464511811598),(828,3481903),(832,26297162157928485549760526),(838,96768164479022),(840,3547447),(844,1121515068297052238),(851,3547457),(855,108202661326189092844003375),(863,1532043),(866,3514703),(870,3383639),(871,3449175),(873,3514711),(875,12323911273100780077126),(880,3023201),(883,131955220938833),(884,1035908187906162790),(894,8855301933373747224606),(898,1080944184179867760),(905,7600878300365559554063),(908,1116972981198831736),(911,326709291443578763060133405436107263696928),(915,11806208973589243494429),(918,8855365002462174257199),(920,24181431311140196295327758),(922,3383631),(924,927847086018904097),(926,10551893420373096783894),(942,1585333595127021600),(955,299615645461891771489036132384),(969,596758433233301074223644999712),(986,55012028466725677159202870),(988,837749804301860922),(993,927821796849270862),(997,15975173134247602159645),(1008,9150512907648506642489),(1012,14094557277),(1030,963872582959571002),(1064,1585333595462623264),(1066,1585388572990169120),(1068,131953878524016),(1072,1116991675178483832),(1080,113810125013127),(1083,118211392823431),(1085,113813011112078),(1086,127007485706375),(1088,3383655),(1090,13872496542763753201751),(1092,1117019161626460249),(1093,8486186887577791701081),(1095,1117024659184681049),(1099,2941215),(1100,19647110820264355939172366),(1101,3449209),(1103,279794095989347741577211330592),(1106,8892195431967533416464),(1107,3383599),(1110,4464634531778367258656),(1117,36573843430029008950460454),(1118,1080990364070625361),(1129,11142297321521979711530),(1133,11806425149669892284448),(1135,8855301932278463569979),(1136,932333094467477639),(1140,11437526296992653131814),(1141,14508844018487257410519054),(1145,16175087818),(1148,12618036865563303231567),(1152,3514721),(1153,34155548960842945191600160),(1155,24181431311148993462222862),(1156,3449143),(1159,1040449725315760209),(1164,3383607),(1165,26296534905579585715617823),(1166,19647073926779507122053142),(1167,2810167),(1168,195611453197918226425913270294),(1169,2810143),(1175,819735405792378934),(1176,3547439),(1178,26599578134329822517215302),(1180,121508921065505),(1182,1117010367546597430),(1185,87971601784979),(1187,8486430102296889712670),(1189,136351925076083),(1192,19647258394225192422604814),(1196,87421711753363),(1199,13208413754460270542886),(1200,19647110820264355939139598),(1201,116560246309013),(1202,14508844000472858901004302),(1204,105563720712225),(1207,3481969),(1211,11806208971939372072977),(1212,87421711753366),(1214,7084382987553988771984),(1222,12550873269),(1225,13556883499),(1226,6862832853051513225232),(1231,19647258394225192691040270),(1233,36573843362457421347078166),(1234,1116976274834137143),(1240,13208332681418425950255),(1243,7852630109),(1245,13893157006),(1246,8892393606303452627088),(1251,16175087786),(1256,7084369466306188484638),(1257,16710811702),(1259,2040035),(1260,1859767),(1268,1540347076943732806),(1274,2271889873847502041422045460684834),(1276,1080972771884908625),(1279,34155401386890355515187232),(1282,103366957998188231465033759),(1283,1720527),(1285,1080969473349263407),(1286,13577312604387052888111),(1288,3449191),(1293,31435871654542306642878486),(1298,87971601719435),(1302,205),(1303,13960339654),(1304,1585317652208025625),(1305,26599578134303431016529942),(1312,4169450597799847788561),(1316,106115221397657),(1321,869290946692645017),(1322,1116998271308333089),(1324,1080949679992610849),(1328,16174882992),(1330,1657386792527921231),(1335,114363102478471),(1336,1080977170870444062),(1337,1020120928945452853645846184016),(1339,16712081601),(1341,34156139315207796238442528),(1345,9150449851754554531870),(1348,96718234826095207838384153),(1349,3394597274163891191830),(1357,36573843362462369485094944),(1361,9150666030035837517881),(1363,36574175471417937340137497),(1364,122105197422654854925770786),(1367,1657421977235554384),(1371,14764630091),(1374,3394597262067920928797),(1377,5030631862445306618660444455690272),(1378,1974492),(1381,8855364983772758269967),(1385,36573400636101000828477472),(1386,10551929453568162258958),(1389,1802379),(1391,16711909557),(1393,36574175471417386913234969),(1395,299615645461855750389538013198),(1396,8855473096552094556231),(1400,13557522579),(1402,106114214731921),(1408,1040428282691068039),(1413,12550594707),(1414,1802447),(1420,87421443268750),(1421,824246703410520199),(1426,3246987288378746339342),(1427,106115020095641),(1428,106114483224721),(1429,100061531258905),(1439,12550668447),(1440,96723215973969593341706272),(1441,118208171499662),(1442,98416425255046),(1444,11806208971939774726173),(1445,118208238706835),(1448,788210208669253766),(1449,11806208973588706598929),(1452,15168299178),(1455,255041945181199821217651351566),(1458,116009148244110),(1459,1654941),(1461,213),(1464,927828394320977935),(1468,105563720646689),(1472,26296202859679909463449614),(1473,1504264403250921486),(1476,34155991790799201449361446),(1477,7600923336362504347663),(1480,1933405),(1484,788217906391621767),(1486,810742502202261534),(1489,864790096045736000),(1494,87421443252359),(1501,837755296490463257),(1506,788217355763310608),(1519,6457072074813548388382),(1520,96768768532615),(1524,13577348635934797389872),(1526,8892141388778314014750),(1529,16712040629),(1530,1999089),(1534,9150548930945954291766),(1535,74959009283906837427200087),(1536,136349643120727),(1537,136353804386393),(1541,4169432583401271197713),(1544,127004197142558),(1546,8855473083357954695207),(1549,1080977172481056822),(1555,14362001441),(1558,7084337941660231131169),(1560,108202698242195238399959087),(1562,12322934004626561294350),(1566,1035945575932084363),(1575,13892698183),(1580,102264246001680),(1581,4464580488031405129753),(1582,1117010367815032890),(1584,927840490828922958),(1585,8486430115490425069607),(1589,102816619249798),(1594,85772108693537),(1598,9150620988537844391975),(1602,100949106358957323512569887),(1607,594269252609454745176567570470),(1609,11806425149670160719904),(1613,23878056036510077672480790),(1614,5756068778414351368225),(1615,106114617442449),(1624,96218006151313),(1626,13960339591),(1631,7084337941660902293654),(1634,1974429),(1639,8560262142083443318919),(1643,13872496536164938293303),(1646,720663361822531719),(1647,594259581756520863575273717872),(1649,9150512902143969075257),(1652,1933469),(1658,105565599457344),(1664,886401642303803698614343491631),(1666,1080963428250927248),(1669,106394622638937284675223584),(1674,102264782872600),(1675,86871888822305),(1676,716156463458951214),(1681,87421443268753),(1682,106114483216529),(1687,106394622792125097779626016),(1689,927827295346475041),(1690,1080949682677350433),(1723,1085462078800461854),(1725,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53e20c81110895 0x10640a781430ed9 0x50c0a7876e8287 0x97c05c801b03b2) (w 0x22c09c80f91806 0x286c0be4143825a 0x43c2ab8111078a 0x1d542d28737145e)) (q (w 0x1c12087c45308ca 0x104c08780ed196a 0x50c22988bd0a22 0x76405c80f904be) (w 0x22c00d812d0272 0x1eb2087c08b01fa 0x22c08780030196 0x4b61e580688197))) (q (q (w 0x1243b680df10cd 0x226c00781b5025a 0x192c34886cd1102 0x148c37286db0dba) (w 0x3e4007c25f1806 0x1b9c0eb84150093 0x43c00d80cb03b2 0x22c05c803b0116)) (q (w 0x32e30780608117 0x37e04580030f32 0x90a087c47f1821 0xfac0af4139841a) (w 0xfe209cc08b0272 0x2fd428385cb0c1e 0x6c0eb8a77158a 0x37c04581390172)))) (q (q (q (w 0x7f42ab876e8117 0x4e62ab83c081bf 0x8e20a1c28f0469 0x2940be414f851e) (w 0x2be14780ae814b 0xb72056c28f0159 0x2640be415f851e 0x2ae055817c8133)) (q (w 0x25f20b3c29902f9 0x2d440be4171851e 0x6365cc817c82e7 0x5f20c3c18702f9) (w 0x2f840be4191978a 0x65e1478d048327 0xdba0cdc28f04d9 0xa3c121419d851e))) (q (q (w 0x6b6223817c8357 0x5f20d7ccbf02f9 0x2c040be41b1993e 0x6de658817c836b) (w 0x5f20ddc46b02f9 0x6040be41c394a6 0x71e21c817c8303 0x5f20eec3f702f9)) (q (w 0xa3c06641e197be 0x27e04f817c819b 0x5f20f9cc2d02f9 0x9c40be40ff81fe) (w 0x1be037817c83f7 0x5f20a8c15102f9 0x23c0be42078766 0x8361478290811f))))) (q (q (q (q (w 0x5f2072c0e502f9 0x8440be41218242 0x106020817c8423 0x5f2093c12702f9) (w 0x4c613416f82de 0x2bd4594828882fb 0xc2468b8457164e 0x22c08384190352)) (q (w 0x22ec21281e28437 0x115c0d8821f1862 0x16742c1828119d2 0x251c538815914ca) (w 0x1e440d4821b0f3e 0x155c0be84db0f46 0x41c3d387ad0f52 0x186a083c08b0006))) (q (q (w 0x22c06bc58701ae 0x30f2083c03b020e 0x6a404140a18142 0x2aba041c1070116) (w 0x7ac2ab818702b2 0x70c0c68b27024e 0x27c0a589430082 0x1bc0d886e7082a)) (q (w 0x49e28b81d28083 0x5ba0a5c1a918ea 0x6a40d8814b0082 0x10541ea806f02fa) (w 0x5f40d480e50026 0x10604181070116 0x318438c8d010e09 0x250c5938bad15ea)))) (q (q (q (w 0x29ca037cd25144a 0x1c141a988810066 0x2bd40378c610e32 0x28944a18b27175a) (w 0x141c54540339a4a 0xe740d084ff0212 0xb54278800a80df 0xa454584370a0e)) (q (w 0x327404981a50212 0x34d41e5845b00de 0x28940be81271a66 0x3452005cd250352) (w 0x2c30785031776 0x4c0d480331806 0x2e083808b02fa 0xa60d480b10f85))) (q (q (w 0xb1c3828ae70e31 0x1c41518b5e8067 0xcc09481a500b2 0x87c0be80290796) (w 0x1e0a014c1a91286 0xa8c5af854b038a 0x2d9c0d1805900e2 0x6a420a8029083e)) (q (w 0x2c373814b02fa 0x10404181070116 0x250c5d686e88017 0x49c3c44029944a) (w 0xce0d4876d0382 0x25e428b81550315 0x1d3c0e287891492 0x6a400580330052)))))) (q (q (q (q (q (w 0x182005c1070116 0x22c009841507aa 0x43c005c03b0016 0x2eb43dc40298006) (w 0x1df40e08d151286 0x1244307850308e2 0x2e404580130352 0xeda005c0290016)) (q (w 0x302c40285570876 0x6744008b2b13ae 0x1d7c0ec8741012a 0x23c00e801b03ae) (w 0x2c20a80030f2e 0xacc2e68a408053 0x24c403d8b25081a 0x117427385230dca))) (q (q (w 0x32c4004033803a 0x75c3af87f10066 0x1d0401487f7011e 0x1e5c00e801b03b2) (w 0xe20a800b0006 0x1054001803b1009 0x8fc11840038016 0xb045bc89390802)) (q (w 0x5c66b87231202 0xc3cd832301f2 0x1ea423f87a70aae 0x2e001804f0f5a) (w 0x14740be843301c5 0x1cd436689010046 0x155c300871b0e46 0x136c07c87a08037)))) (q (q (q (w 0x2c3cf8a710036 0x1eb43c887a908fe 0xc0278a830f4e 0x13c23f400b8646) (w 0x2fb409f40298006 0xce2c38b790022 0x84407c84f7002d 0xcc28d86a51202)) (q (w 0x2c014858707e2 0x13c3d6879b0646 0x1abc00b40418006 0x1040d580f90a4e) (w 0xcc28d869d1102 0x161c3cd832307e2 0x2c01480950f3e 0xc02787ad0f4e))) (q (q (w 0x27e444785228017 0x69401b81cf03a2 0xe8415181930d1a 0x1a32019c69d0db6) (w 0x39a01bc2150546 0x33d2020c00b0646 0x7540db40598006 0x236c0ca8d1518b2)) (q (w 0x1df40e4800115c6 0x205440585570a06 0xcfc001880f1026 0x104005860f00b2) (w 0x9429a40619296 0x84434e87430e6a 0x103440c880b0a36 0x66c1ea801311e6))))) (q (q (q (q (w 0x10402c832307d6 0x5a020c60f00c2 0x1d0c030c0f900f2 0x15344038041032a) (w 0x20642ab80030646 0x6a403f406f9026 0x1be005806f00f3 0x201c3bb80f918b9)) (q (w 0x206400183230a9a 0x113c229859c80f7 0x22ec39083c512de 0x7344068cd7132a) (w 0xac403d801302fa 0x15342ab806f043e 0x204c40a8819100e 0x104001804f0646))) (q (q (w 0xc0ee406f887a 0x1d1426d8c0a80ff 0xc07c8061103e 0x94c06c40838aae) (w 0x4941058185006a 0x2d9c43d84510c42 0x316c3b1841900ba 0x20c0d4801302fa)) (q (w 0x209c2ab807f043e 0xc8c00188251056 0x27a201ac00b0082 0x1b6c0c283c50d9a) (w 0x106416081db1376 0x3e400b807f89b6 0x2c05583230082 0x5a03cc00b00f2)))) (q (q (q (w 0x1a9448080f90582 0x20e19f832311b6 0x5c38280a700fd 0x20c07680f906be) (w 0xd400580410646 0x313c45d407f80f2 0x4942ab821f0136 0xc20c8b6707f6)) (q (w 0xd1452c4083867e 0x1fc0be84db0106 0x1e601a800b00f2 0xdfc25c84fd0c39) (w 0x10640ed8101030a 0x1fe00580410156 0xe341e2834f12a1 0x2d9c293878f0a8e))) (q (q (w 0x174c20c819d0df2 0x1c62041c86b0562 0x26c06e814111c2 0x56c06981cb0142) (w 0x31f404181a90026 0xd403c886700fe 0x2c191800300de 0x4b407c881e806b)) (q (w 0x20940df881d07de 0x5ca037c0030f76 0x26468c8bad0246 0x2a9c0ca87610e86) (w 0x1e640980e90aae 0x1a4447480370741 0x2a6c39283730d4e 0x3e400b84db19ae))))))) (q (q (q (q (q (q (w 0x58a01bc33f0646 0x544373807f873a 0xdc03880990322 0x20e19f8557032a) (w 0xfa437287cb0f11 0x10407c800f05fe 0x20fc22d800b0646 0x1fc374408b806a)) (q (w 0x116c0458071014a 0xcfc03c8083107e 0xc8c04f804100de 0x1e2a03cc00b006a) (w 0x1b3435380330e4e 0x1b9c5d681390daa 0xfbc07c8017025a 0x210438280a5006e))) (q (q (w 0x20543e680ed10c6 0x104037833f00f2 0x2c191809f006a 0xc02e81a28067) (w 0x7cc0b940378352 0x72c06e818d1286 0xdc0d4800300f3 0xc8c04f80410066)) (q (w 0x2c6402440338016 0x1c641ce816300e2 0x27c435884508b6 0xc8c0058041006a) (w 0x1cd417240378066 0x1c9c07b869d0a16 0xfa45d6878f0eaa 0xf2c09684d709b2)))) (q (q (q (w 0x29407c8017001e 0x1f54001882b006e 0x21ac422845b10be 0x2c020803510ce) (w 0x3e01988190646 0xe7458c807102c5 0x46400b40378e32 0x2404291804981f2)) (q (w 0x1a8c352873512de 0x1e3c15d8b530d3a 0x2945d683e90eaa 0x10400789a5006e) (w 0x20640058323013e 0x116c43380031056 0xcc4358035108a 0x2641f480dc801f))) (q (q (w 0x3c0ad80d30396 0x2c00180331056 0x234c1bc889e801f 0x229c158821f00f6) (w 0xbfa019c8db0d3a 0xcc41f845b01f2 0x10446d86a51202 0xf02019c00f006a)) (q (w 0x2eb443180df123e 0xf2c09688bb0dce 0x1c141f780f9002e 0x218c07687cd067e) (w 0x1ee4208323182a 0xf9446f8ad3002d 0x2b6c20f85070a2e 0xc019881500f6))))) (q (q (q (q (w 0x104037833f0016 0xce191800f006a 0x1b5c32f80050d75 0x1bdc21286910d8a) (w 0x257c02980870df2 0x155c10f8b890c5e 0x209c0df881d05fa 0xc40387bb104a)) (q (w 0xe6c1b988e8800b 0xf2c35386911016 0x87c66b88bb0e4a 0x14e26d833f0aae) (w 0x2b6c2008cdd0dd1 0xc06483fb0a2e 0x2b6c66f406f8352 0x3b452c87510a2e))) (q (q (w 0x72c06e806f00a6 0x140d4800b039a 0x3c019801302fa 0x8a002c041006a) (w 0x1b1c37287110092 0x211440c83230ba6 0x20ac43582b110ce 0x337438c40238006)) (q (w 0x1c40a0851715b6 0x34c0e58b5f01ba 0x8c0d4817d02b6 0x21ac433845b0562) (w 0x3c002882b108a 0x1040058003006a 0x3e02080eb000b 0x114c22e88a50041)))) (q (q (q (w 0x207417e84db00d2 0x8e00187bb104a 0xce26d80630eb9 0x146c01ac6a51202) (w 0x3c011833f0093 0x1407c80170b0e 0x242011c3230082 0x10402e83f101aa)) (q (w 0xc00285870046 0x18e0d4807880a7 0xbec048894303e5 0x6a402983f101aa) (w 0x142c380030046 0x6ea011c0410016 0xdc05281c70032 0x1d5422e812d1802))) (q (q (w 0x3ac42283f101aa 0x20ac3ea886700c6 0x27c07c80170046 0x10400583230006) (w 0x6600285870182 0x2144040849b0515 0x116414a865f11f2 0x1a44369890108aa)) (q (w 0x1be437b812d1262 0x7c00b86af09b6 0x3ac40e84a10546 0x2084412882b043e) (w 0xc8c00188070f76 0x640d585270082 0x10407c4023800a 0xdc0198016806f)))))) (q (q (q (q (q (w 0x146c19f86a51202 0x8c00285870646 0x174c37c86ae806f 0x128407c82a3002e) (w 0x206443380eb108a 0x1041918023006e 0x1400c81ab0a4e 0x42402e819e8047)) (q (w 0x1abc37b86d3048e 0x209441580eb103a 0x149c020800b0006 0x6a400280190356) (w 0x113a01bc02302fa 0x14e237809b0406 0x1ce400882d918c1 0x1c6c0d985fe80c7))) (q (q (w 0x30403186af1102 0x1bc250833f02fa 0xc0e584db01ba 0x3c0d5852702fa) (w 0x1400c80410016 0x2182005c0370046 0x2c0ad8011013a 0x10400280c10046)) (q (w 0xbf412b40058006 0x1601d80048017 0x7240e680ff0e85 0x2a2007c003100e) (w 0x8c4503850100e2 0x135c03940118832 0x1e6405582308033 0x1430780030312)))) (q (q (q (w 0x424283805a8047 0x300c68a801709fe 0x81c2f68b65035e 0x2640d681b502e6) (w 0xe8415182bb18b2 0x1e64281877d0002 0x201c2a688151016 0xc0c4880f1032)) (q (w 0x1401183230c1e 0x140c4847e8047 0x183c00740378006 0x8e0118037001f) (w 0x12201ac035002d 0x17b400b40378b0e 0x1eb44e88037806e 0x62406b879b0646))) (q (q (w 0x1060118003000a 0x201c2a68323006d 0xc00283231032 0x104007860f0046) (w 0x148c4878016801f 0x202c11582c10832 0x240440c880f0002 0x236c281877d0d4a)) (q (w 0xc8c403854d102a 0x183c0018005001e 0xc28181c8801f 0x3e307800f0047) (w 0x146c01a85ed0009 0xc8c40c854d0b0e 0x164007860f0006 0x3c3078022801f))))) (q (q (q (q (w 0x8e0ea8146801f 0x3e00780b90009 0x3a01ac2b10b31 0xe5a002c0050bc2) (w 0x19040c584af01f6 0x160c53d400f8a2e 0x11cc21680378a0e 0x1405a81808083)) (q (w 0x2d43cb40598052 0x18e001804f000a 0x1403183570301 0x140c0405980b2) (w 0x16601d805880c7 0x1d02034c0050875 0x164030893d1816 0x3e44028557003a))) (q (q (w 0x20043ff8069000a 0x3aa030c0b5000a 0x2d403080050876 0x164034820c80c3) (w 0x16601d80b500c2 0x4040ed82b50159 0x1861af8419161a 0x1be2f282050f2d)) (q (w 0xa600280030052 0xc02783570f2d 0xc0378029000a 0x17bc4094029800a) (w 0x183c2468669017e 0x17c412f80591296 0x1be01d885900d2 0x3e2039c0af1631)))) (q (q (q (w 0x18c014407980de 0x24f203dc06f06ae 0x306c3ff812d0082 0xc3f987b30fee) (w 0x1ec0378059000a 0xd5a020c07904be 0x2e4020807980de 0x1e4400404180de)) (q (w 0x482020c0050082 0xf41a8800903c2 0x6a4002801d025e 0x16740988158807b) (w 0x29c4099803d0562 0x5f44b4825d16f2 0x1e440208005003a 0x155c02c879f0f36))) (q (q (w 0xc02787ad0f4e 0xc0988c10807b 0xf4001804f0082 0x6a458d8132807b) (w 0x10400e803d00df 0x88c0a24079800a 0x10400e8003024a 0x17bc01e8079000a)) (q (w 0xf60028041003a 0xc027806f0f51 0x13e0028041003a 0x209c02781cd0ea1) (w 0xf42f780410006 0xec0028041003a 0x1062aa8034807b 0x6b4027c135034d)))))))) (q (q (q (q (q (q (q (w 0xa404c80690206 0x13a037c03d02a6 0x271c0fd827f02ce 0xf401480590b0e) (w 0xa4037806307d6 0xfac0d5803c8053 0x93c55440298052 0xa42f78068809f)) (q (w 0x1660e582f88053 0x2af2031ccc50079 0x12842c382a31722 0xe3401e80f9127a) (w 0xc3f980630ef6 0xe01480050fe2 0xec001802906ad 0xa002c3710007))) (q (q (w 0x154c0014029870a 0xf602280028077 0xa022c0f9002d 0xbcc00140638a52) (w 0x1be17a800280d3 0xa03cc2690005 0xe0c001407b84e6 0x206002826080ff)) (q (w 0xa041c4090005 0x9540014087931a 0x23e58580028117 0x5d2048caf10005) (w 0x13340014093800a 0x27663580028133 0xa04fc48f0005 0x1afc00140a5892e)))) (q (q (q (w 0x2ae2c580028153 0xa002c0050615 0x33c00140ad8666 0x32e59f80028163) (w 0xa067c1f90005 0xc400140d382f2 0xe1ac80028063 0x3565b385170371)) (q (w 0x29c454184db0035 0x1e443cf87a70f5a 0x2814422401b8f52 0x24f426d87ad10ce) (w 0x1fa06cc01706c6 0x14169408b8116 0x37606a8028800b 0x36a005c00b1055))) (q (q (w 0xcfc0b04085810a 0xa142bb809081b7 0x2c418185e30123 0xc0a06fc02900fe) (w 0x1fca048c07f0122 0x2e2c17e879b0d02 0x234c14f40e3802e 0x396158859f0526)) (q (w 0x19d408e801f002d 0x20943f98b8b043e 0xa2073c03b0f36 0x15439840918122) (w 0x214c000405780ae 0x87408980550126 0x258444c8c63043e 0x7bc19f88db0906))))) (q (q (q (q (w 0x1672000c03b0562 0x3bc3b140559836 0x140433a8101021a 0x281c118841900e2) (w 0x178c00b40938076 0x19d407bc11d01d3 0x2e8c0498b8b01f7 0x1e6c048825b00f2)) (q (w 0x37c3f98825043e 0x3dc3f940938076 0x16ec2f180e281ef 0x1cf432a8909065e) (w 0x24c5ac881d01ee 0x1e6c41287f3043e 0x24406f83eb0076 0x1a6427987668127))) (q (q (w 0x2b5403880890462 0x2dac03285e3002e 0x234c068867b0c66 0xec1588a2d043e) (w 0x404077876c81ef 0x10640388501031e 0x21207fca070462 0xcdc1c9816b02da)) (q (w 0x1e24319899f11d6 0x35433d8089017a 0x214c07f80e5107e 0xe5411d80f70f92) (w 0x24406f825b00f2 0xa401d80930562 0x396100807e810b 0x7fc00b811b0481)))) (q (q (q (w 0x5b407083930bc6 0x23ac059877b061a 0x1c4c06a80bd133e 0x13e411d80e50fee) (w 0xac4048825b00f2 0x1fec3d9803b0126 0x30d44e940bd810a 0x1fdc38983290d8e)) (q (w 0x1fec3ff80bd16b2 0x2441f580850f66 0x21601d80930562 0x281c282826b0f3d) (w 0x1d642f180ef002e 0x1a745b58a8900ca 0x2e7433d88a70d8a 0x24412d807911a6))) (q (q (w 0x1e9c04982b1145a 0x21601d80850f2e 0x1a742dc88811361 0x24e10f88db113e) (w 0x12aa042c0850051 0x3ea05ec4190bc6 0x24412d80bd1596 0x3b460a88010f52)) (q (w 0x21601480850076 0x6a412e800f12d1 0x37c042800f8026 0x24604482a6810b) (w 0x241a05ec5870509 0x103453084530546 0x52412d83950ad6 0x271c2c382a711e6)))))) (q (q (q (q (q (w 0x162406fc0ab0076 0xfac01d80bd0122 0x2442d080bc8123 0x2161f580850156) (w 0xd43b6855505d5 0x18342aa8598806b 0x20145f985db0b06 0xcd43fd87b30146)) (q (w 0x3960ef807e8123 0xd2077c087074d 0x160c05d818f0e22 0xec19d8bf3104a) (w 0xe201ac86310a6 0xf6c01f8109018a 0x1940fb80b3032e 0xcc412d807b074e))) (q (q (w 0xa404383bd00de 0x28b401d80b100fe 0x96c5ac8000807f 0x236c34e88a70526) (w 0x219c01f8825067e 0xec1048143006a 0x8c441f400190c6 0xd601d80710112)) (q (w 0x1e9c01a80e50001 0xac407788248003 0x415184a110c6 0x7c01d40018076) (w 0x17c2298448806b 0x41203dc41907ae 0x338c06a848502f6 0x1f54435807b0052)))) (q (q (q (w 0xe7c19f85e310be 0xef403280350742 0x18cc34e80170332 0xfc33d88a7023a) (w 0x87c516829512ca 0x5a434c40358076 0x3443b3891b0fc2 0x5c0588841103a)) (q (w 0x1c401280890462 0x50c1f58a2d006a 0xd601d821f0412 0x1eb418d814d17d1) (w 0x1ee3d4833b00fe 0x2fcc17585830081 0x120c5448a830eb2 0x1a74383807b0f36))) (q (q (w 0xec10f8295114e 0xdc56f40418f52 0x1e6c0498a8317e6 0x5c058879f128e) (w 0x10403880250462 0xec07280350f52 0xd61f580850002 0x12c451783c3002d)) (q (w 0x1064280850f0022 0x2040df8056806f 0x19bc01b881d01ce 0x208415682a90cba) (w 0x282c18288270f76 0xde01d82a301de 0x178c00b811d01a5 0x12cc0fb40418076))))) (q (q (q (q (w 0x102a02bcb5906da 0x1c141ed8039018e 0x13bc023831d0096 0x24843b781090602) (w 0x19402b884102fe 0x2a8c06d8017077a 0x1894020856f10d6 0xa943e6885701da)) (q (w 0xc1401b82b10556 0x410f82090286 0xa8c0778a0b145a 0x8c439640018076) (w 0x3bc00080710112 0xec1f580850942 0x1bf2000c0350546 0xa8c00080ef0942))) (q (q (w 0x6042803b006a 0xd60588025007d 0x3840b683930431 0x23ac4cf80b30ef6) (w 0x2d6420c825b16ce 0x160c50640378ff6 0x155c02a403997e6 0x20043fb8039100a)) (q (w 0x254404884828073 0x2ec3888039006e 0xde40087fb060a 0xec03882310e25) (w 0xd401b87f28073 0x1fca015c02b0076 0xac15182b101de 0x1e5c07288010072)))) (q (q (q (w 0x50c1f580010ffe 0x601d80850412 0x2c4166817704b9 0x600080130352) (w 0xae0f781ed0f75 0x161c2f680330f41 0x35dc28d86a51202 0x2a0c001879b0182)) (q (w 0x400180c10b42 0x1e84538875c8067 0x236c35289010bda 0xcc3d48a830f5a) (w 0xec00080030f36 0x180a01ac0010bc2 0x229c4b782931326 0xde158869d0d46))) (q (q (w 0xdc4bb85e11505 0x26ec22980970e76 0x106403083e3196a 0xc3cd803b006a) (w 0xce01987a90002 0xd401bc87d00c1 0x401d803300e2 0xa4c12d80288067)) (q (w 0x19e425082a3006b 0x17b400b8ad50cae 0xe601980010076 0x2fd424385cb04c5) (w 0x21143f083150b0e 0xe40448b8b16e2 0xcc00080030076 0xe600085e10b0e))))))) (q (q (q (q (q (q (w 0x27d201fc5ed0001 0x21ac2ff85fd09be 0x258446d85b305d2 0x195444d811d1702) (w 0x10656a86510d3a 0x324c059827904a1 0x338c551833f0562 0x7c4328869d0082)) (q (w 0xfc00b811d15aa 0xcc00080030a7e 0x1d72023c03b0072 0x2b5432886db037e) (w 0x11c415803f002e 0xe401980010006 0x47426d806a808f 0x941d080170d42))) (q (q (w 0x2e2c39688450fc2 0x400180470112 0x9601d80390066 0x9401cc5e10001) (w 0x11e08e8074804b 0x20aa025c071006d 0x940008003008e 0xcc01f80170072)) (q (w 0x9c26a81e6808f 0x26945b3802d012e 0x18401b8a2d066a 0x9429f80410832) (w 0x19e401580470072 0x5c0198ad50cae 0xec0008003007e 0x94000803b0096)))) (q (q (q (w 0x5a012c025012a 0xc9437285ed045e 0x1fec3d988010562 0xec40280030fe6) (w 0xce1c588508057 0xc943728805002e 0xac2f684a10546 0x1ecc3cb803b0e26)) (q (w 0x400187f30ff6 0xb02015c0250072 0xec15883250dca 0x1fcc3fd87b30f2e) (w 0x5c01c88050006 0x94000802b0bda 0xc04a88008007 0xac02580250056))) (q (q (w 0x8ca000c0010076 0xe15084e10686 0x28ca012c0630051 0x4ac1778249022a) (w 0x142c2848463053a 0xae26d81570eba 0x201bc5ef0001 0x179400040398be2)) (q (w 0x10626d80be807f 0x209c40e882b103e 0x160c1c44047904a 0x12b420684fb0c2a) (w 0x22422d83b500be 0xac41f5807f00d2 0x26dc442404b8076 0x1c44392851f06ce))))) (q (q (q (q (w 0xaa02ac4db0dca 0x324c03e80a30dc2 0x1ddc02a86a70176 0x1e0c09984db002a) (w 0x20ec3e088451072 0xec158804b107e 0xae20a8047004a 0x321447c8855156d)) (q (w 0x12e36386d50dca 0xca202ac3471691 0x5b412080551552 0x196c39e8199022a) (w 0xcf400a804b0d4e 0x21341aa88630f16 0x1f34565884110d6 0x2a4023802b10ae))) (q (q (w 0x420a803b004a 0x5601f8039006e 0x1e842f280410f59 0xdc3d380010be2) (w 0x5600a87a90f3e 0xae39e8923048d 0x161c04582090509 0xfc00a80010156)) (q (w 0x405a803707d6 0x4c058800f0003 0x179407440018002 0x68401680ae801f) (w 0x2d140d340158346 0x318a01bc03b015e 0x181c12c40399206 0x15dc1ca86170ada)))) (q (q (q (w 0x574282802900f2 0x31403f806f00fe 0x23c0d381a10186 0xec0a78099056e) (w 0x28b400080a90bc2 0x2fcc181807e807f 0x2401484ab0aee 0xfe00784bb007e)) (q (w 0xde000803700fd 0x69c667856d0729 0x4a40b48bf30292 0x28b425581e90aee) (w 0x24014807901ba 0xec0548015006e 0x11dc00784bb0002 0x68a007c5e5007e))) (q (q (w 0x8e04681a70046 0xec0578b430131 0x209a01fc0010152 0x3d403f40418062) (w 0x12e0548098808f 0x15e02584bd019d 0x281a02fc00f0002 0x17c030c87101e6)) (q (w 0x32a007c00f0002 0x120a02fc0010352 0x1c400f830f0072 0x2d0c01f850703aa) (w 0xec2f685391696 0x19ac456401f8002 0xdc6918d7b061e 0x20ac3ae84db0db6)))))) (q (q (q (q (q (w 0x3c00087f3037e 0x226c0364039801a 0x1a7435088450fee 0x30041878b4113fe) (w 0x348c03940638562 0x18c01c4065801a 0x403280ed001e 0x7c00b40398076)) (q (w 0x3c02580ed0072 0x300c1878182803f 0x42409e8129002e 0x6fc4158031034e) (w 0xc600488270fe6 0x19c4b1808302c9 0xef403f802703d2 0x69c0d08025145a))) (q (q (w 0x24000813d04de 0x211410787488073 0x1c41498907114e 0x2eb409486e7034e) (w 0x103401882b100c6 0xec01c80170956 0x24014825b001e 0x7a031c001003e)) (q (w 0x13a01cc00f0072 0x142c2848b4100aa 0x1dbc1e3805b0762 0x21ac3e6885704ca) (w 0x1b9c1678906809f 0x1e2c0278bad1416 0x12ac1aa840d004a 0x21045518039002e)))) (q (q (q (w 0xec014825b00c6 0x3c00f80310012 0x11c503401f8002 0x18400f835f0132) (w 0x27200fc001003e 0x20e2012c01f0152 0x1104291884509b6 0xd2018c6c70dca)) (q (w 0x103401880359262 0x21c400485f10956 0x282c09d81a700e2 0x4ec43882290dce) (w 0x3c000803b004a 0x1fa007c05f003e 0x93200fc00d168a 0x7c0d381a1018a))) (q (q (w 0x3c00680370002 0x2fcc33384a8803f 0x9342c389c7071e 0x7e00f804a804b) (w 0x2d2c06380c50041 0x4dc0d3800d015e 0x28b418a82b68043 0x3400780370b0e)) (q (w 0x3c01083d50096 0xec000804b003e 0x940f48014801b 0x1c4eb803b01ba) (w 0x1e000800d001e 0x57c038820901bd 0x2eb409489bd034e 0x12ac2c48577000e))))) (q (q (q (q (w 0x2401480790076 0x3c4eb85e3001a 0x8240af40078002 0x9bc01d84a1017a) (w 0x56000802900f2 0x168c23a822d07b9 0xf5415e80cd02be 0x1e4007803b0942)) (q (w 0x12ac2bb8579082e 0x3400a80090052 0x17c4003c007001e 0x5c423c84a4801b) (w 0x7a44ec857d015a 0x13a421484a1019a 0x179401d80dd0b0e 0xbc00081a1001e))) (q (q (w 0x4ec11481a7004e 0x34248809d0012 0x3c04a80070002 0x5144ac8244800f) (w 0x68c016809b024a 0x360d486590342 0x401f81d91695 0x3e00380b10096)) (q (w 0x20c1d381970605 0x24137841500fe 0x1c000800f0076 0x1fc24a8616802b) (w 0x1c00a84150b0e 0x1c058800f0012 0x2443b80568013 0x600380b10002)))) (q (q (q (w 0x41ab400781fa 0x3e00080f88013 0x1c6200ac0010171 0x2a00fcbff0e3e) (w 0x2e43b1882500ee 0x3c00b80071056 0x2e3f9803b0002 0x2a010c0410345)) (q (w 0x9ec402400b8012 0x127c1f9888b0626 0x27fc1b386311112 0x229c1588d2f08b6) (w 0x2404351896f0d3a 0x21aa012c8db0d4a 0x20043b78ae9000a 0xec0008ac3004a))) (q (q (w 0xc3c005801500b2 0x160078017000e 0x2e00080a517e9 0x1fca002c009000a) (w 0xd5c00b879b0022 0x1fa2012c001000a 0x2404260851f08fa 0x5c34e86a50d9a)) (q (w 0x236c03a886a804f 0x300c0268017004e 0xec0128007061e 0x3c002800106ae) (w 0x2094253882a804b 0x9e3b187f3104e 0x161c3cb80490f59 0x5407580248053))))))))) (q (q (q (q (q (q (w 0x964b48001000a 0xd5c01d80270089 0x9e00a80070002 0x172c48082e71461) (w 0x5c15080030d1e 0x20ac3b1802701f2 0x54412821f000e 0xec00083570fe6)) (q (w 0xfd4053801e8007 0x401d84190462 0x1c00a8025000a 0x5c00a80250142) (w 0x40028357001e 0x1d54157891c803f 0x7f417f402798fa 0x1a9422989191202))) (q (q (w 0x9c28d87930d3a 0x9e00b85870222 0x300c01380490ee5 0x3e40298587002e) (w 0x1c18780250076 0xc0008357002a 0xd2200fc01f000a 0x161c3a0879308a6)) (q (w 0x2ff43bb880100a6 0x1d7c3ff880501f2 0xc3c012803b003e 0x141ab8015000e) (w 0xe1a001c0030002 0x106411883f5014e 0x32c01240058002 0xf2001c0030352)))) (q (q (q (w 0xe001801f8002 0x246c4b0808918c5 0x2b5444b89b0804b 0x1ea45658ae910c6) (w 0x38c23e83b4804f 0xb601d8b8b103a 0x84c13b83370a5d 0x42c33a8c9b1242)) (q (w 0x215c013811d15aa 0x2b2c3e68841182a 0xec00087a9104e 0xcfc63e8c9a804f) (w 0xb415880250fc2 0x6c00b803b023a 0x40078017004e 0x5a00dc007002a))) (q (q (w 0x1c4c1588c1b0a76 0x201440087f70ffe 0xec00d87f301f2 0x6e00380150002) (w 0x460078011002d 0x1ea43d684db0eed 0x9e3cd8a830f4e 0x155c213845314dd)) (q (w 0x24f440087ff125e 0x9c00887f3100a 0xd7c1fa800f002e 0x401d801b0832) (w 0x2092008c007002a 0x6e40e882b0056 0x335c01281e50bfd 0x219c19f84db044e))))) (q (q (q (q (w 0x226c04481f1078e 0x9e08e873d0caa 0x30c449080190985 0x1154013821f0796) (w 0x284406c847d02c6 0x22439e86550d9e 0x6600b811d0076 0x643f085190049)) (q (w 0x4742ca803b0036 0x1c008800f002e 0x2a0c0144019802a 0x3c00b80190f36) (w 0x1d0200cc0070022 0xec15182af027e 0xca437280328037 0xec2c383f10036))) (q (q (w 0x1fdc3fd87b30002 0x643cb87f3100a 0x44003800f002e 0x41ab8011012a) (w 0x209c2ab8c8e8023 0x6fc17e89348033 0x8c423e840d0c8e 0x145c27f8b6701e2)) (q (w 0x136c5bc801300ba 0x9740038a5502fa 0x6f400a80110002 0x144021401b8022) (w 0xf2c498829511a6 0x22ec392811f022e 0x87c2ab8cd71346 0x1e9c54182b109b6)))) (q (q (q (w 0x6c3c8879b1822 0x1c52a80d703ea 0x2de405b80010076 0x24008817d003a) (w 0x2e0c14385208013 0xac401a86c70dca 0x2eb401187048023 0x116c5af401b81da)) (q (w 0x1ba43e187b500e2 0x75401d80230346 0x5c0018d23175a 0x6c010c0210562) (w 0xec0ea8d23001e 0x8e00a80090006 0x20ac40e821f0031 0x27a00cc7f3104a))) (q (q (w 0x1b9468540258002 0x69c03880350022 0xec05480250252 0x1b9c50580090006) (w 0x1c00780170032 0x85c00a80230076 0x282c373800f002e 0x1e00a803b0046)) (q (w 0x1c00780a10009 0x6a002c009002a 0x84001800101f2 0x3400980150076) (w 0xc00281a91286 0x13d45af40038012 0x32450587390dce 0x5f400e800d0006)))))) (w 0x2401d80050352 0x41ab800b002a 0x3e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h77 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4046,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z901 82),(R u98 Z1836 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z316,(R u18 Z1089 18),Z2068,Z3559⟩,⟨Z497,Z1280,(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3813⟩,⟨Z694,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3947⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4071,(R u1 Z101 1),(R u1 Z101 1)⟩,Z936,(R u34 Z1906 34),Z3318⟩,⟨Z341,(R (R Z1181 u95 95) u119 119),(R u34 Z2132 34),Z3616⟩,⟨Z534,(R u82 Z1334 82),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3862⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2901,Z3970⟩⟩,⟨⟨⟨Z175,Z4110,Z175,Z175⟩,(R u18 Z981 18),(R (R Z1982 u47 47) u55 55),Z3403⟩,⟨Z383,Z1212,(R (R Z2193 u47 47) u59 59),Z3683⟩,⟨Z558,Z1403,(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨(R u48 Z790 48),(R u98 Z1742 98),(R u123 Z2942 123),Z3993⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1048 u53 53),(R u48 Z2025 48),Z3491⟩,⟨(R u1 Z417 1),Z1231,Z2233,Z3762⟩,⟨Z613,Z1437,Z2673,Z3924⟩,⟨Z820,Z1790,(R u127 (R u123 Z3049 123) 127),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),(R u98 Z1841 98),(R u123 Z3107 123)⟩,⟨Z320,(R u82 Z1109 82),(R u109 Z2091 109),Z3574⟩,⟨Z512,(R u18 Z1293 18),(R u48 Z2342 48),Z3828⟩,⟨(R Z719 u77 77),Z1501,(R u117 Z2782 117),Z3955⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,Z949,(R u34 Z1917 34),Z3325⟩,⟨Z345,Z1186,(R u98 Z2145 98),Z3620⟩,⟨Z543,(R (R Z1363 u31 31) u59 59),(R Z2513 u53 53),Z3866⟩,⟨Z777,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2909 u119 119) u128 128),Z3977⟩⟩,⟨⟨⟨Z187,Z4117,Z187,Z187⟩,(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z3437⟩,⟨Z389,Z1216,(R u123 Z2204 123),Z3704⟩,⟨Z564,Z1411,(R u123 Z2622 123),Z3906⟩,⟨(R u48 Z795 48),Z1752,(R Z2963 u125 125),Z4005⟩⟩,⟨⟨⟨Z287,Z4162,Z287,Z287⟩,(R u117 Z1058 117),Z2041,Z3500⟩,⟨Z429,Z1239,Z2252,Z3769⟩,⟨Z617,Z1442,Z2690,Z3929⟩,⟨(R Z829 u112 112),(R u34 Z1800 34),(R u127 (R u123 Z3056 123) 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z914 82),(R (R Z1877 u45 45) u53 53),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨Z330,(R (R Z1151 u31 31) u55 55),(R u109 Z2102 109),Z3579⟩,⟨Z522,(R u18 Z1303 18),(R u109 Z2362 109),Z3832⟩,⟨Z724,Z1512,(R u126 Z2793 126),Z3961⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4091,(R u65 Z127 65),(R u65 Z127 65)⟩,Z961,(R u98 Z1936 98),Z3335⟩,⟨Z350,Z1191,(R u98 Z2154 98),Z3641⟩,⟨Z547,(R u123 Z1383 123),(R u34 (R u18 Z2557 18) 34),Z3872⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1666 1) 34),(R u61 Z2918 61),Z3982⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4122,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3460⟩,⟨Z400,Z1223,(R u123 Z2216 123),Z3721⟩,⟨Z590,Z1423,(R u123 Z2640 123),Z3914⟩,⟨Z805,Z1768,(R Z2990 u62 62),Z4011⟩⟩,⟨⟨Z300,(R u117 Z1065 117),Z2053,Z3524⟩,⟨(R u65 Z446 65),Z1260,Z2265,Z3784⟩,⟨Z630,Z1447,Z2697,Z3937⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1812 34),(R u127 (R u123 Z3063 123) 127),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4063,(R u1 Z91 1),(R u1 Z91 1)⟩,Z924,(R u117 (R u109 Z1892 109) 117),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z334,Z1158,(R u34 Z2119 34),Z3602⟩,⟨Z529,(R u82 Z1322 82),(R u126 Z2374 126),Z3854⟩,⟨(R (R Z748 u31 31) u47 47),Z1617,(R (R Z2881 u55 55) u64 64),Z3965⟩⟩,⟨⟨⟨Z139,Z4103,Z139,Z139⟩,Z969,(R u98 Z1948 98),Z3384⟩,⟨Z377,Z1200,(R u98 Z2161 98),Z3661⟩,⟨Z554,Z1398,(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),(R u61 Z2930 61),Z3986⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1021,(R u48 Z2016 48),Z3465⟩,⟨Z405,Z1227,(R u48 Z2228 48),Z3756⟩,⟨Z599,Z1429,Z2664,Z3919⟩,⟨Z811,Z1778,(R u126 Z3003 126),Z4017⟩⟩,⟨⟨Z309,(R u18 Z1081 18),(R Z2062 u112 112),Z3540⟩,⟨(R Z483 u2 2),Z1271,(R Z2274 u112 112),Z3792⟩,⟨Z680,(R u61 Z1465 61),(R u117 Z2745 117),Z3943⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z3091,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4047,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z902 82),(R u98 Z1837 98),(R u123 Z3099 123)⟩,⟨Z317,(R u18 Z1094 18),Z2080,Z3560⟩,⟨Z498,Z1285,(R (R u109 (R Z2327 u77 77) 109) u125 125),Z3817⟩,⟨Z695,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2753,Z3949⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4072,(R u1 Z102 1),(R u1 Z102 1)⟩,Z938,(R u34 Z1910 34),Z3319⟩,⟨Z342,Z1182,(R u34 Z2134 34),Z3617⟩,⟨Z539,Z1341,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3863⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1649,Z2904,Z3973⟩⟩,⟨⟨⟨Z176,Z4111,Z176,Z176⟩,(R u18 Z983 18),(R (R Z1983 u47 47) u55 55),Z3420⟩,⟨Z384,Z1213,(R (R Z2195 u47 47) u59 59),Z3684⟩,⟨Z559,Z1404,(R (R Z2616 u55 55) u59 59),Z3902⟩,⟨Z791,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2946,Z3994⟩⟩,⟨⟨⟨Z275,Z4154,Z275,Z275⟩,Z1051,(R u48 Z2028 48),Z3493⟩,⟨(R u1 Z421 1),Z1234,(R u48 Z2235 48),Z3763⟩,⟨Z614,Z1438,Z2679,Z3925⟩,⟨(R Z825 u112 112),Z1791,(R u127 (R u123 Z3050 123) 127),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4053,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z909 82),Z1850,Z3111⟩,⟨Z322,(R u82 Z1114 82),Z2094,Z3575⟩,⟨Z513,(R u18 Z1297 18),(R u48 Z2344 48),Z3829⟩,⟨(R (R Z720 u77 77) u94 94),Z1502,(R u117 Z2783 117),Z3957⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,Z950,(R u34 Z1918 34),Z3327⟩,⟨Z346,Z1187,(R u98 Z2148 98),Z3632⟩,⟨Z544,(R (R Z1364 u31 31) u59 59),(R u117 Z2525 117),Z3868⟩,⟨Z778,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2910 u119 119) u128 128),Z3978⟩⟩,⟨⟨⟨Z194,Z4118,Z194,Z194⟩,(R u82 Z998 82),(R Z2006 u111 111),Z3439⟩,⟨Z391,Z1217,(R u123 Z2210 123),Z3706⟩,⟨Z565,Z1412,Z2624,Z3907⟩,⟨(R u48 Z796 48),Z1763,Z2965,Z4006⟩⟩,⟨⟨⟨Z288,Z4163,Z288,Z288⟩,(R u117 Z1059 117),Z2043,Z3505⟩,⟨(R u65 Z434 65),Z1247,Z2253,Z3771⟩,⟨Z619,Z1443,Z2691,Z3933⟩,⟨Z830,(R u34 Z1801 34),(R u127 (R u123 Z3057 123) 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4059,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R Z916 u66 66) 82),(R u109 Z1880 109),(R u126 Z3220 126)⟩,⟨Z331,(R (R Z1153 u31 31) u55 55),(R u109 Z2103 109),Z3589⟩,⟨Z524,(R u18 Z1306 18),(R u126 (R u109 Z2363 109) 126),Z3847⟩,⟨Z726,Z1514,(R u126 Z2794 126),Z3962⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4095,(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,(R u98 Z1942 98),Z3337⟩,⟨Z351,Z1192,(R u98 Z2157 98),Z3642⟩,⟨Z548,(R Z1388 u95 95),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z782,(R u34 (R u1 Z1668 1) 34),(R u61 Z2919 61),Z3983⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4141,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1008 82),Z2011,Z3462⟩,⟨Z401,Z1224,(R Z2218 u111 111),Z3722⟩,⟨Z593,Z1425,(R Z2643 u119 119),Z3915⟩,⟨Z806,Z1769,(R u126 Z2992 126),Z4012⟩⟩,⟨⟨Z303,(R u117 Z1069 117),Z2056,Z3536⟩,⟨(R u65 Z447 65),Z1262,Z2269,Z3787⟩,⟨Z632,(R u61 Z1454 61),Z2699,Z3938⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),(R u123 Z3068 123),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4065,(R u1 Z92 1),(R u1 Z92 1)⟩,Z926,(R u109 Z1893 109),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z335,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3613⟩,⟨Z530,(R u82 Z1323 82),(R u126 Z2375 126),Z3858⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z3966⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4106,(R Z165 u2 2),(R Z165 u2 2)⟩,Z970,(R u98 Z1949 98),Z3395⟩,⟨Z378,Z1202,Z2170,Z3665⟩,⟨Z555,Z1399,(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨(R u48 Z786 48),(R u98 Z1735 98),(R u61 Z2931 61),Z3987⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4147,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1023,(R u48 Z2019 48),Z3467⟩,⟨(R u1 Z411 1),Z1228,(R u48 Z2229 48),Z3758⟩,⟨Z606,Z1432,Z2665,Z3921⟩,⟨Z814,Z1781,(R u126 Z3004 126),Z4018⟩⟩,⟨⟨Z310,(R u18 Z1083 18),(R Z2063 u112 112),Z3542⟩,⟨Z486,Z1273,(R u109 Z2307 109),Z3794⟩,⟨Z681,(R u61 Z1466 61),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3944⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R (R Z3092 u59 59) u64 64),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4048,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),(R u98 Z1839 98),(R u123 Z3100 123)⟩,⟨Z318,(R u18 Z1095 18),(R Z2085 u45 45),Z3561⟩,⟨(R Z509 u66 66),Z1288,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3823⟩,⟨Z715,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R (R Z2778 u53 53) u62 62),Z3950⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4073,(R u1 Z103 1),(R u1 Z103 1)⟩,Z940,(R u34 Z1911 34),Z3321⟩,⟨Z343,Z1184,(R u34 Z2135 34),Z3618⟩,⟨Z541,Z1344,(R (R u48 Z2461 48) u64 64),Z3864⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1653 u94 94) u95 95),(R (R Z2906 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨Z184,Z4112,Z184,Z184⟩,(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),Z3422⟩,⟨Z387,Z1214,(R (R Z2196 u47 47) u59 59),Z3686⟩,⟨Z560,Z1406,(R (R Z2619 u55 55) u59 59),Z3903⟩,⟨(R u48 Z792 48),Z1746,Z2948,Z3995⟩⟩,⟨⟨⟨Z281,Z4155,Z281,Z281⟩,(R u117 Z1053 117),(R u48 Z2031 48),Z3495⟩,⟨(R u1 Z423 1),Z1235,(R u48 Z2240 48),Z3764⟩,⟨Z615,Z1439,Z2680,Z3926⟩,⟨(R Z826 u112 112),(R Z1796 u97 97),(R u127 (R u123 Z3051 123) 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),Z1852,(R Z3123 u128 128)⟩,⟨Z328,(R u82 Z1115 82),(R u109 Z2096 109),Z3577⟩,⟨Z518,(R u18 Z1299 18),(R (R Z2354 u45 45) u62 62),Z3830⟩,⟨(R (R Z721 u77 77) u94 94),Z1503,(R u126 (R u117 Z2787 117) 126),Z3958⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4079,(R u65 Z125 65),(R u65 Z125 65)⟩,Z953,(R u34 Z1922 34),Z3328⟩,⟨Z347,Z1189,(R u98 Z2151 98),Z3635⟩,⟨Z545,(R (R Z1366 u31 31) u59 59),(R Z2538 u97 97),Z3869⟩,⟨Z779,(R (R Z1657 u95 95) u128 128),Z2912,Z3979⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4120,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),Z3445⟩,⟨Z396,Z1218,Z2211,Z3716⟩,⟨Z574,Z1413,(R u123 Z2628 123),Z3911⟩,⟨(R u48 Z797 48),Z1764,Z2968,Z4009⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4165,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1063,Z2044,Z3517⟩,⟨(R u65 Z440 65),Z1248,Z2257,Z3773⟩,⟨Z620,Z1444,Z2693,Z3934⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1803 34),(R u127 (R u123 Z3061 123) 127),Z4031⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,Z917,(R u117 Z1881 117),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z332,(R (R Z1154 u31 31) u55 55),(R u109 Z2109 109),Z3591⟩,⟨Z525,(R u18 Z1308 18),(R u109 Z2364 109),Z3848⟩,⟨Z735,(R Z1525 u62 62),Z2859,Z3963⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,Z965,(R u98 Z1943 98),Z3339⟩,⟨Z352,Z1197,(R u98 Z2158 98),Z3644⟩,⟨Z550,Z1394,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z783,(R u34 (R u1 Z1669 1) 34),Z2922,Z3984⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R u48 Z2013 48),Z3463⟩,⟨Z402,Z1225,Z2223,Z3724⟩,⟨Z594,Z1426,Z2647,Z3916⟩,⟨Z808,Z1770,(R u126 Z2997 126),Z4013⟩⟩,⟨⟨Z305,Z1070,(R Z2059 u112 112),Z3538⟩,⟨(R u65 Z452 65),Z1267,(R Z2270 u112 112),Z3789⟩,⟨(R Z643 u45 45),(R u61 Z1456 61),(R u117 Z2733 117),Z3940⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1814 34),Z3071,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4067,(R u1 Z99 1),(R u1 Z99 1)⟩,Z934,(R u117 Z1894 117),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z336,(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3614⟩,⟨Z531,(R u82 Z1328 82),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3860⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3967⟩⟩,⟨⟨⟨Z172,Z4107,Z172,Z172⟩,(R u18 Z972 18),Z1958,Z3397⟩,⟨Z380,Z1210,Z2174,Z3670⟩,⟨Z556,Z1400,(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨(R u48 Z787 48),(R u98 Z1736 98),(R u123 Z2940 123),Z3988⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4148,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1025,(R u48 Z2020 48),Z3488⟩,⟨(R u1 Z414 1),Z1229,(R u48 Z2230 48),Z3760⟩,⟨Z607,Z1433,Z2670,Z3922⟩,⟨Z815,Z1782,Z3015,Z4019⟩⟩,⟨⟨Z314,(R u18 Z1087 18),Z2064,Z3543⟩,⟨Z488,Z1274,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3799⟩,⟨Z691,(R u61 Z1467 61),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3945⟩,⟨(R u18 Z894 18),(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4050,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),(R u98 Z1840 98),(R u123 Z3101 123)⟩,⟨Z319,(R u82 Z1103 82),(R Z2089 u45 45),Z3572⟩,⟨(R Z510 u66 66),(R u18 Z1290 18),Z2329,Z3826⟩,⟨(R (R Z718 u77 77) u94 94),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u126 (R u117 Z2781 117) 126),Z3954⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4075,(R u65 Z115 65),(R u65 Z115 65)⟩,Z948,(R u34 Z1916 34),Z3324⟩,⟨Z344,Z1185,(R u34 Z2137 34),Z3619⟩,⟨Z542,Z1349,Z2488,Z3865⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨Z185,Z4116,Z185,Z185⟩,(R u18 Z986 18),Z1988,Z3428⟩,⟨Z388,Z1215,(R u123 Z2199 123),Z3688⟩,⟨Z562,Z1407,(R (R Z2620 u55 55) u59 59),Z3904⟩,⟨(R u48 Z793 48),Z1751,(R u123 Z2952 123),Z3996⟩⟩,⟨⟨⟨Z282,Z4156,Z282,Z282⟩,Z1057,Z2040,Z3496⟩,⟨(R u1 Z426 1),Z1236,(R u48 Z2242 48),Z3765⟩,⟨Z616,Z1440,Z2681,Z3928⟩,⟨(R Z827 u112 112),Z1799,(R u127 (R u123 Z3055 123) 127),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4057,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),Z1856,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z329,Z1129,(R u109 Z2097 109),Z3578⟩,⟨Z519,(R u18 Z1302 18),(R u126 (R u109 Z2361 109) 126),Z3831⟩,⟨(R (R Z722 u77 77) u94 94),Z1508,(R u126 (R u117 Z2788 117) 126),Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,Z960,(R u98 Z1932 98),Z3333⟩,⟨Z349,Z1190,(R u98 Z2152 98),Z3639⟩,⟨Z546,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3871⟩,⟨Z780,(R u34 (R u1 Z1663 1) 34),(R u61 Z2917 61),Z3981⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4121,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3452⟩,⟨Z399,Z1222,(R u123 Z2212 123),Z3719⟩,⟨Z588,Z1421,(R u123 Z2634 123),Z3912⟩,⟨Z804,Z1765,Z2969,Z4010⟩⟩,⟨⟨(R Z298 u66 66),(R u117 Z1064 117),Z2047,Z3521⟩,⟨(R u65 Z441 65),Z1251,Z2258,Z3774⟩,⟨Z621,Z1445,Z2695,Z3936⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R u127 (R u123 Z3062 123) 127),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4062,(R u1 Z90 1),(R u1 Z90 1)⟩,Z922,(R u117 (R u109 Z1886 109) 117),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z333,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3596⟩,⟨Z528,(R u82 Z1316 82),(R u126 (R u109 Z2365 109) 126),Z3849⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,(R (R Z2880 u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,Z967,(R u98 Z1944 98),Z3359⟩,⟨Z353,Z1198,(R u98 Z2160 98),Z3649⟩,⟨Z551,Z1395,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u48 Z784 48),(R u34 Z1723 34),(R u61 Z2929 61),Z3985⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),Z2014,Z3464⟩,⟨Z404,Z1226,(R u48 Z2224 48),Z3745⟩,⟨Z595,Z1427,Z2652,Z3918⟩,⟨Z809,Z1777,(R u126 Z2998 126),Z4014⟩⟩,⟨⟨Z308,(R u18 Z1077 18),(R Z2061 u112 112),Z3539⟩,⟨(R Z455 u77 77),Z1268,(R Z2272 u112 112),Z3791⟩,⟨Z671,(R u61 Z1457 61),(R u117 Z2736 117),Z3942⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1815 34),Z3086,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4068,(R u1 Z100 1),(R u1 Z100 1)⟩,Z935,(R u117 (R u109 Z1898 109) 117),Z3317⟩,⟨Z340,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3615⟩,⟨Z532,(R u82 Z1329 82),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3861⟩,⟨(R (R Z772 u77 77) u111 111),(R (R Z1630 u31 31) u64 64),Z2898,Z3969⟩⟩,⟨⟨⟨Z174,Z4108,Z174,Z174⟩,(R u18 Z973 18),(R (R Z1979 u47 47) u55 55),Z3399⟩,⟨Z382,Z1211,(R (R Z2191 u47 47) u59 59),Z3680⟩,⟨Z557,Z1401,Z2594,Z3900⟩,⟨Z789,(R u98 Z1739 98),(R u123 Z2941 123),Z3991⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4149,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1037,Z2021,Z3489⟩,⟨(R u1 Z415 1),Z1230,Z2231,Z3761⟩,⟨Z612,Z1436,Z2671,Z3923⟩,⟨Z817,Z1789,(R u127 (R u123 Z3045 123) 127),Z4020⟩⟩,⟨⟨Z315,(R u18 Z1088 18),Z2067,Z3553⟩,⟨Z489,Z1277,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3800⟩,⟨Z692,(R Z1468 u31 31),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3946⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),(R (R Z3094 u59 59) u64 64),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
