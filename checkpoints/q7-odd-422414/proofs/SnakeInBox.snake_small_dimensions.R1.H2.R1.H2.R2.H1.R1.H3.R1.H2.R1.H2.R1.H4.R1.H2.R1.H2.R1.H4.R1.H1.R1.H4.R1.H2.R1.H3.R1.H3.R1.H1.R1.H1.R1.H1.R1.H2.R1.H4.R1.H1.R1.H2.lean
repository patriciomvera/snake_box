import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2076476 : Store4 := (node (node (node (node (node (lf 548871) (lf 97318524510351) (lf 66526426882073) (lf 3162467)) (node (lf 9731956871) (lf 3825639449) (lf 57731273482311) (lf 131951865233436)) (node (lf 3246879176145877778440) (lf 47834057990151) (lf 62129655578672) (lf 16107044931)) (node (lf 1368103) (lf 53331750412361) (lf 68727262249052) (lf 1368103))) (node (node (lf 2582715319200744800263) (lf 132503030849681) (lf 51133398212635) (lf 3187075)) (node (lf 7674638256168252833928) (lf 32438948806682) (lf 66527500755017) (lf 16643981347)) (node (lf 10404224881745549475850) (lf 14027399367) (lf 63779392733234) (lf 827478)) (node (lf 127005338427527) (lf 1728595) (lf 3326211) (lf 127005338427527))) (node (node (lf 13490069641) (lf 133603213598867) (lf 68725987057741) (lf 133050571571216)) (node (lf 14161436819) (lf 8389107765) (lf 59380809351242) (lf 102266795671606)) (node (lf 8117288054694580748428) (lf 129206375243915) (lf 68727597867093) (lf 15435874400)) (node (lf 58827831877675) (lf 6241853525) (lf 3260709) (lf 58827831877675))) (node (node (lf 13624369291) (lf 30239992635415) (lf 53332488618016) (lf 131951596797976)) (node (lf 10256777027746147745798) (lf 581699) (lf 68727060930605) (lf 12482986042)) (node (lf 6509830173) (lf 15906513101) (lf 66528305946681) (lf 138553901154406)) (node (lf 3020251149) (lf 48934106587207) (lf 3260741) (lf 3020251149)))) (node (node (node (lf 1204359) (lf 96768768688270) (lf 53332287234073) (lf 3342691)) (node (lf 11745222791) (lf 12416639129) (lf 57181517660198) (lf 11677319203)) (node (lf 119307280507017) (lf 127007083520135) (lf 132507057660081) (lf 704590)) (node (lf 56628540137479) (lf 62127843434513) (lf 139104664527069) (lf 56628540137479))) (node (node (lf 13355835527) (lf 32439284441139) (lf 50583642456090) (lf 95667175669776)) (node (lf 5570224147) (lf 103366643826858) (lf 13282196226605860028488) (lf 11677491246)) (node (lf 102814874558611) (lf 15638077641) (lf 134706483716275) (lf 16241279062)) (node (lf 1368201) (lf 63228026216531) (lf 3244301) (lf 1368201))) (node (node (lf 1812062219) (lf 133053390676114) (lf 139103053717661) (lf 10200834072)) (node (lf 85772108734610) (lf 139100906021021) (lf 130307900334251) (lf 12214550582)) (node (lf 8117414157133615890572) (lf 6241755211) (lf 112434676557187076642734132) (lf 16643981408)) (node (lf 58827831861259) (lf 7852433429) (lf 3326247) (lf 58827831861259))) (node (node (lf 112709673787531) (lf 30239925518358) (lf 106993846205060452603936802) (lf 10469269532)) (node (lf 12282175639) (lf 598083) (lf 110016824881924623227781164) (lf 128655343566906)) (node (lf 6509830161) (lf 15906480269) (lf 66528238829624) (lf 138554169589866)) (node (lf 7315267629) (lf 48384350765078) (lf 3211591) (lf 7315267629)))) (node (node (node (lf 2617319431) (lf 3288719405) (lf 136903762026649) (lf 3244397)) (node (lf 44533509398543) (lf 1531963) (lf 127558852821190) (lf 639011)) (node (lf 7969822190145161576596) (lf 5436416071) (lf 132506722107568) (lf 15435874382)) (node (lf 12282355879) (lf 62128917192777) (lf 139104597409980) (lf 12282355879))) (node (node (lf 7305658333200028598407) (lf 63225878470707) (lf 53332555817045) (lf 9664315408)) (node (lf 10403094675) (lf 1548349) (lf 136904835915977) (lf 11677728814)) (node (lf 1286173) (lf 1663051) (lf 134156727763122) (lf 827482)) (node (lf 1908913) (lf 102158438002440724053245970) (lf 3293463) (lf 1908913))) (node (node (lf 5033385995) (lf 3825639445) (lf 138553297895580) (lf 10201096216)) (node (lf 30238247673875) (lf 4094107697) (lf 129207784521898) (lf 128655075131446)) (node (lf 1269911) (lf 5436448781) (lf 139104933028053) (lf 16107044965)) (node (lf 129205167055019) (lf 14295916693) (lf 3309875) (lf 129205167055019))) (node (node (lf 112160656171146) (lf 101167352135830) (lf 15705358563) (lf 10469531676)) (node (lf 819738705199775878) (lf 1745097) (lf 139104396091597) (lf 138550948364346)) (node (lf 10805780625) (lf 43435743043599) (lf 136904835801273) (lf 136355683172466)) (node (lf 26941189349391) (lf 53332287348821) (lf 3162451) (lf 26941189349391)))) (node (node (node (lf 4764852231) (lf 7583703085) (lf 136354006204568) (lf 3277173)) (node (lf 6493974569610265067656) (lf 32439015923739) (lf 127008761233574) (lf 15435874339)) (node (lf 1269787) (lf 7047094345) (lf 64329148555315) (lf 16643981390)) (node (lf 15503646887) (lf 132505178579089) (lf 3187075) (lf 15503646887))) (node (node (lf 9731907719) (lf 92487031319405306755432466) (lf 68725718605901) (lf 9664503824)) (node (lf 12013723795) (lf 8389107771) (lf 16175145161) (lf 131953073193006)) (node (lf 121506572230805) (lf 50033081278475) (lf 66528306159701) (lf 16241279066)) (node (lf 1044936280432230536) (lf 1744981) (lf 3293473) (lf 1044936280432230536))) (node (node (lf 10403045515) (lf 1499191) (lf 53332555735073) (lf 10201333784)) (node (lf 47832447000599) (lf 4026990640) (lf 62129722712109) (lf 138550679928886)) (node (lf 1318945) (lf 14832738507) (lf 138555110105300) (lf 128658296356966)) (node (lf 128654538793098) (lf 16443482325) (lf 3350935) (lf 128654538793098))) (node (node (lf 43433863536651) (lf 3825655861) (lf 860261) (lf 10469769244)) (node (lf 48932092846103) (lf 47834058006599) (lf 1974385) (lf 786499)) (node (lf 352291) (lf 43435675926542) (lf 136904768684216) (lf 352291)) (node (lf 26391433527310) (lf 66526963769431) (lf 3293529) (lf 26391433527310))))) (node (node (node (node (lf 548875) (lf 96218744414351) (lf 66526963769429) (lf 3228003)) (node (lf 96216999387271) (lf 8120639541) (lf 57731273482279) (lf 133051376877596)) (node (lf 84122774184073) (lf 56630151012359) (lf 62129655382064) (lf 16241279043)) (node (lf 30239724199943) (lf 62127843434569) (lf 68727262249020) (lf 30239724199943))) (node (node (lf 11208302727) (lf 16174686353) (lf 50033349713947) (lf 3219847)) (node (lf 1204243) (lf 103916399648939) (lf 66528037642313) (lf 16912449571)) (node (lf 10537361555) (lf 14564270279) (lf 63779392602162) (lf 15435874390)) (node (lf 127005875298439) (lf 50033618231379) (lf 3350935) (lf 127005875298439))) (node (node (lf 13490135177) (lf 102266796662930) (lf 53332555702301) (lf 136349106503696)) (node (lf 7748434236364146507923) (lf 8389107757) (lf 59380809351210) (lf 12214362166)) (node (lf 8117414157133615939732) (lf 13691871370) (lf 68727597867061) (lf 15704342624)) (node (lf 32438747488267) (lf 7852466261) (lf 3309861) (lf 32438747488267))) (node (node (lf 13624500363) (lf 30790016974886) (lf 53332220182560) (lf 133051108442136)) (node (lf 10268893331) (lf 614467) (lf 110016824881924623630630956) (lf 12483035194)) (node (lf 2214797329) (lf 14027432077) (lf 66527500640313) (lf 131957099724906)) (node (lf 7315234859) (lf 48934106587159) (lf 3293509) (lf 7315234859)))) (node (node (node (lf 1204363) (lf 96768768655502) (lf 66526963769369) (lf 3211625)) (node (lf 783705509597364358) (lf 16711622839) (lf 57181517430822) (lf 12214255651)) (node (lf 119307280490633) (lf 15436677319) (lf 132506990739664) (lf 737358)) (node (lf 10846928735012479320070) (lf 62128917192781) (lf 139104664527037) (lf 10846928735012479320070))) (node (node (lf 11208417415) (lf 63225610018867) (lf 50583642390554) (lf 100065222246416)) (node (lf 3422773267) (lf 103366643826842) (lf 136905372803303) (lf 11677581358)) (node (lf 102814874558603) (lf 15638143177) (lf 134706483585203) (lf 16643981398)) (node (lf 1908903) (lf 50033618214931) (lf 3162391) (lf 1908903))) (node (node (lf 2885804043) (lf 3825639475) (lf 139103053652125) (lf 95667712540696)) (node (lf 116558434312338) (lf 12685099164) (lf 129758144512202) (lf 12214599734)) (node (lf 1319067) (lf 7315497035) (lf 139104933028083) (lf 16912449632)) (node (lf 90067113590792198824411146) (lf 14564368595) (lf 3162411) (lf 90067113590792198824411146))) (node (node (lf 112710479093899) (lf 101717107957911) (lf 106994141352965631956762658) (lf 95667980976156)) (node (lf 100615582834823) (lf 630851) (lf 139104396091627) (lf 131953878499386)) (node (lf 10625756950164750401552) (lf 44535523139655) (lf 66527433523256) (lf 133057014022256)) (node (lf 7315365933) (lf 48384350666774) (lf 3162443) (lf 7315365933)))) (node (node (node (lf 4764803079) (lf 3288719377) (lf 136903761928345) (lf 3309933)) (node (lf 2951695242168969052172) (lf 33539064487979) (lf 127558852821158) (lf 704547)) (node (lf 7969822186296669536392) (lf 5973286983) (lf 1085497268139327664) (lf 15704342606)) (node (lf 11745419399) (lf 53331750363153) (lf 139104597278908) (lf 11745419399))) (node (node (lf 1122313) (lf 63225610002451) (lf 53332555817037) (lf 9664380944)) (node (lf 12013707411) (lf 4094124085) (lf 16712016103) (lf 11677769774)) (node (lf 3394471143134332141588) (lf 50033081294923) (lf 133605831098546) (lf 15435874394)) (node (lf 1515657) (lf 102158438020455122562727954) (lf 3326231) (lf 1515657))) (node (node (lf 5033517067) (lf 7852204085) (lf 138553297830044) (lf 10201186328)) (node (lf 47830433718291) (lf 4094107681) (lf 1941613) (lf 131953610063926)) (node (lf 1269903) (lf 7315628109) (lf 138555110105330) (lf 16241279077)) (node (lf 129204361715851) (lf 14832836821) (lf 3309881) (lf 129204361715851))) (node (node (lf 1171471) (lf 101167352037526) (lf 16242229475) (lf 10469621788)) (node (lf 1253401) (lf 1745101) (lf 131957302051020) (lf 639043)) (node (lf 88521223381137) (lf 43985767317574) (lf 136905574121688) (lf 138554706460786)) (node (lf 26941189316623) (lf 66526426882133) (lf 3293523) (lf 26941189316623)))) (node (node (node (lf 2617434119) (lf 7583703057) (lf 136354006106264) (lf 3309941)) (node (lf 7674566190327676371080) (lf 32989308665898) (lf 1908841) (lf 15704342563)) (node (lf 50031738724379) (lf 5436416009) (lf 64329148424243) (lf 16912449614)) (node (lf 15503515783) (lf 132505178546321) (lf 3195139) (lf 15503515783))) (node (node (lf 10268778631) (lf 102816619585683) (lf 68725718605853) (lf 126453501706256)) (node (lf 14161207443) (lf 68723570860085) (lf 16712016073) (lf 133052584837166)) (node (lf 121506572230797) (lf 58829174300683) (lf 66528306159669) (lf 16643981402)) (node (lf 1400875) (lf 5973385299) (lf 3178789) (lf 1400875))) (node (node (lf 11476787339) (lf 31339772796967) (lf 53332287299617) (lf 10201374744)) (node (lf 47832446984211) (lf 4026990624) (lf 68726792478797) (lf 12482797626)) (node (lf 2214830105) (lf 15906480331) (lf 2039929) (lf 131956831289446)) (node (lf 128655344099466) (lf 14832803989) (lf 3178821) (lf 128655344099466))) (node (node (lf 43433863536647) (lf 3825655833) (lf 893029) (lf 10469810204)) (node (lf 48932092911641) (lf 56630151028807) (lf 62129722499121) (lf 827459)) (node (lf 417827) (lf 1712209) (lf 1121530463204868280) (lf 417827)) (node (lf 26391433494542) (lf 53332287348761) (lf 3244381) (lf 26391433494542))))) (node (node (node (node (lf 9518817198302440800262) (lf 792729753094504590) (lf 53332287332377) (lf 3260771)) (node (lf 11745239183) (lf 8120639513) (lf 56631493189671) (lf 136349911810076)) (node (lf 119307280507029) (lf 98531217785703672605851654) (lf 62129386946608) (lf 16643981379)) (node (lf 56628540203047) (lf 62128917192783) (lf 68727262117948) (lf 56628540203047))) (node (node (lf 10134610055) (lf 131953275027600) (lf 50583642456138) (lf 83572547584016)) (node (lf 1812127763) (lf 103916399648923) (lf 13282160193960349040712) (lf 100067235512366)) (node (lf 10537361547) (lf 15638012103) (lf 63228495937586) (lf 15704342614)) (node (lf 1450151) (lf 63227757764691) (lf 3293449) (lf 1450151))) (node (node (lf 900803498022609030) (lf 133053390700723) (lf 68725987057693) (lf 138548129792016)) (node (lf 86321931657363) (lf 8389107741) (lf 59380809154602) (lf 12214452278)) (node (lf 8117414157133615939724) (lf 1679437) (lf 112434528969722038816768052) (lf 16107044960)) (node (lf 58827831894059) (lf 5973385237) (lf 3326245) (lf 58827831894059))) (node (node (lf 9887652997286160605194) (lf 30790016974870) (lf 1859683) (lf 136349643374616)) (node (lf 100615582834835) (lf 680003) (lf 110016382146554406048989228) (lf 12483076154)) (node (lf 53328528744465) (lf 15906611405) (lf 66528238960728) (lf 133056611369066)) (node (lf 4094042157) (lf 48934106488855) (lf 3342661) (lf 4094042157)))) (node (node (node (lf 9799024774) (lf 96218677297294) (lf 103972048106303450790821912) (lf 3309929)) (node (lf 1187857) (lf 136901614297241) (lf 56631426072614) (lf 12482723875)) (node (lf 6789122479188201341064) (lf 13423403142) (lf 132506990739632) (lf 786510)) (node (lf 10847144907794593103878) (lf 53331750395921) (lf 139104127525053) (lf 10847144907794593103878))) (node (node (lf 13355901063) (lf 63225878454323) (lf 50033282596890) (lf 102264245534736)) (node (lf 5570256915) (lf 103366643761306) (lf 132506789404873) (lf 11677646894)) (node (lf 12550627475) (lf 14564270217) (lf 134156727894226) (lf 16912449622)) (node (lf 1515697) (lf 63227757748243) (lf 3211543) (lf 1515697))) (node (node (lf 5033287691) (lf 4094074931) (lf 138553297895628) (lf 100065759117336)) (node (lf 116558702747794) (lf 16912982202) (lf 129758144512170) (lf 12214640694)) (node (lf 1319063) (lf 6241787981) (lf 136905641320661) (lf 15435874405)) (node (lf 90068884478223274941366282) (lf 14832804051) (lf 3309867) (lf 90068884478223274941366282))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 106994141370980030466244642) (lf 100066027552796)) (node (lf 12282159251) (lf 11953940565911115726914) (lf 132507057873101) (lf 133053390143546)) (node (lf 10805813401) (lf 44535523139599) (lf 136905641238745) (lf 136355548954736)) (node (lf 1433647) (lf 47834259308566) (lf 3342667) (lf 1433647)))) (node (node (node (lf 1543626759) (lf 7583703087) (lf 136354006204616) (lf 3342701)) (node (lf 2951695242168969052168) (lf 33539064487963) (lf 1044962122311188646) (lf 737315)) (node (lf 7969822190145161576584) (lf 7047028807) (lf 1990771) (lf 16107044942)) (node (lf 15503581351) (lf 62128917192721) (lf 139104060407996) (lf 15503581351))) (node (node (lf 1188989885655097350) (lf 63225878437907) (lf 68725987057755) (lf 9664413712)) (node (lf 14161191059) (lf 4094124077) (lf 136905372803273) (lf 126455514972206)) (node (lf 3394471143134332141580) (lf 58829174317131) (lf 2007157) (lf 15704342618)) (node (lf 1908921) (lf 14228807826) (lf 3244315) (lf 1908921))) (node (node (lf 9597722763) (lf 4094074901) (lf 53332555800657) (lf 10201251864)) (node (lf 30238247673863) (lf 4094042145) (lf 68727060930667) (lf 133053121708086)) (node (lf 1237135) (lf 3984911095072614334476) (lf 136355885498580) (lf 16643981413)) (node (lf 129205167022219) (lf 16443449557) (lf 3277117) (lf 129205167022219))) (node (node (lf 43431850270727) (lf 100617260679318) (lf 16242262243) (lf 10469687324)) (node (lf 31338296188951) (lf 14228750536) (lf 138554371817676) (lf 704579)) (node (lf 88521156264080) (lf 43985767317518) (lf 136905574121656) (lf 138555109113976)) (node (lf 25841409253391) (lf 48934106603545) (lf 3178841) (lf 25841409253391)))) (node (node (node (lf 4764917767) (lf 11879702673) (lf 51133398278219) (lf 3342709)) (node (lf 7674638256168252850316) (lf 32989308665882) (lf 66528037642343) (lf 16107044899)) (node (lf 50031738707987) (lf 7047159881) (lf 63228563054643) (lf 737366)) (node (lf 100617059360903) (lf 131955422757064) (lf 3227907) (lf 100617059360903))) (node (node (lf 10268844169) (lf 133603213631667) (lf 68725987057749) (lf 128652524994576)) (node (lf 12013756563) (lf 68723570860061) (lf 1925227) (lf 136351119769646)) (node (lf 103914386137229) (lf 99740291179273090748661770) (lf 68727329415253) (lf 16912449626)) (node (lf 32438747504683) (lf 6241820755) (lf 3195173) (lf 32438747504683))) (node (node (lf 13624270987) (lf 31339772796951) (lf 53332488683600) (lf 126454038577176)) (node (lf 47832446984199) (lf 4026925088) (lf 68726792478765) (lf 12482887738)) (node (lf 53328528777241) (lf 13758980237) (lf 66528306077785) (lf 133056342933606)) (node (lf 3288703019) (lf 16443416725) (lf 3195205) (lf 3288703019))) (node (node (lf 9731956875) (lf 8120639543) (lf 958565) (lf 126454307012636)) (node (lf 48932092846089) (lf 56630687899719) (lf 62129454063665) (lf 15435874371)) (node (lf 811043) (lf 53331750412365) (lf 2072701) (lf 811043)) (node (lf 25841342136334) (lf 66526426882121) (lf 3293533) (lf 25841342136334))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 66526963769417) (lf 3309923)) (node (lf 11745222795) (lf 11511308765289750364184) (lf 57181517660230) (lf 138548935098396)) (node (lf 119307817394327) (lf 98531217821732469624815622) (lf 132507057856721) (lf 16912449603)) (node (lf 56628003266567) (lf 53331750412305) (lf 68726725247036) (lf 56628003266567))) (node (node (lf 11208351879) (lf 1466419) (lf 414381199000682522) (lf 85771570872336)) (node (lf 3422740499) (lf 102816351084699) (lf 13282196222757368004680) (lf 102266258800686)) (node (lf 12550643867) (lf 14564335817) (lf 134706483716307) (lf 16107044950)) (node (lf 1515687) (lf 63228026200147) (lf 3326217) (lf 1515687))) (node (node (lf 1812045835) (lf 133053122240658) (lf 105181121517887267174711324) (lf 85772107743256)) (node (lf 117108525703317) (lf 95509714816837451367415836) (lf 58830449360938) (lf 12214517814)) (node (lf 8117414155484147122316) (lf 5436448843) (lf 112434676543674628493180980) (lf 16241279072)) (node (lf 58827026554891) (lf 7852499029) (lf 3162407) (lf 58827026554891))) (node (node (lf 86321394720907) (lf 30790016876566) (lf 63229100089443) (lf 138548666662936)) (node (lf 10268893319) (lf 811075) (lf 110016824868412175078228012) (lf 126456320278586)) (node (lf 6509830169) (lf 14832738445) (lf 66528238960696) (lf 136355146301546)) (node (lf 3288702989) (lf 48384350765126) (lf 3162439) (lf 3288702989)))) (node (node (node (lf 1105927) (lf 1450033) (lf 103972048137830297449857048) (lf 3342697)) (node (lf 44532435656719) (lf 16711622809) (lf 128108608643239) (lf 548899)) (node (lf 7969714099905612644488) (lf 1646665) (lf 132506990543024) (lf 827470)) (node (lf 10847144912192639614982) (lf 62127843418129) (lf 139104597410012) (lf 10847144912192639614982))) (node (node (lf 13356032135) (lf 32439284424723) (lf 1810525) (lf 9664225296)) (node (lf 10134659219) (lf 102816283967642) (lf 16175145191) (lf 11677679662)) (node (lf 12550627467) (lf 8560262142083443769480) (lf 134156727894194) (lf 786522)) (node (lf 1450121) (lf 102157552558725185994768402) (lf 3277079) (lf 1450121))) (node (node (lf 2885902347) (lf 4094107701) (lf 121510263619740) (lf 102264782405656)) (node (lf 1237015) (lf 16912982172) (lf 129758144315562) (lf 126456051843126)) (node (lf 1319055) (lf 7315529805) (lf 139104664576213) (lf 15704342629)) (node (lf 102816082649227) (lf 16443416787) (lf 3162419) (lf 102816082649227))) (node (node (lf 112159850864778) (lf 101167352135846) (lf 133606435250403) (lf 102265050841116)) (node (lf 12282159239) (lf 1679561) (lf 139104127639757) (lf 136351925076026)) (node (lf 10805813393) (lf 44535523106831) (lf 136905641107641) (lf 138554572243056)) (node (lf 26941189349415) (lf 1777753) (lf 3244369) (lf 26941189349415)))) (node (node (node (lf 2617368583) (lf 3288702993) (lf 119311240331416) (lf 3285391)) (node (lf 114910844559497) (lf 33539064422427) (lf 127558852591782) (lf 786467)) (node (lf 7969822190145161560200) (lf 5973352521) (lf 64329148555347) (lf 16241279054)) (node (lf 12282290311) (lf 101553901350691461164236816) (lf 3162371) (lf 12282290311))) (node (node (lf 84122371432583) (lf 92487031301390908245950482) (lf 53332555816989) (lf 9664462864)) (node (lf 10403111059) (lf 4094124061) (lf 16712081641) (lf 128654538260526)) (node (lf 103914386186389) (lf 58829979639883) (lf 68727597867123) (lf 16107044954)) (node (lf 1908873) (lf 16242073746) (lf 3326235) (lf 1908873))) (node (node (lf 11476770955) (lf 7852236853) (lf 53332555800609) (lf 10201284632)) (node (lf 47830433718279) (lf 3825606689) (lf 62129722712141) (lf 136351656640566)) (node (lf 87971266216078) (lf 14027432139) (lf 138554908754132) (lf 16912449637)) (node (lf 102266259726474) (lf 14564368533) (lf 3326269) (lf 102266259726474))) (node (node (lf 43433863553039) (lf 1515577) (lf 827491) (lf 10469720092)) (node (lf 48930482233367) (lf 1630279) (lf 138554573168844) (lf 737347)) (node (lf 319523) (lf 43985767284750) (lf 136905573990584) (lf 319523)) (node (lf 26391433527334) (lf 53332287348809) (lf 3211609) (lf 26391433527334)))) (node (node (node (lf 4765048839) (lf 16174686383) (lf 51133398278171) (lf 3252619)) (node (lf 7674638256168252850312) (lf 32989308600346) (lf 62129454243913) (lf 16241279011)) (node (lf 50031738707979) (lf 5973286921) (lf 63779392733266) (lf 786518)) (node (lf 127005875364007) (lf 114912656949392) (lf 3293443) (lf 127005875364007))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 53332555767837) (lf 131951059927056)) (node (lf 14161240211) (lf 4094074909) (lf 59930565173291) (lf 138550143057966)) (node (lf 6936696433977169445004) (lf 99740291233316286277107722) (lf 68727329415221) (lf 827488)) (node (lf 58827026571307) (lf 7852433491) (lf 3227941) (lf 58827026571307))) (node (node (lf 11476885643) (lf 31339772698647) (lf 53332488683552) (lf 128653061865496)) (node (lf 10256632912558071889926) (lf 3758489632) (lf 68727060930637) (lf 12482953274)) (node (lf 2214830097) (lf 14832771277) (lf 66528306077753) (lf 136354877866086)) (node (lf 4094009387) (lf 9003002018649834406036) (lf 3227973) (lf 4094009387))) (node (node (lf 96216999387275) (lf 66524279136281) (lf 1892455) (lf 128653330300956)) (node (lf 3246879176145877778452) (lf 56630687948871) (lf 62129655578704) (lf 15704342595)) (node (lf 1315106070263595042) (lf 62127843434573) (lf 68727329235005) (lf 1315106070263595042)) (node (lf 97318524510375) (lf 48934106505241) (lf 3318163) (lf 97318524510375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a23bbc47b09cd 0xdca3bcc21b042a 0x1d2438c877b870a 0xc9c17a477d8eda) (w 0x1d0424e87488eff 0x1e0e23784908f03 0x15a23c2c49d0ac9 0x17fc2e14787850a)) (q (w 0xbb43c4c17f0bc6 0x1e3613e85688f17 0x1e3e13a81a704e1 0x1dfa3c8c16d0ce9) (w 0x1274282479386ae 0x1e5e30f86108f2b 0x1e660bf84e70b7e 0xbb427387970bbd))) (q (q (w 0x1e5e0e8820c89cf 0xaa23cdc1bb0559 0x85416f479d847a 0x1cdc21b86808f3f) (w 0x1e8e06782708f43 0x1e96246818104e9 0x118a3d3c1c503f1 0x10dc3c847a987f2)) (q (w 0xfe4205871d0caa 0x1e460ac846308c2 0xb7c23185630a09 0x1eb6120800c8f57) (w 0x16ec2e7c6210b9d 0x98a11bc17f046e 0xae416c47af84fa 0x82402e84ce8f63)))) (q (q (q (w 0x1ed6275850a8f67 0x14c23dbc19f0925 0x67c10347b98a96 0x1b1c13e872a8f77) (w 0x1efe0cf82748f7b 0x1b2c36383f90dad 0x1b2c13e87488f83 0x1f1614682708f87)) (q (w 0x17123e3c5db05d9 0x1e222d1c17f0b46 0x15da128c2ed04a2 0x6ac2bc45c58a96) (w 0xaac02f82a88f13 0x11e42b387548f93 0x4bc096800c8f97 0x1f3e0e882068f9b))) (q (q (w 0x13323e8c54b0a5d 0x12ac3b747d388de 0xea421447d58ec2 0x1f662a585728faf) (w 0x1f6e39384ab0e45 0x125a3eec4f10a1d 0x125a3efc195095e 0xea439947e1833e)) (q (w 0xadc34347e38eba 0xb1416e47e58572 0x1a0c15b86ec8fcf 0xf6c09c80cc8fd3) (w 0x119c3a141398162 0x1fb60e782088fd7 0x9c23f7c1ab0a21 0x1fce07287f18476))))) (q (q (q (q (w 0x1fd6193832b0a21 0x1fde35683f90d79 0x19e43a5843b0e5d 0xaf40e2829e8ff3) (w 0x1ff610982de8ff7 0x1ffe02b805b0131 0x1cca400c4d30a19 0xaa2401c6c9030a)) (q (w 0x165a402c1bb044e 0x142dd88078c42 0x6fc0e3880982fe 0x202e24d8566837f) (w 0x15a2406c5390ad1 0x7140fe480f8816 0x204e1eb80cc9023 0x165e2cc85970009))) (q (q (w 0x19922ccc5350b05 0x1af240ac27b04fa 0x1a9240bc6ef038a 0x14dc2c2481984fa) (w 0x203e13f880e9037 0x133240ec1850919 0x174268481f89a6 0x9f416f405d80b6)) (q (w 0x208e24e856a9043 0x1d12412c4eb0999 0xac42c948278436 0x13ac2c748298a6a) (w 0x20b613e873a9057 0x1552417c07303f1 0x14d42c9483187aa 0x82241ac42f1067)))) (q (q (q (w 0x8c414e4837834a 0x20ee0e284c49073 0x165241ec5350b21 0x12b4285483f89a6) (w 0x210e269850a9083 0x15a22f8c6210be1 0x126c24348458a6a 0x17ae31085ea908f)) (q (w 0x15aa424c5370e35 0x2136288884b8936 0x18fa427c5510b25 0x854428c6b90426) (w 0x1de4428485383da 0x21560c0826690a3 0x140a42bc4d50b0d 0xf4c17a485989aa))) (q (q (w 0x142c0d8850e90b7 0xf5419682f490bb 0x2186113827490bf 0x15a2431c5570ae5) (w 0xaba432c5370802 0x126c2bc4867844e 0x15cc0da857690d3 0x21b60e9820c90d7)) (q (w 0xbb400288070bb5 0x8a411788088bb7 0x21be232852e900f 0xaba438c23d04e9) (w 0xf542c74873847a 0x21de0c2872290eb 0x21e638e811b0ce9 0xc32020c04105e9)))))) (q (q (q (q (q (w 0xbcc229487b8646 0xe54231445188a2 0x21f61ec852c88a7 0x14ca43fc5930d7d) (w 0x14dc2b44881847a 0x221621a84249107 0x221e19983390bb5 0x22261948321092d)) (q (w 0x1b1a445c2c505b5 0x1302446c6c90752 0x12ac288488f89aa 0xeac1d185da9123) (w 0x83c24d85109127 0x225614282df0ad6 0x10aa44bc337098d 0x20dc1064899886a))) (q (q (w 0x226e16a8586906f 0x227624f839109fd 0xab4288858b09ed 0x14cc0cc8243034a) (w 0xc841da84930a5a 0x133418682f1064a 0x6ac24c489f88de 0x228e23788a18922)) (q (w 0x13441a08061113e 0x90a030c00b08de 0x11bc030853303aa 0x89c13240618016) (w 0x229606c83ea913f 0x1f4453c17102ad 0x22ae06783ea9153 0x2292456c1690c51)))) (q (q (q (w 0x192c35682ff0802 0x22be35280610d6a 0x26404d85090739 0xe1c0b484628a13) (w 0x22ac35888a90c52 0x1ab435882ff0fee 0x1aac03086b5115e 0x11b424348ab8ab6)) (q (w 0x192a457c5ff0c0e 0x22c61f5841101b2 0x21ac1f786ad05fe 0x22ce35a86a50a9a) (w 0x1aac45988ab0d79 0x6cc2ba48ab80c2 0xe1427f48b3836e 0x21ac1f788b0916b))) (q (q (w 0x117a458c6a50a9a 0x1abc33588b7886e 0x58433548b9824a 0x49433548bb824a) (w 0x22ec45c48bd82ba 0x22c445cc6b10fee 0x1aac45586ad05fe 0x124a030c0610d6a)) (q (w 0x22c60cc88ab895e 0x11bc296854f09ee 0xe0423148bb85e6 0x118c1c286b8917f) (w 0x117c21a86bf09d6 0x1f403385089183 0x5940ae86290cd6 0x22cc35788c102b2))))) (q (q (q (q (w 0xfbc20886b10c96 0x1aac179854d10d6 0x142646086aa82bb 0x1aba459c42f08bd) (w 0x142635887f70a12 0x1f41bb83870c51 0xfac067815700e6 0x1ad435686ab05fe)) (q (w 0x142435887f702b2 0x18603088bb02ba 0x22f40aec8c10d5d 0xfbc20886b10c96) (w 0x1aac45c854d10d6 0xbfc1f5406180c2 0x192c06c86ab0a13 0x21ac35a83ef0822))) (q (q (w 0x153429686ad08de 0xde41c088869173 0x3740ab807306ee 0x56435783eb019e) (w 0x1a2435487f702ba 0x1aac35683b90d66 0x28c35582ff0d62 0x57635686b5001a)) (q (w 0x117a45dc4350b01 0x22ec35748bd888a 0x14d42a786bf0d62 0x57405e88c38a62) (w 0x22e4030800d09a6 0x13443d681d682bb 0x8fc46148b98a66 0x22e4237815d0d4a)))) (q (q (q (w 0xd0c030800d09a6 0x19aa030c06105e6 0x10d421b86bf0592 0x21fe21a887f02bb) (w 0x1abc35588c10d61 0x104432586b102ce 0x22e62a6886b07de 0x230e32580cf0221)) (q (w 0x14d42a788bb0d7d 0x231614482729177 0x10d422f48c7832e 0x21fe217887e9193) (w 0xdf42f2c5e505d9 0x17241b985d91197 0xeac250818b110e 0x11941f38487091a))) (q (q (w 0x1a2435488bb0a5a 0x1abc17f83b90d66 0x1aac356800f09a6 0xdc111809e919b) (w 0x192c35c86290102 0x3641bd8385070e 0x23040ac83eb08ba 0x134c45d887f05fe)) (q (w 0x1abc45d85310486 0x1aac356800909a6 0x1af43fb88cd04b2 0x1ad403088b90d62) (w 0x13dc0cd88aa9173 0xbcc237852d0a9e 0x1eb2030c0611172 0x2c0eb419b83aa))))))) (q (q (q (q (q (q (w 0xdec1b948ab8486 0x23060b3845e9173 0x140a466c2bd0539 0x14d42c048cf870a) (w 0x234e35f852d11a3 0x21ac46ac3ef08b9 0x1af424e84fe91af 0x14a4355838511ae)) (q (w 0x10d435a86b911a6 0x13bc27684d30d7e 0x14c2469c06105ea 0x134c21a88d311a2) (w 0x18417a84ef0d7e 0x22aa469c6af0d62 0x124c01781990336 0x13442ac84b30922))) (q (q (w 0x234c237852d0a66 0x18417a835b09de 0x22ae17f83e680c3 0x11b442348d38d56) (w 0x17fc14786070af2 0xfc432582ed0bc6 0xfbc3fb83f707f6 0xd1435582ff07ce)) (q (w 0x145435986890d52 0x1ad403083a1097a 0x22d435548478d5a 0xf3c43586bd093a) (w 0x134c42382f50796 0x211e35c86b500c2 0x9ca46bc49d090d 0x211c35848d9835a)))) (q (q (q (w 0x236e1e5886a908f 0x211c27682f5079e 0x1fdc469484780c2 0x18435683a1108e) (w 0x15e2423c6b10d6a 0x12cc24988d3834e 0x12cc0cc849291bb 0x152c46d82f491bf)) (q (w 0x177c17648db89de 0x10d426988d08bbf 0x234603088db0d7e 0x13da470c3310849) (w 0x14bc06083b505e6 0x236c423846f11a2 0x234635786b100c2 0xbe249802f0619))) (q (q (w 0x238e24d88db8922 0xe8435687f707cd 0x234445082f700c2 0x186358884708de) (w 0x236a468c4ab0ae5 0x239e23788e5895e 0x163a030c84700c2 0x36c1f648478a96)) (q (w 0x12340c48893110e 0x178c2ff860708da 0xfdc1f8833905da 0xe1417f845d0ef6) (w 0x23ae1c2845c91d3 0x1a92476c5350b09 0x1acc34486a911d2 0x23be0d5827291d3))))) (q (q (q (q (w 0x23a414680e90af2 0x23ac1f783fb0c96 0x1ae435a86b1086a 0x1454474c6ab0d5a) (w 0x1abc17a8345097a 0x1ac447586aa91e3 0x211c435842f07de 0x18447886bf0a96)) (q (w 0x178c17648f18d72 0x23d6232852c91e7 0x12743c284870a6a 0x23e62ac852c91ef) (w 0xbfc35c88f70d69 0x139a47dc6ab11ef 0x1fdc47d48fd83d2 0x1ac435686bd0d6a))) (q (q (w 0xe6428748f191e2 0x23fe254848691f7 0x211c1af84b70a15 0x126c45785e29203) (w 0xe041d1850b05da 0xbfc22e83e706f6 0x145435986890d52 0x1ac421a8345097a)) (q (w 0x18417a89010d7e 0x11b447f48af8d5a 0x178c2ff86070c1a 0x22bc1fb83f105da) (w 0x1ac435586ad05fe 0x145435986890d52 0x13e41a286b5097a 0x22be17a88f10ab6)))) (q (q (q (w 0xfac13b87a31031 0x14a4158816905b6 0x10d435f858f0b2a 0x1ab43fb82ff08ba) (w 0x1aac26586b10c52 0xdec1ab835f0732 0x18445786bd10ba 0x1abc47882f50d6a)) (q (w 0xbfc199877a8f47 0x145435c86ab11d2 0x2352457c6ad0d6a 0x126c285857306f6) (w 0x22bc35582ff090e 0x14b42328061097a 0x1ad435687a30a9a 0x21aa457c6b1086a))) (q (q (w 0x22bc35f884707a6 0x1abc3d1854d00c2 0x23563c286b8915f 0x1ad2474c43511d5) (w 0x18c1a148d591aa 0x23fe26684cb11e3 0x184c27281eb0b09 0xdf417685e30bfe)) (q (w 0x1aac474845d0702 0x10d425e86b30d52 0x23a647b86b48bc7 0x10d447bc58f0d7d) (w 0x240e22e8901885e 0x23a442e837b0d5e 0x1af435586b10fee 0x23a603088af0d5a)))))) (q (q (q (q (q (w 0x241623283310995 0x14d41dc85e31175 0x1fdc357854f0d7e 0x22bc3d188e90d62) (w 0x1e8e21784608bc7 0x1dea457c2ff06e5 0xa8c0eb48bb85fe 0x1fdc24d856491d3)) (q (w 0x23c2483c6bd11b6 0x11bc26587d305e6 0xa6a478c5e300c2 0x12cc46d49098572) (w 0x18c474859511f2 0xbd41ac87d30a66 0x18423784cb11e2 0x12ac28545e38bc6))) (q (q (w 0x23c613d82de91d3 0x242e138802b04dd 0x332486c29f0d4d 0x5e40e6490f8166) (w 0x129623c84a4839b 0xc1a2a3c47d0a8d 0xb8c19f430785c2 0xcf6171833c867f)) (q (w 0x12a2253c479094d 0x11f42a444a988f2 0x151623e85448a93 0x62a11cc17b0471) (w 0x11ec271418b82ee 0x13a623d84e889c7 0xeca272c47b09c9 0xb941d743b385ca)))) (q (q (q (w 0xec617283b0875f 0x63a0e5c1790395 0x5dc0c6418f82ee 0xc161708304831b) (w 0x11a2235c17d08d5 0x5f4236446982fa 0x21b6043886c88db 0x8da463c0eb118d)) (q (w 0x5e40df423782f6 0x221e1718886837f 0x2292449c2e51125 0x167c00248a587f6) (w 0x16862d080048b3f 0x122cdc59b0009 0x16ec0bf40058b3a 0x16ee2de817e8b3b))) (q (q (w 0x5fa2dec5bf02fd 0x170c0bf45bf8b82 0x17062ee82ec82ff 0x1802176c5e105d9) (w 0x18842f345c38c42 0x16ae31085aa8bbb 0x172a2e3c6210b8d 0x188c2cd45cb8c42)) (q (w 0x16ee31185ba8b37 0x180a2e0c6230b81 0x187c00245e18c3e 0x16f630f85bc800b) (w 0x18122efc61f0bbd 0x185c2df45e78c2e 0xbb630b82ec8b7f 0x16c22d2c5ff0b49))))) (q (q (q (q (w 0x17fc2dc45b18bfe 0x17ce2ff85f28b73 0x17f22fcc5ff0bf1 0x17fc2cf45fd8bfe) (w 0x17fe2ff88f28b3f 0x16ca2d3c5d90b4d 0x17642db45b38bb2 0x17262ec85c88b6f)) (q (w 0x16822ebc5d90bad 0xb9c23545a18bb2 0x11a6173846888d7 0x11aa236c2e708d9) (w 0x11dc234446b88ee 0x11b623b846c88d3 0x17661fe83f30bfd 0x2332300c337115d))) (q (q (w 0xadc16d46038236 0xed4060852e8c0b 0x187e18b878a8c2f 0x1e3a310c4a10f15) (w 0x76415746238176 0x23361388818915f 0x224a2e8c59f0ba1 0xf3443e48f38092)) (q (w 0x14bc1e7853290fb 0x244610d8502879f 0x17342cb811d0395 0x78c1a985ff0f8e) (w 0x10b4025830105f2 0xdcc26084c7084a 0x1a2435486b306ea 0x49c1554913866e)))) (q (q (q (w 0x245e16185a2922b 0x176a48cc54d11a1 0x3248dc30105f2 0x1e2a48ec0ef01da) (w 0xe8447a491f8946 0x248e23284c09243 0x762471c46511c5 0xe8429849258f92)) (q (w 0x24a608c842c924f 0x9c2495c22710dd 0xb72496c23f01da 0x12ac288892f841e) (w 0x1d418183769263 0x180c28d842880eb 0xac416e43038b0a 0x24d606c83e89267))) (q (q (w 0x10b249bc0270019 0x221a49cc3750092 0x14d428f493b85f2 0x183249fc465127b) (w 0x13ac47f460d8bfe 0x13942ff86129283 0x250e30584a48c27 0x137c3c549458b76)) (q (w 0x135427f494789c2 0x1544279858e9293 0x253625588da9297 0xb724a7c5350aed) (w 0x46c18149518572 0xbfc24343038876 0x14d429b88f692a7 0x188e060862291ef)))))))) (q (q (q (q (q (q (q (w 0x255608c82270555 0x10924abc25d0a45 0x15542c74959866e 0x240403084f292b7) (w 0x11744aec2f50a9e 0x257e35c83850d76 0xdd4180804b1125 0xcdc48984c70ef6)) (q (w 0x244e1c286890d66 0x244c35b846f120d 0x10c42ff860708d6 0x1ab42b2845d0946) (w 0x1aec35e86a90d66 0x235423f86ab070a 0x257c1a286b90d7a 0xdd246ac6ab0d5e))) (q (q (w 0x214419b809d00e6 0xd8428186b7041e 0x2404269836909de 0x258635c838508ba) (w 0x25824b1c3590995 0x1aac4af88d50a6a 0x22b416e48d58d5e 0x1434285820f0732)) (q (w 0x10bc2ca82b1115b 0xdec285495f89e2 0x13c44af845d12c3 0x11ac17e83e692bf) (w 0x5fc2e183a10bfe 0x1194141859d0a5a 0x1a9c26284c10382 0x10cc480887f09a6)))) (q (q (q (w 0x1aec34486a90d66 0x11c423f84a492cb 0xe842e0852d0c16 0x1174212831906fa) (w 0xbd41dc854f12ca 0x15a42b2849b12be 0x1aa435986b7066e 0x13e435d86af0d56)) (q (w 0x5740eb84cc92bf 0x10bc48085950a4e 0x21741bd890292cb 0x240e2f180610a4e) (w 0x132c1a0896511c1 0x178c1d0890311fe 0x1abc35e895f00c2 0x246a1a0c6ad0d76))) (q (q (w 0xe8414e83e7023a 0x11941e7852d044e 0x131426082f50392 0x134c27886a70562) (w 0xf1c480887f0b26 0x1aa4359842f0866 0x21fe19b85350d12 0x131c26081e309d1)) (q (w 0x177c23286111237 0xe8c1c0837d0a5a 0x21fc212845d0742 0x1afc35486b3066e) (w 0x23fa43fc53509f2 0x184481882b12c6 0xd0429a887f0d6e 0x1afc35786ab0d5a))))) (q (q (q (q (w 0x134c49143418d76 0xac425788ac9207 0x248e21784f10b2a 0x23524afc16108bd) (w 0x165246ac6bf0682 0x23320aec42f02ba 0x15a42918277044e 0x1ab41f480cf11ee)) (q (w 0x258e05285a0919b 0xcdc262842d009e 0x221c49c85a092cb 0x25942348525014e) (w 0x179430388cd09a6 0x10bc21984310bfe 0x117417f82f90602 0x1ae41c283e707d2))) (q (q (w 0x1aac34486a90d66 0x1792466c6ad0752 0xbe4180843312ca 0xcdc1f383e9084a) (w 0x13ac17a86b70772 0x1aa435984d309e2 0x230c1f449398d12 0xf742b48277050a)) (q (w 0x10bc480895b11ee 0x1af41d489390a2a 0x1172461c6b10d56 0x23de1f3842506d6) (w 0x1ab41d488cd1186 0x230e35e86ab0d62 0x1dec183c019060d 0x15924b3c38506ea)))) (q (q (q (w 0x246c2338517094a 0x17042ef860b0c22 0x145e19b8959074e 0x23da461c8c30d7d) (w 0x230c46a491b8752 0xbd2461c6af0d62 0x165446ac4490896 0x238647084ca92d3)) (q (w 0x25ae2f1846f0742 0x259c3bd848109fd 0x1fdc461496d8982 0xfbc47548c38d62) (w 0x18524b7c6b90d62 0xfbc46649718b46 0x1052466c6bd0d62 0x1aec4ae897385e6))) (q (q (w 0x1aac358896f119a 0xea435648cd8d7e 0x13ac35b895d92b2 0x88c287496f8d7e) (w 0x11741bd83870c52 0x21d61e9887492eb 0xfbc358896f12e9 0xcdc47a84c092df)) (q (w 0xbd42a783cb11eb 0x134c03084f10d6e 0x25e643a841492ef 0x1aac4b786bb12ee) (w 0x1abc46188cd0d7e 0x1ab41d4893892df 0x24e443a895a9273 0xd0249cc3ef0a2a)))))) (q (q (q (q (q (w 0x25bc217893907de 0x1aac35888c3119a 0xc1a1a0c6bf0d5e 0x17041ba83730bd2) (w 0x192a183c40708aa 0xdf428b48c382ce 0xb6a28bc45d0702 0x127423448cd82ce)) (q (w 0x93412785210ace 0x137c2ff860702fe 0x100c2c0858509c2 0x24e629b88eb080e) (w 0x24e44b7c4d50b01 0xc1a49cc4350a6e 0x147c2b483a9083a 0x5fc234853b0506))) (q (q (w 0x128c10c85ff0c0e 0xe1427f8503093a 0xd02183c4310866 0x1aa434486bd1272) (w 0x1de43d549778d66 0x102c335864b02e6 0x5642308463086e 0x25ee3fb88ea8ef3)) (q (w 0x14544ad84d3060d 0xe143bc897705e2 0x24e435f897b085e 0x1acc35486890d7a) (w 0x1e1429d817e860f 0xe144b6896709b2 0x10b402489629273 0x6449c83a907d2)))) (q (q (q (w 0xc1c19b877b06ea 0x17fc2f285e90fee 0x25ec21984310b82 0xe143bc8977061e) (w 0x1af434486a90d66 0xc1e30884e48033 0x139635f84eb12e9 0x15942c0849b1085)) (q (w 0x11741bd84e50a6e 0x93c26e817e89cb 0x220c2ff85810b0a 0x256428b83a70a6e) (w 0xe041be84e50d6e 0x1aa435987f708ba 0x6435c86bd0d12 0x5cc44a864a89cb))) (q (q (w 0x118c1bd83870c52 0x256a1a0c34102b2 0x259435b451785e2 0x1a2435484d309d6) (w 0x18a428b83408c53 0xf9c18082f90bca 0x1acc35683a907d2 0x10bc35e85150d52)) (q (w 0x10dc33584310866 0x1ae427284350d7e 0x23fa00cc7f70032 0x2b41d8434185de) (w 0x142a1d8c8851132 0x1432272c3250642 0xb7a28bc50f0652 0xdac2434629841e))))) (q (q (q (q (w 0x11bc1a0896a86d7 0x19ae23788f88683 0x165c215804906f1 0xfac246801b110e) (w 0x17fc3e3860708da 0xe8c1d5845d06fa 0x1ad43bcc2ff11ee 0xbc4187866b11f3)) (q (w 0x1acc25e84eb00c2 0x6435d86890d52 0x23dc1d0897b0d72 0xde2335c7f70d5a) (w 0x24e618083eb002a 0x13c1c0837d1126 0xcdc21584c508ba 0x1acc269866b0d6e))) (q (q (w 0x1fdc35688f70d12 0x1de423786b48cd7 0x178c177830f11fe 0x1a2435486b3097a) (w 0x1de647b83a10d76 0xde426382ff08d5 0x165c024804f12b7 0x17fc3e386071272)) (q (w 0x10ac22e838106fa 0x19ac3bc86b7066e 0x1ab447b83ab0746 0x6434486a90d66) (w 0x1e0c35b466b8fee 0x258e23784ca8ef3 0x25962b582530a8d 0x15924b3c199092d)))) (q (q (q (w 0x10743bd496592ca 0x244c3bc496b87ce 0x181c35d86b508d6 0xbfc35486b30bfe) (w 0xbb430c89650936 0x1acc4b582f705f2 0x10c421a84330d52 0xc3c43f890685db)) (q (w 0x119423586070bfe 0x13ac35b83370982 0x10cc35486b309a6 0x1aec21a86bf0862) (w 0x1ab417686b90d6a 0x1af400c866b0fee 0x206427289668ef3 0x153c2b482f5095e))) (q (q (w 0x248c3bc89010a6a 0x1ad421a86bf0d76 0x1fdc35682ed0d72 0x1de635e80190cd6) (w 0x1ada40cc46f1281 0x21fe26984eb098a 0x16540ae82b11219 0xe04449804b10fe)) (q (w 0x107c49c837306f2 0x1de417f83e7083a 0x1acc35682ed0d72 0x10cc21786bd0d12) (w 0x6433584350d7e 0x66413940198fee 0xd341a483728097 0x13400a85a085db))))))) (q (q (q (q (q (q (w 0xeca335c37706e6 0xece1f383eb0152 0x17ee2ef85fb088d 0xddc1b9804d067d) (w 0xd761ae809a867f 0x13fc282835311f9 0x1aba3bcc49d0d7b 0x168c30740198032)) (q (w 0x15a416985848fef 0x1264192849290ff 0x258c1ac88fe864b 0x14a42c848fd88de) (w 0x241e12382ae9203 0x2436193832b0f69 0x754489c12b0559 0x2dc05e82709247))) (q (q (w 0x25d61d083e692db 0x1ac24bbc5610b09 0xc0444340198032 0x25f611e826e92f7) (w 0x25fe2b4882905b5 0xb6a4c0c5a30c39 0xdec230498384ee 0x1182498c931130b)) (q (w 0x17ac3e34987870a 0x18342534989867e 0x68c12482749317 0xfbc2bb498d81de) (w 0x117c4c8c277131f 0x9dc16f499385b6 0x10f41f8845c932b 0x124419188da932f)))) (q (q (q (w 0x104c20882f49333 0xf4c1af877e9337 0xbc425a88628eff 0x14340d68578933b) (w 0x26861478578933f 0x192c35e89a38936 0x118c1e083fb07ee 0x15f435486b308c2)) (q (w 0x9dc3148516934b 0x26a615c82da934f 0xaa415680bd048d 0x16742e581ca9357) (w 0x26be11d8274935b 0xc041c2866b07d9 0x2ac46888870d72 0x11a428f85250a6a))) (q (q (w 0x17941d4868908fe 0x1acc19985ff0c0e 0x126c24549b18d52 0x221c29a801b0ae6) (w 0xfb426980a50b02 0x1ad423982ff0996 0x221419884291362 0xea448d83f707e2)) (q (w 0x1aec00c86890d66 0x1abc35f8435097a 0x267a4d9c6ad0d62 0x24f24dac4eb0956) (w 0x126c303857308d2 0x25ac17c86bd0bfe 0x10cc21889a508ae 0x15f425e86a90d66))))) (q (q (q (q (w 0x1ae41c283a908fe 0xfc44d846bd936a 0x246c214842507ee 0x1abc00c83a90d7a) (w 0x26cc35884bd0d76 0xa2c2bc46bd8d5a 0x21aa4d2c4b3127b 0x19ac05385230a6a)) (q (w 0xfb422a83f70bca 0x1acc1d482ff07ce 0x10c421986890d52 0x13ac25b899e9363) (w 0x26d601e8114933f 0x6435889b10d59 0x1af435a86bb0d5e 0x1ae424d87b49363))) (q (q (w 0x6c1bd83850916 0xccc2f288870cd6 0xfb41fb83f1014a 0xbfc48d8429084a) (w 0x1a2435486b30752 0x230a4dbc6bb0d5e 0x26dc35648c3851e 0x26cc35e86b51362)) (q (w 0x119426646bd8d62 0x1adc4ae86ba9363 0x1afc357843512bb 0x624d9c6bd0d62) (w 0xbfc35649b78966 0x26dc35a8467090e 0x126c35e86b70d76 0x26ee466864a9373)))) (q (q (q (w 0xa4c11886a5051a 0x15e429a82770a42 0x134c0ae86a70ae6 0x1ad423384c1098e) (w 0xcdc23a86bb11ba 0x1ac435786bd0d6e 0x5764dc80191366 0x57435786bd12b9)) (q (w 0x1aec48d86ac82bb 0x1abc21a815d07de 0x1af615a859c8d4f 0xdec1c287b50d71) (w 0x26ce1bd851092bb 0x9cc4dcc02d10f5 0x5741458199092e 0x26624dec019136e))) (q (q (w 0x4640ab49bf88ea 0x1cc4e1c0cf1383 0xdd41f4842d02b2 0x22b417a49c588c6) (w 0x13ac2ca88750562 0x221a456c42f121a 0xc0417c89c781b6 0x1ae44e2896b07d2)) (q (w 0xea448d8431115a 0x1a24359895d0d5a 0x5741f786bb0d5e 0x1a944db86a70d7e) (w 0x5744db89bf137a 0xea445546a58d62 0x1a9435a86ad0d4f 0x57435d86af07de)))))) (q (q (q (q (q (w 0x1a96237899882bb 0x211a456c37b0a1d 0x186258806111fa 0xaaa48dc28d0aed) (w 0xdf4479495d847a 0x24e444c83790702 0x1adc17f833708ba 0xcac25585e30d6a)) (q (w 0x57400c86890d66 0x23dc1d088eb0d72 0xfbc35884350d5a 0x1a9418788f891e7) (w 0x1aa435984bd0bc6 0xe840ae85150d12 0x23e61f786b111ee 0x13c024860712b5))) (q (q (w 0xe041be88930bfe 0xcdc22e89391132 0xe8c47988f90d6e 0x1acc21a86ad11ee) (w 0x57428a86890d52 0x2522479c3ef0d62 0x25d429648f7870a 0x256e35a847105fe)) (q (w 0x23ce35f88f30d5d 0x178c35a83a11155 0x1ab41f7832b00c2 0x1ac44b588f880c3) (w 0x1a9435a82ff07de 0x57400c88f300c2 0x20ac35c46a58d5a 0x18447c86a5085e)))) (q (q (q (w 0x57447980190a96 0x23d2030c6af0d5a 0xe841bd86b91086 0x1ac44ac845d11d6) (w 0x23cc00c854b07de 0x26dc03086b702ba 0xa3c15889ba8d4b 0x9dc352842f0b26)) (q (w 0x152c35889b70aea 0x256c0ae88f30032 0x642a583ef0d5a 0x1abc030815d11e6) (w 0x16041bd884280c3 0xd02352c43508ba 0x23dc27f86b709a6 0x126c25586b9070a))) (q (q (w 0x1ac421a815d0032 0x141416a84608683 0x149c4704843870a 0x269a293c5e30742) (w 0x6421a85271186 0xccc2ff48c382ba 0xf9c21283f707e2 0x11b429686070742)) (q (w 0x23862328515097a 0xdf402480170bb5 0xde41d183ab0702 0xcdc4ac86011132) (w 0x149a479c2ff086a 0x210c35c4527896a 0x16042c284d30a4e 0x23cc35b88e10a6a))))) (q (q (q (q (w 0x1ad417f84870916 0x1aa4359849b0682 0x10d400c815d0d12 0x15cc00c43418d62) (w 0xb044a3452780c2 0xe14475899707ee 0x1acc2bc88c30d72 0x18400c86890d52)) (q (w 0x14d42c084d30b0a 0x1ac421a83410a4e 0x142c1f088b88d13 0x10d42c084d30d4a) (w 0x1ace11382628d4b 0x256426a86a50d71 0x160434486b7066e 0x1ac421a85270a6a))) (q (q (w 0x1abc35f86ad0682 0x149e2a5886a8683 0x640ae80610682 0x18630b852c8033) (w 0x2942cf415d88ca 0x185e06d82648683 0x1a2623685c30b39 0xbd2181c2bd0605)) (q (w 0xb0c40446a589da 0x1ade2a8886a8d6b 0xbd227ec4fd05bd 0xfec49a46b98aa2) (w 0x210e4a582f48d7f 0xfa41f3801d0609 0x13ac4868978860b 0x17a62e085e89187)))) (q (q (q (w 0x168a470c2f1089d 0x92c11b48f38432 0x17fc30d8544846f 0x216e1ac885a91eb) (w 0x23d247bc9810a89 0x16041c582570786 0x2ac2cb48f98b0e 0x243443a82f4926b)) (q (w 0x6b4288490d89d6 0x25ca4adc5751297 0x904157496b85de 0x25d6113852492e7) (w 0x24d24bcc5ff0c35 0x72426349358092 0x268625989a08393 0x131a4d3c37b08c5))) (q (q (w 0xa0c2d149b788d6 0x26f617984f29377 0x13f623184fd0ad5 0xf9a4dfc3a907d1) (w 0xb5c2b549c58752 0x6600c86aa9393 0x15ca355c7ad0555 0x173c11c45898b12)) (q (w 0x163c3bf85728b9f 0x142c2b6858e9397 0xf542ab49cd89e2 0x10a24e7c5750aaf) (w 0x126c28249d18236 0xac05d800c93a7 0x82c0d0847093ab 0xb2433649d783a2))))))))) (q (q (q (q (q (q (q (q (w 0x276621a84370db2 0x7e24edc1230019 0xadc16e49dd8376 0x278614286d693bf) (w 0x13424f1c1d1055d 0x6ec10449e588de 0x276e09289da93cf 0x117a4f4c1d5055d)) (q (w 0xa1416d49eb8816 0xa0c16082da93db 0xb6c129858493df 0x8442ce49f18582) (w 0x27d61a784e893e7 0xb6a4fbc43712bd 0x1f724fcc2b30502 0x8440bf47dd8732))) (q (q (w 0xf541e5852c93f7 0x27fe041820a93fb 0x1592500c46f13f9 0x76c1064a038a6e) (w 0x26064c08546940b 0x1344266835b0685 0x1064178841a940f 0x106e4bc89648833)) (q (w 0x5224b2c2410555 0xbd24bcc1450162 0x11bc50089990656 0x28260ca82069403) (w 0x282e15680bd0551 0x1fea506c06f0281 0x8c429047fb8236 0x28464338524941f)))) (q (q (q (w 0x832509c4d30a05 0x2e40064a158302 0x28661218532942f 0x9ca483c1cf120d) (w 0x59c32b4a1b833e 0x287e0e281f6943b 0x288615b815f05b9 0x131a511c0c50221)) (q (w 0x75c2684a2588ca 0x28a61958496944f 0x2022515c21503ed 0xd942274a2d830e) (w 0x28c61188522945f 0x98a433c1bb10cd 0x8544784a338462 0xb9c23b8808946b))) (q (q (w 0x28e60f7829a946f 0xa424c4a3b84c6 0x2c0784a3d804e 0x10043c34a3f800e) (w 0x9bc0778a168f0f 0x6143a04a4184e6 0x8a415d829a9487 0x2916073800c8577)) (q (w 0x1fd43524a4781c6 0x29260c088608d4b 0x142a525c4670a41 0x152c0304a4d896a) (w 0x152c43589fd149f 0x13341ad84d094a3 0x294e4fe806086b7 0x141252ac2ff06ed))))) (q (q (q (q (w 0x290c3654a578712 0x296616286789487 0x2282529ca5310d5 0xd0c450c007061a) (w 0x29761c2837494b7 0x173252fc2150a01 0x24da0e5c1cb0b3e 0x166104820700b2)) (q (w 0x1622e6c12f0559 0x155249bc2ad1416 0x16542c88a6187b2 0x14bc1e7855894c7) (w 0x14441b084f494cb 0xfbc0874a678a1a 0x29ae192830c94d3 0x14c2536c46f0925))) (q (q (w 0x69c10340bf817e 0xbdc24c4a6f835a 0x14c41e683b494e3 0xe5438a4a738b26) (w 0x10dc3434a75870e 0x1f343714a77886a 0x1b8c21b866e94f3 0x29f621b866c94f7)) (q (w 0xdca53fc4eb0a19 0x21c0064a81866e 0x91c1554a838112 0x19dc222873c950b) (w 0x212438b4a8794ee 0x2a262a585909093 0x26404f836300e1 0x454409810c9517)))) (q (q (q (w 0x224a409c0e70076 0x13ca546c3390666 0x6bc0864a8f86ca 0x4b407181569523) (w 0x2a560e88a069527 0x1fe2493c535124d 0x74453747f9950e 0x2fe05f8964952f)) (q (w 0x2a3e2c88a8f0b25 0x82a54cc19313fd 0x285c012c0250056 0x23541af844e9537) (w 0x6ac2ba4a9d87b2 0xc7c0088034953f 0x442d2817e8023 0x46049809503c2))) (q (q (w 0x76a049c2f3073d 0x29bc0f0c20b00b6 0x1402550c1ad034e 0x2a9610a8aa3893a) (w 0xd2553c52908e5 0x118c1bb831f0026 0x1652009c387012a 0x143201ac591153a)) (q (w 0xcdc1ba431f8956 0x2aa60398208953b 0xbd2555c3370855 0x7142614aad8736) (w 0x2ac62598492955f 0x2ace24981b10415 0x23c255ac42f0b29 0x119c24648f182ce)))))) (q (q (q (q (q (w 0xfe42008658956f 0x19941fd87489573 0x102c32a4abb9572 0x3041244abd8e3e) (w 0x2af4395452b8a56 0xfec3844abf9576 0xfec32f4ac18ca6 0xfec3a34ac38e86)) (q (w 0x16c1034ac58cc6 0x9bc05c824880b7 0x74c3d94ac784e6 0x16e02d820a8f67) (w 0x1a92564c36900dd 0x15e4533857507aa 0x6c40d5820a8d4b 0x2b3625b8a669597))) (q (q (w 0x1fb23f8c0ed0fe1 0x15e455f47ed810e 0x6542384acf87de 0xb8417c898a95a3) (w 0x21fc464498b88f2 0x20fc281487f886a 0xe144758ad3885e 0x2b5e277859495ab)) (q (w 0xadc56cc16105b9 0x1b4165859495b7 0xbcc20b4add86d2 0x2ae455e4adf85de) (w 0x28de0be8a369573 0x23d24c6c0091319 0x5e40e548f588fa 0x2af60b088bc8397)))) (q (q (q (w 0x251a4c5c2ff1315 0x5dc516494788f6 0x188623c8620945b 0x241a05fc241017d) (w 0x2440949078016 0x27b60b389ec9027 0x221a56ec36715b9 0x13ac3694ae18746)) (q (w 0x1e0c237802e95c7 0x1e0e0f5878a805f 0x62a572c4670911 0xe1c322401f803e) (w 0xe1c3394ae78e36 0x7841034ae98c4e 0x2bb617f848a95d7 0x1d82577c3570685))) (q (q (w 0x1172578c71b05fe 0x9d2579c3e7083a 0x16257ac0ed047e 0x17c0ab4af780be) (w 0x18257cc0870412 0x18c0eb4afb90fa 0x133457ec4cb00c7 0x1f4c031896295ff)) (q (w 0x129e3fb84a680c7 0x29043fbc19d0019 0x18dc1c4870c9603 0x13341ad84f69607) (w 0x29ae5358498960b 0x2c1e39789bf0e3d 0x14dc3964b098e8e 0xda40384b0b8e52))))) (q (q (q (q (w 0x2c36264850c80e3 0x11c2587c23d14c9 0x8f44be8a650332 0x2c4e1d4851e9623) (w 0x175258ac1a512f9 0x12742b345d58b7e 0x2c661108208962f 0x8f44be802b04e1)) (q (w 0x2c7647985e49637 0x2a3c53189bd0aa9 0xca41938578937b 0x2c860cf826e963f) (w 0x10a4493c9270b09 0x2c9606c82669647 0x9ca593c23104c9 0xe7a594c2890322))) (q (q (w 0xe7e286851109e2 0x2cae2ba858b0a19 0x1b7a596c54b0ae9 0x2cbe37386e10d4e) (w 0x1cba306c60d0951 0x28ca598c70d066e 0x27ac3314b33830a 0x6143af49eb8e8e)) (q (w 0x2241064b358dae 0x122429a892a966f 0xb72495c5670f5e 0x8bc1344b39842a) (w 0x5fa59ec0a51677 0x113259fc47d04a6 0x2d060a1813f00da 0x5b4510ca210cf1)))) (q (q (q (w 0x28c61d48a309687 0x120e2b384831465 0x1d624c7c535131d 0xddc1ba82ff066e) (w 0x2d1e3d88768968b 0x2d2604e81af0135 0x29025a5c23d0a61 0x21458c4b4d80b6)) (q (w 0x2d3e0c9820a9633 0x2245a8c0e702ad 0x14dc2a1868896a7 0x1a262c2858703d2) (w 0x5fc2b081e90b05 0x115c2ff89ef05b6 0x101c20186890882 0x1a2621e85fe8ac3))) (q (q (w 0x1e0a48bc2c1122d 0x1e0e28285010716 0x2d5620184070bfd 0x95c2a388f30c39) (w 0xb6c2b585670806 0x118c26b8b5496af 0x116442b44ff89fe 0x216415c895116ab)) (q (w 0x110421e85e496b3 0x2d7620388be96b7 0x9ca344c4410d11 0xb6a5afc1a301d6) (w 0xc642b24b618f7a 0x1ede0d887b696c7 0x7dc0fc8017031d 0xad415985a2802f))))))) (q (q (q (q (q (q (w 0x129a0c7c21505ba 0x49c1564b658586 0x4a6094800c96cf 0x5a5b4c32505e9) (w 0x1e125b5c59d0b8e 0x171c22f8017078e 0xad42f2859d0806 0xa0c16e81c5031e)) (q (w 0x2c2c50740178f3e 0x3a450d4b6d8e52 0x235c00f848896df 0x214105401f893a) (w 0x16742e3818c96e3 0x28cc1598b738036 0x2dd6118826505b6 0x822273c35309cd))) (q (q (w 0x10d42304b7783a6 0x2dee51e8a6a96f3 0x2d6c4bbc97708bd 0x27bc16d8b5d0b46) (w 0x25de4bb82da93df 0x15d25bec0890019 0x6545584b7f8956 0xc1a5c1c46f1703)) (q (w 0x126c40043078b7a 0x2e1610d8a569003 0x82c0ab87b313a9 0x14bc298808508e2) (w 0x46429a84d30c66 0x16142c3815902d2 0x83c21a82db1646 0xae43d8871d0e3e)))) (q (q (q (w 0xdac22e49d58dbe 0xe841f7849b110a 0x14c42bb857508ca 0x10d42c285350a5e) (w 0x1ef438e87090e3e 0xae439189d504ee 0x48c0ab436b8dbe 0xf3c1da49d581c6)) (q (w 0x249c44243cf8a66 0x1c9419b8927886a 0x2144ea83cf08de 0x19545c3c6330cea) (w 0x5640b3816902c2 0x1c7c38482b905b6 0x261c3934b898e3a 0x24c621a82b91262))) (q (q (w 0x5640b48161170d 0x1ef413d86551262 0x1c74384871f1712 0x1b7c15c86c706d6) (w 0x24c61c3846086d7 0x25440dd820f0411 0xe1c3194b879212 0x1c7c042843508c2)) (q (w 0x8c45c387090e3a 0x2e2636f86c70e52 0x5a43198085106d 0x8c4484871f0376) (w 0x1ca45c486df0d8e 0x33c0c082689713 0x2e225c5c157041a 0x263c2c2436b86d6))))) (q (q (q (q (w 0x7860f08a089713 0xd3c18b83c911e9 0x161c23081330b0a 0x118a1e4c44508be) (w 0xc3247ac71f157e 0x246417a4b8d8642 0x22441cc839b1336 0xf264f883c89233)) (q (w 0x161418b83c30819 0xcdc21a88c906ea 0x2e1c384871d00e6 0x5fc2e585f9039a) (w 0xb6c13e82790b3a 0xa7448481dd009e 0x7b4349872112a2 0x1b1c07982b9044e))) (q (q (w 0x195413d88cc8bf3 0x1c7c15c86c70bf2 0x2e2a2fcc6df06d6 0xa7448481190376) (w 0x5a431980850572 0xdac11386c70dbe 0xdae38f85f902b2 0x202a2fcc4af14fd)) (q (w 0x13bc5754b878a6a 0x21ac596899b0356 0xe2c58e4b8b851e 0x2e4655f8568971f) (w 0x2e4e4cd84ef08e1 0x15225cac43713a1 0x171c2ce43bf877e 0x18cc1f78452972f)))) (q (q (q (w 0x6c410e87270af2 0x14325ccc71f043e 0x10cc2304b9b896e 0x1ebc5b98b26973b) (w 0x120c15982b50462 0x1a4c390872b0f7a 0x1b1c39482310a42 0x2dce4cd85788907)) (q (w 0x2e7e14784f1096e 0x50c0a381731591 0x286400580bd0166 0x164c2ca85290a56) (w 0x2e2c4234147848a 0x83c3de82458a96 0xdac39682dd05b6 0x1b7c36382310e52))) (q (q (w 0x2b2613d82da8a57 0x14ae363852b0caa 0xcdc134801d06f1 0x81c38480730302) (w 0x172c2cb81cd0412 0x9e40dd81dd0b3a 0x47c08e82db0536 0x1c7449782dd053a)) (q (w 0x1b7c34987210dea 0x73629581ed0d8e 0xa720eec1690e3d 0x59c38f452b8232) (w 0x87431945cb8caa 0x55a5d0c1dd1717 0x270c1334ba3819e 0x6ec12287bd053e)))))) (q (q (q (q (q (w 0x56410581810412 0x2e840ee8633010a 0x1b1c1b5872d039a 0x2e960e685cb0dbe) (w 0x8245d3c1bb0535 0x2e845d287290462 0x7340ee8633010a 0x2e620e6c6c70dbe)) (q (w 0x208439582df04ee 0x2e725d2c6c7041e 0x168c2f28b9d86fa 0x1ef42b484070806) (w 0x1c8437a82450e56 0x1b7c15982b50d26 0x164c29a871f0e3a 0x1c240e682b1174a))) (q (q (w 0x2dd2122c36b0e5a 0xdcc281848105a2 0x261c1c288b5083a 0x2e7c29085230e4e) (w 0x91439484830462 0x165438f853509a6 0x1c8438e87090b26 0x1cb40f686c70d26)) (q (w 0x73415a82b106d6 0x9ec31442458dbe 0x2e4439544818caa 0x1cb42c985350a96) (w 0x47c150448386d6 0x81c38e81bb16eb 0x28cc0c0859d0b2e 0x1bd413280d101aa)))) (q (q (q (w 0x8c413d86930e42 0x9ec24084830e52 0xac436382450caa 0x1b7c0e682b3056a) (w 0xf3c2648ad081a3 0x916519872881ab 0x82c104818101aa 0x1b1c0a389d50b2a)) (q (w 0x172c36f836b0e5a 0xb4c31980851742 0xac4068815903ba 0xe5428140d1839a) (w 0x7364ef867481ab 0x164a240c1610e3d 0xadc5b044838a96 0x20e439445cb82c2))) (q (q (w 0x2e8606882ca9723 0x172c5d084831721 0x19d415b88790e3e 0x1cb436386df01a2) (w 0x77416f40d186d6 0x13125c5c20f1716 0xcdc3d7842b0532 0x13ac57587250302)) (q (w 0x2e4636f851709a6 0x60409d8ba304cd 0x21401f820b0132 0x11840b681dd0c66) (w 0x1c9c4758385157e 0x10bc46a8b8b1722 0x19d209dc72b0e3e 0x1b1c3de813b0b96))))) (q (q (q (q (w 0x1c24068836b0e5a 0x4ee36f871d0e3e 0x87431981dd08c1 0x10bc10f8727070a) (w 0x1fd42c485168b97 0xa3c58f4589896a 0x1954042803f013e 0x5640ee81670c66)) (q (w 0x1624393838508c2 0x187a01fc42f11aa 0x9e41e2835103ce 0x4cc09a846108be) (w 0xadc0b082db05ba 0x172c01f867510f2 0x10bc384871f0276 0x1a4c39086f501a2))) (q (q (w 0xdac39686c70dbe 0x6d453f8aa0807f 0x4d621b846081a3 0x1c9c3ed86a5063d) (w 0x8544a8413b8e46 0x294c269859883cf 0x71423643518fa6 0x5400e81fd091a)) (q (w 0x27cc2e185ab01c2 0x99c5198229045e 0x23fa1b5c18504c6 0x161c269850f0732) (w 0xf16237871d086a 0x1ca45b685611105 0x1c8437a84bd078a 0x83c38f82b90d26)))) (q (q (q (w 0xf16391872d0f62 0x11ac38488970e39 0xaec11889f30b86 0xf1439281c51212) (w 0x23341b582130c66 0x1c8434982b90e3e 0x1cb43d882150e4e 0xfc356872b0f7a)) (q (w 0x12a21e2c6df0d8e 0x1c7424488c9063a 0x15862ad851508da 0x122c1bb83810951) (w 0x2cf40f880e1003a 0x8c441c890904d2 0x16ac30785610e52 0x9ec4f985a30b86))) (q (q (w 0x254416d821104f2 0x156c15c86930e42 0x47414e4561830a 0x16742cb871d045e) (w 0x9e40e181bd00f6 0x1bd43d881f703f6 0x61415c86930e42 0x166416b836a8b33)) (q (w 0x1666349872102ce 0x16644a882150ac1 0x158639184bd0e12 0x1242cb807b0e11) (w 0xa7c0fe822f13e6 0x7140fb89090576 0x1c8437a85610e4a 0x1c8c0c282b90d26)))))))) (q (q (q (q (q (q (q (w 0x8bc59e829c8ac3 0x85413b813a8b33 0xae44a882db041e 0xe6447445cb8e5a) (w 0x1f6c2bc899b09da 0xcfa307c47f0e4e 0x17b418a845d086a 0x15e42d184a707de)) (q (w 0x140c24d84e109be 0x9e430783850a0a 0x1a4c39087b104ee 0xc5625e847f0ab6) (w 0x83c10a828f0275 0x59c32a8709062a 0x11fc2e581690c66 0x7da09dc72d0ac2))) (q (q (w 0x24243d8831584b6 0x11ac2698aae8b97 0x27cc39385c3063e 0x8c42e5820f042a) (w 0x1c940e289090576 0x11fc34987210276 0x1c7c1e2872d0ac2 0xfc35686c70dbe)) (q (w 0xf1629a8a0e8277 0x11721a8c46f06a1 0x1cc0ab4561880e 0x21e60e2829a8c3f) (w 0x7ec13480731745 0x2cf6269831e941f 0x1ef44f6836b05b1 0x1c7c34987210e56)))) (q (q (q (w 0x23341b54b6d8d8e 0x11945284b8b85b2 0x152c2ba849b0912 0x1c9a5c8c6c7030a) (w 0x83c10a849b14fe 0x5400e81fb0916 0x70c0de817f0b3e 0x21e414d82690e4a)) (q (w 0x9e45c887290462 0x1bd42cc8b8b04ee 0x61438f86930e42 0x1ab436f8b6d0d8e) (w 0x1f4a5b6c13b007e 0x6ec0e2872509d6 0x16c4070801503fa 0x844114872702fe))) (q (q (w 0xb643d78267042a 0x1a4c390859913da 0xfc35686c70dbe 0x1b7c122871f0276) (w 0x47c38e42458d8e 0xa6c14f88070b33 0x1bd416c821103de 0x60c36f86930e42)) (q (w 0x2e2e01f86ad0d8e 0x9125c8c1ef05b1 0x1cac3de87231716 0xc7c393424596da) (w 0x7dc269820f042a 0x11bc39281c50986 0xbd25d0ca5108ca 0x2e843914ba389e2))))) (q (q (q (q (w 0x1c9427787d29743 0x195443c81bb1336 0x9ec12d829b0b8a 0x2e843638b8b04ee) (w 0xfc356813b0e46 0xefc2924b8b8dbe 0x187423483bf8a42 0x9e42ce85a30b86)) (q (w 0x2e845c882629743 0x8c443c829b037a 0x1a4c3908b8b0e52 0xfc35686c70dbe) (w 0x2e2e2ad813b0afa 0x9125c8c46f14a1 0x151a122cb6d1716 0x102c40788c1078e))) (q (q (w 0x7dc2d1861d06d6 0x6143d78a330526 0x1c221b5c2b3056a 0x7f400a880700f2) (w 0x1bd43d782670526 0x203e15a86930e42 0x11bc2978b870925 0x13a410a87a696db)) (q (w 0x131c261834b009a 0xa4c4038b6d0e4a 0x168c30a86f5044e 0xacc34982b50e42) (w 0x15ac0a38abe970f 0x124c192849b11aa 0x19d4158846f16da 0x1cac36f8245056e)))) (q (q (q (w 0xd020a3c13b0f7a 0x71426382a100a2 0x2e1c13281470e4a 0x5fc2ce85c308d6) (w 0x145440781810306 0xdac39182b3056a 0x1c7c122872b0f7a 0xfc356813b0afa)) (q (w 0x1c8434986df0d8e 0x70c5ba41478dea 0x14e405483af0b3e 0xd062f985210a4a) (w 0x23d451a89f50989 0x167c079816700a2 0x71415080a501c2 0x170c30a834108d2))) (q (q (w 0x5fc2ce85a30b62 0x8c41328a330306 0x1bd41b581470e52 0x1ab436386930e42) (w 0x1c7c09d857d007e 0x1b7c12282b3056a 0x1952028c7bd0e56 0x15cc10a899b11e2)) (q (w 0x1224275849b0e4e 0x112c030846508e2 0x152c54484830892 0x3860c2847f0e3e) (w 0x152438e83c70851 0x542cf80a90a46 0x7ec30e81c3052e 0xb440bf85a303ee)))))) (q (q (q (q (q (w 0x1ca41188a3304d2 0x1c8437a818501c2 0xad4158857d0d26 0x156c15b86750566) (w 0x11bc5578724802b 0x134c224806108ca 0x1c8c2a58a890906 0xb4450f8ba08153)) (q (w 0x38611882b504c6 0x16642cf811d0e39 0xefc23481c50542 0x16742d185c30c3a) (w 0x8c4070818302fe 0x1bd400a80a90e52 0xac42be86930e42 0xadc33a82b3056a))) (q (q (w 0x1b7c12280510ab6 0x4ec01f86ad0d8e 0xbcc43e8842802b 0x6f40fb403f85e2) (w 0x306060824280a3 0x2da2070c4eb0a1d 0x82a09dc46f0a9e 0x2144ea87b30fee)) (q (w 0x161c319867509a6 0x83c0ac81dd02c2 0x27b432a87b112ee 0x5438f86df0572) (w 0x242454189e6828f 0x249c1078227047e 0x51c39283370f62 0x1c2400a86df0572)))) (q (q (q (w 0x1cac38e871f086a 0xfbc0db810e828f 0xe6417a845d018e 0x143c28b850d06f6) (w 0x1c9c319867509a6 0x84c0ac81610b0e 0x1ec44bb820f042a 0xae439589ed0caa)) (q (w 0x20400642458e3e 0xdae0ab88a90683 0x27b432a80e90489 0x51c356871d086a) (w 0x1cb415c871f002a 0x206a0a3c72b0dbe 0x916394871d086a 0x9121d7c4350e39))) (q (q (w 0x1cb415c871f028e 0x29aa0a3c72b0dbe 0x14ac1b5459988de 0x25dc0ac81690c66) (w 0x9c4113871d086a 0x1c7c00a892d01d2 0x9dc36f872d0572 0x1cac0a382850caa)) (q (w 0xae438f872b048a 0x10320a3c6df0e5a 0x2ab2122c5c10bee 0x27c447b440d8732) (w 0x134c2c345b18b0a 0x254410789850a1e 0xae438f871d086a 0x18ca2fbc6df0e5a))))) (q (q (q (q (w 0x83c0fc80770446 0xa6c05582368f67 0x231c0064237853e 0x24b41b587f7824a) (w 0x1954319828d01d2 0x5840b381690cea 0x51c38f85f702b2 0x6445a645f7802a)) (q (w 0x254413b820f101f 0x5436f82b905b6 0x79c35648f58e5a 0x1c9c39686df11ea) (w 0x49458045f78bee 0xdac113852a91eb 0xa34074892d04e2 0x59c0b486550c66))) (q (q (w 0xae438f85f702b2 0x540a386df0e5a 0x17de47689928a57 0x286c137805b1535) (w 0xae42fb48ed833e 0x1cb438f871d086a 0x55a47bc6df028e 0x3a404289d511ea)) (q (w 0x6ec40f858691eb 0xae430784731212 0x89c38f83af0dbe 0x5414680e904e2) (w 0x183c43c87248c1f 0x9c411386df0572 0x183e00a828d01d2 0x117240fc0731381)))) (q (q (q (w 0x183c15c83851712 0xebc38488f50d5a 0x19d432a8633051a 0x5640b0816702d2) (w 0x1cb40a3852b11ee 0x51e38f80150dbe 0x2252068c21f01a1 0x195455f852b934e)) (q (w 0x203a307c71f0e56 0x119c29248f5843e 0x143c28b803491ef 0x54144860e924f) (w 0x270447a80149383 0xa2c00a49c18e4e 0x27b610f872693cf 0x14b44fe823f0769))) (q (q (w 0x8fe2a5852f0b8a 0x8fc4f8c191158d 0x27b400a88ed08e2 0x13ac10f8b9a93eb) (w 0x1c9c4e089e713ea 0x9dc31449c1828e 0x286e5ab82de93eb 0x118c21884070ef1)) (q (w 0x1c8437a872308c2 0x86c3d547798e56 0x67c10580850c66 0x1c2438e83850ef2) (w 0x12f400a857d0e3e 0x3250fc72b13ea 0x67c5754a9b81ca 0x2e5c00f4aad802a))))))) (q (q (q (q (q (w 0xb6c23382190566 0x1c8c24e8a1b05be 0x5412c86930e42 0x2ab200fc6df0e56) (w 0x287c392801f13ea 0x51c2be871f04ee 0x1e624fac6ad1382 0xad41598aa30716)) (q (w 0x1de23ccc2dd0f56 0x12f4384871d070a 0x286e1c287088ef3 0x23b4107871f0f56) (w 0x54356871f0ef2 0x1e123bcc57d0e56 0x1e0c2c884030a6a 0x2a8c158839109a6))) (q (q (w 0x1e0e24e82dd0f56 0x8640bf8a1b09fd 0x127434987210dea 0xa0c3c1871f0506) (w 0x1c8437a8723003e 0x1cac2be871f0d26 0x164422584f2803f 0xb7433a82b10b26)) (q (w 0x11d4294820f13be 0x1b7c476826f0f6e 0x7c00a819f09f2 0x51c4fa87790e4a) (w 0x2cb200fc6ad1382 0xcac46a44ff8362 0x1de62e28b2d0906 0x1e0e2a58a9f1699)))) (q (q (q (w 0x523dbc7a30b29 0x545cc878313e2 0x51c356801f13ce 0x1e0e15882da803f) (w 0x6b40708517006a 0x1c8a4e0c27709d6 0x1e6634987210f32 0x9dc4e0879f0e4d)) (q (w 0x11cc57e88249383 0x1ede49987b693cf 0x1c7c0d887b506f6 0x27d6107814709d6) (w 0x18cc50dc2131265 0x20ac2a782f50732 0x145c01a82cb11aa 0x51c27589f501c2))) (q (q (w 0x7c0f689e7003e 0x7324fac14709d6 0xe6c42041cd91aa 0x18e27580629083) (w 0x544e081a5158d 0x27d42fc81ed00c6 0x1412031c147003e 0x1e6436f49c1870a)) (q (w 0x12f4395857d0e3e 0x18c3938215028e 0x13bc09d4799803e 0x19d446a85950b26) (w 0xc9416e82b1056e 0x11bc10a86df0332 0x117a09dc727002a 0x14e4201851f077a))))) (q (q (q (q (w 0xe4430485e508d2 0x1ca43d5818f0716 0x8543cc847f0276 0x1bd425e80630e4e) (w 0x1c7c36f86930e42 0x18e395801f028e 0x10c1bd83ef065d 0x118422f84e50972)) (q (w 0x10e2ca842f11aa 0x27a09dc0770e11 0x5cc01e81b90a0e 0x10c09d86330446) (w 0x19d415880730302 0x277c16e87a703ee 0x5414486df038a 0x8de11b82da831f))) (q (q (w 0x159c2b583c30a8d 0xcd42018446865f 0x1c242308463066e 0xcbc24d851106f6) (w 0x17f430e84d3098a 0x19d44fd85a30086 0xac415b82b305a2 0x63c1078211046e)) (q (w 0x5412c86930e42 0x145436f81c50afa 0x4ee09d86328087 0xacc0c7c97109d1) (w 0x177a11bc2dd056a 0x121c38483b905f6 0x126c1cc82f50c22 0x143c28b863309d2)))) (q (q (w 0x83c10982110a1a 0x131c269834b046e 0x10c3948467155e 0x1c8437a84f90c1e) (w 0x714395857d0d26 0x10e38f86df0e46 0x1eac1c58391002d 0x10c00bc727042a)) (q (w 0x96434987210dea 0x1b7c395871f002a 0xacc5b540438e4a 0x1a4c39082dd056a) (w 0x1b7c0e2801504b2 0x23788fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(8,1115158413742489773173568653849321029069053966),(9,653661660108608193926243950606),(10,12483739734),(11,2676254138269717435970579394880062168240504864),(12,1425454),(15,102260353122336),(18,96768768532615),(23,1094503917638443208),(26,1139540462124204220),(31,76473745663680669208559829),(32,116561923940489),(33,626472621913330682778507141152),(37,127005942538390),(40,265738769448411174),(44,792729753094414482),(45,96768768655499),(46,129207784038539),(48,134156727894228),(49,1117021912687099936),(56,130302598029450),(58,463914747386011655),(73,117112015749264),(84,5132066197312616961117213856063535),(95,1099011912359174291),(96,116010960470195),(104,1139543209359646895),(106,508966138030718993),(112,1139543212648169648),(148,842259452384067718),(154,436899197002973213),(156,14832328853),(157,79170608947215),(163,16912957526),(174,134156727779427),(191,1819509228529090594),(197,1324087980348203014),(198,1324114368627269638),(199,307042983687564127608225759266),(205,8966176068551625236614),(223,264949393987766175309473398790),(228,481939041164943371),(229,163425616307353245215308726278),(230,76472712452273083355889696),(238,5771632657),(240,8634116660276386717862),(243,563012079788089376),(283,69822328753472697142730784),(284,11289920815357093109778),(287,9335174031210079256759),(290,2434136767347830231678982132613144),(296,2028448957264014187374391117234197),(349,562982392705753130),(374,51132592922694),(385,563013181447299101),(386,98531217830747915955060808),(387,277331515939669825596508438562),(394,2103176550423162380330),(399,1121528814205984944),(402,127008761258150),(414,12175328513094859710474),(415,99740291233318485568880710),(416,80274080784522),(424,75264598447103406402150460),(429,129207784546474),(430,62871706699349633019265160),(437,5903651742052378624145),(463,9335137996364001443984),(471,68725987057750),(472,836885249695074570996701364298),(473,102158438020457321854566470),(479,112434676557185976996626482),(482,1103445137201520695),(484,20771621605571397517263396546982158362),(487,133605830836370),(518,132505379938449),(524,16644776088),(525,20605488388510002600252167781001789506),(552,16913244316),(553,508960090112655377),(564,194620672491619),(565,194621209362531),(566,194621209395299),(576,5771632669),(577,1139547611231649980),(594,1621357445551800392),(595,297137347494842340577020051490),(596,1621361844068098120),(625,13429788193594314407980),(626,132506990485703),(627,2515288693821595332952751874785324),(638,4464621025927824343072),(639,1139547611231355057),(644,463919145969901590),(651,132506990485680),(659,139104933011672),(661,8891875632415135498265),(674,13724918087124272185396),(675,13724936101522781667380),(676,13724936103172250435636),(683,138554908754137),(688,544988887400448073),(708,9335174030110232223920),(715,14351864145614343323654),(716,1094503917570801798),(717,14499438098204019736582),(718,1747451634491162658),(719,14942159955973048975366),(720,15089733908562725388294),(721,1842027226665943074),(722,3318025),(723,3350793),(725,3186967),(728,20771621605572304211709172312961204256),(729,3350807),(731,3350811),(732,3318049),(733,1769969632628015138),(734,1787984031137497122),(735,1805998429646979106),(736,14499591248083033849922),(737,3187043),(738,1139547611231617208),(739,3186983),(740,3350823),(741,4611951761045194137642),(742,103366643761291),(743,14352080331592878678034),(744,11326598117525976858630),(746,1427696060947857442),(747,3350845),(748,122408203798455938494070850),(749,2028448957264014187361744988487686),(750,3187015),(751,14647165200672710262850),(752,3252579),(753,8966176081197418266670),(754,15052993570294320398402),(755,3285347),(756,12064621030353373036610),(757,3187019),(760,3187027),(761,3318099),(763,9187041551993266470944),(764,1139543212648358064),(765,2515266406971510306941989988876316),(767,14942313105852063088706),(768,3948067152569081397327),(769,562999985160208413),(770,32439351377949),(774,297139463225707137219013705794),(777,2271899778577775247328590166507564),(779,391843957598208019),(783,87971266215951),(784,2454431560583041301546289728946210),(785,14161469587),(788,11878727712),(821,1012659133566734209357168435218),(836,122408351372412926619615298),(850,76171514199768163258138800),(851,4243215057748501389391),(853,8965964399367460831366),(857,98410049232934),(858,2535548808413842639672633712525318),(859,139104932790485),(860,1139547611365736648),(862,14315123794700413599778),(863,436896998114123801),(955,13429788191944845393964),(956,9335174031207529119901),(957,508960089509019718),(958,1117024657036886086),(959,14832836817),(960,1117019159009239136),(961,12684034080),(962,544999334170386520),(963,66528238821401),(964,136903694680231),(965,247613398103517356856889933858),(966,66528238829623),(967,12282380438),(968,88518807003216),(969,119311240405195),(970,544997684231667760),(971,1058448728514674830),(973,103366643630123),(974,1094478076094898346),(975,62126165450784),(976,1080949679992873053),(977,121502545084448),(978,6752310054181652938822),(979,481917598943272974),(980,544988887064903712),(981,4464621025927287406624),(982,1094477525801844870),(983,66524144877606),(984,68723436617776),(985,8892127827946350436394),(986,1139543212648366288),(987,9335115404140775604256),(988,1139547611231568050),(989,1040432131049119914),(990,136351656362041),(991,1040432131183337622),(992,136351656386614),(993,136351656443961),(994,1121496924475826326),(995,14315123807345938333762),(996,103366643826827),(997,136347227299896),(998,12550627462),(999,1058448728581857446),(1000,1139547611231699122),(1001,1094504467595583658),(1002,9298280537558256320614),(1003,517964540790104090),(1004,1139547611231748312),(1005,1121524407836917846),(1006,1139543210634641553),(1007,132506654916783),(1008,1044962120432017583),(1009,1089997560506671187),(1010,138548934582331),(1011,68722698223645),(1012,1089973374874959933),(1013,1053905541636317280),(1014,102816149790859),(1015,132505111232679),(1016,102816686727315),(1017,842274297670213779),(1018,132505715417264),(1019,824245053874708626),(1020,16912711773),(1021,4612167953619255418909),(1022,30789479956497),(1023,6494024117452704669832),(1024,132502963200105),(1025,1035927975893524519),(1026,103366642786347),(1027,2028404386284037923462672724082694),(1028,247607957051759257103510880262),(1029,128101225758776),(1030,544998782736703544),(1031,101167352119471),(1032,481917598876090382),(1033,828750302836629639),(1034,136349642858551),(1035,9150422825756194070571),(1036,9335147008513407770828),(1037,563016481593065532),(1038,463924642386993199),(1039,87970996772879),(1040,66524144861216),(1041,544997684231733304),(1042,1139543212648317098),(1043,131947838185489),(1044,139102985822269),(1045,1139544862318485724),(1046,136345482108983),(1047,78618302996522),(1048,136355885498585),(1049,139102986403957),(1050,139100838338653),(1051,11745443982),(1052,517946946456313882),(1053,486447588594638895),(1054,139104060145781),(1055,139102986403949),(1056,1085497268072161425),(1057,76473745650166570851860680),(1058,134698295296056),(1059,1139547611231781084),(1060,1135040155125456974),(1061,128101225529400),(1062,8892267489015641079864),(1063,1139547609688088764),(1064,131953073455153),(1065,131951059410991),(1066,91812979466262),(1067,563012083009683516),(1068,563012083009585200),(1069,121510599155912),(1070,16175169744),(1071,134704738697353),(1072,100616455241779),(1073,9298280542513307254996),(1074,4612231017210057261081),(1075,102814672379947),(1076,136903694680169),(1077,16712106200),(1078,129204361674891),(1079,134156727500899),(1080,1094477526070509718),(1081,1094477526070542490),(1082,139104060383445),(1083,1035875196986581031),(1084,481918149437308975),(1085,14564253830),(1086,133605831188693),(1087,4612231017760484450392),(1088,1094498968359362743),(1089,563016481593032760),(1090,563003285842837578),(1091,2028466290842674116885172300431366),(1092,127007620407462),(1093,68723235094557),(1094,100063276326966),(1095,563012083009732682),(1096,1121528813870252208),(1097,2028466291749516060052333485178886),(1098,8892267458776856264729),(1099,481939042305957930),(1100,563003285842771994),(1101,563009333223628833),(1102,508966138433773641),(1103,98410049232918),(1104,127008761249931),(1105,133606435250374),(1106,436896997308817433),(1107,693638465322098830),(1108,693638465322098827),(1109,463919145969926223),(1110,132506990280785),(1111,8633918497494601515146),(1112,132506655146167),(1113,121502545149984),(1114,508966138500882511),(1115,436899197539844125),(1116,114904267309126),(1117,4169428084752130891850),(1118,563003285641101341),(1119,436897547668758560),(1120,53332488683545),(1121,1139547061341741273),(1122,100616455266454),(1123,12282175623),(1124,563003285842886688),(1125,1010189298781407367250928271426),(1126,53330340937753),(1127,508966138030972976),(1128,1121530463808970968),(1129,136904768684199),(1130,139103053611165),(1131,544997684231815238),(1132,100617193570454),(1133,127558852821192),(1134,136904701657304),(1135,136904701657271),(1136,121509726724252),(1137,127007015641187),(1138,132506655146184),(1139,1094507216374653128),(1140,1121528814205984976),(1141,508960090381549647),(1142,1040432681274704047),(1143,128105454166166),(1144,53330005327897),(1145,15089945614031377539106),(1146,132503500677295),(1147,517972787932577842),(1148,1393959929388077116453983849704481997908934722),(1149,1085497266327126161),(1150,1094504467595583709),(1151,129758144512204),(1152,9335147005764091478195),(1153,130307362480202),(1154,129758143471691),(1155,8929066404873044705419),(1156,68723436568618),(1157,101167352135815),(1158,1139543212648243404),(1159,116560246309013),(1160,62129655382033),(1161,846779545692643467),(1162,103366643826845),(1163,1842040973782655010),(1164,75264598474125004569256081),(1165,1121530462130856089),(1166,12282159242),(1167,20106865608529699711243525526577840162),(1168,134156726853715),(1169,1058449279075721355),(1170,8633923006042299809963),(1171,1139543212715114672),(1172,85218258731082),(1173,73446708122085549928800294),(1174,133603012305043),(1175,11878760480),(1176,436899746691678225),(1177,12683968544),(1178,117570471157442691406618630),(1179,846779546095444138),(1180,396364601266618375),(1181,16617195862012337906097615151594356742),(1182,136904768684215),(1183,134705409056850),(1184,1139543212648317132),(1185,1765472633627656264),(1186,277330306866276256178634063906),(1187,309519165997517732023196090402),(1188,563012083009781840),(1189,132506722107577),(1190,1121528813870399688),(1191,136903694680181),(1192,68723436552224),(1193,468430992672743503),(1194,103366642786331),(1195,4280162584141565976599),(1196,481935743771099215),(1197,1121530463808979152),(1198,1094478076094898330),(1199,53332488683549),(1200,132506990739537),(1201,1094504467595583690),(1202,1094478076094660755),(1203,127558852591799),(1204,1139540461520126109),(1205,16644776141),(1206,101167351947411),(1207,563013732679901276),(1209,1094477525197996179),(1210,98414009008210),(1211,4612231007314788188192),(1212,8117414157133615882380),(1213,16617195862012337906097615703833329682),(1214,1094477526137757862),(1215,9335043359741414146080),(1216,307044495029306091029836169250),(1217,12415631392),(1218,114905475416096),(1219,508960090381475872),(1220,17614299407965097948433072918719152194),(1221,36271648796553706618847303),(1222,1089998115900416135),(1223,136901546647641),(1224,136905572950073),(1225,9187577480348923559968),(1226,12415533088),(1227,563003285574426704),(1228,127558852821209),(1229,136903761952921),(1230,9298280542513911234761),(1231,1139547611097555160),(1232,136904701575321),(1233,136903694426217),(1234,136904701575351),(1235,114905475383328),(1236,68723436617760),(1237,1089974476467519658),(1238,247605539200129040543652265994),(1239,842273746773524627),(1240,129758144053347),(1241,132506721845329),(1242,7969822190145161576593),(1243,13060808273374600577066),(1244,14564253847),(1245,15089981642828732006434),(1246,9335169527061636006076),(1247,517963990832963606),(1248,508963939007717424),(1249,87970459901975),(1250,517963990832963654),(1251,136128068501605072126751667837006543773702),(1252,544992735422455841),(1253,9335174031760506552529),(1254,76473745654662473696542925),(1255,9298280542513307263160),(1256,414381199000559645),(1257,128100688592944),(1258,720662262310920334),(1259,68613440138143526198296711),(1260,57128644878783260614418486),(1261,10537361542),(1262,94011465785358),(1264,1116992766971658265),(1265,1058448728716075162),(1266,1094503917571096746),(1267,626470808782882726412142723246),(1268,1058448728715903115),(1269,8928908745346887942176),(1270,97318524026966),(1271,20771641853318679589327826881414971424),(1272,1089973376754573487),(1273,14315123789751940145186),(1275,53332421574685),(1276,32439150051353),(1277,14905419600110645796898),(1278,133605831155925),(1279,792729752825897095),(1280,1094503917571219660),(1281,563016481593163864),(1282,8633913992245169733770),(1283,129207784259722),(1284,127005405601962),(1285,103366643761299),(1286,544755278406032920444406988938),(1287,48362714629485340047826982),(1288,6899847980174138949714),(1289,130299711848496),(1290,96218677100583),(1291,98416425255046),(1292,8966135548799832473746),(1293,103907003203601),(1294,83569394008097),(1296,702614322387746833),(1297,65288783381671362860073107),(1298,124801751007274),(1299,8670987639222433071242),(1300,1040450824424702118),(1301,62125561430054),(1302,2089335797133173826439968242941962),(1303,130306960687260),(1304,4280162589091381600311),(1305,517946396499173414),(1306,508936997617008665),(1307,3652689537965578338310),(1308,2213875028714240466983),(1309,18136064262251954406039599),(1310,127008760782983),(1311,100065759912075),(1312,101167352037514),(1313,1035927976296177703),(1314,84122774159498),(1315,10268893322),(1316,100615380688935),(1317,522480785875066930),(1318,1121528814205796553),(1319,1139547611231699156),(1320,139104933011682),(1321,136905574211810),(1322,463918595744325646),(1323,508963937799503889),(1324,85770296361021),(1325,1040455772428394696),(1326,508960089509019662),(1327,62129655578671),(1328,136355885498589),(1329,1139547061408858300),(1330,1135043461848514738),(1331,1135039612953886896),(1332,5903647236803349512281),(1333,127008760971398),(1334,1094503917638443174),(1335,12416573610),(1336,127008760971335),(1337,9335151513209392218258),(1338,131947905556497),(1339,1134992874514653275),(1340,85221144526906),(1341,837755298839748666),(1342,6715317457704702402614),(1343,1139543212648366256),(1344,481935193277063238),(1345,11745247375),(1346,8929070911221920907410),(1347,138548934877277),(1348,1139547611231781052),(1349,53198639723788536736989320),(1350,2028466291749516073564784185065478),(1351,1139544862251368636),(1352,6789199044230358679700),(1353,842261101517365390),(1354,1058470169796796554),(1355,129205167136943),(1356,96768768483463),(1357,824242854582894726),(1358,481935193277063182),(1359,136905573728423),(1360,128655344214191),(1361,544997684567400496),(1362,544997684567400495),(1363,134705611301043),(1364,96768768688143),(1365,481935743771074586),(1367,486447590205251631),(1368,136904701657254),(1369,1040455770481934478),(1370,139104060145757),(1371,517972787932479526),(1372,10201538649),(1373,136349643120727),(1374,68725987016733),(1375,16644243545),(1376,83569393999950),(1377,1053925882802675799),(1378,1089954680358510679),(1379,1089973376754573478),(1380,32989040082969),(1381,15637799054),(1382,1135044011470176432),(1383,127555698098265),(1384,128658095595687),(1385,9334899240155627520048),(1386,76471494575357100204613680),(1387,1139539913106628796),(1388,53330340872221),(1389,53330273763357),(1390,1139523418150019213),(1391,14564303000),(1392,16617195862012035674642712044056494086),(1393,9335119983613550919734),(1394,517972787999858726),(1395,1134986279256858705),(1396,702640713217220636),(1397,1053944579198673062),(1398,468430991934480422),(1399,14027415690),(1400,1135033558256771143),(1401,29319808829440773958754374),(1402,133602945056915),(1403,792729752087707787),(1404,792729752423284875),(1405,134156727894237),(1407,1062978719843827886),(1409,79172421288017),(1410,1135039063265132714),(1411,63228361768982),(1412,133047350132758),(1413,1135040155125456982),(1414,8892389116999019921579),(1415,9298276039463032807607),(1416,76171477315285562806436023),(1417,522480785270988887),(1418,1094477526137757873),(1419,544999334170386488),(1420,132502896590993),(1421,1094477526137757831),(1422,2292159898610742275262896285294626),(1423,136903225057464),(1424,1040432681274720431),(1425,73448811145479500027363354),(1426,391843957598109721),(1427,517946396499173398),(1428,100617059246230),(1429,76473745654669068887064752),(1430,1139547611231748280),(1431,8486340006664909479994),(1432,7181434955),(1433,4243215040154167599151),(1434,9150620988537844391975),(1435,96218677297287),(1436,62126433886240),(1437,265742617134940179),(1438,1121528813869989997),(1439,1819518574713471010),(1440,623985859804967667872587481233),(1441,5940540695257981255697),(1442,70730646359605113329934350),(1443,9298212913740494864432),(1444,936836693155233932),(1445,1099011913835569335),(1447,96768768458887),(1448,720660613043437703),(1449,788217906056077447),(1450,37783101309056311947132961),(1452,4612194984015662899248),(1453,123315045737123898500644930),(1454,544988886527975456),(1455,1040432681274515591),(1456,1116992768917864480),(1457,544999332492484681),(1458,2535598337803953645333984034848802),(1459,103366643761309),(1463,1040432681274695833),(1464,96768768655505),(1465,1121523864255791257),(1467,1058442681200525451),(1468,563003285842821152),(1469,127008760971407),(1470,96217066496138),(1471,1121530463808970936),(1472,136904701657263),(1473,1121529913650503855),(1474,62129386938385),(1478,14027382918),(1479,18777373921608059924081185396179214370),(1480,1139547611231772903),(1481,76473745636653573416362137),(1482,436899197137412125),(1485,136905372827824),(1486,436899196936232992),(1487,1139547611097571481),(1489,1139543212782420168),(1491,94012271190066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076476,get4 s2076476 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076476 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c2698465155d 0xcbe25781990a1a 0xef6256839b0a21 0x83c00a832f0dbd) (w 0x5c0218725046e 0x1bd439580630e4a 0x96436f86930e42 0x7c0a3871f002a)) (q (w 0x13ac4998a88802f 0x19d2021c4eb13ce 0x29fa031c71d026a 0x10c1078237896e) (w 0xa2c3bc404383da 0x131c1a5818e888f 0x1ca4233834b955e 0xadc1598675088e))) (q (q (w 0xb7415882b5088f 0x15f400a86930e42 0x13a636f81c509f2 0x8fe00a8983047d) (w 0x119c43c822d0695 0x1a4c390823f0e52 0x1b7c0e284f90afa 0x111a11fc4e90422)) (q (w 0x13a4108823f0562 0x10c3928471038a 0x1b7c34987210e46 0x10e27c857d002a) (w 0x6ec2bc8793099d 0x154438487b30516 0x13ac3da8a7f1396 0x8fe00a80430956)))) (q (q (q (w 0x1b7c16e820f065d 0x237a197c725002a 0xadc33a80a908ea 0x11fc11f832f0562) (w 0x10e00a86df0086 0x1c9c11fc2151265 0x51c00f80170086 0x117c218871c865f)) (q (w 0x15e42d183ef0bca 0x2274281849b0716 0x11cc57f84d30a02 0xadc15986750ef2) (w 0x1bd414582dd056a 0x1c7c36f86930e42 0x8540f68723002a 0x125a1a5c0430e4e))) (q (q (w 0x6644d284478646 0x542ca81cd0962 0x111c20b41cd8dbe 0x15e42a8899b0332) (w 0x213a223c28b0aea 0x111c25882f511aa 0xadc33a81cd09de 0x73600a86df05ba)) (q (w 0x15e4223c3ef08bd 0xcbc0e6834a89d3 0x5c0218727042a 0xefa0e6c01f028e) (w 0x28b42d182350c3a 0x131c3d381f7009a 0x1c8437a872908ce 0x182197c1c50d26))))) (q (q (q (q (w 0xacc197854b007e 0x1c8c23882dd056a 0x1c9c10a855b0afa 0x6040fb403f8e4a) (w 0x10c39382150926 0xcbc2588968865f 0x124c24d8500865f 0xcbc26981f70302)) (q (w 0xadc33a80a908ea 0x8fc01f847f1672 0x8540e68725038a 0x7c00b80430e4e) (w 0xdaa00bc1470dbe 0xf408680c5026e 0xfe074801f8512 0x674021c21d0415))) (q (q (w 0x27540ab8125001a 0x145a054c0e9010a 0x13ac2ca88d50446 0x1cac3ca8722839b) (w 0x165447e8a60865f 0xe14509834b8b22 0xcbc38481cd0e4e 0x7343938215070a)) (q (w 0x5405486ad007e 0x2184150432f8e12 0x1cc0c081570232 0x141e0e287a703ee) (w 0xdac06286230185 0x21e414f82270232 0x19d40ac850705aa 0x3a40b4863302c2)))) (q (q (q (w 0x1c7c00a81670caa 0x17f635686df038a 0x1c92307c84112d1 0x18cc054832f0bfa) (w 0x19d40b3865502d2 0x1c7c00a815902c2 0x9241f78a22865f 0x54146877915aa)) (q (w 0x104c2bc45fd8e4e 0x17f2311c28d0962 0x1c240e68727042a 0x17f623384c6839b) (w 0x126c3ed84d314bd 0x188c46a88db0b2a 0x71419b85fd0e46 0x1ca40e6872508ea))) (q (q (w 0xcbc146877904e2 0xfc05486ad0e3a 0x195431980e90e12 0x5840b381690cea) (w 0x5436f801702b2 0x141200bc1470e3e 0x2a61f7803f90d2 0x20ea0a3c38515aa)) (q (w 0x1a9428641cd866e 0x1a0c29b8686865f 0x188e3d786d88bfb 0x1b64352c27d05b5) (w 0x1e6613e866c8f2b 0x117c1fc89310e31 0x20ee0ac87f90f67 0x8e2420c8c90d91)))))) (q (q (q (q (q (w 0x10d439d42398ba2 0x85c0bf45d18eea 0x213e16d82dd04f2 0x244a430c2131041) (w 0xbdc24b48df839e 0x20ee0b6883a9227 0x5640b687f908bd 0x20ee41d864307f2)) (q (w 0x27ea4b4c2cf0555 0x5c441d49718b3e 0x272e3e1888a9077 0x25a411e881b0e8d) (w 0xb140a587f91396 0x1d240ac816d0cf2 0x148a41dc83b0e96 0x12dc36949cb87c6))) (q (q (w 0xb8417283ec93bf 0x7cc105801893cf 0x27d610780730302 0x8e60bd80ab0471) (w 0x1794230834f0b01 0x284e1fb83f116b6 0x17942ff8917109d 0x11841fb83f1071a)) (q (w 0xb1a427c4351192 0x10d42c245d58baa 0x288e17f881c943f 0x88c516c4b7065d) (w 0xfbc3ea857894c3 0xf22556c45f130e 0xb3c15643c9858a 0x266c2bb4aaf83a2)))) (q (q (q (w 0x29dc222867695fb 0x2c06573846094ef 0x2d363fc815902e2 0x11825abc4450bed) (w 0x5c40ac8ae914ee 0x29dc2fb4b69858a 0x7f253bcb6902b2 0x29dc5a64b69809e)) (q (w 0x148a53bc83b02da 0x99413b83e9131e 0x2dae10982dc969b 0xe8c1d482170b61) (w 0x1d0a10bc95905ba 0x2dac00c8217155e 0x19e43fc872f058a 0x5640b6814b0e1a))) (q (q (w 0x1a5c39f883b0ab6 0x5c453b86370e96 0x2dfc2948492842f 0x20ee1d487708b63) (w 0x1ecc22f83f90c85 0x1a1457487a88f67 0x18c41c2863e94ef 0x12ac2d84a7594ea)) (q (w 0x2abe2378ab08b63 0x15e2558c4b3092d 0x2dac00c49cf939e 0x2dd61c3870a96db) (w 0x15d41e9832b082d 0x88c2884b878aee 0x19325c5c4b71713 0x18d240ac81513c2))))) (q (q (q (q (w 0x236410549e1870e 0x22cc2ca4b978322 0x120c5178a889733 0x2e662778b98945f) (w 0x1a02089c0cd0225 0x13c42ca4ba19672 0x154425a88d505ea 0x7ea5d2c5770af2)) (q (w 0x27741564ba9830a 0x1db427587669757 0x18fc275863c975b 0x10bc4198522975f) (w 0x2ece14482709763 0x91c00581d91415 0x61417f8ab6976b 0x249649282a8976f))) (q (q (w 0x12dc5dcc2230a19 0x2ef61c284629777 0x10442598b9300c1 0x152c147886b165a) (w 0x2efe53a84629727 0x162c4358b9f07de 0x2f0e28187369783 0x2f0c28181350d01)) (q (w 0x2ed42758a7510a6 0x2e4c00c84d31782 0x2f164cd886a9787 0x211c2a584cf06b2) (w 0xac42178992978f 0x2f262a58a89108e 0x21425e5cb6b0c69 0xac416e820f1736)))) (q (q (q (w 0x91c00581d91416 0xe1c10987b6979b 0x26823dbc70b0c6a 0xd642658473088e) (w 0x164421783d9089e 0x22dc5d044478b2a 0xd5c4d088e907de 0x133c266834308e6)) (q (w 0x1edc22382b10546 0x2f24123800b179a 0x2f22223c0191786 0x1dc0fc47b782b2) (w 0x1c2c31a8ba18426 0x2f265b586309787 0x18f421b83a912b1 0x2f365b586270c82))) (q (q (w 0x83c428837b01c1 0x10dc5e7c2dd08c2 0x2f245e68ba10c4e 0x2f043db80191786) (w 0xaac15782b10376 0x5b410b8159088e 0x1642223c1710296 0x1ede2a58b931436)) (q (w 0x2d3416f825f03f5 0x89c3db87470752 0x1dc10986cb0e5e 0xabc0dd8ba08f6f) (w 0x111c38686370f6e 0x85c0ac814b02e2 0x2e7c5dd44478032 0x1ecc21b8a768f6f))))))) (q (q (q (q (q (q (w 0x1b2443086348f67 0x6450dc7b30e76 0x190c13e862a94ef 0x1b2c43086369783) (w 0x5b40b88a770e92 0x111e223801902b2 0xf411184af0371 0x9a413b8181166a)) (q (w 0x29de36b822704ca 0x2f0e2b4883508bd 0x233a4d9c49b1365 0xe7c5df48cf842a) (w 0x6ac2bc83ef0826 0x7ea5e8c28d034a 0x2f561098bd380ee 0x2f445ebc70d0c6e))) (q (q (w 0x5c413981810032 0x85c0ac828d029a 0x7540064bd1888e 0x1fd408949bd937a) (w 0x6ac4de839f05e2 0xab40cb81a9034a 0x9cc138823d0fe6 0x6442982dc8227)) (q (w 0xe7e5e68bca832f 0x11ca0cbc4eb032d 0xe7c0cb84cd0096 0x44c15882a31792) (w 0x44e00c8271047a 0x9cc089818117ad 0x52c0a681710512 0x6410b815902da)))) (q (q (q (w 0x332089cbd1088e 0x18d2066c0b107ba 0x27ea0a5c645086a 0x5b403141978bfe) (w 0x5643848633070e 0x18e089871f0226 0x44e221843f0bc9 0xb9437b89590dfd)) (q (w 0x111e15f85a2842f 0x18a4dec37d0f15 0xdf42ff406382e2 0x109405685969793) (w 0x1ec03c836d0856 0x88c3f782729797 0x213c37047ef8512 0x1b6c372862d0de2))) (q (q (w 0x213e36086e30d1a 0x1fe43f285f71601 0x2daa580c15902da 0x2c043a586370572) (w 0x213e00b8159109e 0x5b433781350dc1 0x1b7431683871603 0x4a5e6c1590dc6)) (q (w 0x19cc0bf80770b4a 0xacc15a867b0cd2 0x169610982dd056e 0x264c5e7854b073d) (w 0x18d431882b7086e 0x5b400c85a50c4e 0x7ea1cfc15901e6 0x118c15981f90022))))) (q (q (q (q (w 0x2f32008c21305ba 0x6400b884f073e 0x84c5a1439f80c6 0x645e6839f0c6e) (w 0x2d5c339439f80c6 0x232a2d2c7e50e36 0xe644cd484f87e2 0x2d0e1bd8a549197)) (q (w 0x1d221cfc171073d 0x5b450d863710c2 0x27dc3644a1b82b2 0x1b2c3e0816d0cda) (w 0x18c00b80191436 0x2c021cfc171073e 0x18b436e838702b2 0x6045764a1b80c6))) (q (q (w 0x126c2558ac70dce 0x2c0614685790b8a 0xa7250dc1711435 0x13ac33f4b57844e) (w 0xac415b87e91512 0x189c5e986728fd3 0xa725e6c2dd056e 0x189c31a82b70236)) (q (w 0x6041138bcd0426 0x5b40a6827304e2 0xe7c50d828d02b2 0x2f5250dc1710032) (w 0x1c3413986370302 0xa3450d814d02e2 0x1e2a1cfc39f0032 0x6645634a1b8862)))) (q (q (q (w 0x2f3e1fc89f6979b 0x15925e8c2d11785 0x1c2a5e9c47d08f2 0xfe40b6867313ee) (w 0x1ecc37049f78e32 0x2f560ac816d02e2 0x190c3138bcf0c69 0x1ea456d8684979f)) (q (w 0x5640b68bcf070e 0x5c1cf8bd513ee 0x18d24fbc17100c6 0x1ece0ac816d0f66) (w 0xe0408989bb05b5 0x1eca4ddc46308be 0x644fb821302e2 0xe7e1cf8063002e))) (q (q (w 0x19e431b82b716d5 0xe7c371816d02e2 0x18e031801902b2 0xb7c0c0827704e5) (w 0x7345d7439f83f6 0x10c42ff47b389a6 0x12ac2bc49f78866 0x1d64491800c96d7)) (q (w 0x2f3e0dd81fc975f 0x1b4422f84eb1569 0xfa55ac7c10da6 0x28ba01fc3ef08aa) (w 0x10aa517c5c50822 0x2f562198461068e 0x1a0a58dcb1b0019 0x4ac0944bd7886e)))))) (q (q (q (q (q (w 0x4341eb890e8257 0xdec050490f822a 0x12cc25b875a97b3 0x2f6e0c081850372) (w 0x2f7615589230f59 0x242c1398023121d 0x232436c402381d6 0x2f7e06382f49217)) (q (w 0x266c17a84b50af1 0x2f8625b8578896b 0x45a5f1c2cd0289 0x50401e806d1336) (w 0x12ec35c4be5818a 0xa344cd85790aee 0x17140d58ac68d73 0x6ac5964ac78af2))) (q (q (w 0x9c4139824917cf 0x340358141020a 0x112c1468ac7118e 0x9260d4810c80d7) (w 0x1ac06280e504e6 0x3960d4827280d7 0x1d9a035c28d00d5 0x6f414d4817902e)) (q (w 0xa0c138822702fe 0x1c044b84be984ee 0x12a4b8c2150ea2 0x126c4b04beb8512) (w 0x26d614489b492c3 0x2e8e1de8ba30c1d 0x2eca4bbc43512ed 0x2e443ad4bed847a)))) (q (q (q (w 0x2fc601e809e97df 0x2eaa5f9c2151041 0x160a5fac2b105aa 0x20d42144bf784a6) (w 0x7e241ac3a90a46 0x246431b4bf9837a 0x83c10a82130e8a 0x2fee2328a709233)) (q (w 0x2ff60da81a70925 0x6fa5ffc7c30f61 0x9a40dfc27901b6 0xf3c0fb822704c6) (w 0x1c743998471030a 0x300639a86f70e62 0xf22601c38510b1 0x49c543867702c2))) (q (q (w 0xf2639e86f70232 0x300460185b10e6d 0x66c13b81810e6a 0x39c113826504d2) (w 0x55c15582ad019e 0x1cf42ad807b0792 0xf2628a80731526 0x49c4918a4702ad)) (q (w 0x30064cc88dc8b63 0x2edc3998c058956 0x1cd423a8c030e6e 0x1f9a603c7390e3a) (w 0x302e33b8c0982c2 0x1cf41e48c070b62 0xf2603986e10d92 0x1c2a603c03d0219))))) (q (q (q (q (w 0x33c44f43c98792 0x227e09381570556 0xfe455e8c0d8cee 0x1b2439e873b04fa) (w 0xb62607c71d0dc2 0x9942a180db0d6a 0x303a35ac27d0ad2 0x302a1e4c0730792)) (q (w 0x7e40dd82ad024e 0x641e486e10e7a 0x3740df43c980c6 0xaa4113826904c6) (w 0x2d920dfc1f70376 0x215c1c885010582 0x55a5b2c85909aa 0x49c3394c0b948a))) (q (q (w 0x1184073816102ae 0x23a4272837b061a 0x125c23284c309a6 0x2d9438a84ab0926) (w 0x6040fa81850e22 0x1bcc2ad8073037e 0x1c4a272c70f0d22 0x1cc27286730b62)) (q (w 0x49c33f44e59812 0x6ec23b82ad037e 0x61417f81f7091a 0x142da812096cb) (w 0x256444c83ab000b 0x85c3ac8699066e 0x4144d04c0f886a 0x39c50b8067027e)))) (q (q (q (w 0x19fc09382ab02ae 0x17844db41058c7a 0x48415685b50376 0x22641d483ab0232) (w 0x303c082833712b2 0x302421a821716ca 0xd6c0978342820b 0x119415685b589a2)) (q (w 0xbfc0fb848d0376 0x2d445d745e1830a 0x26de549867d024e 0xdb457083f708b9) (w 0x10d421488990756 0x55c0ea8a4495c3 0x2b8408c8b51855a 0x4142d886690cf6))) (q (q (w 0x139403c807b00ee 0x10d40398a931812 0x22640568004820b 0xcdc21a8c0912b2) (w 0x1a4c37a8725015b 0x29141b544e58e12 0x19d2491c1271246 0x18cc27289231812)) (q (w 0x1c2403c807b00ee 0x4160398a93020a 0x124c17b877b0fa9 0x131c3b084650932) (w 0x6fc0c081f5030a 0x13963838757066e 0x58416f82771559 0x17842d88a870d0e)))))))) (q (q (q (q (q (q (q (w 0x1cb438d84e50ed2 0x2b2082c073020a 0x1b6436286c30d16 0x16c4604866c89cb) (w 0x1e403d84e50da2 0x1cc08286c50db2 0x11341af809a820b 0x4fc0a280c70206)) (q (w 0x55c073800d00ce 0x19bc57089d50232 0x1ec03b8c090c5a 0x1a3437286dd0de2) (w 0x18c00c8105002e 0x227a081c0730792 0x41638c867304fa 0x5dc13e80ad0ecd))) (q (q (w 0x89c0678a0f04ca 0x10d410b82ab02ae 0x19fa1afcc09020a 0x49c44c84e5866e) (w 0x3024082835f0232 0x66e073819a86bf 0xaac15681570bfa 0x2b841fc811910fe)) (q (w 0x16c4334867b0d0a 0x41403c807b06be 0x1b422fec0731812 0x1e403d85b1015a) (w 0x1a2c36186c50cda 0x18ca522cc0900e6 0x1dc33a835f1246 0x4142fe807900f6)))) (q (q (q (w 0x1cc5498c09148a 0x58444f8686820b 0x1dd436c827d1042 0x1ad2082c073020a) (w 0x220c2a18ae10472 0x1ec1fc827d10fe 0x1b0437886ef00f2 0x1a3436d86e50dba)) (q (w 0x640818105002e 0x109a081c3c900c6 0xfdc1be836d1126 0x452082c45f08c2) (w 0xdc22f83ef051e 0xd7e5498b508473 0x49c44c84e50ce5 0x7e40dd82ad0232))) (q (q (w 0x279434144279812 0x10a444c83a90662 0x6ec33a82ad0232 0x30244db81f90b62) (w 0x139625e8ba9086a 0x49c0ab80e717b9 0x139627284268bfb 0x139435ac1531755)) (q (w 0x227e2d8866c89cb 0x139435a8c09084e 0x40c1e480630032 0xde43ea8912884f) (w 0x2ea40c0876114ba 0x1c1c3ab8337037e 0x118411c8ae689cb 0x5440978161001a))))) (q (q (q (q (w 0x16c41af8a870d0e 0x1c6c27287691526 0x8e635a872d0db2 0xb64343812717e9) (w 0x1dd413e882102c2 0x6421386d90472 0x8e608183c900c6 0x1bb21afc1c70159)) (q (w 0x10a419883a913ca 0x1bb2213c4351132 0xfe44f286ef169a 0x2ac44283e90662) (w 0x13c00283ab01b6 0x60c1af86e9084e 0x30240fc81fb0376 0x1bc436e8ba90dce))) (q (q (w 0x5c34686db0d82 0x641e481030472 0x8e65c98a888207 0x126c25589c10e6d) (w 0x1ccc11c84750926 0x1c740df8181030a 0xf2639a86f70e62 0x26841f78b991335)) (q (w 0x19dc0b085e10e66 0x1c7403983c90b62 0xfac1b7845c884f 0x58460644e5885e) (w 0x109c39d827d05be 0x1cc38580630032 0x17861478812884f 0x16c412382ab0f9a)))) (q (q (q (w 0x301c04546b59526 0x75400480b3051e 0x55415582ad048e 0xf2411c86b502a6) (w 0x19dc0938baa8117 0x1cec13e82df02c2 0x1c2c36484270116 0x189a045c0630032)) (q (w 0x20d21e4c16102d2 0xfb40ab82610232 0x126453582f7005a 0xea40c081850e22) (w 0x1c3c3898717037e 0xaaa213c4750de6 0xcdc2168119176a 0x41235ac7590fc6))) (q (q (w 0x1a6c33f8161086e 0xea45eb41058e9e 0x41419b842d0856 0x1f565428119024e) (w 0x2a4c213807900f6 0x1dec3ed442780e6 0x1264249833705ee 0x109c38487230e4a)) (q (w 0x7dc0c0818503f2 0x1784006442788ea 0x2a4c54281d5024e 0x55c09385e09227) (w 0x235456b45e181ce 0x244a491c4131336 0x26ac0dd8427105e 0x18c00c808b0472)))))) (q (q (q (q (q (w 0x244e0b08820884f 0x1e324dbc7190ce6 0x1a1429a878d87f2 0x10ac21784370b26) (w 0x19d2082c105066e 0x1ec082872b1226 0x19fa082c9b700f2 0x1a12489c7671226)) (q (w 0x10ac22c84371042 0x26dc082833706ea 0x41608c81271226 0x1d7c19b8a2514d5) (w 0x61413e87190ece 0x39c0fb82650302 0x6ec0398157019e 0xab411381bb03f2))) (q (q (w 0x43a082c1050556 0x4e4227803b07a6 0x14a42c8859306ca 0x49c0978a07001a) (w 0xaa41568a0b02a2 0x113c4b5810e9227 0x132400685950076 0x29cc1e7854f019a)) (q (w 0x244c0ea8151054e 0xaac0cd8156819b 0x244c54985fd019a 0x640458427020a) (w 0x244c0dd882f00c6 0x18c00c808b020a 0x10dc3eb4105884e 0x66e39586850ee2)))) (q (q (q (w 0xfe441a8261137d 0x20840b086750d06 0x464093819b03ee 0x26ac0dd8a93150a) (w 0x4144d581bb105e 0x22c0318019084e 0x66e3ea86c4820b 0x66c0ea85e10019)) (q (w 0x1cc03c807b1526 0x8e44d581bb03f2 0x41436286c70116 0x10aa0cdc0630032) (w 0x98608c812714fa 0x55c2ca80cf09c9 0x7e4262807309a6 0xcdc13082ad0376))) (q (q (w 0x4b406642618d8a 0x20bc0ab40cd824e 0x6ec0ea8a47019a 0x1cc44f40cd9226) (w 0x2b5455a81f902c2 0x1b4406689ab0376 0x1b140cd87c104c2 0x6404581050d8e)) (q (w 0x24844ac408b80c6 0x120c269842f0982 0x33619b854b1512 0x5141b48b9f09e5) (w 0x10bc53d81190b2a 0x1bb41d48959085a 0x1b843748337019a 0x2a242778bc4820b))))) (q (q (q (q (w 0x233c375419b8a96 0x1092130c4d309d6 0x14d4217851f120a 0xea413085910b2a) (w 0x1b84082819b0dda 0xeac0e3800486d3 0x134c4ac842b098a 0x24e42c98591085e)) (q (w 0x1ba42b483370a6a 0x1b7437086db0d1a 0x14d41308590884f 0xbfc46b44e58ad2) (w 0x584272842689e7 0x1bbc13e83f905be 0x5c36086dd06d2 0x18c00c81030116))) (q (q (w 0x49c01187cc8117 0x7dc0dd82ad0047 0x2eca081c2730302 0x32213c835044e) (w 0x4b41e784710346 0x8f443882ab0f92 0x3a414481028bc3 0x7ea081c0630032)) (q (w 0x17f60fb835f00f6 0x6414682730302 0x1b7407486db0d1a 0x40c37886e90dc2) (w 0x1240fc47c98116 0x10ac1af80ad0f9b 0x1f2437783f91272 0x1a3400b86f1086a)))) (q (q (q (w 0x1ba419b80190db6 0x22c08186dd0dc2 0x1f5609187f68f93 0xcdc08c842b14f6) (w 0x20be36e86e10dd2 0x11640e3889312b1 0xdd40fc82f906fa 0x55c039839f06f2)) (q (w 0x1bbc1fc8939105e 0x1ba419b87c9020a 0x3a4372868d002e 0x22c08186dd0dc2) (w 0x2b823e4c0630032 0x1cc03d81570232 0x604462482f83f6 0x1b9434686f1105e))) (q (q (w 0x20be36e86e101d2 0x1654267841310b5 0x1bac0dd82611602 0x604146814703ee) (w 0x187a42dc28d04e6 0x165408881fb0272 0x9cc13088c30302 0x139456a82770dd6)) (q (w 0xfe437786dd01d2 0x1b74074885b0dde 0x40c00b87c9105e 0x22e03180190116) (w 0xd7c05687cd1131 0x2b619b85fd0306 0x10bc22b88450b25 0x12240dd89b08207))))))) (q (q (q (q (q (q (w 0x7da09cc18503ee 0x1582130c7af100a 0x26cc22e435f8702 0x13965e181030ad6) (w 0x17f613e856187f2 0x23ea3e4c28f17c1 0x284c22f47cd89da 0x14d450f82d5122e)) (q (w 0x6ec26384650a5a 0x1dac44c8119055a 0xcdc4ac83a10752 0x1a743a88701086a) (w 0x1d8c39387150e6e 0x1182402c2150ede 0x14341bd84d31136 0x2bb2417c20f0a22))) (q (q (w 0x26cc3004845830a 0x83c566485b908a 0x20fc2624871900a 0xea444dc959085e) (w 0x1c5439b876b066e 0x18c244fc7630e4e 0x1edc31a48c58f6e 0x24163db863c91f7)) (q (w 0x216c2628b3d0d69 0x18ca35ac8fb066e 0x223444d49138f6e 0x1ad436486d5066e) (w 0x227c46289051226 0x21c411c89ab0376 0x641098215041e 0x21c625586e68d6b)))) (q (q (q (w 0x1bc421a882f10b6 0x1b7437086e906d2 0x1ad400b86c10dd6 0x640458215041e) (w 0x212c417436980c6 0x1ad621a827d07f2 0x1c2c362871b0e32 0x1ad43b3488d8e12)) (q (w 0xeca44dc7350ed2 0x17cc1d9c68905f2 0x150424d89fb105e 0xfe42b4856b0a86) (w 0x1a5437b873b04fa 0x287a44fc73d0e62 0x23163048535122e 0x5f423b846b0a5a))) (q (q (w 0xab40dd84c708ca 0x221444c83a10232 0x240c46d49138a2a 0xef42b5849b0a1a) (w 0x1dd43b0827d07f2 0xcdc42d89130c8a 0x84c1078515113e 0x9f41fc856a9207)) (q (w 0xcdc1d488849243 0x248439d87750ee2 0x226c4818a670936 0x240e402888d041e) (w 0x26c641782d71095 0x1f0436b84351192 0x244a4dbc6c90db2 0x89c58587af030a))))) (q (q (q (q (w 0x46424d82ab0ace 0xcdc21a8899105e 0x1c94396872b0f7a 0x22344db89030e3a) (w 0x14d45474805900a 0x9f41fc85691133 0x240e369876d0e4e 0xf41e983db021d)) (q (w 0x29dc2a780cf0b26 0x4643cd84c49227 0x1dc4531883509a6 0xef411382f51226) (w 0x216c3ee875f124a 0x1cec3b38643066e 0x27ea3cdc5fd0e32 0xa0c22f8b5d13ee))) (q (q (w 0x1b5c489c4e505ae 0x1b0c36486c50f82 0x27de10786cd0d16 0x131c1bc8bfb0e45) (w 0x6040f781f3030a 0xcdc49282270f5e 0x1c7438487250e56 0x83c48189f70f36)) (q (w 0x644028213042a 0x1ad4378479b80c6 0x1bac37086ef0bfa 0xda43cd80170d82) (w 0x640458215041e 0xb041a2830686d3 0x153450f858105ea 0x11bc2588a530a6a)))) (q (q (q (w 0x84424d88450eb6 0x10d43a8869d097a 0x294a258c2150da6 0x12f4232846d118a) (w 0xbfc24646b58a2a 0x1d6c2378c008f37 0x1c5425886b51446 0x1c9c36987510d3a)) (q (w 0x36c4b844b1842a 0x148c5a6853f01ba 0xce408c82ab044e 0x1dac1d488850852) (w 0x1cdc34e84350962 0x1b4c3b787270e2a 0x211439944b1842a 0x20164cd87c88d6b))) (q (q (w 0xa3c4a748c58f9a 0x119447f84d30b02 0x12ac38881850912 0x1f34417899b0936) (w 0x84c38d8631086a 0xd844024903841e 0x20ba492c50d0a22 0x12dc4924971886a)) (q (w 0x25c2258c4b1041e 0x2f244fd4925896e 0x150c2a0835f08ba 0x10d413e83f90ad2) (w 0x1cdc34e87510e02 0x1dbc3b687270e2a 0x227a509c2150da6 0x1cec13e83f91106)))))) (q (q (q (q (q (w 0x1c2c39e86c90e3a 0x2114490875e913f 0xdcc1fc8af2944b 0x25c41bd877515e2) (w 0x83c512849b0a22 0x12b625688e6948b 0x25c446d83bd0c89 0x12b6107846f095a)) (q (w 0x65a529c5c313e5 0x271429d843305f2 0xfe4406856908ba 0x1c1c3ba877304fa) (w 0x25c41bd86a30eae 0x291425684af0a22 0xec2256c213041e 0x27ec2f985ff0666))) (q (q (w 0x159c2a185370a82 0x10d44b8835f0936 0x1a4c396872b0f7a 0x26dc25686f50e42) (w 0xec6509889f111a 0xec2256c3bd11cd 0xda400c808b0962 0x21141f789a28763)) (q (w 0x20f428f44b18d4e 0x12cc24884650992 0x26841f789c505ee 0x1dac1d484b10eb6) (w 0x1b4c39387150e6e 0x8e44d582370472 0x614249875a8473 0x89c26487af0302)))) (q (q (q (w 0x126c09382ab055a 0x58449085910d02 0x9f42b48bc30a6a 0x1b4c3b6872707f2) (w 0x8e610782150472 0x38427583290069 0xec411c803594fe 0xda4045820f0032)) (q (w 0x211443886ee8473 0x1bac4b8849b1242 0xd43784329842a 0x1bac36e86e10652) (w 0xda411c80170d82 0x640458215041e 0xb5c16889ee8473 0x55c11d834086d3))) (q (q (w 0xd0608c82ab1152 0x1dac1d8c3a90852 0x1c9c39b843517da 0x85437588510ede) (w 0xda444144b181d2 0x1bdc39c873b07f2 0x1c2c39e87310d2a 0x1c641fc8a028be7)) (q (w 0xda42b5483d8e2e 0x1d4c3b8887187f2 0x21c43b348e78d3e 0xea44ac874f0d36) (w 0x126c41e821711ce 0x1d8241ec971086a 0x1dd41fc86a71162 0x17cc41e871b0ee6))))) (q (q (q (q (w 0x136c2f2483d88ea 0x160448b84070806 0x2c2c1d7881b10fe 0x1c94396872b0e52) (w 0x1bd439086930e3a 0x83c2f08acd107a 0xda4425483d81d2 0x212e377897107f2)) (q (w 0x1b7437086f1159a 0x5c34686db0dca 0x12c4108820f107a 0x18c00c808b0472) (w 0x21c603981fc907b 0xab40ab81810376 0x3a4146802304e6 0x190c1d887708047))) (q (q (w 0xb5c46443b181d2 0x126c1d883f90ad6 0x259a1d8c43512e2 0xf9c17b8af1095e) (w 0x1dcc3ba83a907f2 0x3a45f685f30762 0xda440589708763 0x1c24396872b1616)) (q (w 0x1bd439086930e3a 0x2fb410982110762 0x442011c02301d2 0x266c25a857707ba) (w 0x1f3442583b1851a 0x18b436e86e10de2 0x5c34686db0dca 0x3a4258883d0046)))) (q (q (q (w 0x22c1098211041e 0x8e11c80630032 0x2fb43b58341084d 0x1bac42887270e6e) (w 0x1ae21a0c0e9042a 0x25621eec6350fba 0x190431883a91762 0x202e3ee83b08963)) (q (w 0x9c411383dd0962 0x1fba1eec28d120a 0xfe427282d7134e 0x20f610786350e76) (w 0x18f42588955084d 0xfe448944b18c82 0x1c0c3a987711097 0x21fe10787170d3e))) (q (q (w 0x46415688a903b1 0x20f4258887f084e 0x3a4109820f07ba 0x34097836a87bb) (w 0x18cc5d988c70476 0x84c2f083dd01d2 0x212c377436b81d2 0x1b9436e86e1020a)) (q (w 0xdac00b868d0db6 0x8e40118341041e 0xd403180190116 0x6411c80230682) (w 0x8e045820f00c6 0x22e42c8b551671 0x262c2d185ed067d 0x141413c84e109be))))))))) (q (q (q (q (q (q (q (q (w 0x22c4cb82d9119e 0x9f416c408b870a 0x1cd46018736820b 0x135438a42398e16) (w 0x2b4369433f8e26 0x85c1c2869d0ec6 0x15dc1f7845d067e 0x10d450f85870a6a)) (q (w 0x85e16c82770472 0x1cc434a808b0e6d 0x12cc388408b8e16 0x23ac259875a8473) (w 0x126c1f781390472 0x14d426985750aee 0x22c21a8a1f0b0e 0xac416c82770ab6))) (q (q (w 0x287c4c788ea8117 0x1b2436986c513b2 0xb6413b82170116 0x219c507408b8562) (w 0x97c1f5421783ee 0x10cc218898b042e 0x126c2bc83ef08ba 0x1a1c1c281270a0a)) (q (w 0x1b6439e876f0e36 0x58416c82770116 0x22e2ad82b105ba 0x3211cc16905b9) (w 0x1f4040877f17ca 0xf414780990142 0x6219fc99b00da 0x274c2b9408b8116)))) (q (q (q (w 0xe14475853507de 0x1c9c3968435143e 0xac4045871d0e12 0x49c19f886a8117) (w 0x17dc29a81610d02 0x1dbc39b8435143e 0x22c107821510a2 0x2f6a045c2b10032)) (q (w 0x49c10b803d0446 0x1b2433b86350683 0x211433e436b89f2 0x14d425b857487bb) (w 0xb6413b836b143e 0xac416e8c0902d2 0x191413b834086d7 0x5840b482d90d0e))) (q (q (w 0xac41b586d905ba 0x5a45b6434189f2 0x12dc19782230c6a 0xd0400c436b851e) (w 0xac4492836a8683 0x49c19f87c8884f 0x83c2138645059e 0x22c00c83410426)) (q (w 0xcfe3cc86848117 0x1c621a0c82d0d91 0x1412213c6c504fa 0x13841c283f7094e) (w 0x1a843b6818511d6 0x23aa258c27d042e 0x94c25886d30f82 0x10d450f858708fa))))) (q (q (q (q (w 0xb740b0833f024e 0x1dd2258c2d9084e 0xd0425886d904fa 0x284c15882d90f7a) (w 0x138619f82d88963 0x12bc5dc45e19812 0x85c13e8b350c86 0x88c456845c8bdb)) (q (w 0x134c2f6862b0f82 0xb641a084350b0e 0x178409382dd02d2 0x4143ba45e18562) (w 0x178615885e10db2 0x17b634283f90ce9 0x45a3ccc4af1489 0xf40da82f5018e))) (q (q (w 0x84c3cc86330732 0x11740b083ef0bda 0x143c28b837b08c2 0x22342c3897109a6) (w 0xac444f8435136e 0xea450845ed841e 0x49c3b984650992 0x299c286802f11b6)) (q (w 0x24840b0849b0d0e 0xac452283bd0f2a 0x1c6c36c872d041e 0x1cf410986450eea) (w 0x22c25885e10bda 0x22e01180630032 0x4e43758b7f0dcd 0x15d41f7849b11d6)))) (q (q (q (w 0x9f426986ef0aee 0x1ba416c858704ee 0x287c21a80ad0a6a 0x1b7437086f10652) (w 0x5c34686db0d82 0x8c15880190116 0x2b656c86768117 0xfbc1d48957137d)) (q (w 0x15d42bc86830a6a 0xe14282849b165a 0xb64340867304ee 0x2ce209cc2dd02c2) (w 0x1b4c336832982c2 0xca433a44b18562 0x2b425881390e4e 0x138209cc2c90562))) (q (q (w 0xac409c832995b2 0xac405641398592 0x8e431340ad8592 0xa3c2ba858b1776) (w 0x12c616482b1096e 0x138622f83ef0f91 0x2b42588161086e 0xb241588328815b)) (q (w 0x2b600c8139015a 0xb6c2f282790b45 0xfdc1f8846106fa 0x1c043a8869d0da6) (w 0x1d6a09cc68102c2 0x4e422f43299446 0x1c543d0868102c2 0x4e610882150e4e)))))) (q (q (q (q (q (w 0x12c625b828f1655 0x58416d45e1841e 0x189e33984270bdb 0xac433b83410bd9) (w 0x26cc49047958592 0xdd23ccc3f908ba 0x20b619b84c503e2 0x20ac2c7867f09a6)) (q (w 0x116441ec5690a6a 0xfe416d8799085e 0x83c342866d067e 0x15403846278c4e) (w 0x15628780a1013e 0x29fc2fc849b1449 0xf44c2805480e3 0x1d9a02ac3f90c86))) (q (q (w 0x117a038c27d00e2 0x189c0b0843700aa 0xb2410782130f2a 0x1ef42f640558562) (w 0x4e42f080550cea 0x18c00c82c9015a 0x2a447540558562 0x271437640a9870a)) (q (w 0x1414269898b108e 0x10cc2188457119e 0xa3c59c80a9085e 0x2b61c286e10ab6) (w 0x2b4082c1050ddd 0x1b7437586c10562 0x19bc53d895e815b 0x18b43db81048273)))) (q (q (q (w 0x1b0415880ad0472 0x134c41686e8815b 0x15a429a858f1056 0x1e6421782db08b2) (w 0x12c4377827d07f2 0x2b410782150dd6 0x5c36086dd0dc2 0x8c158801900aa)) (q (w 0x22a400640558116 0x1cc0fd408b90a2 0x9cc152818102ae 0x9dc16c40ad84e2) (w 0x2b607482b1015a 0x299c082c05d140d 0x6ac23981570116 0x12c093823d0546))) (q (q (w 0xb3c5d987f304e6 0x2b41078289118e 0x8c031801901d2 0x6a4487408b80aa) (w 0x3a45d9828904e6 0x8c031808b0592 0x23bc2ba408b80aa 0x287c29a80e9051a)) (q (w 0x2cfa056c2b10dc2 0x2f2c0fc82d903c6 0x143c2ff87c7041e 0x1174375837b06fa) (w 0xfe42a0835f11d6 0x161c26980ad0dde 0x1a341588435143e 0x1b7437086e50db6))))) (q (q (q (q (w 0x1ac0a98098815b 0x1ae40d2803d15ba 0xac411c862d0596 0x6400b80ad0de2) (w 0x3a4146827300c6 0x1ae01180550116 0x84c375880b0c59 0x3a4035820f042a)) (q (w 0x15400b80ad0de2 0x22c03180190046 0x18b400f813880d7 0x1b8407482b10472) (w 0x4343fa8bde803f 0xa2401e89b50596 0x84c375862d0fba 0xfe400f820f042a))) (q (q (w 0x2b4378806b0dde 0x64045801701d2 0x7e02a802300c6 0x17742f283a30609) (w 0x8e24e859d0b46 0xe441c582b50566 0x40c22e82d91242 0x9f41fc82df0e16)) (q (w 0x118c4ca803e80ab 0x79c38d838508c2 0xea41d1854480d7 0x137c19e808b910a) (w 0x161c2f586190386 0x16fc5ac85cb143e 0x1c3c38d84350b3a 0x165a056c70b0d22)))) (q (q (q (w 0x4e6007859d13ce 0x2562152c1c5112d 0x172a19eca8107c2 0x2b638d80ad037a) (w 0x8bc12e81390019 0xa740bc81c3037a 0x25e408c8125053e 0x15e44cd806d17c6)) (q (w 0x11ec217814b0936 0xe1446780a90a0a 0x9dc1698279015a 0x5a42ad8291002e) (w 0x2a045a340ad80d6 0x75c3c9898b099e 0x54c092810b0136 0x266c0368be30292))) (q (q (w 0x10bc1a9843107aa 0xa4405485750af2 0x126c269873d0ab6 0xa3c38d83850a0a) (w 0x1ec438d8645119e 0x5a41488017015a 0x18c00c801f00d6 0x10d413b80a880d7)) (q (w 0x1b2436286d90f62 0x266a035c01f00d6 0x26e2bb8307068a 0x10d4056c5350b0e) (w 0x4e63a88737143e 0x287c21a847d0159 0x2b9c03b8010815b 0x5a43ab86a30c8a))))))) (q (q (q (q (q (q (w 0x14d404d40118c8a 0x161c04dc1c5037a 0x10d415c85cb0b0a 0x1c2c348870f0e36) (w 0xdaa0a4c27704f2 0x7140de8139015a 0x6415c85cb02f2 0x298400840ad803e)) (q (w 0x52405681398ede 0x7c079827704f2 0x2982056c06b0032 0x5263b78011051e) (w 0x3cc05687b10e36 0x2b60358019003e 0x9dc29a89df0ae9 0x10d415c87b10b0a))) (q (q (w 0x1ac05686c90db2 0x10d42fb406b803e 0x22fa056c70b0e36 0x1bdc0cb422f87ee) (w 0x10f422087310d2a 0x8bc09c85f7086a 0xb4413c82d7015a 0x2b610a80f304ee)) (q (w 0x2ccc113852f0e2d 0x11c429a871110f2 0x240c2c284ab0e26 0x1c5421a89710572) (w 0x4e610a870b0e36 0x27408581531681 0x1174036837b0142 0x15dc1f784111336)))) (q (q (q (w 0x1cdc21a8a1f0a6a 0x211431d410b8c7e 0x18d44b8849b0956 0x83c0858a610426) (w 0xae41478213042a 0x5c03580ad0272 0x18c00c801f0522 0x3cc05681390292)) (q (w 0x85400f8291002e 0x25c2056c01900d6 0x1b2436c86d313be 0x640358215015a) (w 0x2b60b0867280d7 0x161c13c80a90135 0x19a433985cb0b0a 0x9dc343866d0cf6))) (q (q (w 0x1f9416e82d902c2 0x19cc0b085a48137 0xc7c24d83dc8273 0x5843368681105e) (w 0x83c2c385f709a6 0x8bc1284149842a 0x2f5409983a305b6 0x1a1c08d89d102c2)) (q (w 0x1a8c3ab87070e7a 0x26c10881390292 0x6403587e5150e 0x1ae00f8291002e) (w 0x109c3d8888d1425 0xcc4045409b8e36 0x16fc3b38619099e 0x5e40dd81c5037a))))) (q (q (q (q (w 0x94c23e85cb04fa 0x168a045c2b9143e 0x1f1c2f28bcb17f2 0x11741af854106fa) (w 0x1a2c36187c10dae 0x11f412984d30116 0xd0421a8a1f0b0e 0x286a045c2b90f62)) (q (w 0x4ce47584a30866 0x4e62dd81851285 0x1d5c35186d90c46 0x10ac1b681f88293) (w 0x11740a482950526 0x1d5c383813306be 0xea429241498d46 0x94e23282518462))) (q (q (w 0x299c01788db0ee6 0x1d84111825d877a 0x52421984310c42 0xad415981330ede) (w 0xfe449082d90936 0x1cf4008877504fa 0x1b6435187570e0e 0x1ac04d80f30116)) (q (w 0x6400f8291002e 0x11bc41d88848117 0x226c30988ff0666 0x265c22e83f7067a) (w 0x190c287837b0732 0x1e6423e84d30e0a 0xae421a8a1f0b0e 0x126c12e4149841e)))) (q (q (q (w 0x52400887751242 0x284c4db889f148a 0x83c10a82110426 0x1ac04d80f30116) (w 0x6400f8291002e 0xfc42a48a308023 0x16fc22f87170c32 0x15f413b82d30ef2)) (q (w 0xad438786910ab6 0x28c438b406b8566 0x15cc544808b8a6a 0x1414281849b09a6) (w 0x202204dc3ef08b6 0x340c181c30146 0x1f404081fb03f2 0x1c3c34886f300e6))) (q (q (w 0x6c40368b728293 0x5245f881ad1692 0x18c404d845d06f6 0x1c2c035879f02d2) (w 0x1ae38a82b3056a 0x164a04dc5351461 0x12d20a4c4830116 0x1124217806b051e)) (q (w 0x1ae38581490896 0x9dc3bc808b0aed 0x112c4cd806b05b2 0x1b14339870b0292) (w 0x272c593406b95b6 0x2a2429a87390462 0x2b5413b84d30b22 0x213a045c0a9119e)))))) (q (q (q (q (q (w 0x168c22f8461045e 0x5a447d425d85a6 0x22c39b825d05be 0x1a5439882b3056a) (w 0x2e7c39b408b8dee 0x10bc2ca84d3119e 0x1c0412e408b8116 0x9dc054869d0ea2)) (q (w 0x7dc149826286d7 0x11ec1fb84a686db 0xe144678ad50a0a 0x10ac023806487bb) (w 0x1794271833306aa 0x116c1fb83f1067a 0xe8c14b8428808f 0x1965e585e503f2))) (q (q (w 0x11c22e837d0702 0x16f42d185a90c22 0xf743a887010b3a 0x5a41b68177030a) (w 0x156c2be836b05be 0xd5615982b515b6 0xdca1b5c2d309c1 0x116c02382e105c6)) (q (w 0xb8417283e6808f 0xdf41c0806507bb 0x16a4308804708ba 0x1962ce85bd0b46) (w 0x5dc03287b70c71 0xdac16f836d02d2 0x2b6c2be835509f2 0x10f604582b3056a)))) (q (q (q (w 0x1dac258c4eb0ec9 0x134c51881cd119e 0x120c2c985950a6a 0x22e045843d085e) (w 0x10f631a87b70e6d 0x4740de80dd146d 0xa6c5a68525023e 0x138611883a9106a)) (q (w 0x1dac271c7b70c81 0x15163bc843d09c2 0x1514054845715a9 0xb640b4827704f2) (w 0x192045c08b05ba 0x97427c82df02d2 0xad456d857d06aa 0x26c34143558566))) (q (q (w 0x1a0a2a2c4830b26 0x9dc13c8a2f09c2 0x1514217835505b2 0x19dc33d86690ce2) (w 0x1b4a045cadb0116 0xd5613b836b0152 0x1b4a1b5c28f0151 0x5a4315836b0f6e)) (q (w 0x1b421aac35505be 0x134c0e688cf15c6 0xb6413b84b48a8b 0x112c1b583550da6) (w 0x16442ca8551085e 0x22c364866d0a8a 0x6400f8adb00d6 0xadc4c9406b80c6))))) (q (q (q (q (w 0x113c339855102c2 0x16243ee842f11aa 0x1b1438a86310292 0x1c043c5408b8e16) (w 0x1f240a4c69d0ea2 0x8bc1f783f106fa 0xacc16a845f08c2 0x1d8a1aac211042a)) (q (w 0x28ca1b5c19b019a 0x138414d81ef04f2 0xdac3b5444f8462 0xa3c3bc84e286d7) (w 0x26f225ac43d06d6 0x1a7c381875307e2 0x28bc22f8461045e 0x19fa270c27705ae))) (q (q (w 0x336341819b019a 0x58416d827909c1 0xd5422784b5019a 0x84c045843d0422) (w 0xdaa066c20f042a 0x134c51881cd0962 0x120c2c985950a6a 0x22c21e80cd085e)) (q (w 0x33610782150426 0x3342a289270da5 0x854109808b087a 0x7c00c806b041e) (w 0x4400f8291002e 0xad4159813880d7 0xc6416c836d00aa 0xfe45e1810308ba)))) (q (q (q (w 0x17f438a40559242 0x109c02a820f042a 0x1a4438786c50e32 0x288c3af40558de6) (w 0x1dc447f88fd08ca 0xcf42258a310ece 0x1cec3428535085e 0x134c1fc85910b2a)) (q (w 0x2b6c1c288cf15aa 0x6141af89448117 0xdb408182b50566 0xd04490882105b2) (w 0x33639886950e76 0x1c143aa86a104b9 0x11f43e5410384fa 0xdb40b4817700ca))) (q (q (w 0xad456d810305be 0x1e345d640658566 0x165429a84d3039a 0x1e9c5d641038b26) (w 0x11745128bcb0c1e 0x184430580470952 0x16f42dd85a30b52 0x9e416e8adb0b3a)) (q (w 0x1db435087550e0a 0x235418782390c86 0x10bc03282d904fa 0xa6a023c57d0206) (w 0x6f409cc1f704b6 0x19416c833f008e 0x22c0668103085e 0x11e56d80550afa)))))))) (q (q (q (q (q (w 0x10bc2b2896108b9 0x16442ca86d30a6a 0x1f0436b854515aa 0x11e02a80470d92) (w 0x19639d85fd0e6d 0x1c143aa86a1032d 0xfe4045c3f106fa 0xb5422f8461045e)) (q (w 0x8bc04540cd8566 0x9f413c845f08c2 0x12a4512408b85ae 0x23543058ba3061e) (w 0x190c34285bb0892 0x65e3aa86a10eda 0x17fc25283a31155 0x27ec2dd837d0c16))) (q (q (w 0x2f4c22e869d0e02 0xfe449085fd06be 0x84410a820f032e 0x28ea0cbc42f0426) (w 0xb6c0b081970452 0x40c21780cd0116 0x19610a820f00ca 0x85403289f70da5)) (q (w 0x440358055008e 0x7c14880170032 0x2d7c5538a9e8023 0x1da40928a07001a) (w 0x25b414e82b90fca 0x6ec03981570232 0x60428381f703f6 0x3a4138822704e6)))) (q (q (q (w 0x29843224047851a 0x1a0202ac2b90ede 0x1dbc39b86030216 0x3a41388227145a) (w 0x8541098055051a 0x641468047041e 0x11e008801f00c6 0x1561c281330a09)) (q (w 0x1cc0ab89d50fed 0x3a4139818103f6 0x1ae3f280658512 0x89c0fd881f0539) (w 0x9dc13982710302 0x3a4035808b85b2 0x10cc21885e480d7 0x1c6c2d180cd045e))) (q (q (w 0x1a8c3ab87070e7a 0x84415982d50572 0x25dc1fc89b08207 0x1c6438d8715086a) (w 0x17c41d9410b8e16 0x126c2ce817f105e 0x15a42b585430a82 0x1cdc1b483f90a2a)) (q (w 0x1a5437b873b0be6 0xfbc4da41338e62 0x1db4287837b08ba 0x65e26984350c86) (w 0xdec1be850f0291 0xd7c2a1854108ba 0x161c269819707f2 0x83c0998435143e))))) (q (q (q (q (w 0x65e1bd884c8267 0x83c22f845d05ae 0x2fa411785fe8337 0x1f540a1422f85ae) (w 0xe641cd82f5018e 0x8bc2b5849b0a22 0x10bc3fc84330862 0x19143b783f90336)) (q (w 0x1d5c383873d0eea 0x40c08581330d46 0x83c10a82110426 0x6402380e900d6) (w 0x7c148801700c6 0x8c2b540478022 0x117416983910716 0x1592011c3f908be))) (q (q (w 0x10c42c98535123e 0xfe4011842f0866 0x1ae4918ac68047 0x2b6c28386730e26) (w 0x40e074828d0522 0x84c38a880b0c61 0x3a4081820f042a 0x20d43bc876a8207)) (q (w 0x2e92085c7370d02 0xa3433b87351246 0x20d43fb87e88267 0x2f414e810b0266) (w 0x51c03981570232 0xa4456d850703f6 0x9c411382730302 0x55a099c0e9051a)))) (w 0x42c08c829710e2 0x10b856e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425615864559321056148537350),(8,846776797181976673),(9,653661660108608193926243950606),(10,12483739734),(11,1523798),(12,1425454),(15,95667780067386),(17,189334250086883387279989942410304042211302831198404642),(18,96768768532615),(23,1094503917638443208),(26,1139543212648005808),(31,75262421181789881689120816),(32,116561923940489),(33,96218408689806),(35,1135010471868571745),(37,127005942538390),(40,265738769448411174),(42,1349348908758268530623085457000057852746104866),(44,792729753094414482),(45,96768768655499),(46,129207784038539),(48,134156727894228),(49,11678261401),(50,6752228993240006000687),(53,5132066194894765452537431187497113),(56,344406966280355558830989426762445071245359),(58,463914747386011655),(69,55314259881045805213548591),(73,117112015749264),(77,9039422560108445917239),(84,75262421181789881621930032),(86,85768417165345),(95,1099011912359174291),(96,116010960470195),(102,5030277769881739569335454855995439),(104,1139543209359646895),(106,508966138030718993),(112,1139543212648169648),(114,101167351906441),(129,42041886152210042777716021455342755887),(130,129207784259727),(133,189339823388872149328185846050270497438143218712961062),(137,123314123386407213708361757),(148,842259452384067718),(149,102814874558598),(153,2821383220092147060203926714508222470774194223),(154,436899197002973213),(156,18136064266755553899175978),(157,79170608947215),(164,72539681625894416395173932),(165,1134986277444886544),(174,134156727779427),(191,1819509228529090594),(197,1324087980348203014),(198,1324114368627269638),(199,307042983687564127608225759266),(203,8892123343588780810296),(205,8891875632415404392497),(223,31240650976490800638201225251018629158),(228,481939041164943371),(229,163425616307353245215308726278),(230,3984978655114472939567),(238,5771632657),(240,8634116660276386717862),(243,563012079788089376),(267,56523185718672083380461606),(279,9190596528482705074432600806505932842235861333539321922576418),(283,1139547611097555120),(287,103911432511520),(290,2434136767347830231678982132613144),(292,6789154008234084974740),(296,4243192539750297198647),(297,8375339773454902059063),(304,56826413149136933286699046),(338,3948044634570407501871),(349,562982392705753130),(374,51132592922694),(385,563013181447299101),(386,98531217830747915955060808),(387,277331515939669825596508438562),(394,2103176550423162380330),(399,1121528814205984944),(402,127008761258150),(404,594280736224122446237604962351),(407,9298280541963551178928),(415,1116992773615460380),(416,136351656394809),(421,9335169523762765553852),(424,75264598447103406402150460),(429,129207784546474),(430,62871706699349633019265160),(431,544988887400439881),(438,18438295717155611565482022),(463,6752183897313234911246),(471,68725987057750),(472,75264524520489134165532822),(478,1085494517279621265),(479,112434676557185976996626482),(482,1103445137201520695),(484,85771571437601),(487,133605830836370),(494,5906292803),(518,132505379938449),(524,16644776088),(525,20605488388510002600252167781001789506),(531,136351656296505),(547,15089887045795207987229),(552,16913244316),(553,508960090112655377),(564,194620672491619),(565,194621209362531),(566,194621209395299),(576,5771632669),(577,1139547611231649980),(595,297137347494842340577020051490),(596,1621361844068098120),(598,8966203116541158228113),(626,626470504595802672282905280568),(627,2515288693821595332952751874785324),(628,9187523484982486728736),(633,4464621029227030569039),(638,4464621025927824343072),(639,1139547611231355057),(643,55314259881071643736801327),(644,463919145969901590),(651,132506990485680),(659,139104933011672),(661,8891875632415135498265),(674,5132036468312197758195884622266415),(675,13724936101522781667380),(676,13724936103172250435636),(683,138554908754137),(688,626470504595802672282905272376),(715,14351864145614343323654),(716,1094503917570801798),(717,14499438098204019736582),(718,1747451634491162658),(719,14942159955973048975366),(720,15089733908562725388294),(721,1842027226665943074),(723,3350793),(725,3186967),(728,71031328720392280591245454),(729,3350807),(730,1058470169796755611),(731,3350811),(732,3318049),(736,14499591248083033849922),(737,3187043),(738,1139547611231617208),(739,3186983),(740,3350823),(741,4611951761045194137642),(742,103366643761291),(743,14352080331592878678034),(744,1135043453593067613),(746,307039355139028688265558638620),(747,3350845),(748,122408203798455938494070850),(749,2028448957264014187361744988487686),(751,14647165200672710262850),(752,9335174030108084346929),(753,8966176081197418266670),(754,15052993570294320398402),(755,3285347),(756,12064621030353373036610),(764,1139543212648358064),(765,2515266406971510306941989988876316),(767,14942313105852063088706),(768,3948067152569081397327),(769,562999985160208413),(770,32439351377949),(774,297139463225707137219013705794),(779,391843957598208019),(783,87971266215951),(784,2454431560583041301546289728946210),(788,11878727712),(821,1012659133566734209357168435218),(836,122408351372412926619615298),(850,66524480462880),(851,4243215057748501389391),(853,8965964399367460831366),(857,98410049232934),(858,69517071955980309653545007),(859,139104932790485),(862,14315123794700413599778),(863,436896998114123801),(955,13429788191944845393964),(956,9335174031207529119901),(957,508960089509019718),(958,1117024657036886086),(959,14832836817),(960,1117019159009239136),(961,12684034080),(962,544999334170386520),(963,66528238821401),(964,136903694680231),(965,247613398103517356856889933858),(967,12282380438),(968,88518807003216),(971,1058448728514674830),(972,72844274430684240938721335),(973,463924643528040486),(974,1094478076094898346),(975,62126165450784),(976,1080949679992873053),(977,121502545084448),(978,6752310054181652938822),(979,481917598943272974),(980,544988887064903712),(981,4464621025927287406624),(982,1094477525801844870),(983,66524144877606),(984,68723436617776),(985,5132036456827955874179118749048848),(986,1139543212648366288),(987,1139547611096883345),(988,1139547611231568050),(989,1040432131049119914),(990,136351656362041),(991,1040432131183337622),(992,136351656386614),(993,136351656443961),(994,1121496924475826326),(995,14315123807345938333762),(996,136905372663961),(998,1085496716571312273),(999,1058448728581857446),(1000,1139547611231699122),(1001,1094504467595583658),(1003,517964540790104090),(1004,1139547611231748312),(1005,1121524407836917846),(1006,1139543210634641553),(1007,132506654916783),(1008,1044962120432017583),(1009,1089997560506671187),(1010,138548934582331),(1011,68722698223645),(1013,1053905541636317280),(1014,102816149790859),(1015,8892267492866079768721),(1016,102816686727315),(1018,132505715417264),(1020,16912711773),(1021,4612167953619255418909),(1022,30789479956497),(1023,6494024117452704669832),(1024,132502963200105),(1025,1035927975893524519),(1026,136905372565657),(1027,2028404386284037923462672724082694),(1028,247607957051759257103510880262),(1029,5132066196707969669469445427478673),(1030,544998782736703544),(1031,101167352119471),(1032,481917598876090382),(1033,828750302836629639),(1034,136351656902713),(1035,9150639005139001606187),(1036,9335147008513407770828),(1037,563016481593065532),(1038,463924642386993199),(1040,66524144861216),(1041,544997684231733304),(1042,1139543212648317098),(1043,131947838185489),(1044,139102985822269),(1045,1139544862318485724),(1048,136355885498585),(1049,139102986403957),(1050,76471494584361000857124890),(1051,11745443982),(1052,517946946456313882),(1054,23112682179565730624924868906991285049946991353884),(1055,139102986403949),(1056,6715177846115918069792),(1057,76473745650166570851860680),(1058,3837386685927263756335),(1059,1139547611231781084),(1060,1135040155125456974),(1064,131953073455153),(1065,131951059410991),(1066,91812979466262),(1067,563012083009683516),(1068,563012083009585200),(1069,4888496501716447139873966791254063),(1070,16175169744),(1071,134704738697353),(1072,544965794635972625),(1073,9298280542513307254996),(1074,4612231017210057261081),(1076,136903694680169),(1077,16712106200),(1078,129204361674891),(1079,134156727500899),(1080,78618235846694),(1081,1094477526070542490),(1082,139104060383445),(1083,1035875196986581031),(1084,481918149437308975),(1085,14564253830),(1086,133605831188693),(1088,1094498968359362743),(1089,563016481593032760),(1090,563003285842837578),(1091,2028466290842674116885172300431366),(1092,127007620407462),(1093,68723235094557),(1095,563012083009732682),(1096,1121528813870252208),(1097,2028466291749516060052333485178886),(1098,8892267458776856264729),(1099,481939042305957930),(1100,1139542662825082997),(1102,508966138433773641),(1104,127008761249931),(1105,133606435250374),(1106,436896997308817433),(1107,693638465322098830),(1108,693638465322098827),(1109,463919145969926223),(1110,132506990280785),(1111,8633918497494601515146),(1112,132506655146167),(1113,121502545149984),(1114,508966138500882511),(1115,436899197539844125),(1116,114904267309126),(1117,4169428084752130891850),(1118,563003285641101341),(1119,436897547668758560),(1120,53332488683545),(1121,1139547061341741273),(1122,9187564045421981671569),(1124,563003285842886688),(1125,9187564035528591614097),(1126,53330340937753),(1127,508966138030972975),(1128,1121530463808970968),(1129,136904768684199),(1131,544997684231815238),(1132,100617193570454),(1133,127558852821192),(1134,136904701657304),(1135,846779546028187787),(1136,121509726724252),(1137,127007015641187),(1138,132506655146184),(1140,1121528814205984976),(1141,508960090381549647),(1142,1040432681274704047),(1144,53330005327897),(1145,15089945614031377539106),(1146,132503500677295),(1147,517972787932577842),(1148,1393959929388077116453983849704481997908934722),(1150,1094504467595583709),(1151,129758144512204),(1152,9335147005764091478195),(1155,8929066404873044705419),(1156,68723436568618),(1157,76169041687463665823301664),(1158,1139543212648243404),(1160,62129655382033),(1162,103366643826845),(1163,1842040973782655010),(1164,75264598429046121972506671),(1165,1121530462130856089),(1166,12282159242),(1168,544992736026746935),(1171,1139543212715114672),(1172,85218258731082),(1173,73446708122085549928800294),(1174,133603012305043),(1175,11878760480),(1176,436899746691678225),(1177,12683968544),(1178,117570471157442691406618630),(1179,846779546095444138),(1180,396364601266618375),(1181,16617195862012337906097615151594356742),(1182,136904768684215),(1183,134705409056850),(1184,1139543212648317132),(1186,277330306866276256178634063906),(1187,309519165997517732023196090402),(1188,563012083009781840),(1189,132506722107577),(1190,1121528813870399688),(1191,136903694680181),(1192,68723436552224),(1193,468430992672743503),(1195,4280162584141565976599),(1196,481935743771099215),(1197,1121530463808979152),(1198,1094478076094898330),(1199,53332488683549),(1201,1094504467595583690),(1202,1094478076094660755),(1204,1135009922381217946),(1205,16644776141),(1207,563013732679901276),(1209,1094477525197996179),(1210,98414009008210),(1213,16617195862012337906097615703833329682),(1214,1094477526137757862),(1215,9335043359741414146080),(1216,307044495029306091029836169250),(1217,12415631392),(1219,508960090381475872),(1220,17614299407965097948433072918719152194),(1221,36271648796553706618847303),(1222,1089998115900416135),(1224,136905572950073),(1226,12415533088),(1228,127558852821209),(1229,136903761952921),(1230,9298280542513911234761),(1231,1139547611097555160),(1232,136904701575321),(1234,136904701575351),(1235,114905475383328),(1236,68723436617760),(1237,1089974476467519658),(1238,247605539200129040543652265994),(1239,842273746773524627),(1242,7969817686545534206097),(1244,14564253847),(1245,164713282907293160644531043483319980523549),(1247,517963990832963606),(1248,508963939007717424),(1249,87970459901975),(1250,517963990832963654),(1251,136128068501605072126751667837006543773702),(1252,544992735422455841),(1254,76473745654662473696542925),(1255,1135044011537268920),(1258,720662262310920334),(1259,68613440138143526198296711),(1260,57128644878783260614418486),(1261,10537361542),(1262,94011465785358),(1263,1121524412534620214),(1264,648571678695759951),(1265,1058448728716075162),(1266,1094503917571096746),(1267,5839020054),(1268,1058448728715903115),(1269,8928908745346887942176),(1270,97318524026966),(1272,1089973376754573487),(1273,14315123789751940145186),(1274,3288653839),(1276,32439150051353),(1277,14905419600110645796898),(1278,133605831155925),(1279,792729752825897095),(1280,1094503917571219660),(1282,8633913992245169733770),(1283,129207784259722),(1284,127005405601962),(1285,103366643761299),(1286,544755278406032920444406988938),(1290,96218677100583),(1291,98416425255046),(1292,8966135548799832473746),(1294,83569394008097),(1295,563013731606028348),(1296,702614322387746833),(1297,3800470679781707800623),(1298,614087776557536121857010753583),(1299,8670987639222433071242),(1300,1040450824424702118),(1301,62125561430054),(1302,1135044011469766832),(1304,4280162589091381600311),(1305,517946396499173414),(1306,508936997617008665),(1307,3652689537965578338310),(1308,2213875028714240466983),(1310,127008760782983),(1311,100065759912075),(1312,101167352037514),(1313,1035927976296177703),(1315,10268893322),(1316,100615380688935),(1317,522480785875066930),(1318,1121528814205796553),(1319,1139547611231699156),(1320,139104933011682),(1321,13097638680887109738530),(1322,463918595744325646),(1323,508963937799503889),(1324,85770296361021),(1325,1040455772428394696),(1326,508960089509019662),(1327,62129655578671),(1328,1135044011469766801),(1329,1139547061408858300),(1330,1135043461848514738),(1331,1135039612953886896),(1332,5903647236803349512281),(1333,127008760971398),(1334,1094503917638443174),(1335,12416573610),(1336,127008760971335),(1338,131951059804241),(1340,85221144526906),(1341,837755298839748666),(1343,1139543212648366256),(1344,481935193277063238),(1345,11745247375),(1348,1139547611231781052),(1349,53198639723788536736989320),(1350,2028466291749516073564784185065478),(1351,1139544862251368636),(1352,6789199044230358679700),(1353,842261101517365390),(1354,1058470169796796554),(1355,129205167136943),(1356,96768768483463),(1357,824242854582894726),(1358,481935193277063182),(1359,136905573728423),(1360,128655344214191),(1361,544997684567400496),(1362,544997684567400495),(1363,134705611301043),(1364,96768768688143),(1365,481935743771074586),(1367,1121529913650503846),(1368,136904701427878),(1369,1040455770481934478),(1371,517972787932479526),(1372,10201538649),(1373,136349643120727),(1374,68725987016733),(1375,16644243545),(1376,83569393999950),(1377,1053925882802675799),(1378,1089954680358510679),(1379,9335174016363987927223),(1380,32989040082969),(1381,15637799054),(1382,1135044011470176432),(1383,127555698098265),(1384,128658095595687),(1385,9334899240155627520048),(1386,76471494575357100204613680),(1389,53330273763357),(1391,14564303000),(1394,517972787999858726),(1395,1134986279256858705),(1396,702640713217220636),(1397,1053944579198673062),(1398,468430991934480422),(1399,14027415690),(1400,1135033558256771143),(1402,133602945056915),(1403,792729752087707787),(1404,792729752423284875),(1405,134156727894237),(1406,1121530461325557913),(1407,1062978719843827886),(1409,79172421288017),(1410,1135039063265132714),(1411,63228361768982),(1412,133047350132758),(1413,1135040155125456982),(1414,8892389116999019921579),(1415,9298276039463032807607),(1416,76171477315285562806436023),(1417,522480785270988887),(1418,1094477526137757873),(1419,544999334170386488),(1420,132502896590993),(1421,8965959894120512241802),(1422,2292159898610742275262896285294626),(1423,136903225057464),(1424,1040432681274720431),(1425,73448811145479500027363354),(1426,391843957598109721),(1427,517946396499173398),(1428,100617059246230),(1430,1139547611231748280),(1431,8486340006664909479994),(1432,7181434955),(1435,96218677297287),(1436,62126433886240),(1437,265742617134940179),(1441,941308952808382478),(1442,70730646359605113329934350),(1445,1099011913835569335),(1446,75259875414005870571700246),(1447,96768768458887),(1449,788217906056077447),(1451,98410317701146),(1453,123315045737123898500644930),(1454,544988886527975456),(1456,1116992768917864480),(1457,544999332492484681),(1459,103366643761309),(1460,211690075019395083),(1461,1121528813870317752),(1463,1040432681274695833),(1464,96768768655505),(1466,53332354408465),(1467,1058442681200525451),(1468,563003285842821152),(1469,127008760971407),(1470,96217066496138),(1471,1121530463808970936),(1472,136904701657263),(1473,1121529913650503855),(1474,62129386938385),(1475,1121530462466408600),(1476,132506722107537),(1477,136905372598417),(1478,14027382918),(1479,18777373921608059924081185396179214370),(1480,1139547611231772903),(1482,436899197137412125),(1483,100617059221646),(1485,136905372827824),(1486,436899196936232992),(1488,43433863757841),(1491,94012271190066),(1492,463901001410535438),(1497,100617260572822),(1499,34760565381070958293868591),(1501,136905372827793),(1502,508960090113040416),(1503,1080943081916399648),(1504,1116992772810154000),(1506,136905573892249),(1507,76473745663678470251954329),(1509,7890085144293779429479474461425679),(1510,1089998115900424375),(1511,94011398602766),(1512,626454483856473270054340141088),(1513,8121000024),(1514,436899196801646618),(1516,6493974569610130817105),(1523,1139547611231355047),(1524,67129725839514305318606327052386033698),(1525,127005875183766),(1526,1094477526070403222),(1527,76473745663680669274734694),(1529,544997681010171936),(1530,6899775871448246394894),(1531,563009331076210741),(1534,15503999161),(1535,9150404784418038702128),(1536,136904768807138),(1538,136905372786914),(1541,5903651742052110155914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076476 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x281c3bc819908e5 0x46c0dd88a90d02 0xa7414d87630232 0x1cdc428810b10f2) (w 0x9c411382730302 0x42e10a80e9051a 0x18f20a3c80b0c69 0xdec3d142399016)) (q (w 0x97627580e10b2a 0x47c08e807b146d 0xcdc15081fd098e 0xb5412e8239038a) (w 0x89c13981810566 0x844107828d04e2 0x8dc11c433d8426 0x42c0a3833d10f2))) (q (q (w 0x40c099820f0426 0x3a41468271044e 0xad415980228207 0x15a4169845e8047) (w 0x165429a842f0217 0x8c38a84eb0b22 0x1c3c38c871307f2 0x8e38586f30d22)) (q (w 0x5a4099c9b50c85 0x11ec38284e7130e 0xfbc1fc83f707e2 0x3a42be8ad5119e) (w 0xcf60328680828f 0x1dc2032c0650cfd 0x14d411385290a42 0x112c47f8bb308ca)))) (q (q (q (w 0xd5627580e90d0a 0x10bc1aa83f90215 0x13ac2c885950a6a 0x8c0a3833d00ca) (w 0x2b6c283808b056a 0x14d45b1402381d2 0x2fa42c984630bfe 0x10cc21882d105ae)) (q (w 0xfe40cd84e5085e 0x1a4438787190e2a 0x854107870b0de6 0x42e16a8bd080cb) (w 0x9c00680c50491 0x46c0ab88a90d02 0x9c4113829d0232 0xa2439b80e904e6))) (q (q (w 0x1db41fc810b028f 0x1d9a085c21510a2 0x134c2b0873b039a 0x33412e842f0b2a) (w 0x33610782d505a2 0x15842198431045d 0x1d3c34d83f90336 0x83c3b387350dfe)) (q (w 0x604438419b819a 0x89c08c827502ae 0x8be0e28879053e 0x33411780350335) (w 0x8c10780650216 0x44023810301d2 0xa4400b80630032 0xa441664011803e))))) (q (q (q (q (w 0x1b0c2cf85d28047 0x92c055825b050e 0x7dc03c807b02f6 0x7143d38879053e) (w 0x1964228758808f 0x8e0088023003d 0x3360e2831510f1 0x2bf2081c1611375)) (q (w 0x75a085c58b09de 0x66e5e384ff0ffe 0x2bfc23282510e2e 0x334389803d0216) (w 0xa4438586c50c62 0x1d92124c2770562 0x134c4c58847138a 0x10bc01f84310866))) (q (q (w 0xe1405488cf0a0a 0x1cd431e87b70ec6 0x9dc16e81690ab6 0x190212ec2b105b2) (w 0x1414128849b165a 0x18d453a863f0c56 0x163c1e28738850f 0x2a4399842f1722)) (q (w 0xb5e36487371446 0xc561b9841d07cd 0xfc21884331316 0x156c1c280a90a0a) (w 0x1b4c128876a807f 0xf416b819b007e 0xa4457f8465050e 0x2cb41288640807f)))) (q (q (q (w 0x2eec25b86350c56 0x42c57f8465007e 0x924023825d0522 0xb740b482d904ee) (w 0x156c158801901e6 0x11e074808a807f 0xfe1588019007e 0x2a631887b70e29)) (q (w 0x66e3b181cd0e6d 0x162c0cd84f11789 0x11943e8419b89a6 0x89c11884c70ed6) (w 0x1b4c0e28879066e 0x1b22124c7630e6e 0x194368425d8d6a 0x11ec40386ce80cb))) (q (q (w 0x279c03281cd0c02 0x4640bd8157019e 0x1e403d829f0536 0x9745a2807303e2) (w 0x143c18f849b06f6 0x2a40cd82490a1a 0x1daa032c20f0562 0x1b4c1288a2317de)) (q (w 0x9dc0f78a328153 0x2bfc118810b0536 0x2a42328a510ed6 0xa442f087370da6) (w 0x1c52054c2150562 0x85403280a90bc2 0x1d8a032c2130422 0x51c42840a98472)))))) (q (q (q (q (q (w 0x8bc05482370217 0x3a41098215041e 0xa4400b803f00ca 0x1b4201fc0190562) (w 0x11aa032c7671242 0x168451b8609045a 0x131c1708301023e 0x2a0414f817b0156)) (q (w 0x71443c83370c02 0x143c24d837b00ca 0x2a6108820f0a1a 0x4340c080cf04cd) (w 0x28e451941478372 0x304297419b8462 0xbdc18a40c18a5a 0x1d940608471092e))) (q (q (w 0x31c0a381a70336 0x14441cd82f5007a 0x40c16d8459107a 0xfe43cc827d0936) (w 0x1bfc3a7869b00ca 0x13c43d981cd0ece 0x134c2c5858d0a8a 0x85415882910152)) (q (w 0x2a610782130422 0x21e41e382291301 0xfe43cc85690336 0x1a5439d83410e6a) (w 0x84410786c90e62 0x10840c784c4818f 0x1e6414f82290866 0x1c4c38c81c510f2)))) (q (q (q (w 0x2a4348870f0d8a 0x83c2be82b1018e 0x1daa054c211042a 0x89c263853510de) (w 0x21e419b85690336 0x1b4c1fc827d038a 0x1db438a87630e6e 0x2a610a82b10152)) (q (w 0x2894128846f0ee1 0x118a063c4651242 0x1f0436b81039392 0x1cec0638718828f) (w 0x126c1bd81471242 0x13ac53f80e115fe 0xca2063c20f0522 0x1dac060846508de))) (q (q (w 0x9f42b4819b0a6a 0x1db438a86d307f2 0xac414880a9018e 0xf5c20a40a9842a) (w 0x1fbc4da810d0736 0x31e31e8289007a 0xdec09983f90205 0x29fc07088c30936)) (q (w 0x8bc085820f018e 0x85415880a901d2 0x6414880170426 0x7c0088023007e) (w 0x180436740a980c6 0x12bc1bd8065144a 0x196286850f0936 0x134c2a281cd00e1))))) (q (q (q (q (w 0x88c5e0406580ca 0x1961a0842700ca 0x17e424d89530d9d 0x1c625e8a7f00e2) (w 0x13ac038846515fd 0x109c14880650446 0x3343b340659782 0x233a038c2d904fa)) (q (w 0x1b44141805509b2 0x1b0c3e086d70da6 0xb6403886cd0d16 0x1dc43e9875e80e3) (w 0x2bfc23282511446 0x9f43b688cf09a6 0x6ec09c40c78522 0x31e15882d9018e))) (q (q (w 0x47408f807b0bb5 0x141414f81f90946 0xe142188433037a 0x1b4c475828300aa) (w 0x1a2c36187c10dae 0x19403880c70d9a 0xb640238341084e 0x2a415882dd02d2)) (q (w 0x5c0088023007e 0x7c14880630032 0x266c03480988023 0x1edc3a2401f8212) (w 0x8e1098637042a 0x47c2cf403f8d62 0x27ec0c180db00ab 0x28cc59382b1106a)))) (q (q (q (w 0x9440cd85190a76 0x126c53f40659462 0x1a642d88450e86 0x134c232887d0b1d) (w 0x2cc40e281cd098e 0x1c62a7872f0e1a 0xbd403888190e85 0x1d1c0348741077a)) (q (w 0xfc3a487c300ca 0x1be434b873f0d96 0x1f74397870d0e3e 0x84c31b82150e8a) (w 0xfe10780110d62 0x134c27581cd0e85 0xbd443a89b480cb 0xfc07480650a2e))) (q (q (w 0x84c3a286370fba 0x1c34031820f042a 0xfe008872f0d62 0xac457f88790e85) (w 0x1a614886b10b22 0x13bc24d899b0ae5 0x7343a287430a02 0x119403484d300ca)) (q (w 0x28c412882310a6a 0x119406040698d62 0x131a054c54b1446 0x2cc40e2807102ba) (w 0x2a43a08b910e86 0x1c7c03487470a96 0x1cbc14886b10e1a 0x185c2cf40698d96))))))) (q (q (q (q (q (q (w 0x1dc0fc81c30526 0x60c0bf85b902d6 0xadc15a82b306da 0x1d243e1882105b2) (w 0x1cfc07986cb00d2 0x1c3438f86f90d2e 0x1a601f80110d62 0x147a035c28d00d5)) (q (w 0x170c2ff84690a72 0x5fc2ce838306fe 0x1943a28aa50a06 0x1d1c1d48a6309a6) (w 0x1ac437c86970e7e 0x2a9c3d240718e92 0x1d0447f82ff08ca 0x16442ca88fd0896))) (q (q (w 0x28044da40a98e1a 0x2a9428187411606 0x134c03284ef0e8a 0x1ac3a480710152) (w 0xad415987430cf2 0x22c28382b1056e 0xa44358870d0e3e 0x1d02032c0e90e5e)) (q (w 0x194034406b980a 0xfe0088063007e 0x6ec3a1810502ad 0x21e42328119019e) (w 0x94441c8b4d1212 0xae438f83a90462 0x23143a140658e5e 0x1d1431b874110b6)))) (q (q (q (w 0x83c10a82131232 0x288a034c6cb0d62 0xd442e1874108da 0x6f413c87430b3a) (w 0x172c3d881bb038a 0x1cfc032874700d2 0x1cbc15c871f0d2e 0x19636586b10e1a)) (q (w 0x1ebc236822914a5 0x83c0c28a2310b6 0x5ac2dc89fa80e3 0x84c0e287fb0576) (w 0x296c4508a268117 0x22c3a1846f0f9a 0x1d1c0388741077a 0x84c0cd87450c6e))) (q (q (w 0x2ffc16d820f042a 0x1b2c03287490f86 0x1a5c39f806301e6 0x1d2c15c82910e3e) (w 0x1ac4386803f0e5e 0x8b418340658022 0xea42c184390a46 0xde2038c5371036)) (q (w 0xa742c381f10842 0x23fc11384d31212 0x1442045c2b914ca 0x123424d81f31686) (w 0xbfc0458465090e 0x11bc458408b841e 0x1c43a3808b0e82 0x18dc3e683b10e92))))) (q (q (q (q (w 0x84410987430e8a 0x11c117820f042a 0x1cfc031806501d2 0x1ac4386871f0d2e) (w 0xfc3a582b90e5e 0x6ec2da403f8022 0x7dc10b8743008f 0x1d042398185176e)) (q (w 0x1963a3871f0e1a 0x11e0fb8047042d 0x1c612d825f1699 0x12cc4cc893f0ae9) (w 0xea4032828f1342 0x1c7c365872f0e8e 0x2a642287408117 0xa3c596849b0966))) (q (q (w 0x1c3438f80230116 0x2edc03540238d96 0x1c7c358874308ea 0x2314035c7470e1a) (w 0x84c03487450c6e 0x1c34397820f042a 0x1a638f86cb0d62 0x1354280849b1801)) (q (w 0x11d4035808b8e8a 0x19e2035c6cb0e86 0xb6415882c50b62 0x11c0c0807116f6) (w 0x1c638f872f0752 0x251a063c28f16fd 0x33628085050706 0x33424d828f0ae9)))) (q (q (q (w 0x14d429e80c70e8a 0x1194292851f0456 0x1941d4806b00e2 0x1a437c86970e8e) (w 0x1c3439780230e96 0x19638f86cb0d62 0x12fc09387f90b0d 0x6fc0fb82170562)) (q (w 0x22a035c1851446 0x24a410b4071980a 0xc0417c81f51126 0x142c1bd8a8106ea) (w 0x136c0e387450956 0x1304263888f09a6 0x1ac3a0807108ca 0x1be434b873f1662))) (q (q (w 0x1cbc011874b00d2 0x1c7c36586b10e1a 0x288c23280468047 0x604557406b830a) (w 0x1ac3a0846f008e 0x1a403280230e86 0x1c7c36586b10e1a 0x11e25b8b2c8047)) (q (w 0xfc37180630045 0x22b41ba40238022 0x131c26081f109a6 0x1c343a188e508ca) (w 0x216c3a0820f077a 0x1c3439787431662 0x8543a2820f0e3e 0x2a2032c2130c6e)))))) (q (q (q (q (q (w 0x1c7c53f849b0bf2 0xbd41dc888680d3 0x14441bd839b06e6 0x126c25080a701ba) (w 0x61442287af04ce 0x238c28f407185fe 0x1d1c29b83a90ace 0x1c43a083bd095a)) (q (w 0x1943e680690e96 0x85410987450c6e 0x1cbc34b873f041e 0x1963a4871f0e1a) (w 0x6ec26989010551 0x119423a84c70982 0x49c0da881280d3 0x2dec24980e702ae))) (q (q (w 0x1d0c598806914d6 0x2fd403b816a80d3 0x19e40bf81270b72 0x1d2c16282c10586) (w 0x6040c2874100d2 0x208416c82b104c2 0x1c3434b873f01e6 0x1b2c3e180650e92)) (q (w 0x1c34035874080d3 0x26aa035c0650e3e 0x126c249846f0992 0x134c27587450a02) (w 0xac413081810696 0x1ac032874905b2 0x1ae37186b10d96 0x49c2d8807317e9)))) (q (q (q (w 0xb6415882c50cf2 0x1a4035874b1042 0x8c3a487c300ca 0x1b8c35880630d96) (w 0x452011c011007e 0x1a9c1f7828901ca 0x1c7c3a08bed0e8e 0x2fac074872f0e1a)) (q (w 0xfc371802301d2 0x152008c0630022 0xac42c84023823a 0x604538403f8a6a) (w 0x18e0c28ae480ab 0x18ca032c0e904e5 0x2e1c2c9406980ee 0x194c205871880d7))) (q (q (w 0x199c1fd872c80e3 0x2a61fd865c8117 0x4fc0a283db0195 0x27f425d8416818f) (w 0x1daa066cb2d0b8a 0x1792072c76f1106 0x40e1c58391080a 0x1b82072c0e50ed9)) (q (w 0x12bc533410594f6 0x4ce1c286528217 0x216209cc0c50219 0x6c42494145872a) (w 0x2b9c2228ae8828f 0x19841fd872682bb 0x63e561872482d7 0x66e32783fb0dbd))))) (q (q (q (q (w 0x6f632383fb0ce9 0x29020dfc3fb0cad 0x27520e3c00d0346 0x11e425341cd82da) (w 0x85e0bc89ac83eb 0x106a114c28b158d 0x41c00f422f97a6 0x24e1788092803f)) (q (w 0xb8438189c50de9 0x8de26a8742820f 0x1cca11cc11b0d0d 0xfac4df824985fe) (w 0x9860c887ce84bb 0x1b8a143c23b0019 0x1cb2146c6df07f2 0x85a149c74b07f2))) (q (q (w 0xfe43a2405380a6 0x1bba10bc76d0e4e 0x10dc39d428d851a 0x1fe03f8b768553) (w 0x179215dc1670c9d 0x277415742d7922e 0xb2414382aa860f 0xca61588982862b)) (q (w 0xe441dd824b1639 0xb6c22f8bd5053a 0x2b6c08d8135172a 0xb6a09ac2b7086e) (w 0xad42d1433d97ee 0xd2e17f87168683 0xd460bd817d0a49 0x1d721aac3a911ed)))) (q (q (q (w 0xd2e4df83eb0696 0xda610f8191040d 0x18921b5cb750c69 0x287a1b6c16902ce) (w 0x6b4105437f8572 0xe6e16288568707 0x1b4a1d8c1891011 0xece362862b170a)) (q (w 0x1cb21dcc4ab1331 0x19d439287270736 0x1c6c555873c8737 0x8e439e43bb8ed2) (w 0x1c340b486308473 0xf6e0b48634878b 0x215a20dc1690c79 0x13542628aab052e))) (q (q (w 0x10f60b3865e852f 0x112608d8b571645 0x112e17782f10899 0x18da20dc41b0e85) (w 0x58e1b6865902c6 0xa5a1b6c4b71279 0xaf42244297866e 0x8de11b8744857b)) (q (w 0x112638583850e6d 0x82a21ec43d0e85 0x8841de444f8442 0x11ee17788e0877b) (w 0x1a02252c21505b1 0x117c05688eb02c2 0x12c613d8656894f 0x2a6425ac8df0d55)))))))) (q (q (q (q (q (q (q (w 0x138e0d089fe89c3 0x2ac2272c7ad115d 0x4a425a44e7832a 0x8dc3a5412991be) (w 0x12d60e7800c846f 0x24da283c1b1040d 0x142e16d820f0562 0x1b4a28bc27d1255)) (q (w 0x225a28cc75b030a 0x142c16f45438376 0x2b6056870c8a17 0x1e7227fc1ad09fd) (w 0x1c622a2c95d00be 0x1cc52a45619092 0x16260d582068acb 0x163619b8b450e49))) (q (q (w 0x141428181eb03e9 0x101420485e483eb 0x11841a985028b1f 0x21a428043538716) (w 0x168c48b833c8b3f 0xfe422e433d96b6 0x16a609789e88b4b 0xa7a2d8c361099d)) (q (w 0x2c57b45b58572 0x19c09281408b73 0x16ee0e282a08283 0x16f60b380110cc5) (w 0xb6a09ac1610269 0x16f43a345bf922e 0x172e0e788368b7b 0xfb2138c28b04e1)))) (q (q (q (w 0x105a02ac26900aa 0x6b40088579163e 0x174e25b850d043e 0xbdc17f84970e81) (w 0x178625b895a8bbb 0xd0a2f5c3a90859 0x1242cb435986b2 0x23744cf84748bdb)) (q (w 0xfb22f8c4b70fb2 0x181433c45f38752 0xfec23145f78dc6 0x132c1ab88fe8bfb) (w 0x1826145880e8c0b 0x183e46d83210921 0x208215ec43b0579 0x2dec55946118436))) (q (q (w 0x16362c683748c27 0x15e230bc3a90a45 0x282230cc2731372 0x189e0e88623843e) (w 0x20e0418037013d 0x73407385cb0019 0x44093808502ae 0x1c7c0b386550c73)) (q (w 0x56400b84810cea 0x12040ee86328903 0x45c1f7846283bb 0x69c0e7800d018a) (w 0x82c1048b4f06f6 0x1c7c0b981dd013e 0x4410e8015007a 0x1206257851082e7))))) (q (q (q (q (w 0x5ce008808502e5 0x195231ec20f1041 0xfbc4d3467182e6 0x7742a587d90bc2) (w 0x1a1e014830c8cf7 0x3002348c011082d 0x6ec50446958966 0x135416e820f0986)) (q (w 0xc8c34383828d3b 0x1a7439687d9165a 0x2e040ca84e708ca 0xac40ee87250966) (w 0x2e440e88b048d57 0x13e400a86ab08de 0x1ad60ee8b388d57 0x1ab235cc4d50b05))) (q (q (w 0x1aae15886ab0d6a 0x1b7e396854b151d 0xcf234ac46f0d29 0x117c1c884d50586) (w 0x1c7c39683ef08c6 0xb7c13b8b2d0af2 0x85434a87251672 0x77437a86930e42)) (q (w 0x14c26146958966 0x1a7416082c3111e 0x119436f801909aa 0x645c18b810e4a) (w 0xa440ee87210d2a 0x14e355801509f2 0xb062e2899b170d 0x2d8234ac1dd1041)))) (q (q (q (w 0x1a7602981dd0562 0x18cc33a84e30251 0x85410d888b0032 0x14c00a81dd0f7a) (w 0x1cac34a869d041e 0x1a7639686c700a6 0x259405b80b114d1 0x14d401e800d0ad2)) (q (w 0x73c3198a8f09c6 0x208400c820f0436 0x2de27c81dd17e6 0x2da355cbf30d59) (w 0xb6c28587910562 0x1c7c1c28bbd157e 0x1aac39581dd0e12 0x1b1c0ee869d0f7a))) (q (q (w 0x2de029872b002a 0x1cac36381dd17e5 0x2822029c6ad00a6 0x7440a3c195028e) (w 0x2dc23780530d3b 0x1ef42854053802a 0x7445828a51016f 0x1aae27c801503ba)) (q (w 0x77436fc7bd05bd 0xfbc229871e8e1f 0x6c4319870f0af2 0x774107821d035a) (w 0x5cc53a871e88a7 0xb1413d86750caa 0x77442c82dd05be 0x11823a7c4f90d8e)))))) (q (q (q (q (q (w 0x227419e845f11f2 0x156c3a782190e3e 0x77437a86930e42 0x18ca3a7c4d50a2a) (w 0x86c151867509c2 0x2084285888b054e 0x1d3c39587bd14ca 0x1cb400a86c703ba)) (q (w 0x1aac39284530e46 0x2f9c10344e180a6 0x1f4454782a314de 0x86c387474f8a96) (w 0x159c15888988e1f 0x1cac3de849d05b6 0x1aac22984e10e9e 0x14c39184f903ba))) (q (q (w 0x54c4f14453802a 0x1c3c3cb85750a52 0x18cc53781a50362 0x114c23881d1043a) (w 0x2c8a270c01500a6 0x278c08c871d0876 0x10ee0e889370562 0x278c21d812b0ce9)) (q (w 0x12743958a9f0a52 0x60423287230912 0x4ae23881d1040e 0x4ac3968be7016d) (w 0x81c0c981a703ba 0x114c23881d109c2 0x23c205bc053002a 0x1c7c0088655042a)))) (q (q (q (w 0x1182095c6ad0d8e 0x77411f41038206 0x1c7421a8986847f 0x19c221dc1dd0e12) (w 0x1f9c16f867504f6 0x1182229c6c703ba 0x7442854489872a 0xfbc5de871e89c3)) (q (w 0x2dc394467183ba 0x268423940b78256 0x4ac27c81d1160a 0x9ec32a87bd002a) (w 0xb442cf46ab8d8e 0x13542bb85350b06 0x1ef413b86ab0e4a 0xb4605b85150e5a))) (q (q (w 0xb442cfc6710e11 0x2adc4d0872285a3 0x7a447986150eee 0xc7418988b50a0a) (w 0x1c241c28463048a 0x1a4c390843f0886 0x9e413e81dd0dea 0x2dc168859f0afa)) (q (w 0x1ef4363827b0caa 0x7a44c3870883d3 0x7a633a81dd0e3e 0x17540f580d50e3d) (w 0x5cc319821b05ba 0xb442be81e90262 0x1c8413d82790caa 0xa4436381dd0d26))))) (q (q (q (q (w 0x93413140d5802a 0xb7c0f285d503d3 0x1a4c390813105b6 0x7ae2be829103ba) (w 0x10a41c883a70bfd 0x1c7c21b8bd508c2 0x89c15581190e3a 0x79415f817f04c6)) (q (w 0x1c8416d82df0562 0x19d40ee86f50d26 0x1b1c05b80d503d6 0x10ec38f40b7802a) (w 0xe6a05bc0b70e5a 0x35633a872d088a 0x1ca43918467077d 0x15f42cf85c51342))) (q (q (w 0x18740b9871f01aa 0x86c47986550c66 0x9ec13e827904b6 0xb6c16e82770f7a) (w 0x77434987210562 0x12f405b84f90d8e 0x1c8c29a8a4a83d7 0x91625e89a1151e)) (q (w 0x126410e86870415 0x1ca42338723064a 0x1182192c4bd08ea 0x96c21782df09f6) (w 0x130c26982450b2a 0x1b1c0ee89ab0376 0x167c00a80b709f2 0x60409583250e52)))) (q (q (q (w 0x2fc1da4245816e 0x152c238852d0d6e 0x12f42cf824500a6 0xe2c2304053802a) (w 0x5fc2d185ff0226 0x8642018407057e 0x1ef441084fd05b6 0x1bd434987210e56)) (q (w 0x2302122c6c703ba 0x102423141038206 0x40c089825b8722 0xb6c10c82bf0b46) (w 0x14c32a827b11e2 0x1bd43498721048a 0x14e0f586c703ba 0x5bc122c08502ad))) (q (q (w 0x93413280cf024e 0x23c416d82190baa 0x19d40b9865504f6 0x774349872100a6) (w 0x5409582910d8e 0x2b4c24440538afa 0x14c319821b072a 0x512029c1eb03ba)) (q (w 0x96c19e41458436 0x23c42df82190206 0x18cc0b9865504f6 0x1cb406a84d5028a) (w 0x1bd4349872100a6 0x12f427c86c703ba 0x24cc4d540538e3e 0x6b40d88b2d01ab))))))) (q (q (q (q (q (q (w 0x744103820f03ba 0x1c9405b8181002a 0xb7a081c12b00a6 0x81c10781dd05a2) (w 0x2dc0c0801503a2 0x40c09580530e4a 0x83c41086c68207 0x2dc0c081d1040e)) (q (w 0x14c39281030e56 0x14e00a81dd0256 0x209205bc6950d8d 0xc84343410383a2) (w 0x654240820b092a 0x14c393812b895e 0x249a0a2c0b7041e 0xac40dd84c309a6))) (q (q (w 0x1c8c23382db0a16 0x2dc10787bd028a 0x1c9439481dd0ab6 0x5402987270206) (w 0x130c2698b9a816f 0x266c2bd41458376 0x9ec278858b0caa 0x16242858a6f0a1a)) (q (w 0x1b1c0ee8145126e 0x87c0298727002a 0x1c9c392872308ce 0x2dc3958b8100a6) (w 0x1c9c00a87290206 0x266446840b780a6 0x2532081c72b0956 0x516395856f133a)))) (q (q (q (w 0x5140f5c55716d5 0x1c9c39580b70206 0x83c36f410380a6 0x14c39381dd0a22) (w 0x8663de8566828b 0x51212dc55b0936 0x5162ad825b0c1e 0x86215fc1dd0c79)) (q (w 0x96c53342198ab6 0x40c585814484b7 0x74412d4103816e 0x5160298727002a) (w 0x5142c484e114cd 0x14c393801503ba 0x1b1c15f855b0f7a 0xdd4384425b816e))) (q (q (w 0x1cc268837b0662 0x16241048acd0a22 0x2b3215fc0530e4e 0x544f682bf03a2) (w 0x1cac05b80530e4e 0xbec384425b84b6 0x137426d85a30bca 0x119c24d84870986)) (q (w 0x6ec0e8872514ce 0x1a4c3908015057e 0x1c8c02987270dea 0x14dc395853d0a7e) (w 0x40c12d821f0e5a 0x1ca40298727016e 0x11d43138472816f 0x14c3938015016e))))) (q (q (q (q (w 0x17e4158892e816f 0x5423981dd1356 0x40e029872708ea 0x17c212dc6290a1d) (w 0x13ac2ca8a630efe 0x11d423984af0f6a 0x18cc5d08708857f 0x2dc35685f90446)) (q (w 0x6ec23980530e4e 0x1c7a081c4750206 0x1cb42698587075e 0x7ac5bf42d18562) (w 0x1cac18f81ad03d7 0x77415882d10d4a 0x4455c42d188e6 0x1b1c13e80b70ad2))) (q (q (w 0x5217dc1031616 0x6b418f43259356 0xb4423a83250992 0xbec39581eb0d8e) (w 0x14c39384730206 0x163c48b88cc8207 0x19d40b9865504f6 0x1a4c3908441088a)) (q (w 0x15da0f5c6c70dea 0xb462a885930652 0x5cc33a84470225 0x1ef455f8b5d05b6) (w 0x7ac39682d10e56 0x1bd434987210422 0x1c7c20686ad03ba 0xfbc21780530e4e)))) (q (q (q (w 0x1cb4168872a8227 0x1b1c08984531042 0xfbc230842f081a 0x14c393871f08c6) (w 0x44e05b837b03ba 0x169c10988f10025 0xf041a483130bca 0xddc38f846108c6)) (q (w 0x44c319807706ea 0x77437a87210e12 0xdec05b86ad0d8e 0x3840d887b48027) (w 0x7ae02987270227 0x862034c06903f1 0x12dc39542199616 0x14c393849b0432))) (q (q (w 0x83c22980688433 0x1c9c0dd82190a22 0x1ab40f5872d00a6 0x1a60098709016e) (w 0x864288820f01a9 0x1c9c00981eb03ba 0x1a600a806900a6 0x60439187db0925)) (q (w 0x18cc03b81fb1752 0x83c410872b0446 0x1c8a06ac72703ba 0x144424d80630902) (w 0x14c39386c701aa 0x1c9400981030e52 0x2dc356870900d2 0x18e19b84c48027)))))) (q (q (q (q (q (w 0x6ec26987090e3a 0x87c49b81d10e4a 0x1c9c00a821f124e 0x1dfc2f0406980a6) (w 0x19ec38f40b790d6 0x1c9c0098b61096e 0x1a40ee82b100a6 0x1034430863280d3)) (q (w 0x144206ac1dd04b6 0xb7c319820f081a 0xbd425c810390c2 0x1cac3de80d509e2) (w 0x1b1c0ee854b0a9e 0x1ab400980530e4e 0x77408140d580d2 0x164c1b282f50972))) (q (q (w 0x21da081c6ad0b22 0xdec10782630902 0x14c411384611042 0x77408183cd0e3e) (w 0x40e3568593085e 0x40a05bc0b70e55 0x1e0c2c980b704fa 0x1b1c02987270026)) (q (w 0x11c3de40b783ba 0x1c9c06a80b704ee 0x11e034801300a6 0x1c9c0ee84b716c1) (w 0x2df2034c2b100a6 0x2b2c0a28535017e 0x11c0098937039e 0x1a63958069002a)))) (q (q (q (w 0x61424d85170025 0x1cac03486ad0d8e 0x14c39384af0e46 0x6c40298727096e) (w 0x118c1c9868880d3 0x1c7c0bf83ef08be 0x9dc13c82c30af2 0xb7c16e86330e56)) (q (w 0x1a4c39084531042 0x1a436381dd0dea 0x2de023872d041e 0x1cb45d484530275) (w 0x19d205fc6c7008e 0x19541f78173117a 0x9dc13d85790e3e 0x7743d782630e56))) (q (q (w 0x61403480470e5a 0x2fc10986330d8e 0xac448a40bf844e 0x5cc32a827b05b6) (w 0x356363801503ba 0x18cc109813b03f5 0x356363818501aa 0x222c13b84e90f79)) (q (w 0x77406a8675088a 0x1c7c03480470e5a 0x11bc30740bf817e 0x2fc391851114ce) (w 0x4c0238069016e 0x16205fc0530e4e 0x1fb43d64059825a 0x824013805913c6))))) (q (q (q (q (w 0x1a453381d1040e 0x14c3938013008e 0x5405f86ad016e 0xfc41fb85e48027) (w 0x46c15b829e802b 0x11e15c8586804f 0x1232029c89307cd 0x281a02cc46d030e)) (q (w 0x8c4150406988de 0x1b8c2fe864e816f 0xb9c26086fe817f 0xd5c1ae40d585c6) (w 0x4ee10a85048207 0x74410481a50f2d 0x5ce1648b66828b 0x1cba075c0eb1535))) (q (q (w 0x7ae0088187943a 0x17320fdc2c91229 0xd54384421983aa 0x1c2c38b87130e22) (w 0xb0e3f5874084b7 0x1892168c9bf0e5d 0xbfc2f942fb87f6 0xc961ab85b08627)) (q (w 0x144a143c0ef050d 0x217c02284f10732 0x1160dc832d0212 0x1aba084c1cf06d1) (w 0xca635d86ad137e 0xcf631d85090c65 0xd2628487e307d1 0x8f413584b7139d)))) (q (q (q (w 0xd240ee82dc86ab 0x11cc412835784b6 0xab415889b9092e 0xcf21aec3ef019e) (w 0xca40fc825b00ee 0xa8c0ea82bf1162 0x83c111835d0376 0xdb42ba83ef008a)) (q (w 0x4240978355096e 0x9ac067823d044e 0x116143800704da 0x4263a2823714bd) (w 0x15f44a4896f08aa 0x426045810883f3 0x1f8a151c16b0e89 0x2b14290852308ce))) (q (q (w 0x6c45678356867b 0xcb420b4355841e 0x15e42ba81b907aa 0x2e1c179884286bb) (w 0x1e82179c56d0d22 0x2c241ab84a7042a 0xcf411f43578652 0xd5c0c782a30032)) (q (w 0x12ec17985770a6a 0xac4164835506ba 0x14141c28636847f 0x26412d885314ae) (w 0x6424d81b70362 0x96a179c2a3159e 0x129c3d0821515aa 0x31c17983291612))))))))) (q (q (q (q (q (q (q (q (w 0x29ac11f82ad00ae 0x1c9a063c475000e 0xd240ee823f977a 0x422179cb0904b6) (w 0x126c29a81f9018e 0xa8c56785770032 0x29ac17983ef031e 0x33c0aa814d0b96)) (q (w 0x11d409780e9000e 0x9ac11d823d044e 0x31e143804504da 0x2c22084c1670265) (w 0x2b3a099c65901f6 0x4244df85050936 0xb642de8133143a 0x6410a86b51672))) (q (q (w 0x26fa099c2190562 0x1dac39b87270546 0x8f4063886d0266 0x114136826b019e) (w 0x1d12022c28701d2 0x1c7a063ca751606 0x1dba099c72f0fae 0xe14560418f870a)) (q (w 0x2cb419741f98546 0xa1e0cc89ae84d7 0x9ca179c19115d5 0x8f43c74329808a) (w 0xd262b28aca867b 0x1442194c32904dd 0x5bc0a04355896e 0x5be23c89448283)))) (q (q (q (w 0x61a095c21f0255 0x744104435781e6 0xda604385ca86bb 0x8121c5c4b308e1) (w 0x19e2102c0890326 0x221c1ba43958236 0xddc124871c86eb 0x60419442498b1a)) (q (w 0x19e45de86808733 0x1cbc15e86788737 0x1b8a15ec74b0dc6 0x57422f43a788c6) (w 0xfec464415d88c6 0x22c21a8656875f 0xefe231846107f6 0x5121e6c2bb0dc5))) (q (q (w 0x23fa02eca9500ba 0x181442e440389ee 0xb340a1440789da 0x10fe16481288877) (w 0x18a220c1a511b1 0x1cbc3868743046e 0x101e20389408887 0x1c643a48bbd0ed9)) (q (w 0x111e10e8a98888b 0x64413081ad12f9 0x1c6c03888c884c3 0x10d438d40718e16) (w 0x11c456881e088a7 0x19bc16286f083c3 0x22543b742c58fca 0x114c38544898cce))))) (q (q (q (q (w 0x124e310816e88a7 0x19720b2c16508c5 0x22ac1f486cf01b2 0x19e40af8636892b) (w 0x87c1aa415f8792 0x39c044803086ab 0x12e62ee870c8793 0x13162a281d90f39)) (q (w 0xea44e280f907d9 0x1346200889481f3 0x13563b58b850c81 0x195c33186a70cb9) (w 0x1c2c30b871689b7 0x1e1c32b44dd8e12 0x19f2270c71d0e76 0x13a634086850f0a))) (q (q (w 0x190a1c4c3891221 0x214276c74902d2 0xdaa278c15902ae 0x117c2318ae9086e) (w 0x27cc028859c86d7 0x36c59d405184f2 0xd1c1a784c08a17 0xc7c1b08890868f)) (q (w 0x191c0b086588a2f 0x59c0ad86788a43 0x1eb44f1415b8a42 0xb062a582c08a7b) (w 0x28c229fc0c5021d 0x10d42d245578a6e 0x15ee00580ca8acb 0x43a0b2c38702c9)))) (q (q (q (w 0x2c4c39045878796 0x11f423b87310ea6 0x16261fc83e688fb 0x1d2a2c5c4631611) (w 0x79c3a5458d92a2 0x161a0f3c6e30e8a 0xb2c2c943d187a2 0xf3c05d833c8b0f)) (q (w 0x11ca05dc23d1102 0xfbc5de4287850e 0x28f40d08ab28b3b 0x16961fc88228b3f) (w 0x15042b483c10b01 0x128c16c89170bca 0x252c2bc44a38a02 0x2a43a04501896e))) (q (q (w 0x1b8c498862c8153 0x1a6a2a0c15902e2 0x5e60bc817d112e 0x13c6067811909e1) (w 0x124a2d3c1a1166d 0x7941e3831906fa 0x15a42b5846304ae 0x1a7c16d89eb05be)) (q (w 0x102c14281670e06 0x7bc03144938cc6 0x175412682630e2e 0x1d9447882db0422) (w 0xb242ca84d309d6 0x10bc3a9869f0522 0x10d43b984370d06 0x1aec13d879f0ed6)))))) (q (q (q (q (q (w 0x163c45f45b182ce 0xacc4fd85a30bfe 0x59c47882db0422 0x16c4376871704f6) (w 0x1c0c34f84310866 0x7a22d8c6bb0ea6 0x17943ae85a3030a 0xdf410782111122)) (q (w 0x1dc4202840906f6 0x117c23088f105b6 0x1d4c381869f0926 0x1aec13d879f0ed6) (w 0x16c438b866302ce 0x28aa0c2c6630e72 0xad40ef86ed0732 0x9dc14083530f16))) (q (q (w 0x1a7c10a879f1672 0x59c35d87530e06 0x102c3b88409080a 0x12a40f78aec83d3) (w 0x134c30580630e52 0xe043ae85130b82 0x118c458840d0862 0x11d43b2855108be)) (q (w 0xdb453f857507de 0x2e743a98703096e 0x1aec107877109f2 0x13e424987710516) (w 0x61436a871702ce 0x7be3b986630e72 0x77c376839903ed 0x17920efc6bb056a)))) (q (q (q (w 0x117c23184310702 0xb721a9cb9d0b1e 0x77e35d821103be 0xb7c466891703dd) (w 0xd4c34f85a30502 0xa2c0ef87030ea6 0x13e424987710e72 0x59c0c286d50e2e)) (q (w 0x7a45de41df8cc6 0x1b5438b81df0ed6 0x6163318167030a 0x59c0efc2850ff9) (w 0x1ff407e809483d3 0xe1c109816702ca 0x190435d809580ee 0x1d1c33181850e2e))) (q (q (w 0x1dc449086d481fb 0xc742b1860c830b 0x3f600880fc83df 0x18c39c4211843e) (w 0x134c27587650e2e 0xa7c1588211124e 0x2baa108c5b50ee6 0x4d43a343998356)) (q (w 0x1ce43a987030d3e 0x10741b944058dda 0x102e4ca85788813 0x2c3220ec42f12fd) (w 0x124e0958623095e 0x2b141fc87c90ee1 0x12a63a3872907de 0x118a249c21f0925))))) (q (q (q (q (w 0x1d1c38b83870952 0x102a254c74702d2 0x126c5de877107de 0x135410d81690f56) (w 0x12a43b58387011a 0x2ef2046c7470e2e 0x198c3a3871702ce 0x1d92205c729158a)) (q (w 0x143c07084d300c6 0x118c464837b0ee6 0x1ca456287390e2e 0x3f458c81bb0442) (w 0x1dac0b3808d0c82 0x38633187470816 0x1bb40ab81190421 0x21403f835d148e))) (q (q (w 0x6ec11080e102e2 0x23432080fd1632 0x1d7418f87708423 0xdec231860107f2) (w 0x1d9403184d30a1e 0x1ca439c87170422 0x2c640dd82210e8e 0x846046864101fa)) (q (w 0x1d740cf831f0309 0x14341bd849b0c02 0x1d9403184d30a1e 0x1d1c39487390e2e) (w 0x6ec042844f0442 0x23432080fd1632 0x102e54c800c830b 0x1a0c0e6818500fe)))) (q (q (q (w 0x1d1c110821102c2 0x190407080fd010a 0x48c2054185811a 0x291c20281570d06) (w 0x3840b8807f06ba 0x3f404281850ed6 0x3f410e808d0c82 0x23aa070c08d0c82)) (q (w 0x181c2ff83f10862 0x8240dd889708d6 0x22d428284d7041e 0xbdc17c84910936) (w 0x1d943008a810eba 0x1dac1c280e108ea 0x2343208085030a 0x1c5c39c87290e8e))) (q (q (w 0x23607e87530e06 0x2242070c42114b9 0x10044bf40fd86f6 0x157c16d4185850a) (w 0x10065378b208423 0x1442202c3fb1779 0xb2441f43998732 0x10861118a7e8817)) (q (w 0x12a60428195089d 0x11a26ac6010cbd 0x143433384d3086a 0xf34245849b0842) (w 0x197417f84d503a2 0x195450e837b0952 0x6041108b190ca6 0x58c32c8085089e))))))) (q (q (q (q (q (q (w 0x14440db809e8843 0x2140ac82210842 0x6a404f442182c6 0x58c04281590416) (w 0x127c54683ec8953 0x125c32e82ff1176 0x196c32485050936 0x58c10e84a889ab)) (q (w 0x197456785088953 0x19545658195034e 0x33c0b180850ca6 0x10e0b180850086) (w 0x56402189db02ad 0x10e0b180850a42 0xc2c046836112c5 0x193419080b7073a))) (q (q (w 0x6ec04b84410062 0x214106820b140a 0x14a04bc00715de 0xccc24f85a1002a) (w 0x295445d848b009a 0x193432e82ff0a16 0x25c0c0819d0342 0x55c08c8127079a)) (q (w 0x148432d86510c92 0x194c32a8a1d02b2 0x19840848163010a 0x3c25486590842) (w 0x83c26a404d8086 0x33c012802b005a 0x424021800f009a 0x195450e84210cc2)))) (q (q (q (w 0xdca012c6590ca6 0xfb41fb845b151a 0x4ea021c2ff0a12 0x199425586610212) (w 0x13624b849b1242 0xb432680430cba 0x192406780ef0056 0x194c32a8a1d0cb6)) (q (w 0x3c012864b0cb2 0xb401c8030805b 0x1a2018c1630102 0x16ec150865f0376) (w 0x25e152865e8073 0x89c1e7846508de 0x1f5a01cc6530072 0x2344e2810988ae))) (q (q (w 0x195450e865d0072 0x4ee0ac81570232 0x426046810909b5 0x67622b83e30851) (w 0x2a341b984590855 0xc2c187819d1156 0xbdc09d847f0086 0x287432d86490062)) (q (w 0x9432586530caa 0x4640078009000e 0xb40ab8127079a 0x14840b1808102b2) (w 0x179c23640318cb2 0x89c06f85bb0b5e 0xeac50c83cf04b2 0x123445584650742))))) (q (q (q (q (w 0x10c0848515033a 0x196c324847f05fe 0xb4c41c41098caa 0x193401c808d1466) (w 0x604084865d0346 0x46409383cd0062 0x3c040802d02ae 0x58c29080070012)) (q (w 0x19643298a1d02b2 0x3c2007c0250c96 0x49403e81570332 0x1a432f402d801a) (w 0x7da018c1bb038a 0x26fa01cc29f05aa 0x119422b825101be 0x23450385ad0fae))) (q (q (w 0x70c018865f0b36 0x28c01c81bb038a 0x1944324802d0016 0x60432a8a1d02b2) (w 0xdc45e78172805b 0x115c21a89c50cce 0x55a018c5eb0fae 0x21cc3d68a3f00fa)) (q (w 0x1ffc2724039855e 0x198410784ad0352 0xe40dd8a2b03ee 0xaec0938031011a) (w 0x28740ac8181005a 0xb632586530caa 0x166401c85430cbd 0x7ec33340318ca6)))) (q (q (q (w 0x1f5c2928435044e 0x49c018808d0752 0x24ec4e240698caa 0x149422b8431046a) (w 0x3c61d485eb0fae 0x3c40468599012d 0x29ac2328069079a 0x287432d8649005a)) (q (w 0x3c32586530caa 0x5640b18521004a 0x2f3c4f2402d8cb2 0x1f5c1f5808d0036) (w 0xcdc22c845b0cbe 0xc041bc83770662 0x195450e802d00f6 0x9432586590ca6))) (q (q (w 0x29ac2328030805b 0x69c13586608063 0x60451581ab034a 0xe40dd864b0062) (w 0x33c1d583e880d3 0x1ec03c8157000a 0xc40c081fd00e6 0xe40dd80691576)) (q (w 0x194c32a86510c92 0xc614881190c96 0x55c002807316d1 0x26fc18080cf014a) (w 0x1492002c119138a 0x170c09084690156 0xce400a87c70b6e 0x115c4ac84250666)))))) (q (q (q (q (q (w 0xea40b083f707e2 0x19344d7800c8073 0x6040ab804d00fa 0x26fc00282f7019e) (w 0xc40468039138a 0x196c32886490522 0x28740ac816302c2 0x9432586530caa)) (q (w 0xb408c8659001e 0x7cc1ba40058cba 0xfdc22d83f10602 0x9dc4df83ed05b2) (w 0x193413a826f019e 0x14941288227052a 0x19240c08a6b08ca 0xea408e86530cb6))) (q (q (w 0xdda018c655011a 0x1094443807b0602 0xfdc22d83f108ae 0x37c0288a32809b) (w 0xc042cb859b0b5a 0xc402689c5137e 0x1944324808d0752 0x47432986550cb6)) (q (w 0x10cc3e34031823e 0x228c32f40518862 0xbdc3258653054a 0x1e61be845c80d3) (w 0x8c303846b00d1 0x195432886490602 0x1a628a865d0ca6 0xdf4449807b06f1)))) (q (q (q (w 0x108c20f845d0702 0x195450e865b0c92 0x9b451f40978ca6 0x2c03e83cf02ae) (w 0x197c2cc846f144e 0x3c63298331066e 0x1954034809707cd 0x19743258031023e)) (q (w 0xf842124069943a 0x1a422d845706e6 0x141e6803101e2 0x58c32e802d0232) (w 0x194c32a8a1d02b2 0x196400780250c96 0xfb4052819c800b 0x3e17f88ab009a))) (q (q (w 0xf8c52a807b0085 0x1172016c00f08b6 0x16454640318812 0x170c5e58379066e) (w 0xe041be84590f8e 0xea41d1802d0062 0x192c00282ff001e 0x287432a8653004a)) (q (w 0x196432d86510c92 0x5041eb857a800b 0x962198078801f 0xb633080d90da5) (w 0x13632c80d91611 0x147402cc5330119 0xfa2034c3a108ca 0x1ee404640798742))))) (q (q (q (q (w 0x25e4b9808c80f7 0x12078c46f0b3d 0x59c002410981b2 0x20da09dc0110243) (w 0x5640738157054e 0x5041b4800c8283 0x4ec12081211506 0x21ec24b82488283)) (q (w 0x43408880c7036e 0x80c0628acd078a 0x8041478073010a 0x25cc54980e312d2) (w 0x5ce0ac8009025a 0xe0c0ab81271025 0x11c400681a101ce 0xda40b983cf1506))) (q (q (w 0x4ec090814102b2 0x5ce0748b288283 0xc7a0cec1210276 0x134c2968471043e) (w 0x11c1d0863f0a6a 0x256414b82b9143e 0xf6c31686450296 0x4ec0b4841b078a)) (q (w 0x7c2bc41a38282 0xf3c0068471091e 0x4640ab80e30056 0x9dc1698227053e) (w 0x6040ac826704d2 0x89c0348958803f 0x1b841348435112e 0x7c37886e90dba)))) (q (q (q (w 0x82c10481810376 0x68c04281410242 0x8740d1401f8276 0x11941e7402b8276) (w 0x19b411381cd112e 0x1b0436486c51212 0x7c0b086d10db2 0xac04282090376)) (q (w 0x50409d81210346 0x16e40ed401f833a 0x82400f80cf02ae 0x4ec0d180850056) (w 0x147a00fc1590282 0x1602015c3a90a6e 0x221a09dc43909be 0x23d20a0c6990e9a))) (q (q (w 0x364329419d8512 0x15a20d1c0110e12 0x14bc04641c38ac2 0x7ce296808c838b) (w 0x2320fbc5310119 0x14542aa41fd88de 0x9663d6808c8493 0x232135c51508e9)) (q (w 0x1454123426d8a52 0x9d62a5808c848f 0xeda14bc54f0119 0x8f4046429f8a2a) (w 0xaee28a8552847b 0x23216ac54d0119 0x145423942418482 0xc7e28a8830861f)))))))) (q (q (q (q (q (q (w 0x232190c51510c5 0x178c0464375925a 0xf5e28a898c876f 0x232030c0610119) (w 0x1454483440993fa 0x10864b2808c883f 0x232211cb0f0119 0xbc046442b94ca)) (q (w 0x10e658a808c805f 0x23222bc79d0119 0x2c44046445992fa 0x11a6544808c88b7) (w 0x232237c51514c5 0x2cb404644739696 0x123e50c808c88eb 0x232241c4830119))) (q (q (w 0x2e0c04643cf879e 0x12b658d808c8953 0x23226ac5151355 0x145407240c18182) (w 0x41e28a810681cb 0x232066c0cd0119 0x14545e644d797ce 0x137e28a89f089b7)) (q (w 0x2321a5c5150695 0x151404641298252 0x13fe27f808c89cb 0x232285c8730119) (w 0x29b4046450f949e 0x14764ae808c8a27 0x23215fc515057d 0x145412d452195f6)))) (q (q (q (w 0xcf619e808c84b7 0x23215ec2bd0119 0x149c046443f887e 0x1316262808c8a4f) (w 0x23226ec51509b9 0xb04046426184c2 0x14a6500808c8583 0xa1a23ec51508f9)) (q (w 0x14f404642878a2a 0x2ee05d808c8a5b 0x232297c5150b15 0x1664046453195ea) (w 0x13628a804c8a67 0x232078c0f10119 0x14540e1401f803e 0x283416282da811b))) (q (q (w 0xc340b182ef0896 0x3443a241c3829e 0x9dc31b82df0436 0x3b411d878e85df) (w 0x3b60448087001a 0x3b4177828902c5 0x8ee10d82de81db 0x343f884df06e9)) (q (w 0x2e12177c089010e 0x3b4177444b8f02 0x1c34576871e81db 0x4c418182bc85df) (w 0xaf63a5872f0dc6 0x992154c2a90e91 0x215424c430384f6 0x21c0e988368933))))) (q (q (q (q (w 0x74c1358a6a89bf 0x90c56883ce8a2b 0x130e23384c28a7b 0x151639783f90e75) (w 0x1bbc3a48b950d09 0x1b8c01386788a97 0x153e1c88b8e8a9b 0x118c22f82b30862)) (q (w 0x1b722a8c2df05b6 0x154e37586e3177a 0x1b4a2aac11b0fad 0x10dc364455f977a) (w 0x257c33645618cda 0x1586365856107de 0x153c2f2834105b9 0xd042f243918722))) (q (q (w 0x84629c853b0422 0x6541a0c21d16e1 0x19340b386ca8a9f 0x15ee0b086ca8ac7) (w 0x2622c5c1690d95 0x55c5238067043a 0x111c4ed4067810a 0x56401e801100ce)) (q (w 0x19c2bd866c80cf 0x162c31540678ac6 0x89c0fb406780ce 0x126c25583b2888f) (w 0x19bc0b086e28767 0x1ea415486848ac7 0xadc41c457b88c2 0x163e3e185f68b17)))) (q (q (q (w 0x28a21cac3950e5d 0x8c437045998646 0x26fa2cdc265137e 0x3ee59384b101f6) (w 0x3ea2d0c167160d 0x1c3207dc1dd0212 0x10a4212811d12f6 0xea439f869707da)) (q (w 0xfec1ff83f50e5e 0x168421781dd000a 0x27ec16c45a1800a 0x8c292822d052a) (w 0x64513813308ca 0xd640918157010a 0x1cbc34b842f001a 0x55a099c6f90e7e))) (q (q (w 0xf5c099807d024a 0x1a9c4ac8741087a 0x1cbc1d481630e1a 0x3d406b80f702ce) (w 0x3ec03385a1019e 0x7740028159079a 0x42418140f5885e 0x20403e831500ce)) (q (w 0x58c0fd8227024e 0x8644ac874281ef 0x3bc12340fb942e 0x3dc0ab80b901f6) (w 0x7ec0ac81210e1a 0xd5c1d482c9024e 0x774217800501ea 0x58433e40b982b6)))))) (q (q (q (q (w 0x4400240ef8e82 0x3de29a844681eb 0x210207dc2ed1311 0x49636583ef00ce) (w 0x125435383a50bf5 0xee436186cd0d9e 0xe04369890d04d6 0x158409883ef070a)) (q (w 0x4c4cd834d0d96 0x117c09286c50db2 0x1b2c1f7806708c6 0x4c61d48304824b) (w 0x1b2c4ec831f0b25 0x4741504133885e 0x5fc06f81c1046a 0x1b4402885ff0b56))) (q (q (w 0x2714486801d0622 0xe4400986d3137e 0x1a2c36682850506 0x10cc21884630d86) (w 0x1b6409986c10dae 0x1b2c22f81251192 0x76364806707de 0x15ac2b483190421)) (q (w 0x1b0c34586cd003a 0x1b0436b843308c6 0x49446486d90266 0x19c1f786cb08be) (w 0x273436c401d8d92 0x2324369842f06f6 0x1b145de845f08c6 0x1b2c00e896b0d92)))) (q (q (q (w 0x1b7200ec3ef00ce 0x496113823103f6 0xb4c0dd8a1504c5 0x4ce1188839016e) (w 0xaac0a180b3048d 0x52e0b4814a8383 0x8c40aa8ba70419 0xea401c84288423)) (q (w 0x15e40428aca8073 0xaf433c422d8022 0x13602686ca846b 0x117a123c01306d6) (w 0x1b2a141c46103f2 0xa5603386c50abe 0x1cf439d827f1105 0x220a15ec0d9137e))) (q (q (w 0xea44df853712ae 0x193432b86670cca 0xc1648586ca8607 0xc0c15e80670d92) (w 0x1b6215ec013157e 0x19c36486cb075e 0xc5621b85548607 0x18b437781690f51)) (w 0x3442a7828f018e 0xc7e00880170dc6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,10200817688),(7,8117544759873206624395),(8,1425561),(9,1491030),(10,123314123386405015691821122),(11,1523798),(12,1425454),(14,119309226369078),(15,9298280538107340922913),(17,122407096840672632358789126),(18,436899197540229197),(19,50031738830877),(21,4612231017210795745367),(22,8855256894083166822423),(23,1058473471284674674),(24,29319808829438574935531590),(26,1139543212648005808),(28,1282431700738532142382873055664329203086999585),(31,139104059564093),(32,116561923940489),(33,17115838926879030924528188660329398278),(34,1121499123834839191),(35,68726725247035),(37,127005942538390),(38,6715299453201998872663),(40,117269494288334069109948482),(41,16617195864489124568339110882378334214),(42,69823804402924402805981206),(44,124258908258418),(45,96768768655499),(46,129207784399023),(48,134155586928754),(49,486447589735653418),(50,101167352037529),(51,12214255649),(52,97863179329587),(53,9335174031757284933784),(56,9298275989426595807264),(58,463914747386011655),(60,116004383023126),(61,1139547609016713330),(63,1058442681200550027),(65,62870636662092568835793031),(69,1134990677303369817),(70,76171476765780980680736824),(73,14295900304),(74,436892597718556689),(75,842266599142613106),(77,9039422560108445917239),(84,1035911484024758359),(86,10469621793),(91,517946396431958042),(92,1139532211961094177),(93,124257364795506),(95,6862873390397438509088),(96,1099002566376079474),(99,16107307089),(102,9335174021861411586162),(104,1139543209359646895),(106,15704358979),(112,34155733491348372264804366),(114,76171477301709337948520504),(117,100615582834826),(118,9334876756245774196832),(119,126454307012641),(120,1058472917770231922),(122,11677212696),(123,115456573587507),(124,4243161012352741482521),(125,17614299415394551720453234350447181890),(126,1121528813869989969),(129,7564079388915934544008),(130,102265051127866),(131,63228026224707),(132,684594975807381527),(133,1135039612953878704),(137,139104396075216),(144,10201341985),(146,9334759629665683824691),(148,6936818041062914310258),(149,132506655146159),(152,807171665994927526810191773768),(153,52895744001403356337938458),(154,279804675603064522010156875805),(156,55616491367525793297227912),(157,563013732679770189),(160,4665206776114060220146751226658822),(162,129205167054990),(163,127008761045162),(164,72539681625894416395173932),(165,1134986277444886561),(173,10470228001),(174,9297861653862831292448),(175,10470162465),(177,10201727009),(178,436897547668365329),(181,1080947480969617497),(183,33853797224871843798024226),(185,12282355865),(188,128648968003619),(191,1819509228529090594),(194,9335043359741346840601),(195,10201284641),(197,1324087980348203014),(198,1324114368627269638),(199,9298239945236414079055),(203,8892123343588780810296),(205,837753100084912186),(206,132503433502873),(209,95662746558487),(222,702645111263797276),(223,684600475714789463),(224,544750443698991235197847158899),(225,343037694175610638709372712669401851150392),(226,134155586650226),(227,1040432681274458250),(228,481939041164943371),(229,163425616307353245215308726278),(230,86321931640974),(238,704545),(239,544961395582771217),(240,1053967119858139311),(243,9298239979321207152672),(244,544988884380098577),(245,11677679649),(247,277330306792439746886575341625),(249,134155586912370),(250,2434168957717639150333346605039650),(251,134154512908402),(252,1080947479962918993),(253,139100771729565),(254,129208120270962),(258,96768768688263),(264,52896629607279267643088951),(267,136355548889177),(268,129205234262155),(276,1139547609419432119),(278,1121515066820337809),(279,2515318406800537372743199611224130),(282,138550948626528),(283,1135039063197065312),(284,1134992876326314011),(285,62126165327889),(286,102816619585650),(287,8854874052928723345440),(288,102816350888050),(290,788217906056052881),(291,55011880861242940744990752),(292,136355885252723),(296,4243192539750297198647),(297,8375339773454902059063),(300,842271545871089778),(301,1053968764360048690),(302,8486020236247892090902),(304,1058448729051619442),(309,15705333875),(310,134705409581170),(312,136901480038550),(314,139104933027954),(321,1080947479962943520),(323,8375664083209836191859),(326,136351924822074),(329,138546787590233),(330,131953609867318),(331,139104664330354),(335,14161166451),(337,131951596798041),(338,3948044634570407501871),(340,136347495669789),(349,138555110105203),(350,1135043457754267763),(351,1139543212111134835),(352,9335174019113974956146),(353,1053968764360220768),(354,138550948626493),(360,517966739612033046),(362,136905641074802),(363,309515236066230751995881824290),(374,51132592922694),(375,57181517643814),(377,1053944579668443311),(381,5608458770086332391440),(385,1135007167494406169),(386,9297978718315480530976),(387,6899884008966661201934),(391,15436898419),(393,4243215057748434214934),(394,4243188036150669828125),(399,9335092935077953478714),(400,9298280537014675341427),(402,129206643695786),(404,1121499123901980838),(407,9298280541963551178928),(414,102816619348082),(415,1116992773615460380),(416,11745411217),(419,58830449418317),(420,8596970924914128846927),(421,8486020237897226706966),(424,7718191139),(425,1010189298781438891347935494169),(426,136905372598447),(429,129207784546474),(430,1058448728581857422),(431,544988887400439881),(436,12550791307),(437,702640713217277984),(438,136905372663991),(442,101167351881842),(447,563013731606028347),(449,101716570980494),(452,62129655373841),(453,136904903041251),(458,85768349900827),(460,8892384600202501554351),(461,8855139765306268057628),(463,6752183897313234911246),(467,837717914571718688),(471,4612122917624860639257),(472,17115838850115866865028371556230905866),(473,9187528014426342031414),(475,8670915580528077717550),(477,1135035757280067610),(478,1085494517279613073),(479,9297843613625127403552),(482,9664315425),(484,7305698874393506152583),(486,102264782405665),(487,124256760512626),(488,7859263322892843270280),(491,1040433780785995891),(493,79171347496993),(494,5906292803),(512,1040432131183337642),(513,1135039063265132748),(514,4169401057656271274009),(515,139104396075234),(516,124259378307186),(517,1139531664554434669),(518,132505379938449),(524,16644776088),(525,128652524994593),(526,9334597487985141678112),(527,6899902034917157068915),(528,846779544618819698),(529,9298276030114566692978),(531,136351656296505),(533,1135043460707270770),(540,842274297670410354),(541,76170444040871572367687828),(542,128653061865505),(543,9334894770645156020338),(544,12282372246),(545,1135039063196958762),(546,1117024657037000736),(548,131947905630289),(549,9150620950603082883089),(551,1085463728604979342),(552,16913244316),(553,138544975421518),(555,846779546565165170),(556,842274297670320242),(557,76171477274727327435513970),(564,1139547610761625714),(565,194621209362531),(566,194621209395299),(567,1139547061005811827),(569,1098993770350174322),(570,1139547610493157490),(573,14832705692),(574,942181),(576,132506654998704),(577,1139547609687883890),(580,623984649550820330555711356960),(583,8338874179505261527154),(585,132506923622575),(588,8523413684425008275478),(593,20771641885508445931559944650437820450),(594,62126433959983),(595,1080949678986199128),(596,1121525515335098482),(598,6899911046513921441906),(600,83568923975735),(602,842269349062525062),(604,1044926379458224199),(609,517973337956999210),(610,8633923006042635354226),(616,8892267458776789155865),(618,846779546498056307),(619,1139547607271792754),(621,1040433780853497971),(622,63779392569394),(623,15772016779),(624,136349643341914),(625,1040428282691068039),(626,846779546564911218),(627,136904701427887),(628,74962256289176073404088348),(630,136349106503713),(632,9150373256467639918615),(633,4464621029227030569039),(638,4464621025927824343072),(639,139104932470898),(640,136905372664016),(643,128104850079910),(644,463919145969901590),(645,842273747041992818),(647,1139547610090733682),(649,1058473471284396146),(650,69821923213377438257037427),(651,1121528813870227632),(652,8855473083357954695207),(654,846779546565034098),(656,134155587002482),(659,139104932790386),(660,1058472920589369458),(661,8891875632415135498265),(662,71031291772857637833588850),(663,517962341028200470),(664,100616455217266),(665,1058472917166243954),(670,70729023456002577330749554),(671,65287897924442826694877320),(672,6862913959078774038586),(673,770174366729855055),(674,136345482371159),(675,13724936101522781667380),(676,13724936103172250435636),(677,9150422815860589289554),(678,837755299041075242),(679,15503581329),(680,18777373921610175802492902583382065184),(681,1080966171056357408),(682,4243165518152532975645),(683,37783396492986990186684471),(689,102265050841121),(690,4612231007314721300560),(701,9150287675433960472608),(707,1139544860908798108),(708,544988887064920134),(709,517946396431851546),(710,1134959886615314464),(711,9150422830156656410656),(715,14351864145614343323654),(716,127008157278374),(717,56219293759581809543667734),(718,977343248056573984),(719,127008761045127),(721,1842027226665943074),(722,4464621029226963460152),(723,127005338452103),(724,129205167079563),(729,3350807),(737,3187043),(739,3186983),(740,3350823),(743,14352080331592878678034),(744,1135043453593067613),(745,1121528814205829329),(747,3350845),(748,122408203798455938494070850),(749,2028448957264014187361744988487686),(750,8560036900521772703815),(751,14647165200672710262850),(752,136905574195408),(754,15052993570294320398402),(756,12064621030353373036610),(757,517963990765748250),(758,117570471080877648846643206),(760,1139547611097522392),(764,1139543212648358064),(766,436896997979717657),(767,14942313105852063088706),(768,3948067152569081397327),(769,562999985160208413),(772,136901480022191),(775,127558852821201),(776,544997681010049041),(777,127008761045158),(779,522480784801194034),(780,9187523493234663153830),(783,87971266215951),(796,842261101785850001),(821,1012659133566734209357168435218),(840,119311240331438),(846,1058472921193210031),(850,66524480462880),(851,4243215057748501389391),(857,98410049232934),(860,563013732679901244),(862,14315123794700413599778),(863,436896998114123801),(957,508960089509019718),(958,1117024657036886086),(960,1117019159009239136),(961,12684034080),(962,544999334170386520),(964,136903694680231),(967,12282380438),(971,1058448728514674830),(973,463924643528040486),(975,62126165450784),(976,1080949679992873053),(980,544988887064903712),(984,68723436617776),(989,1040432131049119914),(991,1040432131183337622),(992,136351656386614),(993,136351656443961),(994,1121496924475826326),(995,14315123807345938333762),(996,136905372663961),(999,1058448728581857446),(1003,517964540790104090),(1007,132506654916783),(1008,1044962120432017583),(1018,132505715417264),(1020,16912711773),(1022,30789479956497),(1024,132502963200105),(1025,1035927975893524519),(1026,136905372565657),(1030,544998782736703544),(1032,481917598876090382),(1034,136351656902713),(1035,9150639005139001606187),(1037,563016481593065532),(1038,463924642386993199),(1040,66524144861216),(1043,131947838185489),(1044,139102985822269),(1045,1139544862318485724),(1049,139102986403957),(1051,11745443982),(1057,76473745650166570851860680),(1058,3837386685927263756335),(1064,131953073455153),(1070,16175169744),(1074,4612231017210057261081),(1077,16712106200),(1078,129204361674891),(1082,139104060383445),(1085,14564253830),(1089,563016481593032760),(1090,563003285842837578),(1091,2028466290842674116885172300431366),(1092,127007620407462),(1096,1121528813870252208),(1097,2028466291749516060052333485178886),(1099,481939042305957930),(1106,436896997308817433),(1107,693638465322098830),(1109,463919145969926223),(1112,132506655146167),(1113,121502545149984),(1114,508966138500882511),(1115,436899197539844125),(1116,114904267309126),(1117,4169428084752130891850),(1120,53332488683545),(1121,1139547061341741273),(1124,563003285842886688),(1125,9187564035528591614097),(1126,53330340937753),(1129,136904768684199),(1131,544997684231815238),(1133,127558852821192),(1134,136904701657304),(1140,1121528814205984976),(1141,508960090381549647),(1142,1040432681274704047),(1144,53330005327897),(1145,15089945614031377539106),(1146,132503500677295),(1151,129758144512204),(1156,68723436568618),(1158,1139543212648243404),(1163,1842040973782655010),(1165,1121530462130856089),(1166,12282159242),(1176,436899746691678225),(1178,117570471157442691406618630),(1180,396364601266618375),(1181,16617195862012337906097615151594356742),(1182,136904768684215),(1184,1139543212648317132),(1191,136903694680181),(1192,68723436552224),(1196,481935743771099215),(1210,98414009008210),(1215,9335043359741414146080),(1217,12415631392),(1224,136905572950073),(1228,127558852821209),(1229,136903761952921),(1232,136904701575321),(1234,136904701575351),(1235,114905475383328),(1236,68723436617760),(1247,517963990832963606),(1248,508963939007717424),(1249,87970459901975),(1250,517963990832963654),(1251,136128068501605072126751667837006543773702),(1259,68613440138143526198296711),(1261,10537361542),(1263,1121524412534620214),(1264,648571678695759951),(1265,1058448728716075162),(1274,3288653839),(1276,32439150051353),(1277,14905419600110645796898),(1282,8633913992245169733770),(1283,129207784259722),(1284,127005405601962),(1285,103366643761299),(1294,83569394008097),(1295,563013731606028348),(1296,702614322387746833),(1302,1135044011469766832),(1304,4280162589091381600311),(1306,508936997617008665),(1312,101167352037514),(1313,1035927976296177703),(1315,10268893322),(1316,100615380688935),(1318,1121528814205796553),(1324,85770296361021),(1328,1135044011469766801),(1333,127008760971398),(1335,12416573610),(1340,85221144526906),(1343,1139543212648366256),(1344,481935193277063238),(1345,11745247375),(1349,53198639723788536736989320),(1350,2028466291749516073564784185065478),(1351,1139544862251368636),(1352,6789199044230358679700),(1353,842261101517365390),(1354,1058470169796796554),(1355,129205167136943),(1358,481935193277063182),(1360,128655344214191),(1361,544997684567400496),(1364,96768768688143),(1365,481935743771074586),(1374,68725987016733),(1375,16644243545),(1376,83569393999950),(1380,32989040082969),(1381,15637799054),(1382,1135044011470176432),(1383,127555698098265),(1389,53330273763357),(1391,14564303000),(1394,517972787999858726),(1396,702640713217220636),(1397,1053944579198673062),(1400,1135033558256771143),(1404,792729752423284875),(1411,63228361768982),(1419,544999334170386488),(1420,132502896590993),(1422,2292159898610742275262896285294626),(1423,136903225057464),(1426,391843957598109721),(1427,517946396499173398),(1428,100617059246230),(1431,8486340006664909479994),(1432,7181434955),(1436,62126433886240),(1447,96768768458887),(1449,788217906056077447),(1461,1121528813870317752),(1463,1040432681274695833),(1468,563003285842821152),(1469,127008760971407),(1471,1121530463808970936),(1474,62129386938385),(1476,132506722107537),(1477,136905372598417),(1478,14027382918),(1482,436899197137412125),(1483,100617059221646),(1486,436899196936232992),(1502,508960090113040416),(1503,1080943081916399648),(1513,8121000024),(1516,6493974569610130817105),(1525,127005875183766),(1534,15503999161),(1541,5903651742052110155914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076476 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe14475803916f1 0x124c3754039886a 0x10d44ac86e90072 0xea4008831f0de2) (w 0x1b8436e86e30c9e 0x5c23f86e50db6 0x1f5c44184f0863f 0x321abc9bf08be)) (q (w 0x214271807f039a 0x26a43d884ed041e 0x8c430186850ece 0x441ab83f90f82) (w 0x206a03fc3a912b2 0xa3c03f87490572 0x1fe00b82770512 0x14e44e2893b0849))) (q (q (w 0x994291811d01ba 0x47611883a90fae 0x1b2c36c843500fd 0x11945fe407f8512) (w 0x1fe00b807f04a2 0x4640ac824507b5 0x99414e82db019e 0x1cbc39e82310572)) (q (w 0x4413b807f0d92 0xa3c38c407f8512 0x1c2c362871b0aae 0x1fe00b828900fe) (w 0x1fc00289a90ccd 0x183a03fc31f04ee 0x12ac01a889104d6 0x2ef44798014848b)))) (q (q (q (w 0x83c5ce82450cc2 0xb6c16f82b10566 0x195c32886490cb6 0x5c13b80050cb2) (w 0x91603f831f051e 0x282455084c908dd 0x21ec29f428997fa 0x125c0448155001a)) (q (w 0x6cc0b6820b00b6 0x4416581a7036a 0xa260d680110512 0x1994159c8b312fd) (w 0xa240028659157e 0x91603f8277048a 0x914329828f0511 0x744135407f80fe))) (q (q (w 0x9160d68bfd1412 0xdec1df42898022 0x19842fc8481063f 0x914135864b0f3e) (w 0x195413b81ad17fa 0x1fc14480050cb2 0xfbc5b58abe80ff 0x199c01c86611192)) (q (w 0x194432b865908fe 0x2b3a01cc6550cb6 0x12cc2bc42898966 0xafc5de866086af) (w 0xd5c035856d1332 0x194c32c80050512 0x135450581c6857f 0x236c13584c90432))))) (q (q (q (q (w 0x71e237824905e2 0x126c25788b50cc1 0x117c2178593038e 0xafc55f846f09a6) (w 0x1432980390cb2 0x117a0e3c07f0522 0x196421b8005157e 0xafc144845e857f)) (q (w 0x71c1648647086e 0x196432986570072 0xe6148807f000a 0x1cdc31a821b0a09) (w 0x1c2c464871a838f 0x124c135812a8513 0x4be097841e857f 0x167c0d0879704d5))) (q (q (w 0x53c54843578112 0x440e88797040e 0x38c15780b3032a 0x440e8800d025a) (w 0x9ac0ca8612825b 0x2dbc0978357025a 0x4b603f80390022 0x15e45b5849b038d)) (q (w 0x1ea4231873b07de 0x71e31a838707b6 0x6ec13489c3016d 0x8c42278b190302) (w 0x8b439d42af810a 0x1c2c5de87a907de 0xb4c10843578e5e 0x33c1348b270302)))) (q (q (q (w 0xd5c0998119114e 0x21415787370892 0x8c4397801702e2 0x2dbc364812d0dc2) (w 0x71c079807f0022 0x5c03f870b0e5e 0x19ca0e3c0f3025a 0x1502108c6dd004e)) (q (w 0x28c2169c437172a 0x19b43428357929e 0xfbc1fc82d30cde 0x6ec2a6836b0422) (w 0xea403f801116de 0x3cc0968017038e 0x1e82108c16d02b2 0xfdc13c81f516d6))) (q (q (w 0xb74230857b07de 0x11fc1b5882105be 0x19a43368ae903eb 0x1b7213cc20f002e) (w 0x9e421b85550a82 0x4b400b807f16de 0x5b40ac81c701e6 0x440a782110412)) (q (w 0x1b8c510863685a7 0x844104820f05a6 0x44096814f02da 0x94c365421181e6) (w 0x4b43718017038e 0x3cc03f801116de 0x9a20a3c011028e 0x9e2129c157019e)))))) (q (q (q (q (q (w 0x445b78017062a 0x71c079812d00fe 0x2a4213cc15f028e 0x440aa8a83018a) (w 0xc561c3846285a7 0x6040d089db04a5 0x8c413c82d3041a 0x844079807f0022)) (q (w 0x9e63e089be84a7 0x33c13c83b30af1 0x8340d089db02ae 0x71c096801705a6) (w 0x445b7801d0422 0x19b213cc0f300fe 0x2dbc129827915b6 0x83c079807f0022))) (q (q (w 0x83c0fa4253828e 0x1b741c386c10d1a 0x20da0fac62d02d2 0x51c12981f505a6) (w 0x1fc0088b6f002e 0x51e10880f3025a 0x432129c5150019 0x4de2ca81370076)) (q (w 0x1bc409b84c90c25 0x76c0ff842f086a 0x55c08c8429000e 0x7d40e6825301ce) (w 0xea403f8b6f0dc6 0x3cc0968017038e 0x51c10081ff0422 0xec08a41378022)))) (q (q (q (w 0x7d605b801c8077 0x444058803b04a5 0x2dbc0ab811903ea 0x7fc0dd80f300fe) (w 0x94a01dc0110402 0x4dc01d80e301ce 0x844008814703fe 0x39c0ca82528077)) (q (w 0x452071c01101c6 0x8b42bc8211036e 0x152a09bc0f300fe 0x34062854d07f2) (w 0x84401d811115f2 0x71c1d4807f0022 0x6ec079812d002e 0x45209bc0e3026e))) (q (q (w 0x82c01d8171006e 0x1fc00880890342 0xdac2a6414781e6 0x3406281f582be) (w 0xec09b811115f2 0x4b403f80110422 0x51c0dd81c701e6 0x2c4006413781c6)) (q (w 0x214453811100be 0x440a3813702e2 0x2c607180f300fe 0x48c05b81050851) (w 0xea408c805f001a 0x6dc24b405f8376 0x7340628203021a 0x229a082c01102da))))) (q (q (q (q (w 0x6ec0fa4123810a 0xfbc00e805f0246 0x2dbc00b81c70162 0x38c079812d00fe) (w 0x41400641378022 0x84401d813715f2 0x5c43d805f0246 0x7407181c7025a)) (q (w 0x1fc0088b6f0162 0x87401d405f81e6 0x2240d0820b0163 0x19e202fc01100be) (w 0x38e37186cb0b16 0x2c410440f3872a 0x38a058c01100be 0x19ca071c11b172a))) (q (q (w 0xbd2071c0e30736 0x2822082c4150a2e 0x17c05880850076 0x10dc141403b8022) (w 0xea407180f3037a 0x66c2a9405f8026 0xfec2cd40b18dc6 0x1b2432b84b101b2)) (q (w 0x4c05880f300be 0x19dc15b88cc80bf 0x38e36486570962 0x2e543238ae90bf9) (w 0x58c02680e30752 0x17c4190404d8026 0x2afc25588910126 0x18b41c380be81c7)))) (q (q (q (w 0x38c02686dd0dc6 0x136009816300be 0x8ea02fc163048d 0xa8c365863704f6) (w 0xe402f80e307f6 0xec0b18013009a 0x17e560870c809b 0xb7c24d8277159d)) (q (w 0x18da05fc21b170a 0x46e05f80f385f6 0x70a09bc9a5157d 0x2cc3f082cb08de) (w 0x9ac26481b5048a 0x54c5bd878f001a 0x82c13b891d0112 0x67c47687bb00b6))) (q (q (w 0x161c072405b8076 0x11ec44482490902 0x1e7c24b830d05e2 0x136c1eb8277036a) (w 0x16c00c803b02c6 0x120439b40e58332 0x55c15389c5064a 0xf7c014830905ea)) (q (w 0xa1c064829f001a 0xaec10c891d0f1e 0x9ac01d82cf08a2 0x7a43a2402985ee) (w 0xa453f84450c7e 0x6d43cf826b092e 0x5d40b1827717fa 0xe40cc805b0032))))))) (q (q (q (q (q (q (w 0xec026813701ca 0x33c1b58b068053 0x4dc0b180290096 0x1344d2804d0076) (w 0x1c2421b89308053 0x19d438e871f0c66 0xa601d81630052 0xe7a025c24511d9)) (q (w 0x7a4183872b008a 0x12c35680770426 0x5c3198709024e 0xec0b1871f0caa) (w 0x77c3a440298052 0x120406340458c6e 0x12e0b1846306f6 0x58c02580450cb1))) (q (q (w 0x33c03b839e808b 0x118c297870d0c6e 0x12e0f680c710a2 0x11609b89a50089) (w 0x58c5df82bf0031 0xac3a5404d8076 0x82c5fe80ed08ca 0x1d24358819f11da)) (q (w 0x1144d2804d0e5e 0xa601d8029026e 0x17c07980bf02d5 0xae009816301c6) (w 0x26fa022c3150c49 0x18d4315804d81b2 0x116009804502ca 0x1c2c329804d0d89)))) (q (q (q (w 0xec0b1802b008a 0xb42015c0290026 0x196400986cb01b2 0x38c05f82a2808b) (w 0xac3868637008a 0xa6014803b02c6 0x1b2c31b827b0ff9 0x31a015c1630cb2)) (q (w 0x112026c37b1122 0x1341f7816308c6 0x13601d80290832 0x1fd444880930209) (w 0x24e14588ec80b7 0x16c049804b0031 0x10641f78163009a 0xe7a014c03b0052))) (q (q (w 0x11403b89bf019e 0x58c397870d0c6e 0x11f42f481308097 0xe4c1c68431020e) (w 0x136231845f070e 0x18c44e2836f073d 0x118c4df804d019e 0x25431a405b88fe)) (q (w 0x58c02d870b0cae 0x23c432b405b8096 0x1afc31540778d92 0x1dc1d4804d0c4a) (w 0x58c23f804b00b6 0x18cc04a87088097 0x13601d871f0caa 0x3cc5b582770ff9))))) (q (q (q (q (w 0x13402583ef157e 0xec0b181ed044a 0x46a025c029041e 0x2694009404d82c6) (w 0x17c10f82a3009a 0xa401d83ef157e 0x1c22026c04b0032 0xec0b1871f047e)) (q (w 0x177407c405b809a 0x11424d82df033e 0x2ef4282872f0cb2 0x118c3a2404582c6) (w 0x114231870c8127 0x58c063805b0126 0x64014820f0076 0x6410f804d0096))) (q (q (w 0x2c2014c0290096 0xfec14a4045879a 0x153c014404b8c9a 0x12e02586ca8053) (w 0x68c016859d03cd 0x15403585770212 0x94451884650a6a 0x6413b84b10752)) (q (w 0x114009804b0462 0xb2026c03b0052 0x16e13281090f3e 0x1540848b390059) (w 0xea412882b108ca 0x8c402d84b1009a 0xa40258019008a 0x702022c03b0026)))) (q (q (q (w 0x56c1588119085e 0x12942f5842502b2 0xfd41518887146a 0xea44df805f07fe) (w 0x60c132823302f6 0x4c02580d904ce 0x28742028736809b 0x9ec026870b0e5e)) (q (w 0x11f402580450072 0xa400c80130076 0x83c07e852e8073 0x1cbc50e807707f6) (w 0x69c2ee40458026 0x17c1fd8acf07da 0x11400983a9137e 0x116255801301b2))) (q (q (w 0x195c327809b16fd 0xec022807f025a 0xc0a022c0390026 0x114326801d0be2) (w 0x76009803b0072 0x1b5c01cc8b30309 0x1afa022c0670d96 0x99439784e10a36)) (q (w 0x11406c8abf137e 0x199420e811c808b 0x192432d864d0c9e 0x4b400286530cae) (w 0xaf440a8abf0026 0xaf4022803b003a 0x4c00e8abf102a 0x59c01c401d8076)))))) (q (q (q (q (q (w 0x22c201cc70d0e32 0xac4107803504d6 0x1242022c2db05be 0x14d424d882b04d6) (w 0x59c3a485690ad6 0x203449d404b808a 0x117c21286970e92 0xbdc025842f0172)) (q (w 0x26fc4e280d701a6 0x2874022404b8752 0x1112022c04b0e5e 0x20a42b4404b830a) (w 0x59c3a28749094a 0x1e7c3a2404b8096 0x12c21780b908be 0xe7a022c039008a))) (q (q (w 0xbe41b785ff13f6 0x118c0128431019e 0x26fc4e281671182 0x1cec3a486a10e0a) (w 0xe402282850502 0x1d22022cabf08fa 0x269c244404b8ba2 0x21943a581670f3e)) (q (w 0x12c460404d850a 0x2afc022804d0e92 0x2ef42958726808b 0x1c7c0ee87090e56) (w 0x2e22022cabf008a 0xca426d404b86f6 0xec022828b0332 0x4b426d403b803a)))) (q (q (q (w 0x7400c803b00fe 0xfe427e401d8052 0xa4c3ba402984fa 0x92c14c85ce8077) (w 0x99c13480ab00a2 0x116263842d084a 0x9dc147815b05b5 0xac416484b308ea)) (q (w 0xfa41d0807a809b 0x15606c8265044e 0x266c160865904ee 0x134241846906ca) (w 0x1361f786cb0026 0x131c0dd8aa906f1 0x16e17382e305c2 0x134c41088e90e09))) (q (q (w 0xdcc06a837b011e 0x12f417182e106f2 0x16c10782210c5e 0x1be4478865080b7) (w 0x131c1bc81f10022 0x6417382e305c2 0x1be202dc6f300b6 0xae4352406b910a)) (q (w 0x101c442870680ef 0xb8c0fe86f90dee 0x7402d86ff05ca 0xfe41aa870480b7) (w 0xb8417283e70df2 0xb8437a86f31172 0x2074354407f85c6 0x1bf417382e100fe))))) (q (q (q (q (w 0xb842c4405b80b6 0x1dec37c407f85ca 0x26e0fe869c8127 0xb8c17080930de5) (w 0x82a02dc05b0e02 0x73c48e4093843e 0x1942058c4010f7e 0x1b0c1f783fb1236)) (q (w 0x102403040b980b6 0xb94171806a817f 0x1c1413a80b880d7 0x1c1c37c805300fe) (w 0xbac17086f500d6 0xc000868f0df6 0x1bd2000c6f705d2 0x25d43e2400387ba))) (q (q (w 0xfec382865101d2 0xb94173800307f2 0x437a805b0d86 0x14d44c840018df2) (w 0xe2918265137e 0x63a029c1950125 0x117c2248453086a 0x5ba02dc44308c6)) (q (w 0x1ae2b585690a76 0x117c0028abf1181 0x1cca03fc42f157e 0xa3c4d085790692) (w 0xfbc1fd86570022 0x1c2c3978449177a 0x144a049c4f90e3a 0x12c459240b98966)))) (q (q (q (w 0x32632b86c91006 0x83c21c89510dc1 0xa2c23a873d065e 0x1cdc25b871d0192) (w 0x32600886af0126 0x6942cc82d50d21 0x12dc28885010bc2 0x38e0df846281ab)) (q (w 0x3541bd872f0022 0x24c39b871d0192 0x1cbc40280e28193 0xd54286837b06c2) (w 0x1cdc25b80c9043e 0x1f22049c71d0126 0x1cbc50e83db1196 0x2641b1839c8193))) (q (q (w 0xf6c042821d007a 0x1cbc0ac828f163e 0x21404f40c98192 0x1cbc1ed821d007a) (w 0x24c0ac81870192 0x1e2049c09303d6 0x96403380c301b2 0x7740ac843b067a)) (q (w 0x604408843c8187 0xf340eb81b9099e 0x4f40fb84210ade 0x113406180b50166) (w 0xfbc002815b09ee 0x55403980a10656 0x1f4006834302a6 0x2b7c020809f0102)))))))) (q (q (q (q (q (q (q (w 0x1fd40b1832702b2 0x15403340418d22 0x10423a82770516 0xcac1f7800503ba) (w 0x59c35840418d22 0x106002804100ab 0x1d045208a4305dd 0x126c2b884b30356)) (q (w 0x28606c826480fb 0x15d413b828b00ce 0x89c0b381dd00fa 0xf2c1ea800f03ee) (w 0x58c0ad804107a6 0x1302020c00500aa 0x10f40858237151a 0xfb405c83ff00d2))) (q (q (w 0x89c521818307d6 0x19c13282670bba 0x15e449e8277034e 0x1cfc34b800503ba) (w 0x1a629381210e1a 0x1b410a8bd90a09 0x12dc0db82f50e8a 0x19a036c49b0976)) (q (w 0x1b449e80690212 0x58c0ad81dd02b2 0x104090886b05aa 0x10600280550126) (w 0x3641f581210971 0x11340078a4100ce 0x15d423a8adf05aa 0x6b40d88579159e)))) (q (q (q (w 0x58c0028041034a 0x105a007c1dd02b6 0x27c2ba8b1f05aa 0x2b2c10581a9034e) (w 0x5640b1821d010a 0x234c1054041801e 0x58c10e80851596 0x82a007c00f0082)) (q (w 0x45405780111506 0x15e40db81b1022e 0x3c14781590f12 0x2641b1899a8083) (w 0x4401e8085013e 0x156007804102b2 0x56454181550271 0x74c29e40698022))) (q (q (w 0x7340c984b5001a 0x4fa036c20b106e 0x1f6166843b06ce 0x1f3c00fc01f0885) (w 0x81c19781bb00fa 0x3140db81a908ea 0x1b4541815300d2 0x1540af82f50c12)) (q (w 0x5640088413051e 0x15600780410822 0x137c18583c90019 0x7340dd801f0952) (w 0x57c0348475041a 0x87c10e81af0362 0x104c0088055034a 0x3e007828f0082))))) (q (q (q (q (w 0x7e1d384630b19 0x7c0a281530a59 0xfbc209830b0792 0x6c443680c70af2) (w 0x69410f821d035e 0x12a4147800f041e 0x25c00640418022 0x744044815300ab)) (q (w 0x18da04bc35d00d3 0x31c00f8463104e 0x5c40368a8a803f 0x452057c03d010a) (w 0x82c0db8155029e 0x2d614787890af2 0x25c0578a2d003d 0xfbc147800f09be))) (q (q (w 0x1060088041016a 0xb2a032c19100c9 0x340868591018a 0xf240aa814f09de) (w 0x2b2c185899b012e 0x104c0db81b10356 0x104293827508ea 0x4403284a909be)) (q (w 0xe2c0304041851e 0x149c13a84750822 0x15400f4065851e 0x814042808702a6) (w 0x3c02d81bb106e 0x19405a83ef159a 0x16a02ac0110082 0x139c43d85a70376)))) (q (q (q (w 0x29e4156409787de 0xf2414881bb0562 0x7c02d82dd08c6 0xfbc20980970616) (w 0x6bc0d880c70af2 0x83c0d2821f043a 0x3c020806500aa 0x2962020c011051e)) (q (w 0x156158874b0252 0x644137823d05e5 0x66430c849680b7 0x11d2032c4b30516) (w 0x13204bc0cd0716 0x21ec004824308c6 0x210c03d85e106f6 0x166420b83d30796))) (q (q (w 0x2b7c1f7800f092e 0x6d414582750a4e 0x1360208097034e 0x11c203dc4090a1d) (w 0x136293807b009a 0x120c158800f1305 0x277a04bc52707a6 0xb6c59c866104f6)) (q (w 0x1d6c2848714816b 0x9cc00b80cf1672 0x81c1db80b508e6 0xac404b847509ae) (w 0xf2c43a84830992 0xfbc00782f107a6 0x243429484ff00f6 0x9d40208adf009a)))))) (q (q (q (q (q (w 0xb413340978a4e 0x4c3cf85190da6 0x13243c18590805b 0xa2c016801914de) (w 0x105c195847504ee 0x1344868529012e 0x149c13a8adf00f6 0x1962016c041001e)) (q (w 0x284333404d8142 0x89c182804d1192 0x166420b83cb03ee 0x9dc009804108e2) (w 0xfbc2b780bf034e 0x1ee049800f005a 0xc6c12a8b1d0edd 0xdec08080ff0bc2))) (q (q (w 0x233416f84330862 0x199c22f846301b2 0x435187570e96 0x364284870c812f) (w 0x2324050c6590e82 0x1040078093012e 0xc1413b802d0026 0x24c2b7807b0a52)) (q (w 0x2b7c1f7802d001e 0xfbc182407b8082 0x3c1f788c8812f 0x1e7c00c40b58126) (w 0xc8c3a280bf89ce 0xb5420b8327149a 0x12cc294857509ea 0x2d432c827b0142)))) (q (q (q (w 0x1ec04b8adf07de 0x24c0078041005a 0x2fc3b740a18026 0x105c1938a4d0646) (w 0x14a42ba84f505aa 0x199c13d8adf0966 0xb403d80970142 0x1ee049800f0082)) (q (w 0x1d8405ac5090e35 0x28433380d900f6 0x3c0498013012e 0x1ee1f7802d0082) (w 0x23d432280950031 0x1c6c5de876f14c2 0x1ec14583ef001e 0xb402086670e96))) (q (q (w 0x12b42d48470812b 0x25e1ba80bb047a 0x7a050c8c903cd 0x5343fa809f813e) (w 0x9bc3c781a502aa 0xcb4193828b07de 0x16c10e801e817f 0xfbc20180a10032)) (q (w 0xb5420b80bf04da 0x2b7c032828b012e 0xb403d80950082 0x161200fc093001e) (w 0x5340a187f9058a 0x7c197844102a2 0x14d416a844d0196 0xb341ba80950aea))))) (q (q (q (q (w 0x10456f8065012e 0x7e016807b0516 0x9cc0aa814d013d 0x6dc0d881ab073a) (w 0x25c00f84bb096e 0x2b7c03d828b00ca 0xb4020800f07de 0x16e0508018803f)) (q (w 0x8540f389510335 0x16e00c805b0546 0x1d2c3b0808b0169 0x5c067860900b6) (w 0x1e240d8845904e6 0xa2c4d2836d0af2 0xb4020800f0126 0x1a8c2a8405b803e))) (q (q (w 0x174a032c0010eae 0x19203dc50106c2 0x1bc43b7808b04f6 0x1963a586670db2) (w 0x1b2c371827b1351 0x19446480958cb2 0x2541bf819a813f 0x1b8a032c065013e)) (q (w 0x118a04acb791352 0x9dc04a874b0116 0x12dc280857906f6 0x196435853500ca) (w 0x69c45280b915e1 0x12dc03d857909ea 0x1c6a04ac86b05aa 0x25404fc76f177a)))) (q (q (q (w 0x140204ac6d90026 0xb5404a809f0ba6 0x1d2c333808b10d6 0x104016801f00b6) (w 0xebc0094095801e 0x245c09d8014813f 0x1924330845f143e 0x21ac29a809f0cb6)) (q (w 0x5600084350026 0x4c00a831f0a01 0x104016801f00b6 0x560498095001e) (w 0x13d454b802b0031 0x1ec2bc85d3081a 0x15e2015c4b70a02 0x2a5c0e887890a0e))) (q (q (w 0x83c0a98b4e80f7 0xb7c15880550556 0x1d0c02686b9044e 0x1d143cf801900f6) (w 0x1964365827b0056 0x4c0328095002a 0x21ac29a82d500b6 0x3c020802d003e)) (q (w 0x6ec221400f8126 0xe3c31b40159412 0x83c10e85030946 0x1f0c3a28237002a) (w 0x434b873f0e96 0x118c21b8448802b 0x1dc375401f88be 0xae3b786d30eda))))))) (q (q (q (q (q (q (w 0x1d6a016c01f09d1 0x1c5439b801d0d4e 0x93412b86168083 0xc49a8050809b) (w 0x1a643af842d153a 0xc041f286cf0e9a 0xcdc22a8a810c02 0xea41fb83f912b2)) (q (w 0xa3c1ab40038002 0x1d7c26f8a950dce 0x74187865d0eb2 0x11541b940558026) (w 0xd44443405b884a 0x36c06e847d00b6 0xfbc02a82ff07da 0xfc41fd83f707f2))) (q (q (w 0x4c00e80030752 0x1d405380de80ab 0x18ac2d98617070e 0x15dc11685e50a6a) (w 0xbfc1f6828f173a 0x19c3e0864d0d9e 0xea400e80550d9a 0xfc41fd83f707de)) (q (w 0x62a02ac0010026 0x12340bb801b138e 0x17fc2e4860708da 0xccc19b82ff0bca) (w 0x11dc243401b8002 0xfb402d801b08f2 0x7b417f83f107ee 0x144200dc0550026)))) (q (q (q (w 0xdec039821f1596 0xcdc30083790efa 0x19600982ff0ece 0x93c15a811f0761) (w 0xa6c150826504d2 0x281c14682270376 0x166000805d00b2 0x2e740f789f505bd)) (q (w 0x221c021877b06f2 0x1194243848d0312 0x1a8403284df00b2 0xf8c00786d70eaa) (w 0xbfc00d83a10756 0x4c1f883f707f2 0x29aa00dc00100aa 0x10e0fe80f1032a))) (q (q (w 0x171c235818d0089 0x14418083e50b86 0x1d541fb895900b6 0x41fc8767066e) (w 0x2c642358542808b 0xe1c2ff86430c0e 0xf84540877d06fa 0x10c3b38337008a)) (q (w 0x7b436b875f0eaa 0x4c1f883f707f2 0x3c000801b00aa 0x464091401b80aa) (w 0xf8c540842d018e 0x60413380cf07ca 0x11619b8abf0c26 0x159c11385350389))))) (q (q (q (q (w 0x236c0c0849b04c6 0x15604283bd089e 0xde4047809105bd 0x126202cc3371502) (w 0x18dc02c82f707ca 0x1d0c3a4804500aa 0x13c14c81ca808b 0xf84132842d0156)) (q (w 0x156000830107ca 0x1cc31b821d0411 0x78c02a837900b2 0x7b426088970376) (w 0x85a02ac743066e 0x82458c820f1546 0x1d60dd84bf00cb 0x2c5c2d1825705b1))) (q (q (w 0x17bc1cb84d909f6 0x18c1a785e50bbe 0x164039863700ea 0x1d0417f860106f2) (w 0xcdc02a8465008a 0xff439f86970e86 0x116000874907e6 0x23fc30383450bb1)) (q (w 0x425e846508da 0x23fc01e810280ab 0xf604281710996 0x235c0c0844f042d) (w 0x7f43a082ff091a 0x4c39f8055007a 0xf60428abf0e92 0x7f426480650e81)))) (q (q (q (w 0x15626980850e92 0x19e40e68243079d 0x1961468abf004e 0x2c0c086b3079d) (w 0x1940dd8a07041a 0x21401e805500ba 0x2e00986cb008a 0x83c4a087b10525)) (q (w 0xe241ad8209042e 0x18dc3a480650376 0x11402e828d0016 0xf626980130d96) (w 0x62406e80330041 0xde40628887021e 0x1d0401382ff0cf2 0x6ec10180a30a66))) (q (q (w 0x5540a78a07001a 0x1a5c0398089010e 0x6ec03240218e7e 0xa34010803d099a) (w 0xff455f83ef00ba 0x1b2c022874907e6 0x87c28640218026 0x235c24382170936)) (q (w 0xce3a082ff0e92 0x16042c182ed05ad 0xf600084870aba 0x13ac10b821b1545) (w 0xcc269803d0076 0x11940fe874105fe 0x11400586370042 0x1d243e183fd07e6)))))) (q (q (q (q (q (w 0x1b2c39f8697001e 0x176a005c0130036 0x1094216804905da 0xff41f9888706f2) (w 0x17d2010c0010752 0x103c1bc842d0bda 0x1af2019c001110e 0xb642cb86e3009a)) (q (w 0x27d419c80730f2e 0xddc161818104be 0xc5c243848b06e6 0x36c39f8697063a) (w 0x1d0417f83ed01ba 0x1b8a01dc0010752 0x4643a1822713c6 0x1f5c4ac86171462))) (q (q (w 0xec01983c10786 0x36406d80dd0042 0x743a082ff07da 0x1a5c39f800b0752) (w 0x2e009801b0d96 0x36413d8a4304cd 0x6e00986cb0cb2 0x6400d801d001d)) (q (w 0x6e0058011157e 0x2a2010c2151381 0x840b584ab108a 0xfec3268abf0936) (w 0x2e742ff40218026 0x185c11582df13f6 0x15e429a8277001e 0x196c32480210ae6)))) (q (q (q (w 0xfec1f880f50c9a 0x4455f801b07ee 0x4c1f7800b0032 0x4bc54a400b8002) (w 0x119c36e87130037 0x1c4426e851f0462 0x1b141d4801d061e 0x3c38c40218026)) (q (w 0x1c64147805e8067 0xee009870d07f2 0xec2bb85350041 0x441fc87190066) (w 0xfbc005805f0e1a 0x3ec230400b8026 0x18d4243838708ce 0x15e4116849b07b6))) (q (q (w 0x4c17f872f0e62 0x4385801d0e66 0x1cec32b8093051e 0xfe41fb83fb07e2) (w 0xfbc009800b0e5e 0x5f43cd86988017 0x2a4391402182ee 0x2cbc20580628067)) (q (w 0x19f42cb811f009e 0x221421b80510ec2 0x2564217874d0d32 0xcdc49c85eb0752) (w 0x1d6439989c505f2 0x16a01dc0010e46 0xea4052803b07ca 0x1c8c3a083370bd6))))) (q (q (q (q (w 0x2a7201dc7590e66 0x1154074816d0c3e 0xec12e80030066 0x4643a084370cfa) (w 0x1c8c1d489590bd6 0x1d643888733066e 0x24f40d583288007 0x734605403b8516)) (q (w 0x4433e84df02da 0x109432e8119086e 0x1b3c00186bf0bd6 0xf639987230752) (w 0x36c1fb83f10281 0xdc41f683e701ba 0xea403986cf007a 0x1b9a01ec7330e46))) (q (q (w 0x132c00d84d3008e 0x221432e83310022 0x10d439183a90d7e 0xc3c20387610e66) (w 0x14c2022c7410d9e 0xa8c0204047833e 0x42ff40498e4e 0x13e00087c6809b)) (q (w 0x165a028c0010bc9 0x433540558002 0x17e000822e80b7 0x4d2011c0010045) (w 0x41a940658002 0x1ce093850a8003 0x1d62b480f704c9 0x23d2027c055009d)))) (q (q (q (w 0xcf437840558516 0x9dc3c184c480ef 0x108c238823d0162 0x247403b407b8de2) (w 0x1bc411e807b0b52 0x11640cc809680ef 0x1ec145807680f7 0x59c3a540778522)) (q (w 0x1dc19e80e90cce 0x1ee0b4874a80ef 0x32047c33b0391 0x82c0e681d30326) (w 0xb6a048c21f106e 0x24e2a4828104ae 0x191204ac03b0451 0x5a43a0407b80f6))) (q (q (w 0x52c22e40978c76 0x28613d8266813f 0x1d62051c1230021 0x4400585090a9e) (w 0x1c4c05180cf01d2 0xf441da40a593b6 0x11c43ac86a7091e 0x2c50287350342)) (q (w 0xdc3898011172e 0x1c00480e70102 0x58433f8639014a 0x7740ac843d0836) (w 0x260cb8462800f 0x2a01bc04d02fd 0x22c1f78abf012a 0x14040fc40818cb2))))))))) (q (q (q (q (q (q (q (w 0xfbc0028b7906f6 0x20432b8659157e 0x4c01d80168103 0x20455f83ef07f6) (w 0x47c176804e8117 0x35c44385eb084a 0xcc17f831301a6 0x1cfc34b870d003a)) (q (w 0xea404083f507fe 0x13e045871f0e5e 0xcc1f684850141 0x119436588dd01b2) (w 0xea4371851f0076 0x1c7c040872f009e 0x2afc43585350116 0xce55f800f07de))) (q (q (w 0xb7c16d81e500d5 0x1d043af828509fa 0xee4e286a705f2 0x1d0201cc03900e1) (w 0x59c027c70d0d4e 0x1ae0198187003a 0x117c142841d0e59 0x1cac38f871d1192)) (q (w 0xee010803a8103 0x7401d80390e19 0x1cf201cc0330102 0x1cec29b807f030a) (w 0x20401c84e10e5e 0x1a9c36740398066 0x77201dc6c50d92 0xe601c806b80d6)))) (q (q (q (w 0x18a03fc37b09a1 0xbcc3b384d3102e 0x190c111811310ba 0x118c0b2877506f6) (w 0x1cec22287191192 0x18c159828500c7 0x240a440818066 0x95c1a683c70702)) (q (w 0x118c2b4820f03ca 0xb7c16d84fd08be 0x18c0408071050a 0x247419e40098066) (w 0x22dc34240638b52 0x1cec464807703f6 0x18a038c23d0066 0xcc1594063847a))) (q (q (w 0x1e0c28e408180e2 0x232455e8677024e 0x1c4142808100ee 0x2601c80330012) (w 0xb6a038c07f0f51 0xa1422f85690afe 0x1d140fe878080ef 0x1d2c4bf8a7f0a42)) (q (w 0x126c29a820f0572 0x15ac2b482df05b6 0xcc03187490dc6 0x243a482850072) (w 0x10a406b802280c7 0x151c1d183c707d2 0x762011c2570572 0x115c53c815313ae))))) (q (q (q (q (w 0x1b8c05d84e50a3a 0x168c0bf861d0046 0x83c0f282b104ae 0x18c2b482df05b6) (w 0x1a5c01c80330e5e 0x1d24142871f0e7e 0xbc403040098012 0xdca011c1fd005e)) (q (w 0x1d1406b8a8d0096 0xbfc28484a11156 0x1cfc34b87410f02 0xa92017c49b0e92) (w 0x1f84248801908ca 0x23c1a388928033 0xe8418c81f308ca 0x6417b83e71502))) (q (q (w 0x8c3a18b311272 0x15a424d8535005e 0x1d2439f86970ad6 0x77401986e30e1a) (w 0x1d24142818702c6 0x6601c800902ce 0x116c0d981ad0131 0x55448e81d500ae)) (q (w 0x8f403981fb067a 0x5640b1815b0032 0x1dba004c0390012 0x1dc159807109fa) (w 0x27e418880368033 0x1b5c3778431114a 0x79439d87550d42 0x205416f82db0032)))) (q (q (q (w 0xcc22f8463069a 0xb1a011c0090026 0x79412682a90bae 0x23c4132845f0002) (w 0x1c6446480d91592 0x6439d87550dae 0x8c14880130066 0x1d2000c009102a)) (q (w 0x9fc06c801980f2 0xcc00087490d96 0x600480130072 0x200cc0330031) (w 0xe400c402382ce 0x1d2413f801301b2 0x2400080670046 0x1a9c00e865c8003))) (q (q (w 0x195c32986550066 0x2e2200cc0010013 0x10c4312805f0936 0xdec1be83870702) (w 0x2ef4231845f0cc2 0x6433280330cae 0x400286590afa 0x195a00cc0010ca6)) (q (w 0x6433380331192 0x1400086590002 0x2e2c02440018002 0x118c5de863306f6) (w 0xcc384871f02ca 0x44c57840058002 0x2ef4464837b0082 0x1a9c3a0800308c6)))))) (q (q (q (q (q (w 0x2e2c2244019938a 0x594231863506f6 0x401980190e5e 0x9c401d4019800a) (w 0x24c30b82270d7e 0x10c4219804d0c36 0x117c46480cf05fa 0x1c441d489bf138a)) (q (w 0x1400c870b0e1a 0x42ad803308fa 0x3c0004005803a 0x3c03580050033) (w 0x600c80090002 0x4c00080eb1651 0xa3446486f0800b 0x5cc00840098dc2))) (q (q (w 0x1a9c39e40198002 0x232011c0451212 0x8c40118719084e 0x2c01d84070012) (w 0x137c50381bb002e 0xc3c00c80010022 0x13c3974009803a 0x740058009005f)) (q (w 0x42004c019002e 0x8a019c00100aa 0x11435386e10462 0xc3c2038289002e) (w 0x6ec01780170076 0xcc00584df140e 0x4008801d061e 0x6a004c009002e)))) (q (q (q (w 0x8e000801102e6 0x2600e830f0012 0x1374217883308a5 0xac40178bbd08be) (w 0x281c11881bb0536 0x137c2a9803b0082 0x400880190016 0x5c00e8009061e)) (q (w 0x2600e830f0046 0x114a011c6a713c1 0x8c017c25b024a 0x8e231845f06d6) (w 0x88404e805703b5 0x8c0b880851632 0x2c01d846306f6 0x7400080110006))) (q (q (w 0xce00c80130012 0x1cba01bc21f0731 0x1b8c36582c304a2 0x4c004801d0066) (w 0x2a4c00640338032 0x5c404282210106 0xec231802306f6 0x24005812f0006)) (q (w 0x6400080110026 0x1cba011c01d0066 0x1c34019c00b0d4e 0xe63a080190026) (w 0x19ca011c01d0046 0x7c22f8bbd005e 0x8c005803b0082 0x640098009003a))))) (q (q (q (q (w 0x1d0401980128013 0x1c3400c8009003a 0x1a9c1ed40098012 0x1a9c3704013878a) (w 0x11400982af0dba 0x2403381dd02b2 0x74187801b0016 0x8e00c80010022)) (q (w 0xf447580e1016d 0xbe38886e70e66 0xce09981190145 0x1a9c1a586dd019e) (w 0x74004806703ba 0x4404280190016 0xcc370403b8002 0x4c042803b148e))) (q (q (w 0x6ec0118041005e 0x2c26f801b140e 0x7418780010022 0x2400c806703ba) (w 0x130c4008ae48037 0x88422781bb0302 0x142011c0851632 0xe9419a805b093e)) (q (w 0x22ec1c28487075a 0x8417f88ab04ba 0x33c091402188ce 0x1c2c01d89bf024e) (w 0x8c0208021015a 0x2c001847d0026 0x77400e80010022 0x2400d80070032)))) (q (q (q (w 0x2001c01d0072 0x47c3164009833a 0xd7c49c83871126 0x2aac012856517a6) (w 0x52c0bc833712b2 0xf141ed807b09da 0x7840954013800e 0x40088493043e)) (q (w 0x111401486808037 0xaa00ec295003e 0x7e14a84450052 0x2a0c1c140138026) (w 0x40cf8b6f008e 0xc02140218006 0x7c13e82b28047 0x2c00b8295088a))) (q (q (w 0x4008801b0042 0x42a78010803f 0x126c0ca84968053 0xbdc17c843100be) (w 0x2a0422e857d004a 0x4c1ed83c509da 0x5c005801f000e 0x840118029018e)) (q (w 0x6c00180010022 0x8dc01f82d8800f 0xe2410d856909a6 0x1f0c38687490e8a) (w 0x8c01480070c6e 0x4400d80210016 0x57c0ae40078002 0x2c26f8035015e))))))) (q (q (q (q (q (w 0xc1658009043e 0x15ea009c0010022 0xdc1bd840d02be 0x240608017052e) (w 0x4c23880010022 0xeea00dc003000e 0x117c2c285630472 0x14d400d87f9058a)) (q (w 0x11c4004800b0182 0x400880030026 0x242c74013800e 0x9c0dd8b1902be) (w 0x4c39786e30cf2 0x2baa009c0010022 0x43408881a91186 0x21c0aa800d018a))) (q (q (w 0x87c068806d0112 0x5b400880030012 0x1f4037401b8002 0x21400680c5027e) (w 0xb34044808702a6 0x7e000816d0122 0x2f405983d90875 0x30421585590486)) (q (w 0x6c00f84710012 0x44001801302da 0x1a12004c0070002 0x3bc0b0833f0b4a) (w 0x4e253801d0f42 0x1d043a484f30e89 0x1a12009c0130e1a 0x85c3aa86a100ca)))) (q (q (q (w 0x5c146854507f2 0x13a40b0802c8037 0x129c21785870a6a 0x7600380090036) (w 0xadc14e8a4905dd 0x1d1433c8395093a 0x743a086e30e92 0x1c004800101d2)) (q (w 0x8610e80ae803f 0x1d043a487850e89 0x11940608535003a 0xc00f800b0026) (w 0x4e0048007002e 0x1fe411a801b094d 0xc2009c0090026 0x200dc8ab05fe))) (q (q (w 0xf6a00ec0030042 0x118c04b83c50036 0x874036401b818e 0x64005801b010a) (w 0x1c00b80110006 0x4e00080130012 0x60422583410c6d 0x1d243a2849d05de)) (q (w 0x24009870d0e82 0x3c0008011000e 0x2245c640078006 0x14c10f87df0902) (w 0x2faa004c0010022 0x15ea009c00101d2 0x153c002815f018e 0x4008800906d2))))) (q (q (q (w 0x9b45474005800e 0x5e00181fb0592 0x26c00b809f08c5 0x4c06386130016) (w 0x14004854f032a 0x1c00080110006 0x11c2002c003001e 0x5e00180bb04c2)) (q (w 0xc23880690289 0x740af836a8033 0x141b480170016 0x2e0008011000e) (w 0x6e120843f0855 0x3200fcb530001 0x3c00c801f0036 0x2c0b6812706d2))) (q (q (w 0x40088003000a 0x18443a24005800e 0x1d240af86370d96 0x3c2a780130012) (w 0x1400080110006 0x1d2400480148017 0x10fc296800f0026 0x5b4093801f06d2)) (q (w 0x400880030016 0x1d0a004c005000e 0x1f0c31b805d00b2 0x3c00b801d0032) (w 0x1d0417f872f0006 0xda4002870d0e3e 0x400880070012 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h64 h79 h84 h86 h95 h96 h97 h111 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076476 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1158,Z2233,Z3765⟩,⟨(R u79 Z331 79),(R u32 Z1406 32),Z2597,Z3957⟩,⟨(R Z590 u140 140),Z1764,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4095⟩,⟨Z917,Z2016,(R (R (R Z3198 u61 61) u64 64) u190 190),Z917⟩⟩,⟨⟨(R Z113 u131 131),Z1218,Z2285,Z3866⟩,⟨Z405,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2655,Z4013⟩,⟨(R Z639 u15 15),(R u98 Z1826 98),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4116 u107 107)⟩,⟨Z962,Z2064,Z3327,Z962⟩⟩,⟨⟨(R u84 Z186 84),Z1280,Z2343,Z3915⟩,⟨(R u65 Z452 65),(R u32 Z1513 32),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4034⟩,⟨Z719,Z1888,Z2977,(R Z4135 u112 112)⟩,⟨Z1032,(R u34 Z2128 34),Z3493,Z1032⟩⟩,⟨⟨(R u65 Z238 65),Z1355,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3936⟩,⟨(R Z534 u15 15),(R u34 (R u1 Z1663 1) 34),Z2768,(R Z4055 u109 109)⟩,⟨(R u32 Z793 32),(R u98 Z1943 98),Z3087,Z4157⟩,⟨(R u18 Z1082 18),Z2172,Z3637,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),Z2241,Z3774⟩,⟨(R u79 Z343 79),(R u84 Z1428 84),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3981⟩,⟨Z600,Z1782,Z2901,(R (R Z4103 u103 103) u107 107)⟩,⟨Z937,Z2021,Z3220,Z937⟩⟩,⟨⟨(R u65 Z127 65),Z1236,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3900⟩,⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),(R Z2673 u20 20),Z4020⟩,⟨Z650,(R u98 Z1837 98),Z2947,(R Z4121 u107 107)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2076,Z3375,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1286 u81 81) u90 90),Z2374,Z3920⟩,⟨(R (R Z506 u66 66) u90 90),Z1536,Z2733,(R Z4040 u109 109)⟩,⟨Z723,(R u34 Z1910 34),Z2991,(R Z4139 u112 112)⟩,⟨Z1043,(R u34 Z2137 34),Z3506,Z1043⟩⟩,⟨⟨Z277,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2511,Z3941⟩,⟨(R u79 Z544 79),(R u34 Z1714 34),Z2779,Z4060⟩,⟨(R u32 Z797 32),(R u98 Z1950 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4161⟩,⟨(R u18 Z1089 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3644,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u32 Z1184 32),Z2265,Z3813⟩,⟨Z363,Z1447,(R (R Z2641 u119 119) u123 123),(R Z3993 u103 103)⟩,⟨Z614,(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),(R Z4108 u103 103)⟩,⟨(R u84 Z948 84),Z2028,(R (R Z3225 u125 125) u128 128),(R u84 Z948 84)⟩⟩,⟨⟨Z139,Z1248,Z2330,(R Z3906 u103 103)⟩,⟨(R u65 Z437 65),Z1500,Z2681,(R Z4025 u112 112)⟩,⟨Z671,Z1852,(R (R Z2961 u123 123) u125 125),(R Z4125 u109 109)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2088,Z3428,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1302 18),(R (R Z2378 u109 109) u112 112),Z3926⟩,⟨Z515,(R u32 Z1617 32),(R (R Z2752 u119 119) u125 125),Z4045⟩,⟨(R u111 (R u79 Z763 79) 111),(R u34 Z1918 34),Z3003,Z4145⟩,⟨Z1064,(R u98 Z2152 98),Z3560,Z1064⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1390 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3947⟩,⟨(R Z562 u107 107),(R u98 Z1736 98),Z2793,Z4064⟩,⟨(R u79 Z808 79),Z1971,Z3117,Z4165⟩,⟨Z1132,Z2224,Z3697,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1197 32),(R (R Z2272 u107 107) u112 112),Z3847⟩,⟨Z400,Z1464,(R (R Z2646 u119 119) u123 123),Z4005⟩,⟨Z618,(R u34 Z1811 34),Z2921,(R Z4112 u103 103)⟩,⟨(R u84 Z952 84),Z2053,Z3318,(R u84 Z952 84)⟩⟩,⟨⟨(R u84 Z173 84),Z1260,Z2337,Z3910⟩,⟨(R u65 Z446 65),(R u32 Z1504 32),(R u84 Z2692 84),Z4030⟩,⟨Z704,Z1867,Z2968,(R Z4130 u109 109)⟩,⟨(R u84 Z1021 84),Z2117,Z3473,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z231 65),Z1341,Z2450,(R Z3931 u112 112)⟩,⟨Z522,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2757,Z4049⟩,⟨Z777,(R u98 Z1936 98),(R (R Z3017 u90 90) u114 114),Z4153⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2160 98),Z3613,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z316,(R u32 Z1395 32),(R u34 (R u18 Z2557 18) 34),(R Z3952 u112 112)⟩,⟨Z575,Z1751,Z2859,(R Z4085 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z3122 u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2229,Z3730,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1167,Z2235,Z3769⟩,⟨Z332,(R u32 Z1407 32),Z2598,Z3958⟩,⟨Z593,Z1765,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4097⟩,⟨Z934,Z2017,(R (R (R Z3199 u61 61) u64 64) u190 190),Z934⟩⟩,⟨⟨(R u65 Z117 65),(R u84 Z1227 84),Z2294,Z3868⟩,⟨Z406,Z1478,Z2664,Z4015⟩,⟨(R u79 Z645 79),(R u98 Z1827 98),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4118 u107 107)⟩,⟨Z963,Z2065,Z3328,Z963⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1282 u81 81) u90 90),Z2344,Z3916⟩,⟨Z455,(R u32 Z1515 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4036⟩,⟨Z720,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2978,(R Z4136 u112 112)⟩,⟨Z1037,(R u34 Z2131 34),Z3495,Z1037⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3937⟩,⟨(R u79 Z539 79),(R u34 (R u1 Z1666 1) 34),Z2775,(R Z4056 u112 112)⟩,⟨(R u32 Z794 32),(R u98 Z1944 98),Z3091,Z4158⟩,⟨(R u18 Z1083 18),Z2174,Z3639,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1180 u95 95) u119 119),Z2242,Z3794⟩,⟨(R Z349 u103 103),(R u84 Z1429 84),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3983⟩,⟨Z606,(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z2906 u119 119) u128 128),(R (R Z4104 u103 103) u109 109)⟩,⟨(R Z938 u20 20),Z2025,Z3221,(R Z938 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1239,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3901⟩,⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),Z2678,(R Z4022 u103 103)⟩,⟨Z652,(R u98 Z1839 98),Z2948,(R Z4122 u107 107)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2077,Z3422,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1290 18),Z2375,Z3922⟩,⟨(R (R Z509 u66 66) u90 90),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z2747 u119 119) u125 125),(R Z4041 u112 112)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u34 Z1911 34),Z2992,(R Z4140 u112 112)⟩,⟨Z1044,(R u98 Z2145 98),Z3517,Z1044⟩⟩,⟨⟨Z282,Z1370,Z2512,Z3943⟩,⟨Z546,(R u34 Z1715 34),Z2781,Z4061⟩,⟨(R Z799 u15 15),Z1959,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4162⟩,⟨(R u18 Z1094 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3661,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u32 Z1190 32),Z2269,Z3816⟩,⟨(R Z377 u136 136),Z1452,(R (R Z2642 u119 119) u123 123),(R Z3995 u107 107)⟩,⟨Z615,(R u34 Z1801 34),(R Z2911 u128 128),(R Z4109 u103 103)⟩,⟨(R u84 Z949 84),Z2029,(R (R Z3226 u125 125) u128 128),(R u84 Z949 84)⟩⟩,⟨⟨Z141,Z1251,Z2331,(R Z3907 u107 107)⟩,⟨(R u65 Z440 65),(R u32 Z1501 32),(R u84 Z2682 84),Z4026⟩,⟨(R Z694 u142 142),Z1854,(R (R Z2964 u123 123) u125 125),(R Z4127 u109 109)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2089,Z3430,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1303 18),(R (R Z2379 u109 109) u112 112),(R Z3928 u103 103)⟩,⟨Z516,(R u32 Z1618 32),Z2753,Z4046⟩,⟨(R u111 (R u79 Z765 79) 111),(R u34 Z1922 34),(R (R Z3013 u90 90) u114 114),Z4147⟩,⟨Z1065,(R u98 Z2154 98),Z3586,Z1065⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z3949 u103 103)⟩,⟨Z565,(R u98 Z1739 98),(R (R Z2802 u86 86) u114 114),(R Z4079 u103 103)⟩,⟨Z814,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R Z3118 u123 123) u128 128),Z4166⟩,⟨Z1135,Z2226,Z3704,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1202 32),(R (R Z2274 u107 107) u112 112),Z3848⟩,⟨Z401,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2647,Z4007⟩,⟨Z628,(R u34 Z1812 34),Z2922,(R Z4113 u103 103)⟩,⟨(R u84 Z953 84),Z2056,Z3319,(R u84 Z953 84)⟩⟩,⟨⟨(R u84 Z175 84),Z1273,Z2339,Z3912⟩,⟨(R u65 Z447 65),Z1507,(R u84 Z2693 84),Z4031⟩,⟨Z706,Z1868,Z2969,(R Z4131 u109 109)⟩,⟨Z1023,(R u34 Z2119 34),Z3488,Z1023⟩⟩,⟨⟨(R u65 Z232 65),Z1343,Z2453,Z3932⟩,⟨Z528,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2761,Z4051⟩,⟨(R u32 Z789 32),(R u98 Z1937 98),Z3071,Z4154⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2161 98),Z3632,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z319,(R u32 Z1400 32),(R u34 (R u18 Z2560 18) 34),Z3953⟩,⟨Z584,Z1752,Z2875,Z4087⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R Z3123 u128 128),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2230,Z3745,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1176 u95 95),Z2236,Z3771⟩,⟨(R u79 Z334 79),(R u32 Z1413 32),Z2610,Z3959⟩,⟨Z595,Z1769,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4099⟩,⟨Z935,Z2019,(R (R (R Z3200 u61 61) u64 64) u190 190),Z935⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1232 u86 86) u96 96),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3895⟩,⟨(R u1 Z417 1),Z1479,(R Z2670 u20 20),Z4017⟩,⟨(R u79 Z646 79),(R u98 Z1828 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4119 u107 107)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2067,Z3357,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1283 u81 81) u90 90),Z2345,Z3917⟩,⟨Z486,(R u32 Z1516 32),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4038 u103 103)⟩,⟨Z721,Z1905,Z2989,(R Z4137 u112 112)⟩,⟨Z1038,(R u34 Z2132 34),Z3496,Z1038⟩⟩,⟨⟨(R Z268 u2 2),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2488,Z3938⟩,⟨Z541,(R u34 (R u1 Z1668 1) 34),Z2776,Z4057⟩,⟨Z795,(R u98 Z1948 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4159⟩,⟨(R u18 Z1087 18),Z2179,Z3641,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1181 u95 95) u119 119),Z2247,Z3799⟩,⟨Z353,Z1430,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3985⟩,⟨Z612,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z2907 u119 119) u128 128),(R (R Z4105 u103 103) u112 112)⟩,⟨(R Z940 u20 20),Z2026,Z3223,(R Z940 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1242,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3902⟩,⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),Z2679,(R Z4023 u107 107)⟩,⟨(R u79 Z656 79),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),(R Z4123 u107 107)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2080,Z3424,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1293 18),(R (R Z2376 u109 109) u112 112),Z3923⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z2748 u119 119) u125 125),Z4042⟩,⟨(R u111 (R u79 Z757 79) 111),(R u34 Z1916 34),Z2994,Z4141⟩,⟨Z1046,(R u98 Z2148 98),Z3524,Z1046⟩⟩,⟨⟨Z288,Z1381,Z2513,Z3944⟩,⟨(R u79 Z550 79),(R u34 (R Z1729 u2 2) 34),Z2782,Z4062⟩,⟨(R u79 Z804 79),Z1962,Z3111,Z4163⟩,⟨Z1129,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3670,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1191 32),(R (R Z2270 u107 107) u112 112),Z3817⟩,⟨(R Z378 u136 136),Z1453,(R Z2643 u119 119),(R Z3997 u109 109)⟩,⟨Z616,(R u34 Z1802 34),Z2912,(R Z4110 u103 103)⟩,⟨(R u84 Z950 84),Z2031,(R (R Z3227 u125 125) u128 128),(R u84 Z950 84)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1254,Z2332,(R Z3908 u109 109)⟩,⟨(R u65 Z441 65),(R u32 Z1502 32),Z2690,Z4028⟩,⟨(R Z695 u142 142),Z1855,Z2965,(R Z4128 u109 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3445,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1305 18),Z2446,(R Z3929 u107 107)⟩,⟨Z520,(R u32 Z1620 32),Z2755,Z4047⟩,⟨(R u111 (R u79 Z768 79) 111),(R Z1929 u166 166),(R (R Z3015 u90 90) u114 114),Z4149⟩,⟨Z1069,(R u98 Z2157 98),Z3602,Z1069⟩⟩,⟨⟨Z307,(R (R Z1393 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z3950 u107 107)⟩,⟨Z571,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2804 u86 86) u114 114),(R Z4081 u107 107)⟩,⟨(R (R Z829 u96 96) u112 112),(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z3119 u123 123) u128 128),Z4167⟩,⟨Z1141,Z2227,Z3725,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u84 Z1214 84),Z2281,Z3849⟩,⟨Z403,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2652,Z4009⟩,⟨Z637,(R u34 Z1813 34),Z2932,(R (R Z4114 u107 107) u109 109)⟩,⟨Z960,(R (R Z2058 u103 103) u112 112),Z3321,Z960⟩⟩,⟨⟨(R u84 Z184 84),Z1274,Z2341,Z3913⟩,⟨(R u65 Z449 65),Z1510,Z2700,Z4032⟩,⟨Z714,Z1875,Z2971,(R Z4132 u109 109)⟩,⟨Z1025,(R u34 Z2122 34),Z3489,Z1025⟩⟩,⟨⟨(R u65 Z233 65),Z1344,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3934⟩,⟨Z532,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2762,(R Z4053 u103 103)⟩,⟨Z790,(R u98 Z1938 98),Z3085,Z4155⟩,⟨(R u18 Z1077 18),(R u98 Z2163 98),Z3633,(R u18 Z1077 18)⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1401 32),(R u34 (R u18 Z2561 18) 34),Z3955⟩,⟨Z585,Z1754,Z2878,Z4091⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,Z3177,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2231,Z3747,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),Z2240,Z3773⟩,⟨(R u79 Z340 79),(R Z1418 u20 20),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3960⟩,⟨Z598,Z1770,Z2897,Z4101⟩,⟨Z936,Z2020,(R (R (R Z3201 u61 61) u64 64) u190 190),Z936⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R (R Z2298 u47 47) u173 173),Z3896⟩,⟨(R u1 Z420 1),Z1490,(R Z2671 u20 20),Z4018⟩,⟨(R u79 Z647 79),(R u98 Z1836 98),Z2946,(R Z4120 u107 107)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2070,Z3359,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1285 u81 81) u90 90),Z2354,Z3918⟩,⟨Z498,Z1525,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4039 u107 107)⟩,⟨Z722,(R u34 Z1906 34),Z2990,(R Z4138 u112 112)⟩,⟨Z1039,(R u34 Z2134 34),Z3498,Z1039⟩⟩,⟨⟨Z275,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2499,Z3939⟩,⟨(R u79 Z543 79),(R u34 (R u1 Z1669 1) 34),Z2778,Z4059⟩,⟨(R u32 Z796 32),(R u98 Z1949 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4160⟩,⟨(R u18 Z1088 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3642,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨Z88,Z1182,Z2249,Z3800⟩,⟨Z362,(R u84 Z1440 84),Z2624,Z3989⟩,⟨Z613,Z1799,(R (R Z2909 u119 119) u128 128),(R Z4106 u103 103)⟩,⟨(R Z941 u20 20),Z2027,(R (R Z3224 u125 125) u128 128),(R Z941 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),Z1247,Z2329,Z3904⟩,⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),(R u84 Z2680 84),(R Z4024 u109 109)⟩,⟨(R u79 Z658 79),Z1850,(R (R Z2960 u123 123) u125 125),(R (R Z4124 u109 109) u112 112)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2086,Z3427,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),(R (R Z2377 u109 109) u112 112),Z3924⟩,⟨Z512,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z2750 u119 119) u125 125),Z4044⟩,⟨(R u111 (R u79 Z759 79) 111),(R u34 Z1917 34),Z2997,Z4143⟩,⟨Z1063,(R u98 Z2151 98),Z3553,Z1063⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1389 u95 95) u123 123),Z2525,Z3945⟩,⟨(R u79 Z555 79),(R u98 Z1735 98),Z2787,Z4063⟩,⟨(R u79 Z805 79),Z1965,Z3113,Z4164⟩,⟨Z1130,Z2223,Z3691,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1196 32),(R (R Z2271 u107 107) u112 112),Z3823⟩,⟨Z398,Z1455,(R (R Z2645 u119 119) u123 123),(R Z3999 u112 112)⟩,⟨Z617,(R u34 Z1810 34),Z2920,(R Z4111 u103 103)⟩,⟨(R u84 Z951 84),Z2037,Z3317,(R u84 Z951 84)⟩⟩,⟨⟨Z172,Z1259,Z2333,(R Z3909 u112 112)⟩,⟨(R u65 Z443 65),(R u32 Z1503 32),(R u84 Z2691 84),Z4029⟩,⟨Z703,Z1866,Z2966,(R Z4129 u109 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R (R Z2116 u97 97) u107 107) u109 109),Z3449,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1306 18),Z2448,(R Z3930 u109 109)⟩,⟨Z521,(R u32 Z1623 32),Z2756,Z4048⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1932 98),(R (R Z3016 u90 90) u114 114),Z4151⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2158 98),Z3604,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z310,Z1394,(R u34 (R u18 Z2551 18) 34),(R Z3951 u109 109)⟩,⟨Z572,Z1746,(R (R Z2805 u86 86) u114 114),(R Z4083 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R Z3120 u123 123) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2228,Z3726,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u84 Z1215 84),Z2283,Z3854⟩,⟨Z404,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2653,Z4011⟩,⟨Z638,(R u34 Z1814 34),(R (R (R Z2933 u59 59) u61 61) u185 185),(R (R Z4115 u107 107) u112 112)⟩,⟨Z961,(R (R Z2059 u103 103) u112 112),Z3325,Z961⟩⟩,⟨⟨Z185,Z1277,Z2342,Z3914⟩,⟨(R u65 Z450 65),(R u32 Z1512 32),Z2707,Z4033⟩,⟨Z718,Z1877,Z2972,(R Z4133 u112 112)⟩,⟨Z1027,(R u34 Z2125 34),Z3491,Z1027⟩⟩,⟨⟨(R u65 Z237 65),Z1349,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3935⟩,⟨(R Z533 u15 15),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2767,(R Z4054 u107 107)⟩,⟨(R u32 Z791 32),(R u98 Z1942 98),Z3086,Z4156⟩,⟨(R u18 Z1081 18),Z2166,Z3635,(R u18 Z1081 18)⟩⟩,⟨⟨Z329,Z1404,Z2594,Z3956⟩,⟨(R Z588 u140 140),Z1763,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4093⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2014,Z3196,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1156,Z2232,Z3756,Z1156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
