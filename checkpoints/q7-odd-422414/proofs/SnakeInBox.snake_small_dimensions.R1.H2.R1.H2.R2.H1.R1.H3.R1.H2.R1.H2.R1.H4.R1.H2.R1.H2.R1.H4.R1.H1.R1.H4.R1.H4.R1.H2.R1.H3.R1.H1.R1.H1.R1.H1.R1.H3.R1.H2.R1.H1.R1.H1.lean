import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (lf 155655) (lf 8633913990596238000266) (lf 15101239449) (lf 119856431841296)) (node (lf 113809185431687) (lf 7852171315) (lf 6913024039) (lf 835619)) (node (lf 102814874558603) (lf 139101174472877) (lf 8121131113) (lf 128657491050586)) (node (lf 123705863954589) (lf 7315628109) (lf 3473729) (lf 123705863954589))) (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 68725987057755) (lf 119856968712216)) (node (lf 97316510998665) (lf 1515577) (lf 15772442795) (lf 123157516910646)) (node (lf 103914654638235) (lf 869298094524989600) (lf 3162371) (lf 15704342630)) (node (lf 8264866511433774596240) (lf 1504245711217672206) (lf 3539291) (lf 8264866511433774596240))) (node (node (lf 5033287691) (lf 62125695688721) (lf 123709890928797) (lf 113260167282716)) (node (lf 945853788618653843) (lf 1414163272303001642) (lf 1695919) (lf 13087801408)) (node (lf 1288047087694594062) (lf 1745097) (lf 3490077) (lf 1288047087694594062)) (node (lf 1482925) (lf 123709085556881) (lf 3244397) (lf 1482925))) (node (node (lf 95118293082253) (lf 8855301943827497320616) (lf 15101304993) (lf 119857371365406)) (node (lf 828750302635262088) (lf 68723570860085) (lf 1099011914909499570) (lf 1597542)) (node (lf 35736342749201) (lf 58829979623499) (lf 3359023) (lf 35736342749201)) (node (lf 12416589993) (lf 7852433491) (lf 3375485) (lf 12416589993)))) (node (node (node (lf 1335431) (lf 7315365933) (lf 1558296054712647754) (lf 131951059927056)) (node (lf 113810124955787) (lf 12685090997) (lf 62129454243913) (lf 16107462768)) (node (lf 102815008776331) (lf 7084401006900703232156) (lf 2072701) (lf 15033221216)) (node (lf 106113677910161) (lf 15906480331) (lf 3178821) (lf 106113677910161))) (node (node (lf 13356032135) (lf 1360113478899384334) (lf 68725987057741) (lf 10201382936)) (node (lf 7674638247921714299016) (lf 66524816023593) (lf 110016824868412175078228012) (lf 138550679928886)) (node (lf 103914654638229) (lf 106115221553312) (lf 3293443) (lf 16912449638)) (node (lf 811043) (lf 62128917192783) (lf 3440993) (lf 811043))) (node (node (lf 11476787339) (lf 62125695639569) (lf 139103053717661) (lf 15369207836)) (node (lf 99516339658901) (lf 103916399648939) (lf 1657386792527921200) (lf 12885737536)) (node (lf 10738720922) (lf 1026937276964864194) (lf 3473695) (lf 10738720922)) (node (lf 1368103) (lf 8855446076609906966728) (lf 3441009) (lf 1368103))) (node (node (lf 25840603766799) (lf 102816619602099) (lf 1053967672365564066) (lf 128653464518686)) (node (lf 50029725442067) (lf 106115557187765) (lf 112434528969722038816768052) (lf 1597560)) (node (lf 35736342732825) (lf 129207314784459) (lf 3522863) (lf 35736342732825)) (node (lf 1400875) (lf 16443416787) (lf 3506557) (lf 1400875)))) (node (node (node (lf 1597579) (lf 11611234445) (lf 121510733439131) (lf 86871619387416)) (node (lf 113811198697607) (lf 16443220149) (lf 128108407095464) (lf 105564793733166)) (node (lf 120409073868939) (lf 35738222010417) (lf 1711436585662906428) (lf 138553498501216)) (node (lf 106113677893785) (lf 14832738445) (lf 3359055) (lf 106113677893785))) (node (node (lf 92919001391241) (lf 11745452175) (lf 139103322218715) (lf 10201530392)) (node (lf 3422740499) (lf 106115288719529) (lf 139104396091565) (lf 119859250413626)) (node (lf 8117288054694580748428) (lf 1663171) (lf 3482023) (lf 16107110512)) (node (lf 1859747) (lf 62128917192777) (lf 3539297) (lf 1859747))) (node (node (lf 7453250302387237781643) (lf 106114751783081) (lf 9298167940976811344028) (lf 10469965852)) (node (lf 17044108140563) (lf 103366643761306) (lf 1085497268139327664) (lf 12885884992)) (node (lf 1318945) (lf 13893165191) (lf 3195173) (lf 1318945)) (node (lf 100617059360903) (lf 133605361361107) (lf 3539313) (lf 100617059360903))) (node (node (lf 43432789794823) (lf 133603213631667) (lf 1876195) (lf 12215148598)) (node (lf 50031738707987) (lf 103916399665309) (lf 1135041812513980596) (lf 15369617486)) (node (lf 53330676293661) (lf 120410416439435) (lf 3359035) (lf 53330676293661)) (node (lf 102816082665643) (lf 16443482325) (lf 85771570872336) (lf 102816082665643)))) (node (node (node (lf 1105927) (lf 15906250925) (lf 120410617757850) (lf 102264782405656)) (node (lf 7600842271574581174406) (lf 101167352135846) (lf 1630362445917274154) (lf 105565330604086)) (node (lf 8043618172539877081226) (lf 1441187618644951072) (lf 139104597409980) (lf 16108003440)) (node (lf 123708011454621) (lf 43435743043599) (lf 3359067) (lf 123708011454621))) (node (node (lf 1138699) (lf 26941189333009) (lf 139103053766861) (lf 100066027552796)) (node (lf 14161191059) (lf 864792845495992488) (lf 1974479) (lf 128655343566906)) (node (lf 8117414157133615890572) (lf 1646787) (lf 3162383) (lf 8117414157133615890572)) (node (lf 1482915) (lf 123709085573321) (lf 3359083) (lf 1482915))) (node (node (lf 95117487743115) (lf 132504104607917) (lf 193520556802080) (lf 102265185058846)) (node (lf 10805780629) (lf 35738222026797) (lf 133605898215603) (lf 14631329882)) (node (lf 53328528793629) (lf 1712329) (lf 3162407) (lf 53328528793629)) (node (lf 11879653543) (lf 133605361344659) (lf 3424633) (lf 11879653543))) (node (node (lf 96216999387275) (lf 8929061900174174208146) (lf 7047274595) (lf 13825064995)) (node (lf 102815008792731) (lf 139100906021021) (lf 991335) (lf 138552290541646)) (node (lf 53330676293649) (lf 8634004080183119200394) (lf 3522875) (lf 53330676293649)) (node (lf 102816082649227) (lf 1745049) (lf 102264245534736) (lf 102816082649227))))) (node (node (node (node (lf 9518817198302440800262) (lf 1417261) (lf 15101141145) (lf 123154966773776)) (node (lf 96217938927759) (lf 12416622771) (lf 6912794663) (lf 1335398)) (node (lf 120407060603019) (lf 139101174472861) (lf 8121131065) (lf 131956025983066)) (node (lf 88521357598865) (lf 7315496973) (lf 3506497) (lf 88521357598865))) (node (node (lf 13355786375) (lf 1433647) (lf 53332555816989) (lf 123155503644696)) (node (lf 114910844559497) (lf 66524816023607) (lf 1062978719843958954) (lf 12214648886)) (node (lf 121506840682651) (lf 106115490054320) (lf 3187075) (lf 16107044966)) (node (lf 319523) (lf 13893198023) (lf 3318163) (lf 319523))) (node (node (lf 10403029131) (lf 62126769446957) (lf 139103322218701) (lf 119857237147676)) (node (lf 15944596496403) (lf 1414163272303001626) (lf 131957100495022) (lf 113262583201856)) (node (lf 1288047087694561294) (lf 1876169) (lf 3522845) (lf 1288047087694561294)) (node (lf 1876141) (lf 132506252353737) (lf 3342701) (lf 1876141))) (node (node (lf 112710479126669) (lf 8855234388183685070992) (lf 123709823778976) (lf 123155906297886)) (node (lf 1269787) (lf 68723570860077) (lf 133605831098546) (lf 15705071722)) (node (lf 53328528793617) (lf 58829979639883) (lf 3408175) (lf 53328528793617)) (node (lf 11879653513) (lf 5704933397) (lf 3391869) (lf 11879653513)))) (node (node (node (lf 1597575) (lf 7315234829) (lf 1558296054712647706) (lf 9664659472)) (node (lf 113811198697611) (lf 12416622741) (lf 62129454243881) (lf 983075)) (node (lf 120407194820747) (lf 9298023808194401697964) (lf 68727329235005) (lf 128657893703776)) (node (lf 123705863954577) (lf 14832771277) (lf 3293509) (lf 123705863954577))) (node (node (lf 891803995215036551) (lf 1360112928808026126) (lf 68725987057693) (lf 128653061865496)) (node (lf 7674638256168252850316) (lf 66524816023577) (lf 110016824881924623227781164) (lf 105565599039546)) (node (lf 103914654638221) (lf 680003) (lf 3326211) (lf 131957099724906)) (node (lf 1368227) (lf 53331750412305) (lf 3473761) (lf 1368227))) (node (node (lf 13624270987) (lf 62126769446929) (lf 139103053652125) (lf 10469818396)) (node (lf 117108525703317) (lf 102816351084699) (lf 1657386792527724592) (lf 128655746220096)) (node (lf 87971601793166) (lf 1630279) (lf 3490079) (lf 87971601793166)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3457393) (lf 88859811120682653817520134))) (node (node (lf 43432789811215) (lf 133602945179827) (lf 827491) (lf 131951999451166)) (node (lf 50031738724379) (lf 106115557187757) (lf 112434676543674628493180980) (lf 16913031292)) (node (lf 53328528777241) (lf 120410282221707) (lf 3162419) (lf 53328528777241)) (node (lf 58827831877675) (lf 1810645) (lf 3539325) (lf 58827831877675)))) (node (node (node (lf 1335443) (lf 15906218155) (lf 120960977617098) (lf 10200834072)) (node (lf 113811198828687) (lf 1499191) (lf 1925227) (lf 11677777966)) (node (lf 6862900449933387776138) (lf 1441187618913452080) (lf 1711436585126035516) (lf 835685)) (node (lf 123705863938201) (lf 15906480269) (lf 3457359) (lf 123705863938201))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 123709890977949) (lf 138548666662936)) (node (lf 5570224147) (lf 106115288719513) (lf 139104127393965) (lf 123157785346106)) (node (lf 8117414157133615939732) (lf 1728707) (lf 3514795) (lf 138554572243056)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 3162467) (lf 10773348927599370633250))) (node (node (lf 1155085) (lf 97318524493969) (lf 9298167940976811278492) (lf 138548935098396)) (node (lf 17044108140551) (lf 102816283967642) (lf 1990771) (lf 138551351017536)) (node (lf 18144022470681) (lf 927851487757353094) (lf 3227941) (lf 18144022470681)) (node (lf 783718705347707014) (lf 16309248211) (lf 3178869) (lf 783718705347707014))) (node (node (lf 43433863667727) (lf 133602945163411) (lf 1908965) (lf 12483584058)) (node (lf 50031738707979) (lf 139100906021045) (lf 1103514964915290292) (lf 13825261646)) (node (lf 35736342700049) (lf 129207314768011) (lf 3391803) (lf 35736342700049)) (node (lf 102815948431499) (lf 1728711) (lf 86871082516496) (lf 102815948431499)))) (node (node (node (lf 1543626759) (lf 12684992653) (lf 1810525) (lf 105563317338136)) (node (lf 1187857) (lf 12349530290) (lf 1630361895557480490) (lf 13087719478)) (node (lf 85837127537679366701088780) (lf 106115557171361) (lf 139104597278908) (lf 983141)) (node (lf 106113677861009) (lf 1504246261309063238) (lf 3391835) (lf 106113677861009))) (node (node (lf 2885787659) (lf 62125695688745) (lf 121510733389981) (lf 102265050841116)) (node (lf 12013756563) (lf 864792845361676440) (lf 1974447) (lf 131953878499386)) (node (lf 1302559) (lf 1679555) (lf 3457297) (lf 1302559)) (node (lf 1417385) (lf 114912858284177) (lf 3391851) (lf 1417385))) (node (node (lf 112709673787531) (lf 106114751733905) (lf 1585320401323032608) (lf 105563719991326)) (node (lf 12416393365) (lf 35738222026781) (lf 134156727894226) (lf 15033983072)) (node (lf 18144022437905) (lf 1908937) (lf 3211559) (lf 18144022437905)) (node (lf 12416524455) (lf 8929206032956583854226) (lf 3449251) (lf 12416524455))) (node (node (lf 113809185431691) (lf 1482805) (lf 7047274567) (lf 13825761358)) (node (lf 120407194837147) (lf 106115557138589) (lf 991287) (lf 123159932829786)) (node (lf 88521357631641) (lf 8634058123378647646346) (lf 3350935) (lf 88521357631641)) (node (lf 129204361715851) (lf 1843401) (lf 105562780467216) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 3288703019) (lf 123159531028632) (lf 9664512016)) (node (lf 113810124972175) (lf 12685058227) (lf 1908841) (lf 15704342563)) (node (lf 102815008776339) (lf 139100905971869) (lf 8121032761) (lf 14630715482)) (node (lf 106113677910169) (lf 14027432139) (lf 3522881) (lf 106113677910169))) (node (node (lf 11208351879) (lf 1360113478899417126) (lf 68725718605853) (lf 10201374744)) (node (lf 6493974569610265067656) (lf 35737953542169) (lf 1941613) (lf 128655075131446)) (node (lf 121506572230797) (lf 106115490054304) (lf 3227907) (lf 16241279078)) (node (lf 352291) (lf 936862535504150670) (lf 3375457) (lf 352291))) (node (node (lf 13624254603) (lf 62125695672337) (lf 123709890863261) (lf 123155772080156)) (node (lf 46731190542357) (lf 1414163272302936090) (lf 1974385) (lf 119859653066816)) (node (lf 1288046537603203086) (lf 1745101) (lf 3359007) (lf 1288046537603203086)) (node (lf 1876149) (lf 123709085524113) (lf 3285391) (lf 1876149))) (node (node (lf 112711552966797) (lf 1466419) (lf 1859683) (lf 15369224222)) (node (lf 32437673631771) (lf 68723570860061) (lf 2007157) (lf 16107724912)) (node (lf 53330676293663) (lf 99739700883462732043010058) (lf 3457327) (lf 53330676293663)) (node (lf 12416524425) (lf 1745107) (lf 3416479) (lf 12416524425)))) (node (node (node (lf 1204363) (lf 11879686315) (lf 1558296054712582170) (lf 138548129792016)) (node (lf 96217938911367) (lf 16443187381) (lf 66528037642313) (lf 1335416)) (node (lf 120409073901723) (lf 9298010295745849426076) (lf 1711436585663037532) (lf 131956428636256)) (node (lf 123708011454623) (lf 14027432077) (lf 3342661) (lf 123708011454623))) (node (node (lf 1122313) (lf 11879702699) (lf 123709890978005) (lf 131951596797976)) (node (lf 7674638256168252833928) (lf 106115288719541) (lf 139104127639725) (lf 13087752250)) (node (lf 121508719763613) (lf 811075) (lf 3350935) (lf 15704457322)) (node (lf 1400995) (lf 62127843434513) (lf 3490145) (lf 1400995))) (node (node (lf 11476885643) (lf 106114751783085) (lf 9298167940976811344076) (lf 128653330300956)) (node (lf 954862087250813074) (lf 103366643826858) (lf 1657386792259289136) (lf 131954281152576)) (node (lf 10738720910) (lf 13893181639) (lf 3522847) (lf 10738720910)) (node (lf 100617059377319) (lf 12470512450370236071954) (lf 3482023) (lf 100617059377319))) (node (node (lf 43433863553039) (lf 133603213615283) (lf 893029) (lf 10604183582)) (node (lf 50029859659787) (lf 106115557187741) (lf 139104664576213) (lf 119860592590926)) (node (lf 35736342732817) (lf 129206375243915) (lf 3277107) (lf 35736342732817)) (node (lf 58827831894059) (lf 2007253) (lf 3383707) (lf 58827831894059)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 120960977617050) (lf 10939990040)) (node (lf 7600842263877932630150) (lf 3691307031) (lf 1630362445917470794) (lf 131953073193006)) (node (lf 8043492070650799079562) (lf 1441187618913452064) (lf 139104664395965) (lf 1876070)) (node (lf 106113677893777) (lf 8707854109071898132620) (lf 3490127) (lf 106113677893777))) (node (node (lf 900812294652502150) (lf 1450033) (lf 139103053766869) (lf 86871887822876)) (node (lf 5570453523) (lf 101717107875993) (lf 8855504637150434525356) (lf 15369453626)) (node (lf 8117414157133615939724) (lf 1859779) (lf 3547567) (lf 16241328242)) (node (lf 1384611) (lf 123709085573325) (lf 3309923) (lf 1384611))) (node (node (lf 9887797121270329483274) (lf 106114751783057) (lf 1843297) (lf 10940039198)) (node (lf 10256632912558071889926) (lf 1548349) (lf 64329148424243) (lf 13825065027)) (node (lf 18144022470673) (lf 1646791) (lf 3309861) (lf 18144022470673)) (node (lf 3288670247) (lf 14698569875) (lf 3342709) (lf 3288670247))) (node (node (lf 81605370723237347941498886) (lf 133603213598867) (lf 1941733) (lf 12886237248)) (node (lf 87421711769747) (lf 103916399599773) (lf 1135041811574325428) (lf 131955220676686)) (node (lf 53328528744465) (lf 8634058124478226456770) (lf 3473723) (lf 53328528744465)) (node (lf 129205167038635) (lf 1720518) (lf 10939924496) (lf 129205167038635)))) (node (node (node (lf 2617368583) (lf 15906349229) (lf 53332555817045) (lf 13087473688)) (node (lf 82209907429036952849072140) (lf 12349530278) (lf 15906726115) (lf 113261912113206)) (node (lf 85837127663781805736280084) (lf 106115557105825) (lf 139104060407996) (lf 1876088)) (node (lf 123705863905425) (lf 1504246261309063182) (lf 3473755) (lf 123705863905425))) (node (node (lf 1812062219) (lf 35737416622097) (lf 139103053766813) (lf 105563585773596)) (node (lf 14161240211) (lf 1531963) (lf 1925327) (lf 12483231802)) (node (lf 17044242358287) (lf 1745091) (lf 3277079) (lf 17044242358287)) (node (lf 1482921) (lf 132506252353743) (lf 3457387) (lf 1482921))) (node (node (lf 95118293049483) (lf 132504104607913) (lf 193520556703776) (lf 13087522846)) (node (lf 12416458905) (lf 68723839311931) (lf 134156727894194) (lf 1876163)) (node (lf 35736342749209) (lf 1646729) (lf 3326247) (lf 35736342749209)) (node (lf 11342766217) (lf 1744981) (lf 3187075) (lf 11342766217))) (node (node (lf 87420906365063) (lf 3825639475) (lf 7047274535) (lf 14631067738)) (node (lf 102814874558611) (lf 139101174472885) (lf 942183) (lf 15369715802)) (node (lf 88521357631633) (lf 1679437) (lf 3375425) (lf 88521357631633)) (node (lf 129205167022219) (lf 1843353) (lf 13087408144) (lf 129205167022219))))) (node (node (node (node (lf 1204359) (lf 4094042157) (lf 51133398212635) (lf 128652524994576)) (node (lf 96217938911371) (lf 16443154611) (lf 66528037642343) (lf 15704809578)) (node (lf 120407194820755) (lf 139100905906333) (lf 1693419988130267192) (lf 138553095848026)) (node (lf 123705863954585) (lf 14832738507) (lf 3547567) (lf 123705863954585))) (node (node (lf 13355835527) (lf 1360113478899417102) (lf 68725987057749) (lf 15369175064)) (node (lf 7674566190327676371080) (lf 66524816023605) (lf 68727060930667) (lf 12214796342)) (node (lf 121508719730843) (lf 106115489988768) (lf 3260675) (lf 983142)) (node (lf 417827) (lf 1712209) (lf 3408225) (lf 417827))) (node (node (lf 10403045515) (lf 62126769446953) (lf 139103322218653) (lf 10469810204)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 1657386792527921232) (lf 123158187999296)) (node (lf 87971601793166) (lf 1876173) (lf 3408159) (lf 87971601793166)) (node (lf 1026919682631073954) (lf 132506252353681) (lf 3375473) (lf 1026919682631073954))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 106994141352965631956762658) (lf 10604036126)) (node (lf 50029859676187) (lf 68723839311901) (lf 68727597867061) (lf 983107)) (node (lf 18143888220177) (lf 120410416455883) (lf 3506479) (lf 18143888220177)) (node (lf 8560118009301034123400) (lf 14832804051) (lf 3473789) (lf 8560118009301034123400)))) (node (node (node (lf 1335435) (lf 12684992683) (lf 1558295504352788506) (lf 85772107743256)) (node (lf 113810124955783) (lf 12685058197) (lf 66528037642281) (lf 16912769148)) (node (lf 120409073868947) (lf 1581121) (lf 1711436585663037500) (lf 15033368672)) (node (lf 88521223381137) (lf 15906611405) (lf 3162443) (lf 88521223381137))) (node (node (lf 84122371432583) (lf 11745452199) (lf 123709890977997) (lf 133051108442136)) (node (lf 3422724115) (lf 101717107974297) (lf 139104396091597) (lf 113262180548666)) (node (lf 6936696433977169445004) (lf 1630403) (lf 3416479) (lf 138554169589866)) (node (lf 1466531) (lf 62128917192781) (lf 3514795) (lf 1466531))) (node (node (lf 13624369291) (lf 97318524526737) (lf 8265136760400524181660) (lf 131951865233436)) (node (lf 954862087519273109) (lf 103366643826842) (lf 16175177905) (lf 133053792796736)) (node (lf 10671571086) (lf 13490512007) (lf 3178789) (lf 10671571086)) (node (lf 100616656707719) (lf 16309199059) (lf 3506545) (lf 100616656707719))) (node (node (lf 43432789794827) (lf 102816619585683) (lf 958565) (lf 138549069316126)) (node (lf 50031738740763) (lf 139101174472891) (lf 139104664576181) (lf 123159127523406)) (node (lf 53328528777233) (lf 129207314800843) (lf 3326259) (lf 53328528777233)) (node (lf 90068884532266470469812234) (lf 1745045) (lf 83572547584016) (lf 90068884532266470469812234)))) (node (node (node (lf 873787397950750854) (lf 11879686285) (lf 120960977551514) (lf 100065759117336)) (node (lf 7600842271574581174410) (lf 101717107957927) (lf 1630362445917470762) (lf 11677925422)) (node (lf 8043618171440365453450) (lf 1441187618913386528) (lf 139104597410012) (lf 15705350250)) (node (lf 123705863938193) (lf 1695823) (lf 3342675) (lf 123705863938193))) (node (node (lf 900812294652559497) (lf 26941189365777) (lf 121510733455517) (lf 10940022812)) (node (lf 10403094675) (lf 106115288703129) (lf 1974507) (lf 12483084346)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 3244301) (lf 16912449656)) (node (lf 1417379) (lf 114912858316945) (lf 3342691) (lf 1417379))) (node (node (lf 86321394720907) (lf 106114751766673) (lf 193520556802128) (lf 100066161770526)) (node (lf 1253401) (lf 35738222026805) (lf 134706483585203) (lf 13826023502)) (node (lf 35736342749213) (lf 13490512009) (lf 3326245) (lf 35736342749213)) (node (lf 3825606697) (lf 16309182611) (lf 3252619) (lf 3825606697))) (node (node (lf 87420906365067) (lf 6863008549520194945170) (lf 2007269) (lf 1597603)) (node (lf 87421711769739) (lf 139100906021037) (lf 991347) (lf 13825409102)) (node (lf 53330676293657) (lf 8043708269824413548682) (lf 3506491) (lf 53330676293657)) (node (lf 129204227498123) (lf 1843413) (lf 95667175669776) (lf 129204227498123)))) (node (node (node (lf 9597689991) (lf 15906218125) (lf 53332555817037) (lf 113259898847256)) (node (lf 82209907429036952849072136) (lf 12282380454) (lf 15772442827) (lf 119858981978166)) (node (lf 85837127663781805736280076) (lf 106115288670369) (lf 1139544861982818492) (lf 16913309820)) (node (lf 123708011454609) (lf 1504246261309030414) (lf 3490139) (lf 123708011454609))) (node (node (lf 2885804043) (lf 62126769446959) (lf 139103322218709) (lf 13087506460)) (node (lf 14161436819) (lf 33539064422427) (lf 1925295) (lf 138550948364346)) (node (lf 1288047087694594070) (lf 1679561) (lf 3391773) (lf 1288047087694594070)) (node (lf 1876137) (lf 132506252353741) (lf 3539307) (lf 1876137))) (node (node (lf 112711552835723) (lf 132504104607889) (lf 1585320401323032608) (lf 113260301500446)) (node (lf 12416393353) (lf 33539064504349) (lf 134156727763122) (lf 835651)) (node (lf 53328528793625) (lf 1663051) (lf 3244331) (lf 53328528793625)) (node (lf 15637749927) (lf 6241820755) (lf 3219847) (lf 15637749927))) (node (node (lf 96216999387271) (lf 4094074931) (lf 6913024071) (lf 15033720928)) (node (lf 120407060603027) (lf 106115557073053) (lf 843831) (lf 14630568026)) (node (lf 106113677910173) (lf 7315529805) (lf 3408193) (lf 106113677910173)) (node (lf 8633859947400709554314) (lf 1646745) (lf 113259361976336) (lf 8633859947400709554314))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce6120824b0d21 0x1ce42fb823f0bf5 0x1ce61ac83488bef 0x151239dc5f70999) (w 0x1cf62be85458bda 0x1cfe38484870e1d 0xc5a3a0c5ed0af9 0x3bc09f47438e7a)) (q (w 0x161629a85848e8b 0x152c18c85330b05 0x17662ed85d88e8f 0xd222edc3590809) (w 0x17b42b0474987fe 0x1d360b2845c8e97 0x15c23a7c5450b49 0xecc30245718bda))) (q (q (w 0x168c2aa47518e46 0x1d4e19b81b30b16 0x15823aac1db0535 0xdbc20945618e82) (w 0x1d5e150829a8e83 0x1ce23acc3d30825 0xeec1a44739870a 0x2ec271475b876e)) (q (w 0x153629a854c8ebb 0x12a42a985d70b81 0x154e3a585c68953 0x193a2e0c23f0631) (w 0x15223afc7030846 0x193a3b0c5650b9a 0x3bc0a0476385b6 0x13e427d86a28ecb)))) (q (q (q (w 0x1a9c27f87268ecf 0x121c39d47698ece 0x1dae0f682268e77 0x1db60b281610c05) (w 0x5323b7c5a508b9 0x13e437f47718316 0x153c2ee856a8ee7 0x13d22b5c1b304ce)) (q (w 0xb842874775851a 0x123c26444e789ce 0x1d840a0423b8476 0x83c10985188eef) (w 0x1dee2b8857c8ef3 0x1ce23bec18d0299 0x105c20a846307ca 0x178c2f285a68e73))) (q (q (w 0x1e062d785ac8eff 0x1e1622d87838b06 0x17342c94787862e 0x1e2612e83288b27) (w 0x159e2b385af0b29 0x116a2cac229073e 0x17942bf478b8e9e 0x17b42cc478d8bc6)) (q (w 0x15da3c7c5a50b33 0x17942b947918a66 0x167a3cac5470f27 0x19f400b47918f22) (w 0x16642f0467d8db2 0x1b0433a80168db3 0x19fc36d80168ceb 0x1ab433980168cff))))) (q (q (q (q (w 0x110c21f83488ce7 0x1d261fc87488db7 0x15923cbc783062d 0x160411485658a62) (w 0x11dc18485188f33 0x7160e181c508ea 0x1a4636184c10d21 0x44a3cdc3b50691)) (q (w 0x104a3cec011002a 0xb0a3cfc3310666 0x11dc28b47a184ca 0x13ec34e47a388ea) (w 0x19c400b469d8dee 0x14d42b446718d36 0xc0412683268ad3 0x1e9621c83488d37))) (q (q (w 0x152a2f1c5e50bc5 0x2240a545338a66 0x162419b454b8212 0x11d423b85188f4f) (w 0x1c7c34781c68f53 0x195c27d866c8d1f 0x6cc29685568caf 0x155e08281488a5b)) (q (w 0x169238fc47709b9 0x22433a47ab8e96 0x6ac0d7829e8f5b 0x1ec6043814e8f5f) (w 0xfd23d6c7ad0d85 0x1b423d9c32f0666 0x1c3a34cc69909f6 0x6ca350c6a109f6)))) (q (q (q (w 0x1dfc22f44a98952 0x1ed63cc831688bf 0x16423dbc1070291 0x1ee62d285918bda) (w 0x17942cd47bb873e 0x1efe2c985488f7b 0x96419347c1873e 0x194a3e2c3010f87)) (q (w 0x192a3e3c2dd05b6 0x5a3e4c6b705b6 0x1f2e3d987af8f5e 0x19ee36b867b002d) (w 0x1b5e238847709b5 0x192a0e9c1ab03a5 0x1f3635b866701ca 0x1f3e17482690599))) (q (q (w 0x172a3e8c26f0535 0x109437d47d38a62 0x16e23eac6450e22 0x7b416245b98bda) (w 0x8f418c45ed85ca 0x1f660bd81488faf 0xc523edc3510055 0xc323eec5110f1a)) (q (w 0xa2416747df8512 0x7b411547e18506 0x89c2b083168fc7 0x148c29080028fcb) (w 0x148e272850e8a43 0xc5a3f3c1070cfd 0x83410047e98ef6 0x15cc2f285628fd7)))))) (q (q (q (q (q (w 0x1dee3bd82c48fdb 0x1fbe12e830d0645 0x1fc635e81ed0d2d 0x53229ac5350af1) (w 0x9042664579811e 0x14c42c047f38766 0x10d43d245318b96 0x13ca2e5c413086b)) (q (w 0x543a447a587da 0x1fde2e685bc8feb 0x16ea3fcc1ed0931 0x15cc16245bb8bca) (w 0x89a297c52f05aa 0xfc428e45538aa6 0xcc419984188ae7 0x16242ee858e8ff7))) (q (q (w 0x2b21b2c33706ca 0x8f4304458986ba 0x163e111823f0d2a 0xd2234ac4a70a25) (w 0x1ff61fa834d07ee 0x132a3ffc3d30831 0x1d540e94801894e 0x200e21783488eab)) (q (w 0xfd2402c2e50c79 0xfac1a448078052 0x9401483a49013 0x1b0c04787ac9017) (w 0x20361f683488f5b 0x203e1fb83fb0691 0xa7a408c35107e9 0x6ec15d481384ca)))) (q (q (q (w 0x10b62168802902b 0x1e6a0f3c48503cd 0x76c0e943b98772 0x1e6e3aa829e890b) (w 0x185630e8615002d 0x11a2401c2850649 0xa4427a4817897e 0x6d400b45158a2a)) (q (w 0xf0e1e18348836b 0xa7a40cc0770295 0x9c4169481b84e2 0xca410a8324903b) (w 0x20861ac8462903f 0x52a411c3ed0a2d 0x11a2412c0770316 0x1e5c22c446988e2))) (q (q (w 0x11441a284528f2f 0x114e1d9845c88a3 0x173a413c3d30829 0xfc426d45cf8b5e) (w 0xf461e884151053 0x2a2415c35507e9 0x1052416c38b0722 0x138a1c3c419070e)) (q (w 0x17942a3482f84e2 0x104c02783789063 0x135c2794379882a 0x1ee422b4833850e) (w 0x125241ac3a9073a 0xd5c01a4495894e 0x64419240238046 0x166e418859a86af))))) (q (q (q (q (w 0x20c620184010691 0x10321dfc3bf0785 0x16721e1c36301ce 0xb322dec5bd0b9a) (w 0x117241bc2870522 0x20e60a0874f8e9e 0x4fa41dc06b0756 0x554307483d81ca)) (q (w 0x7c01a483f8bde 0x1162056c0ad0156 0x210e20588418f1e 0x16b20c1c1830299) (w 0x9c426e45ad8b9e 0x12241d884c68b9f 0x11743dc839a908b 0x1d3e3a7813e908f))) (q (q (w 0x1a4a424c1fd1039 0xca2425c69709f2 0x169c22c484d84b6 0x73c15a829c909f) (w 0x16362c6833690a3 0xca2429c089029d 0xb9416148558336 0x2166158829890af)) (q (w 0x102a1b6c36d0945 0x3bc163485b816a 0xda4217841290bb 0x217e077840c86d3) (w 0x13d219bc58b066d 0x162e26d84e3050e 0xa6a430c8070539 0x116a431c2710566)))) (q (q (q (w 0x1172432c39d0f72 0x16bc2cf47bb8f76 0x219e1f584128b3f 0x532434c43f0a2d) (w 0x502435c149008e 0x1f040a0486d80d6 0x6c423447c180d6 0x9e60d7827888d3)) (q (w 0xf6a279c47709e5 0x6b410043db8666 0x7fe0d681fe8403 0xd4a1bbc33106ed) (w 0x11dc278432f865e 0x9de0d7827686a7 0x13d2278c4770ee9 0xcc41bd44f588ee))) (q (q (w 0x12d623a84b486f7 0x12421bac33106e9 0x11dc3d2447388e6 0x1dd60d687ea8923) (w 0x20ca3d2c1b1102d 0xfc428a47eb88ee 0x13ae23784ea8a2b 0x13a20d2c1a503dd)) (q (w 0x69c13341ef88de 0x11be23684aa84cf 0x72a1e6c32b0799 0x6a423341a38346) (w 0x72e0d3856a8353 0xa233c7b30ff9 0x14ac00144ab8a52 0x1496292800289d3))))))) (q (q (q (q (q (q (w 0x6ca001c5270005 0x15440d945278a9e 0x6ce2aa81b28a53 0x14ea295c5e50a7d) (w 0x16bc2a0453b8b9a 0x15062c385428a7f 0x14e22a1c5dd0b65 0x17742ac45398bba)) (q (w 0x14a62ef85288a9f 0xa292c5d70a49 0x168c25540038b8a 0xcde2d183368957) (w 0x15ba2a8c57b0ab9 0x15ec27445558af6 0x6ae0d5801689d3 0x5a0dcc1b9002d))) (q (q (w 0x6b400b41b18362 0x6be0d78016835b 0x5a0dbc1b7002d 0x1a0c00b45598caa) (w 0x15ae34480168abb 0x5a2b7c637002d 0x1a1c00b457b8d1a 0x5e2fa80168b0f)) (q (w 0x71a004c009038d 0x4c0e3400f801e 0x71e33b81c68027 0x6a6235832d0351) (w 0x1e92196c33508d1 0xfa43f5446988e2 0x145623b85148b47 0x71a0d8c3350361)))) (q (q (q (w 0x19742ac41c78dba 0x1576370855c8ab3 0x15ba2b5c6e50ad5 0x1ba42bd456f8c7e) (w 0x161e37185868af7 0x20ea00bc5fd002d 0x3ac42b45af82c6 0x171601081d28b67)) (q (w 0x6ba2e6c025053d 0xc522ebc00f0012 0x1340ff45dd85b6 0x1796003879a8bbf) (w 0x20a22fac1c90539 0xfa427145fd87ce 0x1efc0a043e989ba 0x103a31fc3a10c6f))) (q (q (w 0x87425a459b8b36 0x103232ac8690a36 0x109407585130db2 0xbfc193467785ca) (w 0xf040cb84628d07 0xf2c26f4687888a 0xe72346c2650d13 0x1c08b46378c6e)) (q (w 0x1ac1d686368dbb 0x1b8e139829a8c6f 0x19da372c2650ead 0xbbc28e47a5894e) (w 0x16cc26a840a8f7f 0x99414d44d58a22 0x1ff603e814c8fd7 0x21b240bc1870299))))) (q (q (q (q (w 0x854131482981ca 0xc9a419c329064a 0x135241dc25905d6 0x133226ac42501d6) (w 0x102a42bc3190a62 0x98a434c0e7084a 0x2fc2f2486f8562 0x21c615983568bcb)) (q (w 0x2de09a80b70199 0x1e5a439c02707e9 0xd8c204487582e2 0x112c1a448778796) (w 0x14b42e144498892 0x208e1f588228b87 0x102a43cc1770629 0x97c193487b8796))) (q (q (w 0x21fe1e784da90fb 0x220e1a4888187da 0x137243fc4ed10fd 0x97c194488589de) (w 0x14443bf8458910f 0xc543c184589113 0x223617782d09117 0x21d2447c4f10535)) (q (w 0xa4427a487585b6 0x224e06380c09123 0x118a44ac0bb0535 0x129426843bf877e) (w 0x22661fb83be912f 0xd2244dc2710531 0x144a21bc43b086e 0xa0c13c489d8efe)))) (q (q (q (w 0xb1244fc29f053a 0xb7418a48a181ca 0x229616e83169147 0x229e25682f70a39) (w 0x12b4454c3070a39 0x22b616e87969157 0xa6a457c3d909c5 0x1e0c22e48b184e2)) (q (w 0x22d610e851a9167 0x104a45bc34b07e9 0x4e245cc38f0712 0x9c416748bb842e) (w 0x22fe2588518917b 0x1352460c13d0815 0x12b428c44d585ca 0x231614882ce9187))) (q (q (w 0x113a463c5ad0995 0x91c29648c98682 0x72a121c3190486 0x444424424784fa) (w 0x9c43aa881a9197 0x233613a82d28eab 0x12d2467c26509b9 0x16b426648d1868a)) (q (w 0x234e1d984530b5b 0xa6246ac7910589 0xfec36d429984ca 0x227644e845891af) (w 0x231e1d988c708a5 0x102a2d6c5ad08b9 0x108445648d981d6 0x10843c288a4915b)))))) (q (q (q (q (q (w 0x236e17285128f0b 0x20020fec1fd05a5 0xaac44545318a62 0x15862b0822691bb) (w 0x237e16e877b1149 0xc52470c42310e9 0x210a152c2d7054a 0x8f43c248e38846)) (q (w 0x1e3c204478582f2 0x414338440988b2 0x1ee41ce48e58212 0x1a0e12b86828f73) (w 0xc92473c275059d 0x3ac2f648e985f6 0x23b6073814091d7 0xde06f81e5006d))) (q (q (w 0xe9206fc16f0c69 0x1a520f2c3510102 0x154a1a8c3b308be 0xc5a22fc80103da) (w 0xf5c3ae45538ef6 0xcbe1aa832e8ebb 0xf4c27148ef87ea 0x136c14384e291e3)) (q (w 0x9dc27148f387a6 0x229213bc3d311e6 0x1e6a298c24b0a62 0x1fb416248f58176) (w 0xb6c0b6831691ef 0x224e1eb889291f3 0x1f9a1f2c3e51021 0x1fb416047e78216)))) (q (q (q (w 0x23ee085814a8fdb 0xa6a47ec7f70935 0x74c0de81db04f2 0xe3c22748ff913e) (w 0x892480c51b0a32 0xa1c28c49038ad2 0x241e25b832c920b 0x152433c49f10cd)) (q (w 0x193a484c5250a6e 0x87c028490b85ca 0x9c197490d8426 0x9444f432f87ea) (w 0x1fb4115489f91fe 0x23fe139879a8fdb 0x243e07d843d082d 0xb0414cc1c90531))) (q (q (w 0x24462b48535044a 0x204a489c4b30a39 0x30c08e48138392 0x1cc2f940c381d2) (w 0x1a42ff40e980da 0x133248ac0e90cbe 0x1ee422e4917875a 0xb9c32247b98752)) (q (w 0x196c0b185fa9233 0xf4c26d491b8d8e 0x247e07c8148923b 0x1aec33580e50c9d) (w 0x248e21584589243 0x1aa639484ff0d51 0x2496128824d0011 0x1ad400780090ce5))))) (q (q (q (q (w 0x249e046814c8ce7 0x19ca3d2c3630f49 0xf9c1ed46738026 0x3c2ac43db8822) (w 0x199400986650012 0x14641f884f29253 0x13741f484f09257 0x21c0468674925b)) (q (w 0x24c606e814c925f 0x24ce08281090ce9 0x229a49ac2890599 0x229e17b84ad1256) (w 0x12d22b9c57309e5 0x14640ff838f0976 0x7fa3bcc7790a36 0x147410984b50976))) (q (q (w 0x1de63bc834507e2 0x24d2495c0bb053d 0x76c11949358506 0x15cc1a9493783c2) (w 0xeac1d986f486a7 0x108421186528ae7 0x424082867e9273 0x94498493b8d66)) (q (w 0x41416581ad053e 0x24c249ec7b3009a 0x11a426e493f811a 0xd6e1ad84729283) (w 0x6a24a1c5910739 0xe6a296c52d0b6e 0x3d40a4439b86c6 0x118c1c68138928b)))) (q (q (q (w 0xf5c477438d888a 0x20c0438016928f 0x2340a74949811a 0x25360e8829e9297) (w 0x1f2a01bc35d006d 0x53a4a7c07700fa 0xd142024027804e 0x10ac3834951867e)) (q (w 0xb4249cc9390c86 0x254e084814b0092 0xb324aac38f0969 0x1394344495785e6) (w 0x1f5649c87d48d13 0x24e628c89550a35 0xd224aac175118d 0x113a1e2c3c1078a))) (q (q (w 0x11241c586db086a 0x40c20b438b87e2 0xea422d495986e6 0x257624384c892b7) (w 0x14724afc2ef0645 0x44a1c5c5190716 0x11cc2684961809e 0x258e1b1840c88e7)) (q (w 0xb124b2c3050a35 0x1d2c2b88227007a 0x7b424b403d83da 0x259e496829a892f) (w 0xaa4b4c3d709c5 0xca24b5c08d03a2 0x5224b6c2510562 0x2fc13c492b9256)))))))) (q (q (q (q (q (q (q (w 0xa1e14384d7017f 0xc8a4b7c3630e5d 0x147a4b8c24d0602 0x12d61a2843f096a) (w 0x20c24b9c1d90539 0x13e43334831867e 0x17cc0bc866292eb 0x10cc39c476d8eda)) (q (w 0x10be217880e8867 0x1e1a39cc3a908b9 0x14723c3c2db02e2 0xcd423449778612) (w 0xf6e05e83da88d3 0x175a3b6c76d1235 0x70445345d78026 0x246e0058748914f))) (q (q (w 0x162a1bcc79f06f1 0x1404c458b8dae 0x71c2eb4097812e 0x175e26088ee8133) (w 0x19ca46ec17711b9 0x13d426e46738d6a 0x14cc0a046b587d2 0x14003811292f3)) (q (w 0x1b7600286dc8227 0x1e0422c497b829e 0x1be41d5860c92fb 0x2606156832292ff) (w 0x9e613c800703a5 0x1cda4c1c16b0c79 0x5224c2c729090e 0x3dc0a54895912a)))) (q (q (q (w 0x5fc474414b810e 0xa740e881aa930f 0x180c1d686ee9313 0x263604187709317) (w 0x249400780130ab9 0x15ea492c251049a 0x1c74004800f0026 0x9344c8c2ad131f)) (q (w 0x129c463499383c2 0x265e1b1840e932b 0x14424ccc3630935 0xb3a4cdc8690db2) (w 0xba40e087cf0bbe 0x2676138892c85d3 0x14722dec5bd0935 0xd4c45f499f8962))) (q (q (w 0x111440748bf8962 0x8cc14b82cc9343 0x3c00981b09347 0x2624d2c4710012) (w 0x4c0d549a784d2 0x26ae0e3800f1353 0x26b632884250e09 0x13a21b3c367101d)) (q (w 0x96c4d349af81a6 0x9c416649b184ae 0xd4e1a985189367 0x26d62d183db0a35) (w 0xfd43d983551011 0x229a4dbc51b1013 0x26e617581f51366 0x24e41a988d109e5))))) (q (q (q (q (w 0x2346012829c89e7 0x26ee279821906a5 0x1a2620586890a21 0x173a4dec2f3059d) (w 0x23dc11348c5918a 0x26fe3cc831291ef 0x189c00780130c29 0x161a313c6270012)) (q (w 0x1c5c009800f0012 0x1f4c23d89168b0f 0x1d9407785490f82 0x6b24e0c06b075a) (w 0x1ad24e1c0130012 0x13424e2c2b1134a 0xd8c4324385870a 0x394321486580da))) (q (q (w 0x27260a08765138f 0xb0c0f680e50c99 0x27242a387930582 0x1abc21188649397) (w 0x18ec35986b10bf2 0xd8c37d46b38d72 0x120c1cf48658dde 0x271e07789c6939b)) (q (w 0x15724e7c2ef0599 0x12ec42549d189fe 0x5bc0b585ee93a7 0x3ac077863482d7) (w 0x89c3b0876493ab 0x1eae3d582268ec3 0x3c00980090ab9 0xbf419249d78e2a)))) (q (q (q (w 0x89c2b3839c93b3 0x276e03487608acf 0x115435783ab0d65 0x1ace31d85f902de) (w 0xf4c1c388090829 0x27760fa89b2870f 0xc5a4efc3ed09e1 0x18c22649e1847e)) (q (w 0x1752031c133025e 0xa0413381ef0aaa 0x163c2fb86cc825f 0x7860f0826083df) (w 0x982140c4a7092d 0x78e05580a703c6 0xcd4199833d0b15 0xbac0f989b284c3))) (q (q (w 0xb9c212899a83e7 0x155613884de867b 0x10322c7c1c11029 0x1a40a045d591aa) (w 0x7b44ed481581de 0x266e213833691ab 0x69243cc2ab10f1 0x139446741a5807e)) (q (w 0x8940d28228919f 0x266e214899a834b 0x894113801d0345 0x27961d8845c93c7) (w 0xd924f3c99b0a19 0x108421484270752 0x1e0434a880113ca 0x16042c185e30fa6)))))) (q (q (q (q (q (w 0x278a1b2c3170afe 0x116a213c5270a9e 0x3dc40c44298842 0x2224281888a8a4f) (w 0x153e012881a8a07 0x1a262f187bd0d11 0xade17d82b706ad 0x15da214c3b30851)) (q (w 0x10ac445c2c312fa 0x23624bec2e501ca 0x14c11049e58846 0x27a61f7813880a7) (w 0xf124f5c3b30995 0x8a24f6c4630802 0x3bc34449ef846a 0x27c607787a10842))) (q (q (w 0x129c01e83650931 0xc5c2be85b903da 0xb0201ec2dd047e 0x9ac14d42c183da) (w 0x27ce3f582c286cb 0x11ba4fac26b1109 0x1414264446f8b86 0x27de28084c88b87)) (q (w 0x1fe24fcc0730ec9 0x73414e47f986c6 0x27f623c84c893f7 0x8a22fac5f50455) (w 0x6744f649ff88fa 0x23de0f688f6833b 0xe0c01d820b1211 0xb1428980d101a6)))) (q (q (q (w 0x14d42f1883d023e 0x16c42d3854d0a82 0x151a01dc0e505ca 0x1cf40a0411f8d12) (w 0xe0e1d987328417 0x15cc2ff83a90c11 0x15ce1d586048a27 0x117421083ab0dd9)) (q (w 0x3c4e1460988b2 0x11d428c483d838e 0x4c00781149213 0x8f403687e49387) (w 0x267e17b899e8fcb 0x27b6361806d0bf5 0x1802500c44f0f45 0x1702501c60d0842))) (q (q (w 0x281e4ad8a058f06 0x282638284fb0d3d 0x1e12505c4fb0ca1 0x3ac32047858756) (w 0x7b43654a0d8dda 0x2846150829c941f 0xb744f84a138392 0x18e6505863893e3)) (q (w 0x45209ac0610269 0x19ea505c005000e 0x462087c111021e 0x88208cc005000e) (w 0xc1c09a4a1585aa 0x32e0658130826b 0x235250bc0c901c1 0x1fc43964a19847a))))) (q (q (q (q (w 0x287627e87269437 0x140a50fc2f713b9 0xabc1b24a218842 0xb0c14c82289447) (w 0x289627c87088533 0x5e42f84a278e1e 0x4c2b74a2982e2 0x19b2515c00f0012)) (q (w 0x4c2b54a2d92ea 0x19022b5c00f0012 0x10742c64a2f82e2 0x17160ee85c49463) (w 0x28ce39784210e01 0x4c6185821b0261 0x3c607880f30955 0x3ce36484fd0d9d))) (q (q (w 0x1b44185c4f90d91 0x28d60ac863c8d9f 0x18f242ec1ed10b9 0x108c1e14a378846) (w 0x7b42de885e8787 0x28e608086748b7b 0x20f251dc44f0a39 0x97404c4a3d841a)) (q (w 0x28fe17787a909e6 0x103a520c301117d 0x39c31b47918f22 0x205430340e786c6) (w 0x2722521c6b90cd2 0x1984321807302b2 0x2692358c6b10dda 0x23b2522c30105fa)))) (q (q (q (w 0x17c23c5c4230f16 0x263a523c15902c6 0x1372524c30105fa 0x23ac38242918522) (w 0x1af439687370ca2 0x19b407285ec9497 0x293635e87370ca2 0xe52527c8ed0d61)) (q (w 0x98a050c0a30142 0x221a051c1bd0382 0x37c2f948878336 0x1cc32c40df948e) (w 0x25cc41946af8d5e 0x7b43f64a478652 0x1bd412085fe8fdb 0x294e1d4878a94a3))) (q (q (w 0x2724527ca4f0c75 0xb40e481e694ab 0x17e407285f0805b 0x19020f3c9210482) (w 0xc8a52bc6f912fa 0x290c3804a5992e6 0x2bc1f1812e9487 0x16cc43484d50a22)) (q (w 0x1e4c3de85e3023a 0x55447685470a56 0x186a057c2e500d2 0x184208ec16502be) (w 0x18a2097c16502ee 0x26421f1c61709fe 0xc9c192825704b6 0x3c004867c89ab))))))) (q (q (q (q (q (q (w 0x564307452b8026 0x1c642b5461782be 0x19f60398a528ad7 0x1c662fc89f90c01) (w 0x21a635d89f90e05 0x234a295c6fd0a55 0x20f44e746fd890e 0x26463d488ed934e)) (q (w 0x5ac30781750be1 0x19643578a4e82d7 0x293e21586508cb3 0x117422c842112fd) (w 0x1be433c803a94a7 0x16c42a689f90c82 0x293e52787368077 0x1e2252dc1950651))) (q (q (w 0xd4439647898562 0x18021a8c60b0e62 0x1bca52ec6ed00da 0x298637b8a5f89f2) (w 0xc82531c71d0131 0x2652532c19504ae 0x280c51987030482 0x29024cac5090842)) (q (w 0xbac4ee4a338382 0x14541a2837885d7 0x26412c832309ea 0x9ac48e83d308ee) (w 0x290625b832d0536 0x2904533c9df1239 0x23ba534c4b7065a 0x106420981230226)))) (q (q (q (w 0xdcc43081b68833 0x26440f84190662 0x9ac13983d30dae 0xa447743738536) (w 0x130a20cc29d07ea 0x22042c548618446 0x29a41b9886094d7 0x127e24f841286e7)) (q (w 0xd3c20284371102 0xe1c1fa88ef0226 0x29a61e986d704c2 0x13c41a283f106f1) (w 0x29a622a8a6889e3 0x29a4278832d09b5 0xdce06b837307a6 0xc34090812d104d))) (q (q (w 0x6f412e83290646 0x1062096c2b10376 0xdcc158882787a6 0xecc120845e86e7) (w 0xcb4535445f80d2 0x29b625e83d314d3 0xc94191825b0341 0x29be0dd81bd061a)) (q (w 0x1ac21b9ca6d06e5 0x16c42a686590e8a 0xa72536c7d508b2 0x4da538c22303a6) (w 0x29ce17f8323042e 0x95c054821b0645 0x113453981a094eb 0xd0c04c881f14ea))))) (q (q (q (q (w 0x8420285db067e 0x29ce08c88d1053a 0xa6c13580cd14e2 0x29c61e783d708aa) (w 0x1e6a536c45514d9 0x9044344a758446 0x15a42a682290e32 0x144c530845d0b62)) (q (w 0x23043584719922a 0x16942a6859914aa 0x1f5453684590b62 0x654031486988aa) (w 0x46414f81c90e32 0x11544e282ff14ea 0x18e15680cd096e 0x263c08cc4f90e29))) (q (q (w 0x144c41c48c18132 0x4e40718195122a 0xe3c1b64a55826e 0x1740fb8a55089a) (w 0x128a02ec2ff08aa 0x844032821f06ee 0x113419f840480cb 0xbfc02e806514aa)) (q (w 0x21a403184d91182 0xf3c53882ad019a 0x35c22a83cb07ae 0x1760af8373096e) (w 0x245428987bb14c1 0x196401d86b080c7 0x116419585b10a9a 0x2a403087d510d2)))) (q (q (q (w 0xf24031809b04ae 0xd3c0118405068a 0x23bc19783f50696 0xab44ef84db134a) (w 0x115425b805d0832 0x8e0af837301ae 0x294c4bf86090c01 0x15142d2803b88ba)) (q (w 0xdd448680e30282 0xac19f84d1035e 0xdc1f984050bb6 0x65448a809708aa) (w 0x96411182ff064e 0x1760778842806f 0x172031c15f10d1 0x14ac34786730842))) (q (q (w 0xd6c01b405d82be 0x24b415682971182 0x18c261832d14e2 0x35c1e583d7079e) (w 0xdcc0af802304c2 0x2644e240378446 0xdc5344063855a 0xbfc53240238046)) (q (w 0x96c52d8a6e806f 0xdd41c4838480cb 0xe74528409b896e 0x1441af809b0a26) (w 0x1644114822b03d2 0xec2d885a50ad2 0x4ac0908915012e 0x29bc194832300ca)))))) (q (q (q (q (q (w 0x7643e584550446 0x9cc0e481df039e 0x8c158829b053a 0x8e1b9815f01ae) (w 0x116450189950705 0x2174303409788ba 0x50c03486010bf2 0x25c2d8854d0a6a)) (q (w 0x13e4398409b82be 0x48622e84530ea2 0x74c1f280cd14e5 0xa6c139826b053a) (w 0xdcc06b84550446 0x654341412b8046 0xd1625c802283bf 0x89c38182410c01))) (q (q (w 0x14d4163813d01de 0x1af209ec1ed0ad2 0x4f41a7c6b709f2 0x16c42a68a43027b) (w 0x259c132809b012e 0x26e196837302be 0x1b5a1b6c32d12cd 0x17604c805d0796)) (q (w 0x220a01ac35d0069 0xdd63d983bb076e 0xd403d80590151 0xd7420240598f96) (w 0x1641f280810fb6 0x1740e1825706ea 0x26c1b68273052e 0x115425e8345065a)))) (q (q (q (w 0xab4011837301ae 0x3bc2fc40598256 0x50c09f80690c02 0x19425c809a80bb) (w 0x8c06b8455097a 0x2712011c0590562 0x9c4175829b055a 0xa6c196899c80b3)) (q (w 0x16602c808184e2 0x13e439240238046 0x2934396409b89ee 0x1d4427c860a8257) (w 0x15142d2845d0242 0x1cdc4be86508287 0x295c35742978d7a 0x1ee21a2c22900e6))) (q (q (w 0x2564382436d80e6 0x1cdc20d8421149e 0x26c50e873486e7 0xba2011c02306ef) (w 0x27bc19142e984d2 0x6842d882ed0ad2 0x2454289883308ba 0x250a176c4550446)) (q (w 0xe2a1c1c5a50756 0x12c412c84d106b2 0x264004879a84b3 0xe141808258870b) (w 0xd6c3d9890713ea 0x1464181844e84b3 0xd1c23a87a3123a 0x88c43f825908ee))))) (q (q (q (q (w 0x19421c5c90708aa 0xf2635e8a1b1142 0x1bdc295c0730fd9 0x1bca303c6bd0e5a) (w 0x13e435b87210a56 0x72414d82650c0e 0x97419182d5053a 0x12e425b838b0562)) (q (w 0x48c2088a0a8717 0x20ec25887bf0823 0x179402681ad03fe 0x20bc4e782cf0666) (w 0x241c1c5827105de 0x26a21c5c4b70446 0x14ae00781c70012 0xe2e011838b06ed))) (q (q (w 0x147202ec14300b9 0x1572303ca45093a 0xc04461460989f2 0xe1408c8a628cb3) (w 0x19f432846738536 0x19f637b87310e0a 0x24843af88430e05 0x1a3e1d48a5e8d07)) (q (w 0x1adc37989f90dfd 0x11742d884f90a9a 0xc0c33e86830d1e 0x196433981d90646) (w 0x209c20c83cb050e 0xe2c0af82230986 0xa6c135829d0046 0xfd41aa84048ce7)))) (q (q (q (w 0xcb41e9887f0d07 0x1abe1bd880a8d1f 0x1420285db067e 0xd241a683a48d63) (w 0x1ec054805b008a 0x682022c7b306ea 0xca402283230606 0x74c0df81dd03b2)) (q (w 0x1a3c43f86b10f96 0x9cc33984bd065a 0x1154111829b053a 0x22aa022c02301ae) (w 0xe141aa8113086a 0x1b5c47783f5070e 0x28ea02dc7b307a6 0xe1418084ad03be))) (q (q (w 0x1c64202833f0686 0x16c22a829f0392 0x196202dc2230986 0xf3c02d88c1050e) (w 0x130c15882ad01ae 0xe2c02280230446 0x208c202405b82be 0xfd41c28355095a)) (q (w 0x88c261805b0dae 0x8c1c580d708aa 0x16e02282b1055a 0x68614f86b10f35) (w 0x16c20dfc4f90d6d 0x17422c8a43027a 0x146c0ef841b0286 0x1760af83031272))))))))) (q (q (q (q (q (q (q (q (w 0xc0404c83471401 0x994143805d1202 0x21fc34183d30342 0xac402d84bd065a) (w 0x11541118045055a 0xddc011838b01ae 0x20f415888b0808b 0x130c17584a113ea)) (q (w 0x16e17789b30f52 0x10440d6405d8446 0x179409ec7bf064e 0x20bc109820d0666) (w 0x17425e832d03fe 0x9c44d982cf009a 0x114177838b0446 0x12444db405d8046))) (q (q (w 0x84c166888d136a 0x77627983530966 0x26c40e481d905d9 0x1ea44af829b053a) (w 0xac447642eb85de 0x130c45382eb055a 0xbae17787a90446 0xa6c14e81d9134d)) (q (w 0xbb617787a912be 0xbaa1bac2b10709 0x1141c5815f01ae 0x772175c05d0046) (w 0xbbc3d484bd05d2 0x11402e82eb0446 0xe7a011c0230716 0x28b2022c4cd08f6)))) (q (q (q (w 0x2f409e40238046 0x20bc167820d0426 0xbbc13881f31366 0x4f603488f680bb) (w 0xc820eec21904c5 0x23a431341f3861a 0x151c297832285d7 0x58c46a8815046a)) (q (w 0x2ba0b1c0ef03da 0x182c328870501ca 0x17d2057c7370d7a 0x117c2f7432180d2) (w 0x1864319862d0c56 0xe7e27e862e8717 0x15a42c889cd0451 0x245c208c5d10b8e))) (q (q (w 0x79c1a244358482 0xa740a082650392 0x16c42b4854d0536 0x121c3f941e788ba) (w 0x18c427c8628868b 0xca2279c02308bf 0x88c523452f92e6 0x17d62798191096e)) (q (w 0x37c48a851303cd 0x79e2fa84b7097a 0x185c30787eb12f9 0xdc03282ea8beb) (w 0x230414d4065832a 0xadc194825b05d7 0xc3201bc19b006e 0x185e192881f06ca))))) (q (q (q (q (w 0x6f40dd825b03e5 0x66c01b861683e7 0xa7201bc1e709e6 0x213412dc29b04f2) (w 0x96a13cc19b056e 0x9e40f9829b1006 0x88c279819b006e 0x12e4520403783ce)) (q (w 0x18ac2f781630c42 0x8c01b838b0c32 0x17bc0b18621025a 0xdc31586190716) (w 0x8c22a80650046 0x18cc31485f5073e 0x230201bc0230c32 0xa6c135835705fe))) (q (q (w 0x1940c8852e80cb 0xa6c13588c080cb 0x1960328036825b 0x1adc394897d0c95) (w 0x58c27c829682c7 0x19406f829b04ca 0x6ec1868a5881bf 0xca410a812c82c7)) (q (w 0x66c0f9819b064a 0xddc01b806501be 0xacc22f4037945a 0x13ca01bc023006e) (w 0xde01b830310e2 0x12dc25e88270cf9 0x8d442a40658566 0x159419082250c16)))) (q (q (q (w 0x9940e482c70aea 0x19450d829b053a 0x1af432880e50446 0x19632881590566) (w 0x1bdc03983a91071 0x19440ac8731097a 0x13cc01b806481bf 0x1bcc2d7860480cb)) (q (w 0xacc44384f90f9a 0x19427980370972 0x79e1e986fe825b 0x1cc1d484190f16) (w 0x12f432587230de6 0x18120f9c4f90566 0x894190823510aa 0xb1c0e485750aca))) (q (q (w 0xa6c0f6829d04ca 0x7cc35b87cd0e42 0x4b427982b3006e 0x192a096c06509f2) (w 0xdc27c812d02b2 0x904469403780ca 0xbf40ec8a6280cb 0x4b61928329103e)) (q (w 0xde516803706ed 0x13ca011c0230c61 0xde1bb803710c6 0x28aa0f9c777044d) (w 0x27ac39842278c92 0x974175425b8c16 0x261c192832905fe 0x45c0a7425d82fe)))))) (q (q (q (q (q (w 0xf4c0e9800511a2 0x9e63718419053a 0xdc12e82230972 0xadc0dd87ee856f) (w 0xdc12e829b04d6 0x18342d985f084bb 0xade0368a5d0bf2 0x255212ec25d06ed)) (q (w 0x200448542eb894e 0x193a190c1ed1222 0x291a1abc5f10766 0x88c12e803702fe) (w 0x9ac0b182788717 0xdc25e81638536 0xd4213cc38b0446 0xd5c21582e509f2))) (q (q (w 0x90419043578ea2 0xc862f8864d0c9e 0xb041cfc4f90e41 0xc8421582e506a2) (w 0x16c42d585350fa6 0x1ca2190c35708ba 0xd5e39b835189f2 0x1ae435d824105d5)) (q (w 0xd5c19086190bf2 0xa6c132816b04ba 0x1cca12ec2790716 0xdda032c60d00ca) (w 0x2614032425d84ba 0x1dc47d40658e66 0xbae4a7814c84f3 0x97401b8189112a)))) (q (q (q (w 0xc8646887ca84bb 0x5240a680470dc6 0x225444f438b830a 0x9741c58185029a) (w 0x1f2a12ec0370446 0xe2e01b817f128a 0x5fc215c0f70291 0xbfc45d832689e7)) (q (w 0xcfc1a1844d0012 0x21cc1e78405019a 0xac415982ad08aa 0x5340a480fb128a) (w 0x974279838b02fe 0x13e4382438b806e 0x9cc3e544f38dfe 0xac411181d3053e))) (q (q (w 0x1fe4320452f84ba 0x1be22fac6430c9a 0x236c39787070ff2 0x178c2d285b90bea) (w 0xcb453345f58b4e 0x176c2684619896e 0xec2fa83cf094a 0x1f541ad816b11de)) (q (w 0xc7c15984b908aa 0x97430c82b1096e 0xe1a268c34f0716 0x18be1e9810b0dae) (w 0x17c4327824112a9 0x128c25288db0c1e 0x1941a1800f03ee 0xadc1ce835f080a))))) (q (q (q (q (w 0x169c29a85910bc6 0xf3c26c85b10b4a 0x144c53088ef0076 0xd3c132816b097a) (w 0x192a0fbc4550faa 0x292c16184f905ca 0x19404b85b10a6a 0x130c044814f01c6)) (q (w 0x9941a7862f03ee 0x14bc26881d3053e 0xac415680370446 0x974159838b02d6) (w 0x176c44b85f480cb 0x9c1fa83cf0d66 0xd6c3ea81170076 0x115425b84b90c32))) (q (q (w 0x25e003800502d6 0xf4c34188671101 0x194427c864a83ef 0xadc4f284f2856f) (w 0x16941fa85990796 0x7dc08b803b004e 0x140b58455097a 0x13c2013c34f000e)) (q (w 0xee1e9891d1022 0x53c0b5c08f0985 0x9c196803b022e 0x1940028007012e) (w 0xacc01b8223063e 0x9e1c5825d0562 0xee00381d31255 0x21ca032c047022d)))) (q (q (q (w 0x45c3e5809787a6 0xec0a4814d008e 0xdc111838b004e 0xbaa013c25d0562) (w 0x88c01381890076 0xddc12e82b1006e 0x74e17f87c2804f 0x97601d889f0299)) (q (w 0x2021adc94505d5 0x1b437b4081896e 0x88c0f7438b8c16 0xe7638a892483df) (w 0x20c2251c17d0a4d 0x9a446243398672 0x10fe21f865484d3 0x39a268c1c1117d))) (q (q (w 0x11b423740e782aa 0xce61a1833888df 0x1f2a21fc4ed087d 0xb3c024826f02d6) (w 0xdda024c14f05a2 0x9e013805980b2 0x5ae30084230be1 0x238a168c2131079)) (q (w 0x90437e44d981d6 0x1aec35b86bd0bf2 0xbf405189808a4f 0x127624e832c8147) (w 0xc9c4a9820d03fd 0x2762297c2ef1366 0xf6c40445f5855a 0xd4c28d838f0092))))))) (q (q (q (q (q (q (w 0xbbc3d480a30922 0x1f2c35884c28093 0x1343bc810d020a 0x9c440d89b3059e) (w 0x6140c482ef0092 0x4840b584588093 0x38c16185770f02 0x1ac43e58089029e)) (q (w 0x240416a831b053a 0xf5c0d0826509ae 0x130c43f868307a6 0x5fc0a8832d0a4e) (w 0xdc02481850312 0x9c1bb822308aa 0x182c27c860482d7 0xbb61ba82ec871f))) (q (q (w 0xdd617787a91372 0x180438283450e05 0x25ec47743458dfe 0x27941a243db865e) (w 0x16ac2cc87d3056e 0x144c293845d0b4a 0xddc0fb83db0796 0x28c0b584bd06ea)) (q (w 0x54401384550446 0xdc0c2818902fe 0xbbc3d482ec8147 0x6ec12c84d082d7) (w 0xbbc3d482e902d6 0x2fc20c416b896e 0x24241c240bf8536 0x124405f82b10636)))) (q (q (q (w 0xa6c2678904817f 0x2fc15682fd1302 0x2fe0b584b91466 0x1fb20fbc4d9056d) (w 0x1acc0fb870114ba 0x135c0e4890105aa 0x115414d829d04ca 0xf4c1e5832d10fe)) (q (w 0x96423b890083ef 0xf4c0fb82b10636 0x2fc43f84b90d06 0x5fc0a88455065a) (w 0x5ac25b81850312 0x88c01380370146 0x8644a7886e8147 0xd4c2ab8325064e))) (q (q (w 0x225205fc5f505de 0x53412e889f0562 0x2fe0a680bf03ef 0x9762fa83750a5d) (w 0x53402388950641 0x77419342b78292 0x45c26b83030a32 0x21cc01283d3053e)) (q (w 0x534023894f0f96 0xec15b82b10292 0xac405f825d05d3 0x49c22740bf856e) (w 0x11d43d1891d0a32 0x96443f8477068e 0x1f140b589a503ee 0xac40a485f5017e))))) (q (q (q (q (w 0xdc01380a3056e 0x257a013c22308aa 0xb441098a3f0562 0xd4c3d4888d059e) (w 0x9cc4b0403785de 0x28e27184150826 0x27a205fc4a30cfd 0x56c2f841f78882)) (q (w 0x97641f861084b3 0xbb633781530ca5 0xc8633581530c9d 0x9621a2c2fb131d) (w 0xefa12cc25d02a6 0x129c4ae43758802 0x139c235852c870b 0xefe25382810476))) (q (q (w 0x2642200c5890159 0xbbc4d98327041a 0x3ac37f420d8bea 0xe141ce44418c96) (w 0x1cdc527889c870b 0xe142c344918e1e 0x8d4128824d05f6 0xd121c2c329064a)) (q (w 0xca41928251049a 0x9c44ce829a849b 0xc86190862c84a3 0xd1639182410c09) (w 0x1d4a267c27106ed 0x27ca244c48b0912 0x66438444d181ca 0xc940d9864b1336)))) (q (q (q (w 0x143416a82e305ca 0x1404247848d0a1e 0x13e438986df0d02 0x139448e452789ce) (w 0x109428786ff0a5b 0x1c22297c2e511b6 0x664314860512aa 0x24420c8c191032a)) (q (w 0x1626425858783da 0xc9416a82fb073a 0x1744297864b0322 0x13e435b85270992) (w 0xe72293c235094e 0xb942c3884b06ca 0xb542c44365846a 0x192c0c88325070a))) (q (q (w 0x17ac2f387d306ca 0x1adc19682350a4e 0xd9627c8721094e 0x247438484210dfd) (w 0x143c32584e50332 0xe16253852f0d2a 0x1adc0c687cd13e5 0x149c49187088a4f)) (q (w 0x1c22293c1510c96 0x6540cc860508a6 0x17a429a87810a4e 0x54416a83850bd6) (w 0x1c841b283290646 0xcb427c87290d6e 0x1c8a1b2c37700b2 0xd961b2838589f2)))))) (q (q (q (q (q (w 0xb0437f826511e1 0x14bc2f5853511d6 0x216c16342c185ca 0x142c48e86ff01e2) (w 0x141c36f868109ca 0x6a402085b50956 0x16e42ec84970932 0x123c2e385c90b32)) (q (w 0x89400e84270476 0x134c2b485350ed6 0x7b438986df0d02 0x7617184a709ce) (w 0x742df85d1077d 0x7634084d305c6 0x16e416284070931 0x1bfc2e885c70a6a))) (q (q (w 0x1394280891d0992 0x13e400e86950a1e 0x16da00ec1ed094e 0x8ec0d489e30aa2) (w 0x15a42dc87d3092e 0x742f585e10bce 0xe74253884b03da 0x13e439486b70e42)) (q (w 0x1641968293046a 0xab4150837709a6 0x1dfc491401d86ca 0x279c0d940f18a5e) (w 0x131c2738501091a 0x16ac2d387d30bc6 0x1d4409082450492 0x192c0c881950c0a)))) (q (q (q (w 0x1b7c340870901e2 0x3c60a884f90e26 0x21b4090c4c10de5 0xb042f586930a9a) (w 0x199c3e686050a5e 0x6640c6819f0c96 0x13e435b815101e2 0x130427840f1894e)) (q (w 0x13820c8c91d07a6 0x236413283cb13be 0x1bfc212823b8b66 0x1a4c29a85990322) (w 0x14bc16085eb0bc2 0xc9c4eb82ff0c96 0x1adc39084a701e2 0xcb400e84f90e52))) (q (q (w 0xac4156837700b2 0x26b200ec38506ca 0xb9446d850f0a5a 0x64438240f18ca2) (w 0x1c3c01184290d2e 0x1cdc0a8819902fe 0x263c0ef860b0566 0x1162011c2ad0562)) (q (w 0x19b2122c151149e 0x914387818d09a2 0x1af439b865105ca 0xa5e14b870e848b) (w 0x1c1431881670185 0x7ac30581cb135a 0x122c13d88f31446 0xc3416282c304aa))))) (q (q (q (q (w 0x85407283c90992 0xc94194866d046a 0x134c1498245056e 0x150432882e50e36) (w 0x179c3e985eb0a6a 0x129c07885e90f02 0x1cdc35e87310e5a 0x194417284908187)) (q (w 0x1bda122c1510e6e 0xf2443682558982 0x67c336860b01ca 0x129c0a88245031a) (w 0x194417287310e5a 0xa02122c6bd0e6e 0x264c264884b08f2 0x52213dc4a7046a))) (q (q (w 0x1cdc2f68a4d01c6 0x1c12160c6510d7a 0x1a5c0c889ad0476 0x166406182450582) (w 0x17ac2f0854d0a6a 0x129c35e865101e2 0x30e39b87310e5a 0x1cdc2538235118d)) (q (w 0x1c12078c7310c16 0x143c21084e5123a 0x114a11dc4a70d2a 0xb5411d85e90f02) (w 0x1c3c30580f10646 0x1cdc0a88199032a 0x27f414040f18e62 0x212c2c385bf0ba2)))) (q (q (q (w 0xca412682d5046a 0x129c35e80f1064a 0xcda078c7370e62 0xd84286840b07c2) (w 0x12540d9842101de 0x92423c82e10e0a 0x2114263823b0322 0x1f4c2f1869704b6)) (q (w 0x9c1d985990b72 0x19b42d285ab0b4e 0x6640bf80230e1e 0x129c38d86e70d16) (w 0x80c39b87310e5a 0xac44c781df0c16 0x1df43364023855a 0x9ea0c8c06700d2))) (q (q (w 0x158c3a585bb0b8e 0x9c38781910ed6 0xc9c11a89931096 0xbfc0ef860b0046) (w 0x3c415682b1131e 0x1c9c35e872d0186 0xddc00e87370e62 0xa6200ec059065a)) (q (w 0x151c2a487930aca 0x1cc0cf8141068a 0x1f34379870905ca 0x54427c89750c96) (w 0x58c0138617037e 0xddc25f84bd1096 0x8e1a8801d00b2 0x14a061c3ad0869)))))))) (q (q (q (q (q (q (q (w 0x14ec265809d094a 0xeb40f485490fa6 0x18141a281f30282 0x67c4ba87cd122a) (w 0x275c3798709031a 0x54418f831b09f2 0xb0c34688d881e3 0x2b20b1c5710b32)) (q (w 0x181440782570722 0x1c541d383ad08c6 0x10041e0880e815b 0x8d41a283270436) (w 0x1bcc38a80ad099a 0x17844ef8162815b 0x110437f84250a22 0x203a0d9c64b05ca))) (q (q (w 0x2b211dc3d306d2 0x139428081630b8e 0x110437f81b3084a 0x275c17283fb0476) (w 0x289427c87150c96 0xacc15680f1037e 0x98401184bd0562 0xddc25f884b004e)) (q (w 0x16ca011c059003a 0x8c1c240ad84ca 0x664512402386a2 0x275a0d9c02701e3) (w 0xc9417d84f912e6 0x212c0d9881f0652 0x3341c6880e8367 0xe320dfc199128a)))) (q (q (q (w 0x7dc4078445016e 0x275c17f8327042e 0xab413084f90e2a 0x28940cc82b10566) (w 0x212c01380230366 0x8e00e8377097e 0x67c33688290c15 0x8a205bc151031a)) (q (w 0xeb42b287c10906 0x182c2a480e50482 0x67c05b866d122a 0x2de37b8151031a) (w 0x6ce0a4886b022d 0x2b434442458076 0x54c4fc85470f26 0x1c1407582450cda))) (q (q (w 0xac411d8631135a 0xb9405b86170566 0x1cc4374871d0ca2 0x1bdc39b86bd0e4e) (w 0x212c013870f097a 0x16400e8377097e 0x25cc4c740ad8046 0xc94194881f05f6)) (q (w 0x916013870f0332 0x56c4e0823b0e09 0x85c0fb81bf0cda 0x77c193860b046a) (w 0xac4031863105fe 0x66412282ad0566 0x1bdc013870f015a 0xddc25f84bd1096))))) (q (q (q (q (w 0x1ba439887270d7a 0x16400e80230e3a 0x8e2128688803b 0x7ca02cc0e50585) (w 0xab4474406380d2 0x212c0138a2480d3 0x17b43ca8814815b 0x192c3e686050dfe)) (q (w 0x13e439487210d6e 0x6340a88975037f 0x17f42c541df833e 0x77c10bc3d30146) (w 0x12dc19680ad031a 0xddc00e80811096 0x3c6425802701e2 0x3942bb819112f1))) (q (q (w 0x1944095866d0c16 0x1c3c0cc818d033e 0x12dc0a880f10d7a 0x74040884b004e) (w 0x186403240f186ee 0xadc0a4814d0076 0x25d412c81be8077 0x11cc10e87de80cb)) (q (w 0x21f412f83c70652 0xfec1fe80650257 0xec10b884b015a 0x12dc19680f10f12) (w 0x1961bb801d0102 0x26b41fd812b015d 0x19439b870f0cda 0xcb4149803b042e)))) (q (q (q (w 0x2044258027096e 0x74078878906ee 0x19627c89d68077 0x74c0348081931e) (w 0x7407887890076 0x156c00081a28077 0x60d385290396 0x4235846d092d)) (q (w 0x8ac103827f03aa 0x7b43b5885d058a 0x1e4c2dd856500d3 0x2b607785470a92) (w 0xea057c2b113f5 0x12200ec01d0976 0xccc106805d031a 0xcb40ff882f0376))) (q (q (w 0x16c167804d097a 0xbbc1bb82711366 0xee00e816b003a 0xbbc4dd822d0f9d) (w 0x268c4da832e8093 0xd4c01b82d1139e 0x1244af89810562 0x12fc17787a90982)) (q (w 0x264201bc01d0076 0x221411781f110b2 0x12fc13889b3065a 0xbbc01d84bb006e) (w 0x10c40514037803a 0x3940c881f28077 0x212c50d86510c16 0x18140f680628093)))))) (q (q (q (q (q (w 0x12427c87210f9a 0x6340cf8a2d069e 0xc8c11a8a270332 0x54401b884b004e) (w 0x68426b890080b7 0x6340bf868307a6 0x217202ec32d10fe 0x70c46b406384ca)) (q (w 0x136c49c851b0666 0xee1e9803a81e3 0xe8c259805f0729 0x119c1dc86db0f96) (w 0x1ecc1fd881107ea 0x11dc13984d70132 0x182c120804880bf 0x1bfa095c84b0e62))) (q (q (w 0x1c84302834511aa 0x28b41a7812b09f2 0x289c0cc819f0076 0x130c02d82b300ba) (w 0xdc4258027065a 0x16e0a8801d06ee 0x98a02ec027144d 0x5ae191865912e6)) (q (w 0x13e439880b70ca1 0x135c20c40b78332 0xa6c02e819f02d6 0x212c02d84bd003a) (w 0x634513416b86ee 0x11d404c84dc8323 0x68632c8519134a 0x68e21886070075)))) (q (q (q (w 0x14ec04e81e900a5 0x15241d689db095a 0x18141a286ff13ae 0x2dc4e487230de6) (w 0x24540d18a2d069e 0x6445138199033e 0x5ac15682b1063e 0x212c013805b097a)) (q (w 0x54400e8377006e 0x16e013819080a7 0x1c8430283450279 0xd3c09589c709f2) (w 0x289c0cf803b145a 0x544013832d00b6 0x1b421a405b9096 0x1bbc301898b0e7e))) (q (q (w 0x6340c4870d0e12 0x127c01d409d804e 0x8a2095c3d30862 0x159404f8917005a) (w 0x15241d687d30a76 0x1bcc302834513ae 0xd3c05b89c90e46 0x67c48a812b145a)) (q (w 0x16c25e809d144e 0xbf4180831d0636 0x54402982d50606 0xddc01b884b004e) (w 0x194096402d803a 0xa6c14e881f03b2 0x74029c5f50652 0xfec36d846280b7))))) (q (q (q (q (w 0x17c27183330772 0x292202fc87f08ee 0x3c404ec30100ca 0x16c1588a2700be) (w 0x212c013832d0986 0x7401685f506ee 0x18d40b385f280b7 0x14a02fc25904ba)) (q (w 0xf12029c01d005a 0x118c45581dd038e 0x24a204fc4470a3a 0x95c313822702a6) (w 0x245c37b405f80be 0x13e423e87310c16 0x23641e58808816f 0x8a405b864b0dfe))) (q (q (w 0x110c3de87d30aca 0x14742a385490836 0x8d448a81dd0282 0x19205bca2d138e) (w 0xd3c05b84d504ae 0x289c04f812b00be 0xc9c0d0847709da 0x16c25e85f5004e)) (q (w 0x14c15882e90566 0xdc4258377005a 0x14c158809d003a 0x9e00e802d0bea) (w 0x17ca016c4d90dfd 0x14e33686630dfa 0x192c1e583d30059 0xb60a8817f0d06)))) (q (q (q (w 0xf0c37f83d30d05 0x38c1c386fe80b7 0x1814035886d0eca 0x28b402d864b032a) (w 0x275c4b882b3005a 0x16942a68599015e 0x1bcc1d4845d0b62 0x21fc4fa87150e42)) (q (w 0x5441bb84c1065a 0xd3c00e8027097e 0x1364382402d806e 0x1a0c32883cb07a6) (w 0x16e0a8817f030a 0x182c1e9819b0d05 0x3941e185af0e0a 0x38c1c3870480bf))) (q (q (w 0x182c035886d0eca 0x19b402f8651032a 0x16942a6859900b6 0x1bdc1d4845d0b62) (w 0xb427c871d0e5a 0xddc260832d10fe 0x7401384bf02a2 0xb65138037069e)) (q (w 0xb402dc3850e61 0x1a6c4b68080805b 0x9c016805f8bea 0x1e3c4b1402d803a) (w 0x3ac211895b00cb 0x1bfc07386f2813b 0x1c84333864b0c0a 0x1c1407386f6813f))))))) (q (q (q (q (q (q (w 0x1cb433686510c16 0xec260809f09f2 0x12fc196803706ee 0x6640c6801d004e) (w 0x258a016c02d033e 0xb402f409f81d6 0x9e02d801d004e 0x1bfa016c05d1095)) (q (w 0x11ba02ec72100d2 0x8dc11c82df0702 0x1241e487f912c6 0x194430587050dee) (w 0x17427c868b0e5a 0x1e4c3de85bb0aca 0x27244e385470a92 0x12e448a834f145a))) (q (q (w 0x67c1bb84d30076 0xa4c0a8818d0332 0x12dc19684c50a12 0xdc4258027003a) (w 0x1f14040402d805a 0x7401687890bea 0x7601384bb004e 0x9e03980ad13f1)) (q (w 0x9cc26f83ed0d05 0x4bc32d402d87ae 0x5d42fd4037823a 0x24bc0bc89488077) (w 0x226c11788368093 0x11a44a0899d0d6a 0x1ad202ec26104e2 0x9c4424832d04d2)))) (q (q (q (w 0x1214495405f8212 0x9bc3cd4069912a 0x9c402e879a8103 0x1e0439c405d86ee) (w 0x21e425e85830de6 0x18a401e82dd0e42 0x1c4c39486c90e46 0x741a784f90dbe)) (q (w 0x1f2a056c05d1096 0x54401b806910d6 0x2472056c01d015a 0x15fc37f85e30a46) (w 0xb7446e88790842 0x1c8c3148721094e 0xd3c27c87290d92 0x7405684bf065a))) (q (q (w 0x532056c05d06ee 0x5442ab81510092 0x20e04181828093 0x106c1e9874111dd) (w 0x22b439085030dfe 0x1c4c394803d05ba 0x8fc1a784f90dbe 0x1572057c01d0616)) (q (w 0x181433380690946 0x5e40b284f90c96 0xc2c057815102e2 0x1741bb884b003a) (w 0x1bfc1e985d680d3 0xb7427c85030842 0x20c33340af869e 0x59427c80b78c0a))))) (q (q (q (q (w 0x2bc1a840e782f2 0xddc034830b01ce 0xe1400e80ad00ba 0x1a61d4839a80bb) (w 0x270c0e689371135 0xbcc17b8111008e 0x9c40fc89b305a6 0x18f407e8a38815b)) (q (w 0x2be499865b02b2 0xdda073c01d0615 0x28442e040f18eaa 0x18d2096c1c90257) (w 0x15ba09ec1090202 0x17020acc10501f2 0x1bfc15587450e7a 0xd3c27c8a2d0c52))) (q (q (w 0x17ec243843482d7 0x5d603386c90f5a 0x28120bfc5850b81 0x13e4314845d0556) (w 0x17442c2812a8307 0x1e1a095c84b0e76 0x1adc37f864b0846 0x7240c1817b0256)) (q (w 0x5d43b7874b0452 0x4ae2fb80671096 0x1cec36487c9062d 0x16c42d585850fa6) (w 0x243c20b841b08b6 0x12c2fb85130256 0x5240a780770112 0x28c2095c00d003a)))) (q (q (q (w 0x117422c84e90762 0x1d341d7817581a2 0x34c2e085830f02 0x18a433386ff0556) (w 0x13e434086df0e26 0x5ae01c884b02d6 0x78c01984490269 0x63c02b8033814e)) (q (w 0x441d3875100f6 0x14140bf41838e2a 0x8fc22e85ad0b62 0xea40c186f282ff) (w 0x8fc470864b02fe 0x13e435b86ff1096 0x4ac00e830b02d6 0x1e5a0c1c05d01e2))) (q (q (w 0x61620d843d0f92 0xd7c1b8836d0de5 0x199c11f8185082e 0x4ac0c1830b09f2) (w 0x3c4425805d003a 0x112406583488257 0x1ec01983bb076e 0x25d2019c0570022)) (q (w 0xc2c03dc1650292 0x186a0c1c1510197 0x60c095403b8076 0x9cc449412b803a) (w 0x62622a809b005a 0x1bfc0c488e10c95 0xdda0c4c6b7047e 0x8fc0c2841507b2)))))) (q (q (q (q (w 0x17427c855d0312 0x212c073812b01e2 0x4ac0a8807a8257 0x5440a6407b81ce) (w 0x28d432d40e7808e 0xd2410c80a08257 0x2ac05381e30892 0x1bcc0c783a5069a)) (q (w 0xfe41d383a90ea2 0x192c07b816b02fe 0x4411f86ff11c2 0x1c540238043009e) (w 0x1ec18584f90d6e 0x3c402e884b003a 0x104c1e9809a8143 0x13c11f80a1030a))) (q (q (w 0x3c403d830b09f2 0x28602e884b003a 0x1ec27c88f50ab9 0x41c3e540a18142) (w 0x5440a68a2c82d7 0x7418580a102ca 0x192a0c2c07b008e 0x5c427c855d01ea)) (q (w 0x2840b28185145a 0x1ee00e807b0616 0xe12019c18f0065 0x2863d8807b80f6) (w 0x7e407ac4cf05a5 0x62629c87a6830b 0x3541ee80d70d05 0xc2cb853d079a)))) (q (q (q (w 0x1d9400d80b309d2 0x16c41e5854d0e8a 0x3bc22a84591086 0x163415282428167) (w 0x1d3c2a283b10afa 0x13ac28340d7827e 0x16142ec848d054a 0x16c42d485d30f4e)) (q (w 0x34406981750a42 0x34e07782ab01ae 0x29c007c031001d 0x1e402b818f026a) (w 0x4fc3a78143074e 0x275c0c781348063 0xa7446981cd0c0a 0x13e418c82a10a0a))) (q (q (w 0x292053c09b1446 0x15c0c78135001e 0x1c5411a824b0c0a 0xec40c48074801f) (w 0x1e0422e84530752 0x6c00780a70b06 0x1b7c01c822300ce 0x26c51184f90e26)) (w 0xeb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(7,2821343746007828878052275335735539907124797489),(9,1026919682631073939),(11,657604719695413264),(14,1581239),(17,1032515441575152628214060523546),(19,18943669410329915909079727572120764447),(22,1094497867035508883),(24,1551065097506326404978825243419563146199517456022819258390),(25,344405636788765227344826736616204842180747),(26,92369178402950),(27,864778000075071521),(29,7084234350619175419937),(30,20771479611373918284407259527203119136),(34,911224818389405779267588325390),(36,7084391993652724637729),(41,554644895482896397621522595870),(44,11584825526706189361181),(45,1966192),(46,9298239977674490454113),(47,9298253490675684466827),(49,94907281256061970101428255),(50,13023883251782714515482),(52,100949475383920686996774982),(58,104089212071538263527683826971596428316112119508007050369359339535),(61,8855261409778898772065),(64,842273747310370950),(65,96217938993297),(75,133605360787591),(76,1026919683100868776),(77,1982585),(78,279806791223248854758038175773),(79,104576031414278396255363101),(80,594266533079988147443626614881),(81,4929185149084113603470514470502556),(83,239475540708266516631887618717423345515385440491143200),(86,5132051337498636936644635561001099),(87,58035339121917383789772833),(89,155184878071603840016814380517823795683338),(91,788214054274711568),(95,67705712670180088998838368),(97,34155991790794801254899726),(101,7084270384915363405857),(105,51016718210339774022825117171093336245072833996140962658530828298),(111,594282249004809527697726496794),(115,87421577420833),(116,711647911263723535),(120,102816619544710),(121,16241918016),(122,102816619511962),(135,8080601748622762098766),(137,837756402579759239),(140,1876089),(142,864774697848676383),(143,710651031360953757292124667930),(144,11744886862),(149,7084261378814009409569),(150,96720817586443806847590432),(151,711652310518341665),(152,41875144472763757057525538908229812372),(158,842258351797813276),(161,1292665044115136544),(165,788217906391654539),(172,6899798441129537486876),(177,8377239354492949303023205873852442),(181,8080498150438169821318),(191,36574175444396339576037408),(193,864775798971441185),(194,842273747377537163),(206,8412728728487013326993),(210,747805852612901954708832616486),(212,194621209362531),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,8043618173639657226386),(218,873791246241448070),(219,873793445264703622),(220,873797843311214726),(226,1139536612692541596),(229,282280554095039643588122443794),(240,8855301948225745174700),(242,936862535503716487),(243,133604823580762),(247,1080969473349263407),(249,14508844018487257410519054),(251,8301994203254759858316),(254,1058448728715903115),(255,1053937981860438154),(256,1053944578930204810),(261,1445673074652561422),(267,623995230382287959173497077916),(285,8966176091094701007042),(291,282280554205729115229634494482),(296,1135040711928275127),(298,11745034318),(304,16913424579),(307,11289920813158069854226),(315,8966135553747634798738),(316,986376289995858059),(323,134704335896755),(328,1094498966950027442),(331,623989486508621500718818525215),(338,11806208973589042167833),(347,101167351988383),(360,1067478468093370536),(373,824246703410528401),(374,9297870667660967288857),(389,12885893184),(400,8855148809893817745441),(406,1917155),(407,14094549135),(412,15101141145),(414,37783211917454912755327005),(423,1523770),(424,16912449657),(427,2064508),(429,824246703410618513),(435,8412728727938130337986),(441,9298217435486158069853),(442,72846193360509894789431449),(443,242),(444,8634067138824709456076),(445,1053962173263995018),(449,13023838208638473871374),(450,16107118704),(451,133605965389978),(453,927820696128970767),(454,8301958174457740894356),(455,1179664),(463,15704465514),(476,8412728724089973891266),(482,8412728724089973784721),(486,1522279351851835410),(488,1094498968963555482),(493,8043726285321293521052),(497,12215058456),(498,14295883911),(500,133605831123122),(516,3579082731498653696032),(520,111527207249060129654824974),(524,115462546849975),(533,87971601817739),(534,8412728729038447247554),(535,1026944424931451074),(537,68917073739262014017216666),(538,279805884750195533073965260814),(539,8412710713539151020189),(543,76473524289237686672859340),(544,981870487519322139),(548,9335079443521531822237),(552,1135030266232520860),(559,1245208),(564,1859759),(578,101716503879814),(580,18777475348516194467834805788690710562),(590,1941731),(593,87421711687819),(596,2515288693821595256373964144181282),(602,626471413208890032881357258924),(615,12550856883),(620,3579078222949680152605),(633,1785946),(634,138554908508340),(641,37783396411922745173442592),(649,1080977169931051089),(650,16443482301),(658,14647012050793696149510),(661,1026919682631073959),(664,309519165923712737481087778833),(665,3514655),(666,3547451),(671,3514653),(673,3187043),(674,3383583),(677,932347937941610635),(678,3547423),(679,1094477526070321287),(681,19647258443765338347929626),(682,1099011913835569335),(683,102815075917971),(684,711649014735487006),(686,80273610948710),(688,1445681871819456526),(690,3481903),(691,24181431311148993462222862),(692,3547439),(693,1080962878159519856),(695,702641815480746012),(696,3383611),(697,648574427944591439),(700,113810192195719),(701,80273610948728),(706,3547457),(709,1135040711928479954),(711,105565532823704),(712,3383631),(713,3481935),(714,24181431293134594952708110),(716,3383643),(717,1292583126337929242),(719,3514715),(721,16443400371),(727,436892596644823057),(732,3383659),(733,3416427),(734,264948790484262715057731133471),(736,11806425149669892284448),(737,13577348635934797013040),(738,11678310537),(741,76472970792326687528386754),(742,100617260490887),(743,1099011914909311159),(746,27808651491857247890653210),(747,14094295174),(749,123159531102360),(750,11806208973589243494429),(751,1053937981860438171),(754,116010759078035),(763,864786795631353905),(772,80273610948729),(778,684627416971264024),(787,810742502202212376),(791,133605360918667),(795,34155069322960886986653713),(796,12215091228),(799,23879015370781403396653070),(811,12215107614),(824,819735405792378934),(826,864771402066083904),(827,4612172457219889520669),(829,927821796849270862),(831,1008886590141939808),(833,123159531110552),(835,123708816728209),(836,1032515441575152628765896966170),(840,105558351282222),(842,14020088508102268911676),(844,12886392896),(846,13825917006),(848,15033876576),(852,16912924796),(855,579421832517504857890245132423),(858,1135040711928217778),(871,1572928),(875,16309330130),(876,3121499),(877,9335079445721964413122),(878,981886983818403975),(881,133603012305043),(882,12281389107),(911,133606032556210),(924,1585329197751590944),(926,2629919),(928,1058466873409683663),(929,1292568831210160160),(931,1292568830941724704),(932,125358017364121),(933,3383599),(936,1080943082252017745),(938,1094477526070575238),(939,12282380345),(940,133605428519114),(941,8412670175645416308881),(942,133605830647955),(944,225322920576877649162462814222),(945,8855139778499468304443),(946,10551947470165694996494),(947,1491065),(948,182),(949,11142315338119512449038),(950,1008911880251637793),(952,123705729622158),(953,14630723674),(954,1053944579265749130),(957,1445688469694529562),(960,3514721),(961,2892097),(962,309514329630133965006056054801),(963,29319845686888028321480733),(966,3121473),(968,1418683915904303130),(969,3416379),(970,2580767),(971,3579082717203525926944),(972,1445681871819423758),(973,100617260744838),(974,878304192523108507),(975,14765744323),(976,1414228693312036890),(978,37783101309053013278023709),(979,14315123807345938333762),(980,16980418748),(981,1589797059895312398),(983,873798942822842502),(984,96217939001483),(985,195),(986,19647258394225192422604814),(987,120407261962387),(990,3416411),(995,1134992872366907451),(996,837755299443515453),(997,100615112966278),(998,837756402579324955),(1000,102816686727315),(1001,3481969),(1002,1135030266030686301),(1003,11806208971939372072977),(1004,87421711761561),(1006,37783211921949166198521888),(1008,102816753819802),(1009,11142315338119445266446),(1010,23878683284360327426474001),(1011,8265127720761850642528),(1012,1418669620776534048),(1016,837765196256469035),(1018,125358017028243),(1019,3481963),(1021,14698438810),(1022,87971601719431),(1023,133605361270938),(1026,7084252354570109820987),(1027,14094229639),(1028,125359158345932),(1030,1103507266723184834),(1031,125359426732226),(1032,14094557319),(1033,12281339943),(1035,123705729687694),(1036,720663361889640587),(1037,133603213631654),(1038,1094477526070542490),(1040,123709823721632),(1042,1013397337668722827),(1045,1720521),(1046,8154384215269987958920),(1047,1094498968359362743),(1050,4169401060405050687502),(1051,134702725243050),(1054,1026919682631098536),(1056,190771777732640),(1057,3579082731498653351962),(1059,3579028681705518579744),(1061,1425454),(1063,228704928890912),(1064,100616656593031),(1065,113810125045899),(1067,34155991687204313848217632),(1070,94904624852840169098043423),(1071,12765561280205473407007),(1072,131957100494895),(1074,8265123242997524987979),(1078,10551893412126692425745),(1081,14094033031),(1082,3579082717203458818077),(1083,12766097217358431739983),(1085,1558361475721682970),(1087,139104530219221),(1090,1139544311555596466),(1092,4612208489316651335712),(1093,29319845596812736635076634),(1095,1135041810500346034),(1096,138554908508349),(1100,8892357587952868016288),(1105,11806479192865622130720),(1106,11806479192865622065184),(1108,1139540462862180509),(1111,1094498968963268755),(1112,133603213639863),(1113,176478126473248),(1114,1139544862049927341),(1115,1720391),(1116,130306826453197),(1118,1094478076094898330),(1124,8265136760399987286172),(1125,8966176086144348250251),(1126,1094477525197996179),(1127,133605830336563),(1130,264946673646399610962649014289),(1131,1139536065151606978),(1134,4464548965583463874585),(1135,37781330205425513064038426),(1136,3579078213603831447581),(1138,6899902026121131114550),(1139,1094478076094660755),(1143,14094549126),(1144,133605831172274),(1145,133605831172277),(1146,824254399723495558),(1148,11806208973588706598929),(1150,1914088672081821738),(1151,1094475326443118726),(1153,1950085030084952102),(1155,1974499),(1161,1139531665762648237),(1162,927828394320977935),(1164,8264843975289668640829),(1165,125358017028231),(1166,134156727894235),(1167,102815075917981),(1171,96218006151303),(1174,1135040711928258738),(1176,101715497132174),(1177,7084391984856363483200),(1178,102816753819818),(1179,833262149740863630),(1181,8264857502583775559738),(1182,56524108186543937176166553),(1183,833262149002535047),(1186,87971601817747),(1187,133604488405126),(1189,96217939001479),(1190,100617260753031),(1191,824246152782291087),(1192,15034065048),(1195,1139513522210095274),(1197,12987016787981905813536),(1198,13577348635934797389872),(1200,7490215850328657715346),(1201,12765628834750780792858),(1202,1139544860908757149),(1203,1135040711928242354),(1204,133605830836371),(1205,7305734908138730094727),(1207,9298212923638247186507),(1211,626468994619191868047584755868),(1217,7084252339176946802713),(1220,7158165463547801387146),(1222,123706803478673),(1223,98967590600824),(1227,12765628834200420999194),(1228,13355924648408021327914),(1230,9298253512116429856951),(1231,1139543211641364653),(1232,1026944424931246237),(1234,124806650757288),(1235,8412557571359201657000),(1237,8412526040113757872262),(1239,1012654900665982928595003260938),(1241,1094478076094898346),(1246,1139513522210095258),(1247,19647258430254539801411598),(1248,2292167328366708793777896890294289),(1252,86446239585456102966550542),(1253,38884340828257813667862648739894386702),(1256,80273610948663),(1257,1974318),(1258,711654509138894875),(1262,8966176069101918019757),(1264,11806425149670160719904),(1270,7600923328665922953231),(1272,8458542304514273450104986184146975),(1274,1139544311555612853),(1275,13577348638134156230704),(1276,86441553765684210439553055),(1279,11142306355109513519118),(1281,9298140877039728304144),(1283,279803768724178326555694850080),(1284,14631223386),(1285,981871590655615111),(1286,8043708243427744768027),(1287,8633940952812857188395),(1289,12281389095),(1290,8707655931444491026493),(1291,6789217058629136621704),(1292,264946673867810079443064709137),(1293,1053944579064004651),(1295,9335147005211651268781),(1296,37783396411922195417628704),(1297,133602945179801),(1298,15033376864),(1299,1835104),(1300,702640713217089569),(1302,1294366),(1303,7600761173241754034209),(1307,7084252339178893434944),(1310,1026919682966642856),(1328,1687630),(1333,138554774405330),(1338,100617260417071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f403c800f014d 0x1d43b285450286 0x34c3148a230062 0x107c211841d0c96) (w 0x1bfc07780b30836 0x26c01c85090526 0x1c4c36f868109ee 0xe1a007c4f90e2a)) (q (w 0x28b400780318e2a 0xc2c04d834f09f2 0x1740508185003a 0x2dc314400f80f6) (w 0x2384211824b11ba 0x13e432587c90dfe 0x42c00e830b069e 0x17609d810901ee))) (q (q (w 0x48203ac3a90241 0xfd41e5840f0732 0x141426640a18696 0x28403440a78632) (w 0x175c379872103ce 0x16640a084c1097e 0x16c42d2854d0b22 0x1d4071845d0136)) (q (w 0x1ec02e84f90cce 0x36c060400f801e 0x9cc1eb86e3005a 0x13e42ae84550136) (w 0x28dc362405d801e 0x182405e85d680d3 0x3e02e800f00f6 0x4ac0b881650c69)))) (q (q (q (w 0x1d621e841480bb 0x13e436481650ccd 0x54400e80ca8137 0x39c04d40a1801e) (w 0x251404983da816f 0x1f2c0b5814d017a 0x28405b81510092 0x12600e807b001e)) (q (w 0x3f403dc1650ab1 0x19d2049c05d015e 0x12404d407b80f6 0x1261c2800f003a) (w 0x256c050c4bd0ded 0x160c396878106e6 0x1b9c39b88a5007a 0xb1201ec23f0e36))) (q (q (w 0x1bdc2b884bd1436 0x1e1c18b83a90afa 0x8fc16d842301d6 0x165205bc6bd0d2e) (w 0x10d4065c47b08fa 0x2241d986f701a7 0x128c0a7860b00ce 0x22600e86d1047e)) (q (w 0x103424089030b41 0xeec1d2835f0b7a 0x4dc20d8449069a 0x19c02b8033019a) (w 0x27d446a87610c16 0xcb43968a1b10fe 0x8fc39386e90e3a 0x3436887310d2e))))) (q (q (q (q (w 0x12f435e80ef06ee 0x2dc32880890cda 0x7436886bd007a 0xce39887270d2e) (w 0x15243e985930089 0xf61d489f900e6 0x15c416182650f35 0xcc16a83170afa)) (q (w 0x19b4077803d0dee 0x1a5c35e823f0112 0x1c1405b86510e4e 0x1cc400e86d101e2) (w 0x1c741bb83870092 0x23fc1bb40338092 0xce02480330af6 0x734009403d830a))) (q (q (w 0x233440d87e103e2 0xf42bd83770fa2 0x4e01980490e3a 0x1af4373868b0165) (w 0xe401ec66d0e0a 0xb6416b8488808b 0x2263e98317099a 0x11742d885ab0b0a)) (q (w 0x486260803281af 0x16942cc887b11dd 0x7ec396412b92b6 0x103c1af836300a2) (w 0x166447780570796 0x11742d785a50c16 0x2242a440518dee 0x14202bc5450afa)))) (q (q (q (w 0x4ac21186510752 0x19b409086f701de 0x4c35e80330f62 0x14602487050e62) (w 0x1d94305824b00ad 0x1074028806700f2 0xea4077812b083e 0x1a2c38281210dee)) (q (w 0x1c9c398871b0dce 0x4c35e801d0da2 0x12401987b10cda 0x12438e8377070e) (w 0x14613988ae8027 0x73414580db0575 0xf5c371829f0182 0x15ec1bb808984e6))) (q (q (w 0x12400e80330026 0x1a5c2c289e08027 0x1ad420580ad0b42 0x173c41788370796) (w 0x26cc16a82710e3a 0x12f409586f68067 0x108c1bb8033065a 0x40408886510e0a)) (q (w 0x1cc400e86d10212 0x4c02680e30092 0x2dc04e82548067 0x7436880f70ca2) (w 0x13f4396803d0d7a 0x1cc400987270e0a 0xa4c02480330072 0x194425f80b6807b)))))) (q (q (q (q (q (w 0x74368873101ee 0x1c9c27e803d008a 0x1c1414980130066 0x4b4112403d8092) (w 0x15d42b885650afa 0x8fc3cd826510ba 0x19b435e86971436 0x1cb4211865101ee)) (q (w 0x4c0198705007a 0x124398801d0da2 0x1b9c34580d6808b 0x2761d486bd0e36) (w 0x2ac054818f0069 0x884259834906b2 0x8cc0e6898f060e 0x18dc305809d046a))) (q (q (w 0x11426086f706c6 0xcb439689f510fe 0x38c39386e90e3a 0xcc02680470086) (w 0x1074398801d0da2 0x194407b866d083e 0x1cdc1bb80130846 0x124382803d0842)) (q (w 0xea402b89f8806b 0x1a2c11f84bd0dee 0x1c1435e871b0dce 0x12fc34b40438cda) (w 0x3dc01a8043008b 0x1074211841f0ca2 0xcc3938705007a 0x1cc400e86d10026)))) (q (q (q (w 0x8fc3f440358092 0x99420d888a807b 0xddc1e988f10146 0x1af432882db065a) (w 0x112021c01d0da2 0x40c336804301be 0x12401980350216 0x15ea019c01301c6)) (q (w 0x4c024803311ea 0xddc23484e2806b 0x15ec05e80bb006a 0x4e02480130066) (w 0x19b44a284a30af5 0x5e40b286510c16 0x1b44009815102e2 0x1d52009c01d0092))) (q (q (w 0xddc13882d303f2 0x12ec04087ca8067 0x140a019c0330026 0x10e210803585ba) (w 0x18141d5823d0acd 0x192c0a784a300ce 0xd8c01384d90cce 0x12e447786f30796)) (q (w 0x1b2426980130526 0x13e439081ed003a 0xddc019884b069e 0x4c25b80130976) (w 0x9cc2f284e28067 0xddc19680330f96 0x1f2a022c013096e 0xcc02283770112))))) (q (q (q (q (w 0x1ca2019c773003a 0xd627c86c9006a 0x13e40184045869e 0x1e6a018c03306ee) (w 0x42c0b540338976 0x4c13880328093 0xf2c3c8403386ee 0x1bcc47782c706c6)) (q (w 0x7b43cd84b904ca 0x4c1a784f90e42 0x1dcc425803101c6 0xce00984bb0066) (w 0x104c10b84391011 0x1b5c0d7804f0206 0xf4c4788049105e 0xcb4019875d0f66))) (q (q (w 0x4a018c03106ee 0x17ba018c031096e 0x197a019c17902ee 0x522024c66912c6) (w 0x5c40ac404f82a2 0x1f2a02bc0af0212 0x24a040c0e711ea 0xc2044c05d0202)) (q (w 0xc2049c01d0306 0x24c040801d0136 0x5c42b740318062 0x18f40b785fa8103) (w 0x12ec01840939452 0x1e4c4f840318026 0x28e1af863e813b 0x15dc18a86e50585)))) (q (q (q (w 0x6040a640a98b06 0x2be08588528157 0x1e6205bc27312d1 0xd9a06bc5c1047e) (w 0x10fc1dc40df8662 0xd22073c3bd076a 0x4861fd871d0dd2 0x4ae1e986d7101d)) (q (w 0x17ba096c3ad0a61 0x5cc2f8413582da 0x4d4307413782d2 0x50e0b98016826b) (w 0x209205cc0b90199 0x23c0a740cd8212 0x4d609b813482b3 0x5ae1b181ed0acd))) (q (q (w 0x19a431a87a50cd5 0x17c20b7c6610cbe 0x18820bac16102ae 0xc84315861f0f4a) (w 0x1cb20c1c16f02a6 0x3bc205418589f6 0x6160c286a48313 0x1bbc36181790bfd)) (q (w 0x18040bc86c4831b 0x6562cf80a88323 0x6661b189d50ba9 0x18f430d81530cb5) (w 0x66e0ae860e82a7 0x17520b7c18302de 0x1aa20c1c0eb05ca 0x5dc34c419f803a))))))) (q (q (q (q (q (q (w 0x57436041a187c6 0x69e27d86708347 0x58a0ddc39f0e59 0x228c3ee857d09ca) (w 0x7b40cc416385ca 0x27e4132811e8333 0x193403981571396 0xb744ea81990cd2)) (q (w 0x75414a8000823f 0x5141d0822b08fe 0x217424d80730ed6 0x164c3fb86470c6a) (w 0xb8c2b4854d0a6a 0x16842ce818305c2 0xd8c4b181ed0332 0x1e84344400193aa))) (q (q (w 0xcfc1a0844c828b 0x6660f687e48307 0xeac036838308b5 0x188c0b98602837f) (w 0x15c40a240338066 0x1da20a2c57d0afe 0x233c28841c3803a 0xb7436741c78586)) (q (w 0x166429a85e1038e 0x28b407781890b42 0x75615588a283a7 0x76634a86d912c5) (w 0x119429a806309b9 0xd8c4b185bd0b42 0x12fc425406381de 0x77e4a6884a83bb)))) (q (q (q (w 0x6cc08f80010d95 0x12ec2c5884b07ae 0xaf426984b7065a 0x5a407581628003) (w 0x1cc4316864f0556 0xaf41ed411f8d9a 0x58c1eb81b282c7 0x7543154163857a)) (q (w 0x66a0b7c16f0e5a 0x8fc0ee419b82ae 0x28b40b7819b114a 0x58c4ea81d9028a) (w 0x408f86cf05ba 0x106c53084f307fa 0x1c72000c46107d6 0x44d081198232))) (q (q (w 0x59442740018386 0x1b44387866d013a 0xb1c16e8a0e813b 0x23413281c71096) (w 0x1ebc4b385350bc2 0x102c3b485a10b32 0x5240a680e301ee 0x74a08fc32d02f6)) (q (w 0xf5c279811f065a 0x1014196858b0796 0x253c0bc8604823f 0x11427c814d128a) (w 0x289418582bd0ed2 0x17dc1508312808b 0x253c2c284bf056e 0x1da42d8814d128a))))) (q (q (q (q (w 0x1c3c1d482dd08ae 0x12dc02287310da2 0xfac202841b02f6 0x289404d8034808b) (w 0x106c5308045013a 0x114420d811f09e6 0x600083eb0306 0xcc0d080b705d5)) (q (w 0x48c0a6403582a2 0x27e40ee4045829e 0x60e180008137 0xd5a04ec19f0da5) (w 0x210442f40018002 0x13e4328411f82ca 0x19a20a2c7c905b6 0x58e4ea896313f2))) (q (q (w 0x282431c809f0309 0x5c431c409f8b32 0x17520b7c6a10d32 0x21940f680eb05b6) (w 0x198a0c1c70b0c8a 0x174363864502ae 0x1b3c0b28a2680bb 0x6544b14185945a)) (q (w 0x196c334865705b6 0x5120cac9d50c6a 0x111c5134145857a 0x68619f88c8833f) (w 0x71e32f83a90cd5 0xee019803b0d8d 0x1b0a0c1c1830d8d 0x27c2d241d3945e)))) (q (q (q (w 0x27e0b7869d08b2 0xf2c0d981510811 0xf6c53080b706c6 0x2ca0b7c9070376) (w 0x103433c89c90082 0x15342cc81630092 0x210c2d885a50656 0x5bc02e89d508b2)) (q (w 0x106c0c1809f0526 0x235c25d884b09a6 0x13cc15e8001038a 0x40cf8049896e) (w 0xf2c01a840882c7 0x2984197874906c6 0x241c0dd81190d9e 0x111c225841b008a))) (q (q (w 0x1d94020811e806b 0x19e4361865f0166 0x16c42a684d30daa 0x27e4516404188b2) (w 0x11642d8854d0082 0x112c20d8749006e 0x1da401a82931096 0x18c33240418976)) (q (w 0x10423b86f10e2e 0x58c25d884b006a 0x13cc02480010836 0x71446b4035896e) (w 0xaf40008a270083 0x11643c080a88093 0x283432081d305b6 0x21dc1ed40638d86)))))) (q (q (q (q (q (w 0x115c2d285990376 0x2ca041c0830a26 0x27244b1806f0d0a 0x1694195854d0b32) (w 0x116442181950b62 0x134c041805d13aa 0x27c0318293057a 0x17c405b894e8107)) (q (w 0x38c0758465029e 0x258c0f6849b037e 0x8fc47040b386c6 0x47e365864d0e56) (w 0x16942cc85b90165 0x1d8c36640b388b2 0x19c07188350baa 0x2cc0a8814d0292))) (q (q (w 0x1162059c1ed06c6 0x2cc02e89d500ca 0x18c041884b023e 0xd420d8049013e) (w 0x1041f581a1080a 0x1942024c2bd0002 0x1e1c18984cd0a0a 0x1f4c25f884b047e)) (q (w 0x115c2d885ab0b0a 0x16c53081450752 0x106c0248a270d9e 0xaf40008041006a) (w 0xa740e8800e8093 0xc5415082a30d3e 0x8fc2d8884b0b0a 0x5c416d887508b2)))) (q (q (q (w 0x1b1437d86430e06 0x106c02080490e0a 0x3e01a8001057a 0x1eaa020c001033e) (w 0x210c22b8797057e 0xf2c0f785130066 0x1144048067129e 0x4643a440458836)) (q (w 0x1144b5884a8093 0xf2c2cc8189145a 0xea422b88090b4a 0x16c530802d0026) (w 0xd741aa87690d9e 0xfac20d84050686 0x111c01a80410092 0x13cc000800f0896))) (q (q (w 0x223a000c7b30386 0x1da4007c5cf04e2 0x41f5834f065a 0x185406685ee805b) (w 0x4da01ac16902da 0x183c2b7813d104a 0x18d201ac13b006a 0x4d2020c61102d2)) (q (w 0x155c01a814d00fa 0x54c0cd8040806b 0x116000834e8083 0x1eba031c46108a1) (w 0x1da402f814d0a9e 0x282c3cd405f8aae 0x9c400784a1103a 0x11425f805f0ed2))))) (q (q (q (q (w 0x18c228802d07ee 0x18e3c689e080bf 0x22f402680fd0359 0x3e43ec40659366) (w 0x1b4c4f087328107 0x40407e867a813f 0x18e03186948167 0x1ad2066c0f9029d)) (q (w 0xb3c16982f10942 0x128409389b2823f 0x17c1f5800f023e 0x1552007c271005a) (w 0x1da2016c3e707e2 0x34a007c045001e 0x5b42f9405f875a 0x11dc46b40d38c6a))) (q (q (w 0x24f42c7411f8b9e 0x1340ff81151162 0x173c28a88bd1366 0x45625d8907016e) (w 0x13645e804d1365 0x173c4a685150f96 0x454138832d0986 0x251a08ac769008a)) (q (w 0x45608a8127800e 0x22c40ff891b0b1d 0x26cc3d4804d129a 0x45422582f900ca) (w 0x1da4007804504e2 0x4de39e89e0822b 0x3c08f847111ad 0x1d5208fc769008a)))) (q (q (q (w 0x288c14d82b50012 0x113c1a384bf080a 0xb4138811f0342 0x11408a800f143e) (w 0x14c335402d8ed2 0x24540f781f30cce 0x8401280a50eda 0x7a4425881b03c2)) (q (w 0x3e409181251162 0x22f403289b301c6 0xb422382f9097e 0x4540228a1f096e) (w 0x1da400e800f0ed2 0x5441781a6801f 0xcd4199800b0022 0x400786ad0dd2))) (q (q (w 0x3e0ba80d28003 0x1fea010c2970cd9 0x14cc054402d8f3a 0x39410588f8808b) (w 0x1c2f288ee80a7 0x34e45987d680cb 0x18fa08ac10903f9 0x60448f411f80e6)) (q (w 0x4962e6879a8247 0x4f60f68265058d 0x54e1af80e30c7d 0x1d920b1c4b11151) (w 0xb120b7c0ef0b36 0x92c26541758f2a 0x62621084588307 0x15820cac28d0571)))))))) (q (q (q (q (q (q (q (w 0x66e11f85c100e6 0x67e0ce84030db5 0xa4416785df0599 0x9b40e084b7120e) (w 0x104c4b084148343 0x3141ef811a834f 0x46e0ab85dc818b 0x6b615782b50ad5)) (q (w 0x89208ec11d0d8d 0xcfc48d41b3847e 0x111c0c98462837f 0x92c3a1886c8327) (w 0x198c0ae811c8383 0x244a01bc0370c46 0x1b1a08ec44305ee 0x62c17541c59232))) (q (q (w 0x47e08f884a83a7 0x7560ed87e11079 0x206a0ecc4b914c1 0x269438f40298052) (w 0x9c440e820f03aa 0xa7c45e828903b6 0x1d520eac2710536 0x1c0ea875d08d2)) (q (w 0x34406e861e83c3 0x24540ab813f014a 0x157c08685250cbe 0x6cc0d286ed007e) (w 0x19042a2874b0046 0x8542be857f0df2 0x80c50f82f50436 0xb544d289bf0626)))) (q (q (q (w 0x1b0c4d98935047e 0x128436a86790dea 0x49400c8493097a 0x212c242832d0b8a) (w 0x76415e801d08d2 0xa6c0ed82a10392 0x7540718271053e 0x2417b82508033)) (q (w 0x76c26e828d08ee 0xfe138829f0536 0x24f428e844b1415 0xf4c15d86b51236) (w 0x75401f89b305a2 0x11dc417829f03b6 0x9c414d84dd051a 0x37619e865e807f))) (q (q (w 0x6400e803f0ea9 0x1bb406e86f8807f 0x43c32082f70212 0x26cc0d589ab0166) (w 0x8bc0e884c10d22 0x11dc146803f0446 0x137419983cb09ca 0x7540ed8019105e)) (q (w 0x9c400e829f0536 0x1ac305401983c2 0x2ce03a805c807f 0x18f432d81550bf5) (w 0xfdc090400f801e 0x43e25d81a081bb 0xd2090c4bb0025 0x55c029403582a2))))) (q (q (q (q (w 0x556042877080a7 0x30a0d0c343037d 0xe241bd40c380da 0x6fe07d87d8834b) (w 0x4e412980c91479 0x5aa0c7c18f014a 0x4c4099416b847a 0x76607789968263)) (q (w 0x5ba0f0c8b50a2d 0x25bc38341e386c6 0x7e61f684f483cf 0x1f1c31d82e70d7d) (w 0x7f6277896483f7 0x19d2101c17d0ff9 0x180a083c10b020e 0x24c32286c702da))) (q (q (w 0x1340ff89b28127 0x1f4c2e18312809b 0x5b62f585e70b0a 0x7fe22388211019) (w 0x138a103c687101d 0x82e13983d7065a 0x60a0e0c1610381 0x8444d94183875a)) (q (w 0x1ffc000420d8436 0x1c3c0bc860a842b 0x10540a98412842f 0xb6c3bd811a82a7) (w 0x188c0b8861a8237 0x5a432241718c1e 0x3ce0ea80f28433 0x285210dc4030859)))) (q (q (q (w 0x88618c8315046a 0x147a112c2af142d 0x87e1838139043e 0x78628d81e10611) (w 0x174113c3fd0081 0x19d40ab856e8457 0x17043c1873882af 0x8de1498768845b)) (q (w 0x1cc211cc1811289 0x3bc1b186370976 0x1ffc0b086bd0e0a 0x11c37b860b103a) (w 0x15ec045804b00f2 0xcb439686d1016e 0x15ea023c01d0cda 0x1cd2025c20b0116))) (q (q (w 0x49c2bd4047808e 0x1cd40258047010e 0x1c140b081e2808f 0x182c35e86f70796) (w 0x24419780970cda 0x11c046807f0a9e 0x1cd400e86d100ce 0xf4c0a940478e5a)) (q (w 0x1944382847b086e 0xeb402989c110ae 0x182c03581610097 0xaec04c81a1049e) (w 0x1ba41198937046a 0xa0c33686d10e3a 0x92c02540538542 0x1c74374806b02c2)))))) (q (q (q (q (q (w 0x82025c66d0da2 0x14740ce818f02a2 0x182c017882d014a 0x6841fc83490096) (w 0x83c10982110b1e 0x1cc402987750402 0x1af426086f70976 0xa7440d82650542)) (q (w 0x1ba400281d1129a 0x1c12010c01d0e3a 0x2d437b802f83b2 0x75c0e584c111e2) (w 0x7ac3f8826504fa 0xb141618317062a 0x15143c987bd0afa 0xa4c39a871b0a8e))) (q (q (w 0x74336832d0da2 0xba025c72d057a 0x23bc2cf83cb07a6 0x1cc42580210152) (w 0x19b439386d10dee 0xbe033872d003a 0x1a5c4f084b90e61 0x15f400e86d10982)) (q (w 0x1fc2029c2c30ae2 0x15f42b882c50982 0x15b406a8267054a 0x1a2c05880030a7a) (w 0x7436882930dce 0x15ec0298039057a 0x1cc2001c01b09a6 0x286c25c82c5007a)))) (q (q (q (w 0x82c00180210d2e 0x50409f8067005e 0x1c9c36884d30096 0x1cb415e801d0cda) (w 0x81c01f400386ee 0x484260870f0dee 0x1c7437482db0ca2 0x162a00dc01d0da2)) (q (w 0x1c141e983d100ea 0x38c07280ef0ca2 0x182c2528182805f 0x1f4c22382070a3a) (w 0x152438786f70e62 0x50409084c10976 0x19b438e86e90036 0x1cdc16d865105aa))) (q (q (w 0x6e00e86d105ba 0x6c0108231008d 0xbc001872709a6 0x12d2001c66d065a) (w 0xf140ff81f700c2 0x6e22384630d0e 0x8619c842d06e9 0xbe0bb82ab01a5)) (q (w 0x3ca01cc37f0951 0x27da01ec01d1266 0x5b42c0850f0fa6 0x251430a403f862e) (w 0xc3c0b884a30ffa 0x5440198623025e 0x11e47883768067 0xdda025c4310829))))) (q (q (q (q (w 0x1ad41bb405389c6 0x1e626e837680c3 0xdda00cc01906ed 0xcc30d407f824e) (w 0x17cc0ae85ee8067 0x5cc0b086108117 0xb74161408b8116 0xf4c1bb409181de)) (q (w 0x2661358376812f 0xdda052c4db06ed 0xf3c1bb40b589be 0x34e1eb8376816f) (w 0xdda06ac27506ed 0x206c1bb40f38ffe 0x49e43f83768243 0xdda097c3e906ed))) (q (q (w 0x9dc1bb41539162 0x5b6479837682c3 0xdda0b8c8e706ed 0x26741bb4183925a) (w 0x68648e8376831f 0xdda0e5c9b306ed 0x9841bb41e3910a 0x7fe4ee837683ef)) (q (w 0xdda107c38706ed 0x134c1bb421193ea 0x8c611d83768427 0xdda119c62f06ed) (w 0x4ac1bb405180a2 0x2b605683768257 0xdda11ac75d06ed 0x1d641bb40018002)))) (q (q (q (w 0x8f650f83768477 0xdda121c8bd06ed 0x8c1bb410f821e 0x7560ea83768047) (w 0xdda122c54f06ed 0x8541bb40298052 0x7f60fe8376842b 0xdda026c04d06ed)) (q (w 0x8341bb420b8416 0xe0018376841b 0xdda124c8cb06ed 0x39c1bb424b94d6) (w 0x67610d819c81cf 0xaa0e8c1d10ed1 0x1a0c20283f306ba 0x74409087688057))) (q (q (w 0x1f2c4e888e483a3 0x86e08481d1020a 0xfbc094828f019d 0x5c406980c101b2) (w 0x1574067c55701aa 0x35610d81d109fe 0x33a06cc7cb0ce1 0x74406a80d90436)) (q (w 0x372067c21b0f62 0x76206ac33b09f6 0x1ff405f41298796 0x5c61d48846817f) (w 0x74635384f90d45 0x2ee05e80bb0169 0x2f60c080fb0865 0x1c1210bc2170da1))))))) (q (q (q (q (q (q (w 0x19d2075c65101d6 0x86e4a284a30ffa 0x1b1a10cc1770431 0x86601982191306) (w 0x1a62126c2450d31 0x2ca126c24d007a 0x8d4107404b8096 0x25c1fa40b382c2)) (q (w 0x10840bc86d282c3 0x19d2127c1911406 0x5e433a40818102 0x1b4a0bcc0170cfe) (w 0x19fa128c1fb100a 0x7ec355407b80f6 0x46410341fb84a2 0x94608c8348840f))) (q (q (w 0x203a129c1190fe9 0x46400442558232 0x95e08c88988013 0x112212cc119086d) (w 0x4642e5425b8232 0x97e08c89a684bb 0x20f2107c119041d 0x46411842618232)) (q (w 0x37e08c80de8463 0x1d6a0cfc119033d 0x46429542638232 0x8608c802084cf) (w 0x39a00dc1190035 0x4640ce40e78232 0x2b608c80ac833b 0x2ca05ec1190179)))) (q (q (q (w 0x46421740b38232 0x1b7c27c86e68233 0x16616d805884d3 0x3b603780ed0281) (w 0x9ae13480d1135d 0x9b600481cf0241 0x9b408080fd0f95 0x3f60e582f105ea)) (q (w 0x53a080c7470281 0xd3403f41cb80fa 0x3ca069c0d307ea 0x5f41ad426d86de) (w 0x9be1f5868282fb 0x196a0bac175027d 0x22c30d85fb02b6 0x19740d1861c8117))) (q (q (w 0x1c44103860c8347 0x19bc176815f02b6 0x97c4ab415b8dd6 0xdbc12e415f8012) (w 0x1e040c440d381a6 0x82e25e820a8313 0xaea12fc1511289 0x110c23141e383c6)) (q (w 0x3b4135427184aa 0x9a429240ed827e 0x9a613487a684d7 0xcb207ec0fd01e9) (w 0x130442542738462 0x15e02b808884eb 0x4aa044c37101e5 0x289a079c33f0022))))) (q (q (q (q (w 0x1425c80f30026 0x1afc03186b881e7 0x27a031c6ab0d76 0x15c42be85e10a22) (w 0x139413280630586 0x12e442580a500a6 0x38c25e84c1065a 0x340d3841b0456)) (q (w 0x3cc12e81fb015e 0x74008809706e2 0x22408183970032 0xcb404481110166) (w 0x25c20a400d897a 0x1c440b2809c80c7 0x56c319866f07fa 0x104406584cc8113))) (q (q (w 0x42407b81fa813b 0x296043814c813f 0x167c20783cb0bad 0x1be40a881e70152) (w 0x1425f84c1014a 0x42c38386bf01c6 0x7404f86d30212 0x61c010401d8d52)) (q (w 0x75c10282468043 0x296105807e813f 0xb63cf843d0059 0x2d2030c90700c1) (w 0x2fa057c28d0506 0x206433f40b3928a 0x1ff415e85571276 0x25c45c8048816b)))) (q (q (q (w 0x16942b98456817f 0x93c20584f90b32 0x85c51283cb0322 0x6340a480e310e6) (w 0x24c0df8151011e 0x87a065c1c300fa 0x36c00485a30002 0xa74428829f10e6)) (q (w 0x24c0df80cb0ed2 0x9403e81c307fa 0x147a012c151011e 0x3840ca81390726) (w 0x324112830504b6 0x1241fe80930196 0x54401281bd07fe 0x7c03e800b0386))) (q (q (w 0x18f200fc151029a 0x9609a85fb02ce 0xe3a03ec1510ff9 0x1f422f86cf02e6) (w 0x22a00fc1c3003e 0xff403ec2550d0e 0x70c115800b0193 0x1f402040cb803e)) (q (w 0x22c1fe876c81b7 0x32c0c2408b8386 0x85200fc1c3003e 0x7c03d800d0206) (w 0x94c11d81c300ba 0x17401b823b0876 0x12c04440cb8386 0x70c02e83d501fe)))))) (q (q (q (q (q (w 0x1261b580488097 0xdc00f804b00f6 0x12e06583310386 0xcc40e18049006d) (w 0x22621d82528093 0x22409982850261 0x1ec06383d50182 0xdc00f81510092)) (q (w 0x12628481c300ba 0x12408180ff00f5 0x70c02e80cb0096 0xff422f4049803e) (w 0x19d42ac815d0097 0x12202ec01f0386 0x174008807d07fa 0x67202ec0490386))) (q (q (w 0x70c020800f0022 0x3c0ab8558801f 0x12400f81c300ba 0x3240e18226801f) (w 0x70c024800f002a 0x15bc0b4804a801f 0x13c08580fb020e 0x5443db801f0386)) (q (w 0x5dc0df80328023 0x7c0e1867f0cea 0x3c00881510f6e 0x54413c803a8093) (w 0x440e18049037e 0x20433f4049801e 0x124049814700ee 0x5443db801f0386)))) (q (q (q (w 0x1f9a024c00f0022 0x12408580fb0102 0x54400787b70022 0x1fa007c01f0386) (w 0x70c08b8093010a 0x5240a8814d001e 0x1dc0a6401182a2 0x70c0a880930022)) (q (w 0x1ecc41582508023 0x1760be87688093 0x97c0bc40778022 0x54421581c3003e) (w 0x117a008c01100ee 0x50c33a4025804a 0x25141fe845f0856 0x1de00f81c302a2))) (q (q (w 0x1dc1fe81c30049 0x423140258022 0x1d9a03bc15502a2 0x95406e801505d6) (w 0x3c0a880770782 0x102007c0250022 0x70c0c24011840e 0x70c1fe8184802b)) (q (w 0x42020c00f004b 0x22c02080370346 0x36a007c00f0386 0x540e180250346) (w 0x3c08481488023 0x189a00ac01102a2 0x6d40db8173102e 0x1ecc00b80950372))))) (q (q (q (q (w 0x442ab8675019e 0x7c0e18151001e 0xff41038034802f 0x3c00885570cea) (w 0x35400f81c302a2 0x7c0a8855701b2 0x5400b8011001e 0x3c0918010802b)) (q (w 0x5c1fe8034802f 0x70c00a854b0cea 0x3c0088557003e 0x15c0a4401582a2) (w 0x70c0a88093016a 0x540078011003e 0x2cc0bb821a802f 0x5c04180330076))) (q (q (w 0x70c0078011002a 0x7c4425400f82a2 0x561a5863e8023 0xd2c2cc812907e9) (w 0x5e39c81710b4a 0x1bdc39680730fc5 0x9601681f6803f 0x8ea00fc01f0d79)) (q (w 0x82401c402d81be 0xaa4188895d099a 0x184c3148487054e 0xce155862d0c4a) (w 0x1b8430281970035 0xd607784f28037 0x10f40314039869e 0x39407187370ca2)))) (q (q (q (w 0x1ca403a87cc8077 0xec07184f9012e 0xe609d8039069e 0x286c00f84811331) (w 0x16ec2b284b70376 0x1bdc4fc85470a92 0x12e442587050e4e 0x1cc04e401f8976)) (q (w 0xee37b8731047e 0x10642584bf0005 0x1c9c09d83a90076 0x278201dc6f70e62) (w 0x182c2be8207028a 0x8fc4fc89c10a8a 0x1bdc39887270dd2 0x4ec01d870f0082))) (q (q (w 0x7940d2851c8083 0x154c30582d504c6 0x12f43968a1b1432 0x210c425841b047e) (w 0x20441e580b70982 0x1c143748013000a 0x12f402040578e62 0x1942031c01f0e0a)) (q (w 0x9c430582db032e 0x286c0738a190aa6 0x212c11f80630e5a 0x10402b870f0982) (w 0x7c39887050dd2 0xd3c01c87370ed2 0x6ec01386fe803f 0xa4c25b84f914c2))))))))) (q (q (q (q (q (q (q (w 0x1812020c4bb1096 0x15e3848629033e 0x84c3b484b90081 0xea40c987088083) (w 0x29c0a28033074e 0x13e411f89e10b82 0x15f453081dd00b6 0x124c2a485450fa6)) (q (w 0x18e03981dc8067 0xce019814114c2 0x5bc31f83cb116d 0x1ce4384407586c6) (w 0x164325820700ef 0x7641e5805304ca 0x15143c987bd0b4a 0x5a029c6e10a8e))) (q (q (w 0x3141e6401786c6 0x14fc2cf805503b2 0x2a41be853703d6 0x9542cb826b0236) (w 0x3b4068864b028a 0x1c2402b82070556 0x1c4029813f002e 0x18dc302807500de)) (q (w 0x1a0437086ff06c6 0x13e402d8a610376 0x7c0208033065a 0x1da41098039069e) (w 0x16740f688fc802f 0x12f40d4840f0376 0x9a40f2854306be 0x107c1d387510762)))) (q (q (q (w 0x212c421817f083a 0xc440884c10796 0x14e27c871300b6 0x18142a981970289) (w 0x39c50c81ed04e2 0x212c11f84bd0376 0x1bfc02987090982 0x84c27c805b0dc2)) (q (w 0xe41a7801f0082 0x7c1a88769002e 0x6ec09e8046802f 0x151c3c984b7065a) (w 0x212c53080730282 0x6bc023401f8976 0x14400680971022 0x7e25c801e8083))) (q (q (w 0x8c4019803b0e1d 0x8fc03981f28067 0x4ec001884b1436 0xd7c00a83f48077) (w 0x164325843d0476 0x25c0a085470f26 0x56196804704ca 0x6c28e80bf0d05)) (q (w 0xb0c32582d5087a 0x994093809700b2 0x1da00dc32d008e 0x23bc02481130d0e) (w 0x6c2bb8781041e 0x13e400a806b0c0a 0xcc19681270076 0x16c09d802514c2))))) (q (q (q (q (w 0x6c200ac097003e 0x2044020832d01a6 0x9404b8015001a 0xe41a783570276) (w 0x8ea00ac769002e 0xfd412c834b0146 0xc410781131056 0x26a00bc0970276)) (q (w 0x3bc00a82dd008a 0x27a00dc6bd0e0a 0xb1445188a50162 0x15143c9857d0122) (w 0x7e07782dd0a8e 0x6e3b4801b0141 0xce1a780ef0ee5 0xe616e8a211449))) (q (q (w 0x1cc02d81370281 0xd3c16e84b703ba 0x6e00a801b0066 0x6e00d84bd14c1) (w 0x16c4fc84b90ded 0x237c0ba823f003e 0x1c1400187f11096 0xb74149813b0e36)) (q (w 0x81c32540038376 0x129c0e086770c0a 0x9c42584bb00b6 0x1b8416e829306c6) (w 0x9d200fc4f90dfe 0x16c253803f047e 0xe400f8a610972 0x6ec00184f90dfe)))) (q (q (q (w 0x541a7803505ba 0xe3b482130036 0x6e00180e3041d 0x8ec25f835f023d) (w 0x44c12c834b065a 0x23bc41583f50496 0x942848397041e 0x222200fc0970276)) (q (w 0x1d0405d841b09ca 0x2044196857b04da 0x7c37b800d0082 0x25c16e813b004a) (w 0x9941398046801b 0x106200fc7930586 0xb437b4027872e 0x228c1508119004e))) (q (q (w 0x34387801f0afe 0x25c16e813b004a 0xcb40318016801b 0xc4408824b14c2) (w 0x5e04b813b004a 0x15fc45182ab0095 0x13e400b8709003e 0xb7409d80250a12)) (q (w 0x541a7801b001a 0x3c36787690006 0x90403689fe8007 0x734425400d8186) (w 0x5e046884a802b 0x212a00dc0871095 0x24fc425401f845e 0x9e49b884a804b)))))) (q (q (q (q (q (w 0x212a016c9891095 0x88c0784033931a 0xe63d8884a806b 0x19201dc2230249) (w 0x88c026403f8446 0x1260a5884a808b 0x212a025c94b1095 0x33c425404d815a)) (q (w 0x7600e884a80a3 0x95a029c9271095 0xc51640558002 0x80c36e40038386) (w 0x1b3a02cc1cb00af 0x5142a940638386 0x36442980e301ee 0xd3c11f81ed0416))) (q (q (w 0x6ec001823700b6 0x9d425e876900c6 0x176c357802a80cb 0x45c0bd818112a2) (w 0x5642bc83e50082 0x14003800b011e 0x12f4196800300ca 0x1e25c800f0ed2)) (q (w 0x163c15d8201004d 0xb404c80250017 0x1400b81dd03be 0x1ecc0e180a50026) (w 0x298200bc0030ed2 0x25c20c82a1045a 0xe2c02b814e804b 0x5fc393809d00ce)))) (q (q (q (w 0x8fc0128a610752 0xc3b4801300c6 0x289c02d8007002e 0x8cc057800a8027) (w 0xff420c832f0462 0x70c0e880970f66 0xc0098007046e 0x12402987ae8017)) (q (w 0x12a00bc1810472 0x963d987af022e 0xa7c14d801503c5 0x70c10881e1050e) (w 0xae096838e804f 0x205c01580270039 0x1400d803911de 0x77419681bb004a))) (q (q (w 0x2943d98033002e 0x1b3c02d834f0002 0x1c0e1876914c2 0x1600580030026) (w 0xe32005c23110c1 0xff416180b905aa 0xc642be857104aa 0x38c1328099016e)) (q (w 0x52401d832f0542 0x4c0c080ab056e 0xc3b4834f000e 0x1b3c002805b047e) (w 0x3430540178386 0x204c3da400d89f2 0x1814220806d0586 0x15f43a58571001a))))) (q (q (q (q (w 0x74c00b814513c2 0xd3c052800b047e 0x70c53086cf00b6 0xc00280070026) (w 0x27b402f40058ed2 0x1ecc002400b8bf6 0x364e98005801e 0xde2009c0310cfd)) (q (w 0x24c41378951096e 0x1404b8419065e 0x5e00380030ed2 0x21441d5802f0c51) (w 0xc427c80090c0a 0x1c141d5816a8013 0x6ec004860b0716 0x12dc0fe89d302c6))) (q (q (w 0x70c3678a61000a 0x260038001069e 0x13e439480430dfd 0x1cdc3c287048037) (w 0x2984004801b0c16 0xd3c0e186cf000e 0xc00b800d00ba 0x168c53a40098ed2)) (q (w 0x1641c7401d91de 0x7b40f087e5003a 0x274c48381bb0422 0x45308005096e) (w 0x289c0048145000e 0xc00b86cf069e 0x2a200ec1c30ed2 0x1cdc38280eb0312)))) (q (q (q (w 0x240a2801d0036 0x5c367834f144e 0x25da004c7690386 0x10640fc84af0b1e) (w 0x6840b6811904aa 0x70c05e8021012e 0x1425b832d000e 0x66400640178006)) (q (w 0x1540c08145071e 0xd3c05281d3002e 0x12dc0dd8a610d9e 0x1c0e187690012) (w 0x1ecc0078003000a 0xa002c1f50007 0x4240014007821a 0x3616580028013))) (q (q (w 0xa00bc0f90005 0xb34001401b820a 0x862678002803b 0xa008c0110005) (w 0xbd400140258592 0xae0908002804f 0xa016c1530005 0x26f4001402f831e)) (q (w 0xce0ff80028063 0xa01ac0350005 0x3d40014039819a 0x10608a80028077) (w 0xa021c2430005 0x4740014049821e 0x6600c80028097 0xa029c1d50005))))))) (q (q (q (q (q (w 0xa40014055848a 0x11602280028053 0xa02bc20d0005 0x267c00140598492) (w 0xf601e800280bb 0xa02fc23d0005 0x144001404d809a 0x18e126800280a3)) (q (w 0xa032c0fd0005 0x4c2bd400382be 0x19e44880788027 0x19c00e4025804a) (w 0x98400a829e803b 0x443b480210062 0x10c09780248023 0x77419687690042))) (q (q (w 0x463b4803b0022 0x343b4801f053d 0x6ac14f400d8022 0x19411a804d03be) (w 0x34008832d0042 0x72008c1dd0ed2 0x1da40088021025e 0x14400681dd065a)) (q (w 0x1b1c034895a801b 0x198a008c6cd0d86 0x38c01d4015845a 0x1cc0cd810103d2) (w 0x3411f8019002a 0x76150802c802b 0xdc367805b002a 0x5040718052802b)))) (q (q (q (w 0x7e00c800d00e6 0x17042be8545145a 0x1b3c00e80db001a 0x1da425b801500b6) (w 0x960e4802a802b 0x8fc2e08a130451 0x7418a4031801a 0x402e804505aa)) (q (w 0x3402d8907008e 0x1b3c01880018042 0x15242a285650afa 0x3400a801f00e6) (w 0x28b401b87690032 0xcb40c1802c803b 0x740108015006f 0x73c133401d8ed2))) (q (q (w 0x184025802b006a 0x84006804904aa 0x15942be8030806b 0x7c03985490a8a) (w 0x2182018c019001a 0x1da401dc00d006a 0x1b1200ac01d002a 0x1c1e580691086)) (q (w 0x154403803901c6 0x3c01e802b00a6 0x763638699002a 0x5340c581ef0015) (w 0x12dc36680630d92 0x7401d800d0d86 0x83a005c0150d32 0x6ca003c015000e))))) (q (q (q (q (w 0x15f4001874b03d2 0xac2e081c9039e 0x1d5c01f805b0f96 0x17c0108041001a) (w 0xe3b4800b002a 0xa6c19681db03c5 0x763b480210056 0x71401140038006)) (q (w 0x15fc50386450df6 0x5c15083190faa 0x14c14d823f01c6 0x64010800d00b6) (w 0x2c00a800306ae 0x13a001c0070ed2 0x540018219002e 0x1e25b801c8007))) (q (q (w 0x12dc00bc021006d 0xe3b48003000e 0xa8406b806d071d 0xac14d81d30392) (w 0x84006805b007e 0x1da400580150032 0xd43b440078006 0x3c00340038006)) (q (w 0x643b440038006 0xe0e18003072e 0x294009802902c1 0x1b3a003c76900b2) (w 0x6b4016400b8062 0xa8442b40138006 0x71c11f8487005a 0x196c33186670cda)))) (q (q (q (w 0xe5c02f80130016 0x2e00687690032 0xcc01382210021 0x269424e84a100ae) (w 0xa8415a82af005e 0x15142be85a5005a 0x641cb8003003e 0x1c3b4800b145a)) (q (w 0x941144007896e 0x3a400f85490aca 0x2e00681ef0032 0x19b4243875710ad) (w 0x199c33585f3075a 0x67c0f7800b0cb6 0x1c25b80210006 0x1e00687690032))) (q (q (w 0xcc10e82210d9d 0xbc4d28057000a 0xb415082b5055e 0xc00f85450afa) (w 0x3c3b48007145a 0x1b3c0188000800b 0x7c2a2857d072e 0x5c00287690032)) (q (w 0x3c5168769000a 0x1ebc02a89308003 0x14c14d80090036 0xc00087690042) (w 0x7b30386 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h75 h95 h107 h108 h111 h115 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1074,(R u108 Z2262 108),Z3908⟩,⟨Z333,(R u18 Z1297 18),(R u59 Z2609 59),(R Z4005 u115 115)⟩,⟨Z652,Z1541,(R u59 Z3073 59),Z4128⟩,⟨Z807,(R u34 Z1922 34),Z3617,Z807⟩⟩,⟨⟨(R u65 Z117 65),Z1126,Z2332,Z3930⟩,⟨Z391,Z1394,(R u119 Z2739 119),Z4041⟩,⟨Z700,(R Z1653 u95 95),Z3317,(R Z4153 u115 115)⟩,⟨Z825,(R (R Z1984 u47 47) u55 55),Z3741,Z825⟩⟩,⟨⟨(R u1 Z207 1),Z1192,Z2368,Z3949⟩,⟨(R Z455 u75 75),(R (R Z1469 u31 31) u61 61),(R u127 (R u119 Z2852 119) 127),Z4066⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1736 98),Z3456,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z910 82),Z2052,Z3813,(R u82 Z910 82)⟩⟩,⟨⟨Z287,Z1230,(R u108 Z2474 108),Z3971⟩,⟨(R Z612 u75 75),Z1507,(R Z2962 u123 123),(R Z4092 u115 115)⟩,⟨Z785,Z1860,Z3536,Z785⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3873,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1094 18),(R (R Z2297 u47 47) u61 61),Z3914⟩,⟨Z341,(R u82 Z1325 82),Z2653,Z4010⟩,⟨Z658,Z1547,Z3177,(R Z4135 u115 115)⟩,⟨Z811,(R u98 Z1937 98),Z3632,Z811⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1154 u31 31) u55 55),Z2343,(R Z3934 u115 115)⟩,⟨Z402,Z1412,Z2778,Z4049⟩,⟨Z709,(R (R Z1657 u95 95) u128 128),Z3325,(R Z4157 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2019,Z3760,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1201,Z2374,Z3954⟩,⟨Z497,Z1478,(R (R Z2881 u55 55) u64 64),(R Z4073 u115 115)⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),Z3464,(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨Z917,Z2058,Z3828,Z917⟩⟩,⟨⟨Z308,Z1262,(R Z2537 u115 115),Z3976⟩,⟨Z625,Z1527,Z2989,(R Z4100 u124 124)⟩,⟨Z789,Z1886,Z3543,Z789⟩,⟨Z1023,(R u98 Z2151 98),Z3878,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1108 82),Z2309,Z3919⟩,⟨Z345,(R u82 Z1332 82),(R (R Z2697 u115 115) u124 124),Z4019⟩,⟨Z664,Z1617,(R (R Z3200 u61 61) u64 64),Z4140⟩,⟨Z815,(R u98 Z1949 98),Z3680,Z815⟩⟩,⟨⟨Z184,(R u119 Z1171 119),Z2358,(R Z3938 u124 124)⟩,⟨(R u1 Z420 1),Z1425,Z2794,Z4055⟩,⟨Z719,(R u98 (R u65 Z1692 65) 98),Z3335,(R Z4163 u124 124)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2028,Z3764,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z244,Z1213,Z2378,(R Z3959 u124 124)⟩,⟨Z513,(R (R Z1497 u95 95) u125 125),(R Z2911 u128 128),(R Z4077 u124 124)⟩,⟨Z777,(R u107 Z1790 107),Z3489,Z777⟩,⟨Z960,Z2096,Z3832,Z960⟩⟩,⟨⟨Z318,Z1274,(R u98 (R u82 Z2577 82) 98),Z3984⟩,⟨Z637,Z1532,(R Z3013 u124 124),Z4107⟩,⟨Z793,Z1893,Z3589,Z793⟩,⟨Z1051,(R u98 Z2160 98),Z3896,Z1051⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),Z3924⟩,⟨Z351,(R (R Z1389 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z4035⟩,⟨Z670,(R (R Z1631 u31 31) u64 64),(R (R Z3225 u125 125) u128 128),Z4146⟩,⟨Z819,Z1971,Z3733,Z819⟩⟩,⟨⟨Z194,Z1188,Z2363,Z3944⟩,⟨(R u65 Z441 65),(R Z1442 u124 124),(R u127 (R u119 Z2840 119) 127),Z4060⟩,⟨Z723,(R u98 Z1730 98),Z3382,Z723⟩,⟨(R u82 Z903 82),Z2042,Z3801,(R u82 Z903 82)⟩⟩,⟨⟨Z276,Z1223,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3965⟩,⟨(R u108 Z604 108),Z1502,Z2958,Z4084⟩,⟨Z781,(R u108 (R u98 Z1836 98) 108),Z3498,Z781⟩,⟨(R u82 Z997 82),Z2109,Z3860,(R u82 Z997 82)⟩⟩,⟨⟨Z329,Z1286,(R u59 Z2596 59),Z3993⟩,⟨Z647,Z1536,(R u63 (R u59 Z3023 59) 63),Z4113⟩,⟨Z797,Z1901,Z3596,Z797⟩,⟨Z1063,(R u108 (R u107 Z2253 107) 108),Z3902,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1076,(R u108 Z2267 108),Z3909⟩,⟨Z334,(R u82 Z1316 82),(R u59 Z2614 59),(R Z4006 u115 115)⟩,⟨Z653,Z1542,(R u59 Z3075 59),Z4129⟩,⟨Z808,(R u34 Z1924 34),Z3618,Z808⟩⟩,⟨⟨(R u65 Z118 65),Z1129,Z2333,Z3931⟩,⟨Z398,Z1401,(R Z2751 u125 125),(R Z4044 u115 115)⟩,⟨Z701,(R (R Z1654 u95 95) u128 128),Z3318,(R Z4154 u115 115)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u119 Z1996 119),Z3756,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1197,Z2369,Z3951⟩,⟨Z460,(R (R Z1470 u31 31) u61 61),(R u119 (R Z2855 u115 115) 119),Z4067⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1737 98),Z3458,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z912 82),Z2054,Z3817,(R u82 Z912 82)⟩⟩,⟨⟨Z288,Z1231,(R (R Z2485 u111 111) u128 128),Z3972⟩,⟨Z618,Z1509,(R (R Z2964 u123 123) u125 125),Z4094⟩,⟨Z786,Z1866,Z3538,Z786⟩,⟨(R u82 Z1008 82),(R u34 Z2126 34),Z3874,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1095 18),(R (R Z2299 u47 47) u61 61),(R Z3916 u124 124)⟩,⟨Z342,(R u82 Z1328 82),Z2654,(R Z4013 u124 124)⟩,⟨Z659,Z1548,Z3196,Z4136⟩,⟨Z812,(R u98 Z1942 98),Z3639,Z812⟩⟩,⟨⟨(R Z139 u75 75),(R (R Z1155 u31 31) u55 55),Z2345,Z3935⟩,⟨Z403,Z1413,Z2779,Z4050⟩,⟨Z711,(R u34 (R u1 Z1668 1) 34),Z3327,Z4158⟩,⟨(R u82 (R u65 Z859 65) 82),Z2020,Z3761,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1202,Z2375,(R Z3955 u115 115)⟩,⟨Z498,Z1490,(R (R Z2883 u55 55) u64 64),Z4074⟩,⟨(R (R Z774 u95 95) u111 111),Z1746,Z3465,(R (R Z774 u95 95) u111 111)⟩,⟨Z941,Z2064,Z3829,Z941⟩⟩,⟨⟨Z309,Z1265,(R u34 (R u18 Z2551 18) 34),Z3977⟩,⟨Z628,Z1528,Z2990,Z4102⟩,⟨Z790,Z1887,Z3553,Z790⟩,⟨Z1032,(R u108 (R u98 Z2154 98) 108),Z3879,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1109 82),(R (R Z2323 u111 111) u125 125),Z3920⟩,⟨Z346,Z1341,Z2700,(R Z4028 u115 115)⟩,⟨Z665,(R (R Z1628 u31 31) u64 64),(R (R Z3201 u61 61) u64 64),(R Z4141 u115 115)⟩,⟨Z816,(R u98 Z1950 98),Z3684,Z816⟩⟩,⟨⟨Z185,(R Z1176 u95 95),Z2359,Z3939⟩,⟨(R u1 Z421 1),Z1426,Z2799,Z4056⟩,⟨Z720,(R u98 (R u65 Z1694 65) 98),Z3337,Z4164⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,Z3765,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z247,Z1214,Z2379,Z3960⟩,⟨Z517,(R (R Z1499 u95 95) u125 125),Z2912,Z4078⟩,⟨Z778,(R Z1795 u115 115),Z3491,Z778⟩,⟨(R Z966 u115 115),(R u107 Z2102 107),Z3842,(R Z966 u115 115)⟩⟩,⟨⟨Z320,Z1277,(R u98 (R u82 Z2583 82) 98),Z3986⟩,⟨Z638,Z1533,(R Z3015 u124 124),(R Z4108 u115 115)⟩,⟨Z794,Z1898,Z3591,Z794⟩,⟨Z1057,(R u108 (R u107 Z2198 107) 108),Z3897,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1119 82),Z2329,Z3925⟩,⟨Z353,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z4037⟩,⟨Z693,Z1644,(R (R Z3226 u125 125) u128 128),(R Z4149 u124 124)⟩,⟨Z820,(R (R Z1979 u47 47) u55 55),Z3735,Z820⟩⟩,⟨⟨(R u1 Z200 1),Z1189,Z2364,Z3945⟩,⟨(R u65 Z449 65),(R Z1446 u124 124),(R u127 (R u119 Z2841 119) 127),Z4061⟩,⟨Z724,(R u98 Z1731 98),Z3395,Z724⟩,⟨(R u82 Z906 82),Z2044,Z3803,(R u82 Z906 82)⟩⟩,⟨⟨Z277,Z1225,(R (R Z2459 u47 47) u64 64),Z3966⟩,⟨(R u108 Z607 108),Z1503,(R (R Z2959 u123 123) u125 125),Z4086⟩,⟨Z782,(R u108 (R u98 Z1839 98) 108),Z3500,Z782⟩,⟨(R u82 Z998 82),Z2115,Z3861,(R u82 Z998 82)⟩⟩,⟨⟨Z330,Z1288,(R u59 Z2602 59),Z3994⟩,⟨Z648,Z1538,(R u63 (R u59 Z3025 59) 63),Z4124⟩,⟨Z804,Z1903,Z3613,Z804⟩,⟨Z1065,(R u108 (R u107 Z2254 107) 108),Z3903,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1077 18),(R (R u108 Z2275 108) u124 124),(R Z3912 u115 115)⟩,⟨Z335,(R u82 Z1319 82),Z2647,Z4007⟩,⟨Z656,Z1545,(R u59 Z3080 59),(R Z4131 u124 124)⟩,⟨Z809,(R u98 Z1932 98),Z3619,Z809⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1151 u31 31) u55 55),Z2339,Z3932⟩,⟨Z400,Z1406,Z2753,Z4045⟩,⟨Z706,(R (R Z1655 u95 95) u128 128),Z3321,(R Z4155 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2006 u111 111),Z3758,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1198,Z2370,Z3952⟩,⟨Z472,(R (R Z1471 u31 31) u61 61),Z2859,Z4069⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1739 98),Z3460,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z914 82),Z2055,Z3823,(R u82 Z914 82)⟩⟩,⟨⟨Z293,Z1235,Z2488,Z3974⟩,⟨Z621,Z1510,Z2965,Z4096⟩,⟨Z787,Z1874,Z3540,Z787⟩,⟨(R u82 Z1010 82),(R u108 (R u98 Z2145 98) 108),Z3875,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1103 82),(R (R Z2300 u47 47) u61 61),Z3917⟩,⟨Z343,(R u82 Z1329 82),Z2664,(R Z4014 u124 124)⟩,⟨Z660,Z1551,(R (R Z3198 u61 61) u64 64),Z4137⟩,⟨Z813,(R u98 Z1944 98),Z3641,Z813⟩⟩,⟨⟨Z141,(R u119 Z1159 119),Z2356,Z3936⟩,⟨Z405,Z1421,Z2788,Z4052⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),Z3328,(R Z4160 u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2021,Z3762,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1210,Z2376,Z3956⟩,⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z4075⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u107 Z1777 107),Z3467,(R (R (R Z775 u75 75) u95 95) u111 111)⟩,⟨Z948,(R Z2088 u43 43),Z3830,Z948⟩⟩,⟨⟨Z310,Z1268,(R u34 (R u18 Z2560 18) 34),(R Z3979 u124 124)⟩,⟨Z633,Z1529,Z2997,Z4104⟩,⟨Z791,Z1888,Z3559,Z791⟩,⟨Z1038,(R u108 (R u98 Z2157 98) 108),Z3881,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1113 82),(R (R Z2325 u111 111) u125 125),Z3921⟩,⟨Z349,(R u59 Z1361 59),(R (R Z2721 u55 55) u61 61),Z4030⟩,⟨Z666,(R (R Z1629 u31 31) u64 64),Z3222,(R Z4142 u115 115)⟩,⟨Z817,Z1955,Z3686,Z817⟩⟩,⟨⟨(R Z191 u66 66),Z1182,Z2361,Z3940⟩,⟨(R u1 Z426 1),Z1428,Z2802,Z4058⟩,⟨Z721,(R u98 (R u65 Z1695 65) 98),Z3339,(R Z4165 u124 124)⟩,⟨(R u82 Z901 82),Z2039,Z3773,(R u82 Z901 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1216,Z2435,Z3962⟩,⟨(R Z536 u43 43),Z1500,Z2922,Z4079⟩,⟨Z779,(R u108 (R u98 Z1827 98) 108),Z3495,Z779⟩,⟨(R u18 Z971 18),(R u107 Z2103 107),Z3849,(R u18 Z971 18)⟩⟩,⟨⟨Z323,Z1280,(R u98 (R u82 Z2586 82) 98),Z3988⟩,⟨Z645,Z1534,(R Z3017 u124 124),Z4110⟩,⟨Z795,Z1899,Z3594,Z795⟩,⟨Z1058,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3899,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1120 82),Z2330,Z3927⟩,⟨Z377,(R (R (R Z1392 u75 75) u95 95) u123 123),(R u119 Z2727 119),Z4038⟩,⟨Z694,Z1646,(R (R Z3227 u125 125) u128 128),(R Z4150 u124 124)⟩,⟨Z821,(R (R Z1982 u47 47) u55 55),Z3738,Z821⟩⟩,⟨⟨(R u1 Z205 1),Z1190,Z2365,Z3946⟩,⟨(R u65 Z450 65),Z1447,(R u127 (R u119 Z2846 119) 127),(R Z4063 u124 124)⟩,⟨Z735,(R u98 Z1732 98),Z3427,Z735⟩,⟨(R u82 Z907 82),Z2045,Z3806,(R u82 Z907 82)⟩⟩,⟨⟨Z281,Z1226,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3968⟩,⟨(R u108 Z610 108),Z1504,(R (R Z2960 u123 123) u125 125),Z4090⟩,⟨Z783,(R u108 (R u98 Z1840 98) 108),Z3506,Z783⟩,⟨(R u82 Z999 82),Z2117,Z3866,(R u82 Z999 82)⟩⟩,⟨⟨Z331,(R u18 Z1290 18),(R u59 Z2603 59),Z3998⟩,⟨Z650,Z1539,(R u63 (R u59 Z3029 59) 63),Z4126⟩,⟨Z805,Z1905,Z3614,Z805⟩,⟨Z1069,(R u108 (R u107 Z2256 107) 108),Z3905,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),Z2285,Z3913⟩,⟨Z340,(R u82 Z1323 82),Z2652,Z4008⟩,⟨Z657,Z1546,(R (R Z3097 u44 44) u64 64),Z4132⟩,⟨Z810,(R u98 Z1936 98),Z3620,Z810⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1153 u31 31) u55 55),Z2341,Z3933⟩,⟨Z401,Z1407,Z2755,(R Z4048 u124 124)⟩,⟨Z707,(R (R Z1656 u95 95) u128 128),Z3323,(R (R Z4156 u115 115) u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z3759,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1200,Z2371,Z3953⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),(R (R Z2880 u55 55) u64 64),Z4070⟩,⟨(R (R Z772 u75 75) u111 111),(R u98 Z1740 98),Z3462,(R (R Z772 u75 75) u111 111)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2057,Z3826,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z300,Z1259,Z2512,(R Z3975 u115 115)⟩,⟨Z622,Z1516,Z2978,(R Z4099 u124 124)⟩,⟨Z788,Z1880,Z3542,Z788⟩,⟨Z1021,(R u98 Z2148 98),Z3877,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1107 82),(R (R Z2302 u47 47) u61 61),Z3918⟩,⟨Z344,(R u82 Z1331 82),Z2665,Z4016⟩,⟨Z663,Z1606,(R (R Z3199 u61 61) u64 64),(R Z4139 u124 124)⟩,⟨Z814,(R u98 Z1948 98),Z3661,Z814⟩⟩,⟨⟨Z172,(R u119 Z1168 119),Z2357,Z3937⟩,⟨(R u1 Z414 1),Z1423,Z2793,Z4053⟩,⟨Z718,(R u98 (R u65 Z1689 65) 98),Z3331,Z4161⟩,⟨(R u82 (R u65 Z864 65) 82),Z2025,Z3763,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1211,Z2377,Z3957⟩,⟨(R Z511 u66 66),(R (R Z1496 u95 95) u125 125),(R u119 Z2889 119),Z4076⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u107 Z1781 107),Z3488,(R (R (R Z776 u75 75) u95 95) u111 111)⟩,⟨Z951,(R u107 Z2093 107),Z3831,Z951⟩⟩,⟨⟨Z315,Z1273,(R u34 (R u18 Z2561 18) 34),Z3980⟩,⟨Z634,Z1530,Z2998,Z4105⟩,⟨Z792,Z1892,Z3561,Z792⟩,⟨Z1048,(R u108 (R u98 Z2158 98) 108),Z3895,Z1048⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1114 82),(R (R Z2326 u111 111) u125 125),Z3923⟩,⟨Z350,Z1369,(R (R Z2722 u55 55) u61 61),(R Z4032 u124 124)⟩,⟨Z669,(R (R Z1630 u31 31) u64 64),(R (R Z3224 u125 125) u128 128),Z4144⟩,⟨Z818,Z1958,Z3706,Z818⟩⟩,⟨⟨(R Z193 u66 66),Z1185,Z2362,Z3942⟩,⟨(R u65 Z437 65),Z1432,(R u127 (R u119 Z2834 119) 127),(R Z4059 u115 115)⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),Z3375,(R Z4167 u124 124)⟩,⟨(R u82 Z902 82),Z2041,Z3774,(R u82 Z902 82)⟩⟩,⟨⟨Z275,Z1222,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3964⟩,⟨Z565,Z1501,Z2948,Z4080⟩,⟨Z780,(R u98 Z1829 98),Z3496,Z780⟩,⟨(R u18 Z981 18),(R u107 Z2106 107),Z3854,(R u18 Z981 18)⟩⟩,⟨⟨Z328,Z1282,(R u98 (R u82 Z2587 82) 98),Z3992⟩,⟨Z646,Z1535,(R u63 (R u59 Z3019 59) 63),(R Z4112 u124 124)⟩,⟨Z796,Z1900,Z3595,Z796⟩,⟨Z1059,(R u108 (R u107 Z2250 107) 108),Z3900,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1121 82),Z2331,Z3928⟩,⟨Z378,(R (R (R Z1393 u75 75) u95 95) u123 123),(R u119 Z2738 119),Z4040⟩,⟨Z695,Z1649,(R Z3229 u128 128),Z4152⟩,⟨Z823,(R (R Z1983 u47 47) u55 55),Z3739,Z823⟩⟩,⟨⟨(R u1 Z206 1),Z1191,Z2367,Z3948⟩,⟨(R u65 Z452 65),Z1455,(R u127 (R u119 Z2847 119) 127),Z4064⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1735 98),Z3452,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z909 82),Z2051,Z3809,(R u82 Z909 82)⟩⟩,⟨⟨Z283,Z1228,(R (R Z2461 u44 44) u64 64),Z3969⟩,⟨(R u108 Z611 108),Z1506,(R (R Z2961 u123 123) u125 125),(R Z4091 u115 115)⟩,⟨Z784,Z1852,Z3521,Z784⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3868,(R u82 Z1000 82)⟩⟩,⟨⟨Z332,(R u18 Z1293 18),(R u59 Z2608 59),Z4000⟩,⟨Z651,Z1540,(R u63 (R u59 Z3036 59) 63),(R Z4127 u115 115)⟩,⟨Z806,(R u34 Z1917 34),Z3615,Z806⟩,⟨Z1072,(R u108 (R u107 Z2258 107) 108),Z3906,Z1072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
