import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136903762043093) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 85772310036618) (lf 15906726093) (lf 85772310036618) (lf 85772310036618)) (node (lf 1548437) (lf 737310) (lf 1548437) (lf 1548437)) (lf 1630279)) (node (node (lf 1138699) (lf 15101305037) (lf 1138699) (lf 1138699)) (node (lf 35736342749209) (lf 2007157) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622839) (lf 113261912113206) (lf 16711622839) (lf 16711622839)) (lf 927853687049044106)) (node (node (lf 114909770817679) (lf 123709890896033) (lf 114909770817679) (lf 114909770817679)) (node (lf 127005338427527) (lf 16376496316) (lf 127005338427527) (lf 127005338427527)) (node (lf 1548475) (lf 131953878499386) (lf 1548475) (lf 1548475)) (lf 132506252353743)) (node (node (lf 100615582834823) (lf 132506789404873) (lf 100615582834823) (lf 100615582834823)) (node (lf 132503030849681) (lf 117657945423896) (lf 132503030849681) (lf 132503030849681)) (lf 106115557105825) (lf 14832836821))) (node (node (node (lf 1597579) (lf 136904298930377) (lf 1597579) (lf 1597579)) (node (lf 121506840682645) (lf 132507057856721) (lf 121506840682645) (lf 121506840682645)) (node (lf 1499191) (lf 15704342558) (lf 1499191) (lf 1499191)) (lf 127008023060679)) (node (node (lf 11476885643) (lf 1008927826794610844) (lf 11476885643) (lf 11476885643)) (node (lf 53330676293661) (lf 2007283) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711688377) (lf 126456051843126) (lf 16711688377) (lf 16711688377)) (lf 15906611405)) (node (node (lf 10403111059) (lf 133606435250403) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715851) (lf 3187075) (lf 129204361715851) (lf 129204361715851)) (node (lf 532539) (lf 117660629778496) (lf 532539) (lf 532539)) (lf 132505178546321)) (node (node (lf 963853893275631750) (lf 136355080093896) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12282388627) (lf 100066027552796) (lf 12282388627) (lf 12282388627)) (lf 106115489988768) (lf 48384350765126))) (node (node (node (lf 10134610055) (lf 9150593986187708924056) (lf 10134610055) (lf 10134610055)) (node (lf 2080595991) (lf 132506990543024) (lf 2080595991) (lf 2080595991)) (node (lf 100617327796375) (lf 100067235512366) (lf 100617327796375) (lf 100617327796375)) (lf 13490512009)) (node (node (lf 112160656171146) (lf 15034138830) (lf 112160656171146) (lf 112160656171146)) (node (lf 123708011454621) (lf 66527433523256) (lf 123708011454621) (lf 123708011454621)) (node (lf 103366643826858) (lf 136351656640566) (lf 103366643826858) (lf 103366643826858)) (lf 936862535504150670)) (node (node (lf 14161240211) (lf 57181517430822) (lf 14161240211) (lf 14161240211)) (node (lf 97318524510351) (lf 105562780467216) (lf 97318524510351) (lf 97318524510351)) (node (lf 483383) (lf 128655746220096) (lf 483383) (lf 483383)) (lf 63228026216531)) (node (node (lf 7969822190145161576596) (lf 58830449360938) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 133603213631667) (lf 286750) (lf 133603213631667) (lf 133603213631667)) (lf 1663171) (lf 119311441748119))) (node (node (node (lf 13355901063) (lf 1810525) (lf 13355901063) (lf 13355901063)) (node (lf 18144022470673) (lf 134156727894226) (lf 18144022470673) (lf 18144022470673)) (node (lf 100617260679318) (lf 113261375242286) (lf 100617260679318) (lf 100617260679318)) (lf 15638012041)) (node (node (lf 113811198713999) (lf 53332488618016) (lf 113811198713999) (lf 113811198713999)) (node (lf 1008894837687255184) (lf 136905573990584) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12953559227) (lf 117660227125306) (lf 12953559227) (lf 12953559227)) (lf 62127843434513)) (node (node (lf 47830836387863) (lf 127558852591782) (lf 47830836387863) (lf 47830836387863)) (node (lf 96768768655502) (lf 10200793112) (lf 96768768655502) (lf 96768768655502)) (node (lf 450591) (lf 131955220676686) (lf 450591) (lf 450591)) (lf 963886882651390098)) (node (node (lf 50029859676187) (lf 129758144512170) (lf 50029859676187) (lf 50029859676187)) (node (lf 1466517) (lf 12885426206) (lf 1466517) (lf 1466517)) (lf 1679555) (lf 66526963769431)))) (node (node (node (node (lf 1138823) (lf 136903762043081) (lf 1138823) (lf 1138823)) (node (lf 1286173) (lf 16175177933) (lf 1286173) (lf 1286173)) (node (lf 2007229) (lf 15033171998) (lf 2007229) (lf 2007229)) (lf 56630687899719)) (node (node (lf 13624254603) (lf 15101304989) (lf 13624254603) (lf 13624254603)) (node (lf 53328528793625) (lf 16712114419) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719513) (lf 117659958689846) (lf 106115288719513) (lf 106115288719513)) (lf 1053954476615417994)) (node (node (lf 7674566190327676371080) (lf 1013430876934635680) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1400875) (lf 16376365244) (lf 1400875) (lf 1400875)) (node (lf 12685107357) (lf 136351925076026) (lf 12685107357) (lf 12685107357)) (lf 132505178595473)) (node (node (lf 118209782161559) (lf 136905372803273) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607889) (lf 123155503644696) (lf 132504104607889) (lf 132504104607889)) (lf 106115288670369) (lf 16443449557))) (node (node (node (lf 1597587) (lf 136904298930329) (lf 1597587) (lf 1597587)) (node (lf 121508719763613) (lf 132507057856689) (lf 121508719763613) (lf 121508719763613)) (node (lf 3825655859) (lf 16107044894) (lf 3825655859) (lf 3825655859)) (lf 127008023044231)) (node (node (lf 13624369291) (lf 1843415) (lf 13624369291) (lf 13624369291)) (node (lf 53328528744465) (lf 2040053) (lf 53328528744465) (lf 53328528744465)) (node (lf 16711622809) (lf 128655075131446) (lf 16711622809) (lf 16711622809)) (lf 15906480269)) (node (node (lf 12013723795) (lf 128658297348290) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022219) (lf 9663922192) (lf 129205167022219) (lf 129205167022219)) (node (lf 532535) (lf 12885639232) (lf 532535) (lf 532535)) (lf 8855446076609772716176)) (node (node (lf 88520954929301) (lf 136355549880520) (lf 88520954929301) (lf 88520954929301)) (node (lf 16308953267) (lf 102265050841116) (lf 16308953267) (lf 16308953267)) (lf 106115221553312) (lf 48384350765078))) (node (node (node (lf 11208351879) (lf 50583642456090) (lf 11208351879) (lf 11208351879)) (node (lf 144132232251097102) (lf 132506722107568) (lf 144132232251097102) (lf 144132232251097102)) (node (lf 101167352135846) (lf 102266258800686) (lf 101167352135846) (lf 101167352135846)) (lf 14564335817)) (node (node (lf 43432789811215) (lf 1843297) (lf 43432789811215) (lf 43432789811215)) (node (lf 106113677861009) (lf 136904835801273) (lf 106113677861009) (lf 106113677861009)) (node (lf 103366643826842) (lf 105565599039546) (lf 103366643826842) (lf 103366643826842)) (lf 1712209)) (node (node (lf 14161436819) (lf 127008828350631) (lf 14161436819) (lf 14161436819)) (node (lf 97318524477583) (lf 113259361976336) (lf 97318524477583) (lf 97318524477583)) (node (lf 483375) (lf 131954281152576) (lf 483375) (lf 483375)) (lf 50033618214931)) (node (node (lf 7969822186296669536392) (lf 130307900334283) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 133603213598867) (lf 11677319198) (lf 133603213598867) (lf 133603213598867)) (lf 1728707) (lf 14564384919))) (node (node (node (lf 13356032135) (lf 53332555817037) (lf 13356032135) (lf 13356032135)) (node (lf 35736342749213) (lf 134156727894194) (lf 35736342749213) (lf 35736342749213)) (node (lf 1515577) (lf 102266795671606) (lf 1515577) (lf 1515577)) (lf 58829979639883)) (node (node (lf 113811198697611) (lf 53332220182560) (lf 113811198697611) (lf 113811198697611)) (node (lf 1368103) (lf 136904768684216) (lf 1368103) (lf 1368103)) (node (lf 106115557187741) (lf 12482986042) (lf 106115557187741) (lf 106115557187741)) (lf 62128917192721)) (node (node (lf 47832447000599) (lf 127008761233574) (lf 47832447000599) (lf 47832447000599)) (node (lf 96218677297294) (lf 100065759117336) (lf 96218677297294) (lf 96218677297294)) (node (lf 385055) (lf 123159664394326) (lf 385055) (lf 385055)) (lf 1089987672217763986)) (node (node (lf 50031738724379) (lf 129207784521898) (lf 50031738724379) (lf 50031738724379)) (node (lf 2007219) (lf 1597470) (lf 2007219) (lf 2007219)) (lf 1679561) (lf 53332287348761)))) (node (node (node (node (lf 1204359) (lf 136904298930389) (lf 1204359) (lf 1204359)) (node (lf 121506840682651) (lf 131957302051020) (lf 121506840682651) (lf 121506840682651)) (node (lf 2007189) (lf 827422) (lf 2007189) (lf 2007189)) (lf 56630687948871)) (node (node (lf 10403045515) (lf 14832803997) (lf 10403045515) (lf 10403045515)) (node (lf 53330676293663) (lf 16712114419) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184567) (lf 12214550582) (lf 136902151184567) (lf 136902151184567)) (lf 14832738507)) (node (node (lf 7674638247921714299016) (lf 1859683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816082649227) (lf 3162371) (lf 102816082649227) (lf 102816082649227)) (node (lf 1581245) (lf 13087801408) (lf 1581245) (lf 1581245)) (lf 132506252353741)) (node (node (lf 118209782145171) (lf 136355549880550) (lf 118209782145171) (lf 118209782145171)) (node (lf 131953275027600) (lf 136349643374616) (lf 131953275027600) (lf 131953275027600)) (lf 106115490054320) (lf 16443482325))) (node (node (node (lf 106662426919046) (lf 136903761928345) (lf 106662426919046) (lf 106662426919046)) (node (lf 8117414155484147122316) (lf 132506990739664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107957911) (lf 16241279006) (lf 101717107957911) (lf 101717107957911)) (lf 8486430125394151096454)) (node (node (lf 13624500363) (lf 1843407) (lf 13624500363) (lf 13624500363)) (node (lf 53330676293657) (lf 66528238960696) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 131953610063926) (lf 1531963) (lf 1531963)) (lf 1695823)) (node (node (lf 14161207443) (lf 133056343859394) (lf 14161207443) (lf 14161207443)) (node (lf 128654538793098) (lf 100065222246416) (lf 128654538793098) (lf 128654538793098)) (node (lf 532527) (lf 123158187999296) (lf 532527) (lf 532527)) (lf 1728595)) (node (node (lf 88520954929289) (lf 1925227) (lf 88520954929289) (lf 88520954929289)) (node (lf 16308986035) (lf 105563585773596) (lf 16308986035) (lf 16308986035)) (lf 680003) (lf 48384350666774))) (node (node (node (lf 13355835527) (lf 50583642390554) (lf 13355835527) (lf 13355835527)) (node (lf 1318945) (lf 1990771) (lf 1318945) (lf 1318945)) (node (lf 101167352135830) (lf 105564793733166) (lf 101167352135830) (lf 101167352135830)) (lf 15638077641)) (node (node (lf 96216999387275) (lf 53332488683600) (lf 96216999387275) (lf 96216999387275)) (node (lf 123708011454617) (lf 136905574121688) (lf 123708011454617) (lf 123708011454617)) (node (lf 103366643761306) (lf 13087752250) (lf 103366643761306) (lf 103366643761306)) (lf 62128917192783)) (node (node (lf 1237015) (lf 127558852821190) (lf 1237015) (lf 1237015)) (node (lf 96768768688294) (lf 131951059927056) (lf 96768768688294) (lf 96768768688294)) (node (lf 483359) (lf 133053792796736) (lf 483359) (lf 483359)) (lf 133605092925651)) (node (node (lf 7969822190145161560200) (lf 130307900334251) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515699) (lf 12214255646) (lf 1515699) (lf 1515699)) (lf 1859779) (lf 972895731106496662))) (node (node (node (lf 109960827576454) (lf 53332555816989) (lf 109960827576454) (lf 109960827576454)) (node (lf 53328528793629) (lf 134156727763122) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953526455) (lf 105565330604086) (lf 12953526455) (lf 12953526455)) (lf 113813212455051)) (node (node (lf 113811198697607) (lf 15101304993) (lf 113811198697607) (lf 113811198697607)) (node (lf 100617059360903) (lf 16443613405) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559227) (lf 123157785346106) (lf 12953559227) (lf 12953559227)) (lf 132505178595533)) (node (node (lf 47832447049751) (lf 1908841) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783057) (lf 102264782405656) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557171377) (lf 136353804124246) (lf 106115557171377) (lf 106115557171377)) (lf 14564368595)) (node (node (lf 102814874558611) (lf 1941613) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548473) (lf 13825064990) (lf 1548473) (lf 1548473)) (lf 1745097) (lf 66526426882073)))) (node (node (node (node (lf 1597575) (lf 136903762026649) (lf 1597575) (lf 1597575)) (node (lf 121506572230797) (lf 1974385) (lf 121506572230797) (lf 121506572230797)) (node (lf 1098981675520901268) (lf 15435874334) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 56630687883271)) (node (node (lf 11476787339) (lf 14832738461) (lf 11476787339) (lf 11476787339)) (node (lf 35736342732825) (lf 16443662549) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526425) (lf 123157516910646) (lf 12953526425) (lf 12953526425)) (lf 14832771277)) (node (node (lf 10134659219) (lf 63229100089443) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 3178821) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953559197) (lf 113262583201856) (lf 12953559197) (lf 12953559197)) (lf 132506252353737)) (node (node (lf 118209782145159) (lf 131957033582792) (lf 118209782145159) (lf 118209782145159)) (node (lf 12550856883) (lf 10469228572) (lf 12550856883) (lf 12550856883)) (lf 106115490054304) (lf 1761367))) (node (node (node (lf 10134560903) (lf 8265118743802991411352) (lf 10134560903) (lf 10134560903)) (node (lf 2214846487) (lf 132506990739632) (lf 2214846487) (lf 2214846487)) (node (lf 101717107859607) (lf 16643981342) (lf 101717107859607) (lf 101717107859607)) (lf 15638012103)) (node (node (lf 112159850864778) (lf 1761487) (lf 112159850864778) (lf 112159850864778)) (node (lf 106113677893777) (lf 66528238829624) (lf 106113677893777) (lf 106113677893777)) (node (lf 102816351084699) (lf 133053121708086) (lf 102816351084699) (lf 102816351084699)) (lf 43985767317518)) (node (node (lf 12013756563) (lf 133056612294850) (lf 12013756563) (lf 12013756563)) (node (lf 97318524510375) (lf 102264245534736) (lf 97318524510375) (lf 97318524510375)) (node (lf 532511) (lf 126456722931776) (lf 532511) (lf 532511)) (lf 50033618231379)) (node (node (lf 119307817394327) (lf 59380809351242) (lf 119307817394327) (lf 119307817394327)) (node (lf 102816619585683) (lf 123155772080156) (lf 102816619585683) (lf 102816619585683)) (lf 1630403) (lf 47834259308566))) (node (node (node (lf 11208417415) (lf 50033282596890) (lf 11208417415) (lf 11208417415)) (node (lf 18144022470681) (lf 63779392733234) (lf 18144022470681) (lf 18144022470681)) (node (lf 101167352037526) (lf 13087653934) (lf 101167352037526) (lf 101167352037526)) (lf 15638143177)) (node (node (lf 96216999387271) (lf 53332488683552) (lf 96216999387271) (lf 96216999387271)) (node (lf 123708011454609) (lf 136905574121656) (lf 123708011454609) (lf 123708011454609)) (node (lf 102816283967642) (lf 113262180548666) (lf 102816283967642) (lf 102816283967642)) (lf 53331750412305)) (node (node (lf 30238650343447) (lf 127558852821158) (lf 30238650343447) (lf 30238650343447)) (node (lf 96768768688270) (lf 85772107743256) (lf 96768768688270) (lf 96768768688270)) (node (lf 450607) (lf 136352327729216) (lf 450607) (lf 450607)) (lf 133605092909203)) (node (node (lf 1269787) (lf 129758144512202) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 12482723870) (lf 1548467) (lf 1548467)) (lf 11953940565911115726914) (lf 1777753))) (node (node (node (lf 109961364447366) (lf 15101305045) (lf 109961364447366) (lf 109961364447366)) (node (lf 18144022437905) (lf 133605831098546) (lf 18144022437905) (lf 18144022437905)) (node (lf 12416639129) (lf 13087719478) (lf 12416639129) (lf 12416639129)) (lf 129206509461643)) (node (node (lf 927820697673220230) (lf 15101206689) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 127005875364007) (lf 16376496348) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685107357) (lf 128655343566906) (lf 12685107357) (lf 12685107357)) (lf 132505178595529)) (node (node (lf 100615582834835) (lf 66528037642343) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 105563317338136) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557171361) (lf 136354475212896) (lf 106115557171361) (lf 106115557171361)) (lf 14832804051)) (node (node (lf 102814874558603) (lf 16175177963) (lf 102814874558603) (lf 102814874558603)) (node (lf 2007225) (lf 14362001438) (lf 2007225) (lf 2007225)) (lf 116561924391106) (lf 66526963769369)))))
set_option maxRecDepth 65536 in
private def p1872411 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36a0c9c19302fd 0x2f408b4361818e 0x2ac11d436380c2 0x56417c43658376) (w 0x3cc006431d863a 0x94612f825086cf 0xa321b4c25f0561 0x2fc12b436b84fe)) (q (w 0x5460a882f686db 0x5fa1b7c3450019 0xbe2110c221043e 0x321b8c14902aa) (w 0x7e41984373863e 0xc6a1bac3270646 0xec06d43778272 0x9406d4379818a))) (q (q (w 0x52e0a582f486f7 0x4c21bec2a30571 0x5921bfc1330052 0x71c110438181be) (w 0x74410943838616 0xe1e07b8112870b 0xc4e17981550625 0xc4c0ad815305ed)) (q (w 0xc4e05f838682a7 0xd521c3c0bf04b1 0x534179438983a2 0x56c18a414d85f2) (w 0x96a0a6c14d029e 0xc2a18ac16f02ea 0x4d21c5c30704a2 0x321bdc0c506f6)))) (q (q (q (w 0x91c1844317862e 0xe2c187438d861a 0xa3c0ca82688717 0x39c098428f8522) (w 0x3bc08a438f8272 0x3f4099439180be 0xb24162439381ea 0xb2606f8292858b)) (q (w 0x9ea0dfc1bf02fd 0xc2a1cac0290056 0x514161439781be 0xe6e130828c8733) (w 0xb0a1cec25d0561 0x97c156439f827a 0x9461288356855b 0xd5a1d0c20902fd))) (q (q (w 0x32406d43a38572 0x916122826e874b 0x5dc00082c5058d 0x5de0e3817e8003) (w 0x8ea0e3c0f10231 0x7ec11b426f8376 0xa7e078829e858b 0x2163c0e90229)) (q (w 0xe82000c1d3039e 0x7140bb41cf840a 0x66c03c821482ef 0x74e0cd8270838b) (w 0x81607d81030261 0xa6a138c1ff0561 0x5140b343a181e2 0xea602a81ec874f))))) (q (q (q (q (w 0x6ba1d5c1fd03d9 0xae20d7c033036e 0x51c0b343ad81ea 0xebe10e8236828f) (w 0xc421d8c1b70475 0x2b411b43b382b2 0x7a60c281e8815b 0x8da15fc2a3057d)) (q (w 0x3dc16040a38146 0x9dc01681a0876b 0xecc179402d84f2 0x45400b81128343) (w 0xbce09282b884f3 0x762126c1750499 0x5cc0ed41d982e6 0x5be0b7818c83b7))) (q (q (w 0xe0a0c6c1710345 0x57418941a385f6 0x60b6800082bb 0x320b6c1750495) (w 0x6a4148424b85f6 0xe0e01480cc8627 0xece09980290101 0x7621dbc19b042d)) (q (w 0x14c0ec43b9809a 0x91613e82448777 0x9f609983830261 0xef60328067062d) (w 0x7a21dfc0130019 0x7340f541e983a2 0xf0e03c80928783 0x3f416143c58066)))) (q (q (q (w 0x894113817e878f 0x62413082548793 0x95607181688313 0x9da1e5c11f0229) (w 0x75414c42778492 0xaa414d43cd854e 0x63c12b43cf81d6 0x4f409a418f84b6)) (q (w 0x9dc0d2802c87a3 0x3b414d402d8492 0x1fc09a41a58552 0xe0e1c1813284ef) (w 0x8e21e9c0f10225 0x4940b243d5836a 0x80c100817e87af 0x834103817e8403))) (q (q (w 0x7840d3819282ff 0xaac0a082c28327 0x81e07781188407 0x4fe09f80e70265) (w 0x32c1de80e70229 0xef60788132841b 0xa9615280ed0539 0xafc16081430451)) (q (w 0x3f416042bf8546 0xa641dd829a87b3 0xf6e08181328777 0x6fa1eec17d0451) (w 0x89416141bd837a 0xf7e0e881ea837f 0xf7a1b3c3670265 0xaac15c43e180b2)))))) (q (q (q (q (q (w 0xf960c982b487c7 0x9aa1f3c21d0429 0x6ec11c43e9832e 0x5c026800c87d7) (w 0xfb607b82c2809b 0xa62109c21d0425 0x35a0f1c1e303ba 0x31c09a43ef81c2)) (q (w 0xfce0aa831a87e3 0xb0a0eec1dd0771 0x3cc09943b98432 0x4d4027813087eb) (w 0x8560cd8214809f 0x45a1fbc04b0019 0x6a411443f9817e 0x96a1fdc2c30582))) (q (q (w 0xb0200ac013002a 0xa041da43fd850a 0x5cc10083ba876b 0xa8c14d8299076a) (w 0xa8c14d83ad03c6 0x56c0ab82f483c7 0x5460a882f482af 0x35c06a8025077d)) (q (w 0xeb60ac83f28533 0x66c1f343b582a2 0x55e0ab81a08777 0x68609a804f0531) (w 0x52e18e814f0295 0x46214cc127023e 0xd2218ec0bd00c2 0x4c21dfc34f030a)))) (q (q (q (w 0x77c0ec43e781fa 0xf9e07a83e683b3 0x6de0db81bb06b1 0xec20bbc1770525) (w 0x2f408c435983fe 0xfce15182c08763 0xa12123c2470651 0xb0406383ff8352)) (q (w 0x100e1f384018586 0x504098440581fe 0xdde1bb8166880f 0xdce1b981590495) (w 0xc9a204c0c704f5 0xc2a205c30302b2 0xab4196c32d02b2 0xfd4028829c855b))) (q (q (w 0xb041ff82c280a3 0x52c096837687eb 0x37c201437782b2 0x4e41bb80ff02ae) (w 0x52c09c81690296 0xffe09e816886ef 0x100e09c840502cd 0x100a202c22b0605)) (q (w 0xffc0a5815701be 0x5c06c440d8296 0x44c1fb840f8022 0x65c1334411822e) (w 0x4ca133c2b70572 0x3ec08182050052 0x105609e81648827 0x105e15581410581))))) (q (q (q (q (w 0xae409481210295 0x20c119822903c2 0x20c11083028107 0xa4c13183c905ce) (w 0x80c0d482ab05f6 0xa241f24083882e 0x2b417c423385f6 0x5fc09482d907cb)) (q (w 0xbec15a82b703ee 0xad20bfc2190556 0x5fc18182210412 0x6a411980830516) (w 0xbec1558203082e 0x5fe1c682968107 0xaac15c812906e1 0xe02104c08305ee))) (q (q (w 0x54c1b88221828a 0x20c17b82b30467 0x3f415b40838412 0x73c0568302852f) (w 0xbec10c81f70506 0x4ac16c812905f2 0x64c14682ab056e 0x4ae041820905f6)) (q (w 0x4ac15582970585 0x3f411940838106 0xbdc0c9c2c30257 0x4ae09582f6839f) (w 0x2b610c81fd0159 0xb2a104c1c30171 0x8dc04a80ab04aa 0x8ca055c21905b2)))) (q (q (q (w 0xbe2119c151023a 0x73c09580ad0156 0xbda095c2d903fa 0x85417e41cf8466) (w 0xdac1848219045a 0xc0403d82870346 0x64c11182e705ee 0xc3c17b812b0606)) (q (w 0xb24066407b85fe 0x9fc09881330052 0xe040ab412b8582 0xc0a0c9c0e701ea) (w 0x4ac0d981a3046a 0xbfc0fe82870326 0xb0c10c830f05b2 0x4ae041807b0282))) (q (q (w 0x20406780490231 0xc0c10f822302ee 0x4c409980c5015a 0xbe40a6814b01ce) (w 0x1ec0a082c30256 0x20c18782fb05fe 0x2ac161407b85b2 0xb6418181ff0282)) (q (w 0x7fc1f28083061e 0xb64041830f0606 0x8ac0a082c30432 0xacc1f4407b80f6) (w 0x1c614c80708107 0xed2055c19504d5 0x4741d340ad825a 0x5de09282ba8257))))))) (q (q (q (q (q (q (w 0x6560fc81fd05c5 0x65417281fb06bd 0xd6c0ff82e0832b 0xb2a0cac19506ba) (w 0x59418580dd07d6 0x9c06a41a38702 0x35615582f2804f 0xc0c0ff81b3861e)) (q (w 0x35210ac2d903ee 0x3561b880ad03ee 0xc3c0fe822b05fd 0x2b410a82d901aa) (w 0xe9a06ac15506e2 0xc3a10ac299016a 0xbfc0cc81f902ee 0x1d40308063003a))) (q (q (w 0x5ac06e810100e2 0x854181829902ce 0x3ac0ed407183ee 0xbfc0fa811500a6) (w 0x6440bb830f03f2 0xc0c14c817d0332 0x1c403681f7042a 0x5440a482f902a6)) (q (w 0x14e06a8155025a 0x14c08b80bd0039 0x1c4059829900da 0x3540a482f902a6) (w 0x760aa812d02a2 0x7dc08a80f900e5 0xbfc0fc81b280a7 0xc0c00e805300c6)))) (q (q (q (w 0x35414c81f7042a 0x5240aa82f902a2 0x9c06c401d825a 0xbe0d5802e804f) (w 0xfda029c1590611 0x1b60998135018a 0x132038c175049d 0x7c40ee404d82e6)) (q (w 0x1d61bb83ac80e7 0x14206ac0670761 0x3dc0c9405181e6 0x3e6063820c81e7) (w 0x40606780ff02c9 0x5920a4c139009e 0x5de08e8151828a 0x5f6125800b0821))) (q (q (w 0xdc40aa812d039d 0x5f400881168323 0x99a0bec0d9004e 0x4b40a94193817e) (w 0x5f40818192825b 0xdc409283d7025a 0x496056819102aa 0x9aa0c9c193022d)) (q (w 0x45a0c7c257031e 0x6ce0568371023a 0x441fb811d0225 0xc5406c80270366) (w 0xc1a0d9c371015a 0x554185830f06d2 0x46c0928191003a 0x2b40d9815502fa))))) (q (q (q (q (w 0xc0c05b82ca82fb 0xb620d9c1b50372 0x5441b841cf86ca 0xc1c12f82b10236) (w 0x5f405f830b061e 0x644056801d02aa 0xb2a092c12d024a 0x5540dd837101ba)) (q (w 0x85a0a8c12d024a 0xec125417d83a2 0xf7c1804191807a 0x6e411682fc8377) (w 0xdc418180dd0596 0x4b4092815502a2 0x76e074811282a3 0xe2a0e7c05f039d))) (q (q (w 0x45405d80fb04ce 0x4741fc8287022e 0x2b4096837102aa 0x67c0ce83fc83bb) (w 0x3a40c0824b0362 0x34c05e80f701f6 0xa1c08b811503ba 0x2b4092812d023a)) (q (w 0x20cec15506e2 0x60c0f582350436 0xbc40a8801d030e 0x8bc17f8301060a) (w 0x8b4181819d00aa 0x7b2000c02102aa 0x73c1254021803a 0x2fc18380210002)))) (q (q (q (w 0xb2c056801d017a 0x494096837101ba 0x8bc17f822d0606 0x60ce805502aa) (w 0x44c07583df0619 0xbfc0ce80550002 0x47400e822f0602 0x61b880ad02aa)) (q (w 0x87404a814705cd 0x47400e82350476 0xc041b880ad02aa 0x5460aa802182a2) (w 0xbfc0c283a903b9 0x544181801d0456 0x60aa800105fa 0x3ec00ec23d0585))) (q (q (w 0x2fc0ae811302ce 0x5441818001060e 0x554092812d023a 0x59a000c371015a) (w 0x2b408e8145047e 0xc0a000c00106e2 0x600081550042 0xdc2010c39d070d)) (q (w 0x4940968001072e 0x4e41c0400182aa 0x417b811d015b 0x405682f6824b) (w 0x5460ff82ae825b 0x1ea0aec25d04e1 0xbdc08d80ff073a 0xa6416c81ff0002)))))) (q (q (q (q (q (w 0x60e2058129061e 0x760af80ff0039 0x49609681250306 0xbdc09280df07fd) (w 0x1e41dd41258002 0x1052096c32b064a 0x1d20c1c0df0532 0x1d606f816b023a)) (q (w 0x8820b5c199003d 0x60c1da4187823a 0x90404280b88333 0x3fc14982c30726) (w 0xc0408392833b 0x9c420580b1000a 0x36401b819d04ba 0xcc408d82db00ea))) (q (q (w 0xe040cc80df0252 0x4940ac83b50272 0x67600e8380806f 0xc9c17481590259) (w 0xd64166412d82b2 0x674193812d015e 0xdc00980d7018e 0xcc416d8075012a)) (q (w 0xe040cc80df0252 0x4940ac83b50272 0xa4c0df81bc8027 0x5ec0c681b0806f) (w 0x2be00182690512 0x2bc14980370411 0x6c063828f033a 0xf406c80d70182)))) (q (q (q (w 0x4a407f80130642 0x37c00381390702 0xed4092807502b2 0x70405c40138332) (w 0x6ac018401b8386 0x11601c80448063 0xc4022801d0171 0x6c149829102d6)) (q (w 0x31406f819900ea 0xed409c83810026 0x574193401d824a 0xcc400e80b1006e) (w 0xe0407f81290236 0xb6c03a80df0272 0x2c09281590332 0x4c1da80c506e6))) (q (q (w 0xc8c1dc8384803b 0xe4c03b822b064a 0xe0407f8051065e 0x4c1b983b50272) (w 0xcc201bc12502b2 0x56408d812904e2 0xdc19380ad04ba 0x5640cc82db076a)) (q (w 0x52406c4037824a 0x2dc120803f0586 0xdc149813d025a 0x3141b9807501be) (w 0x741908013076a 0xe0200ec12502b2 0x7409d807d0726 0x4c1da80c506e6))))) (q (q (q (q (w 0xed40128134803b 0xdcc03e83d0815b 0x4c1da813b015a 0x2e2056c0df01ae) (w 0xf4201cc039045a 0x35c1da8025804a 0xa4a057c0df003a 0x2bc01f8041006e)) (q (w 0x7406b80ad0072 0x664092807501be 0x4e4027401d8026 0x9406b403786e6) (w 0xed400e80c701be 0x4c00e80c7006e 0x760c38013876a 0x92a012c0490265))) (q (q (w 0x32c07c803782b6 0x55c08e8153071e 0x4e41c1838e8073 0xde01b8316807f) (w 0x5c0348039007d 0x47408a80250226 0x54c079813902ae 0x104c0834039803a)) (q (w 0x5c01b803900d6 0x3cc08a8113004a 0x4740a9813902ce 0x45200ec01d02ae) (w 0x14040403980c6 0xe3c0678164800b 0x14c195403f8272 0xb9c0ac82e88083)))) (q (q (q (w 0xc040ac832480a7 0x4d4015808080c7 0x56417e402b809e 0x56416640758642) (w 0xed420681b30372 0x2060a5801d065a 0x2b618381590651 0x6d404080b70815)) (q (w 0x7419683b5081a 0x39c09b40818296 0x32e0788130815f 0x3c41e980170229) (w 0x3e60ca823681e7 0x49607381210225 0x103c12580490725 0x534062814b038e))) (q (q (w 0xbfa096c00105ee 0x19418780550756 0x92c0c08125040e 0x417b801504b6) (w 0x6ea00ac29905b2 0x19402a82ff03fa 0xc3414c82d9040e 0x4b400082f70296)) (q (w 0x7a41804135861e 0x1ec185413985fa 0x417b82b104be 0x3fc18782990236) (w 0x4ec1b683068277 0x31c14a80710296 0x5260a6800105ee 0x576187811b0739)))))))) (q (q (q (q (q (q (q (w 0x2fc0b680ff0535 0x31c0a580f1025a 0x4b600082f7029a 0x52c090815d0291) (w 0x5240ff84048293 0xa6416c8121061e 0x49417b41498296 0x64409c41258002)) (q (w 0x494187813503fa 0x52c06c8015060e 0x1c414c82d9018a 0x417b80c7052a) (w 0x560a482ff029a 0xc3c0fe815d0275 0x5405f83070242 0xa6416c814d0296))) (q (q (w 0x4b4186814905fe 0x5340988119019e 0x5600082f7023a 0x4b600080e705ed) (w 0xbdc03d828b0581 0x99409d407b8002 0x7f4038825b060e 0x4d614c82d9061e)) (q (w 0x1ec09a83c10539 0xc3c17f80d903fa 0x3fc06a80110032 0x154087824b024a) (w 0x5406280c70092 0x3f409681310266 0x417b811d029a 0xfd200ac29905b2)))) (q (q (q (w 0x4c063807b81fe 0x52c206815f02ae 0xf9c00082f7002a 0x96200ac00105ee) (w 0xab2092c16d0316 0x4c09e83f50542 0x52c0ab800105ee 0x4d40c78306826b)) (q (w 0xaa403880cf061e 0x1054063813d07ea 0x4c00a800105ee 0x63a09ac14b02ae) (w 0xaa40388139819e 0x1054063813d07ea 0x4c00a800105ee 0x2b209dc14b02ae))) (q (q (w 0x4d4085813b02fe 0xfd415082a9061a 0x4f400982f5018e 0x55c0a5800105ee) (w 0xb0c11e840c815b 0x417b813d040a 0x68c205410b8296 0x81416182190216)) (q (w 0x4f42068095015a 0x52c00a800105ee 0xfac20540ad82ae 0xfd410c80c70216) (w 0xb2c05682ab0406 0x25409e841501ba 0x55c2068013065a 0x5400082f70296))))) (q (q (q (q (w 0xbdc098812d0027 0x9ec14240ad8002 0xbdc0a080ac8217 0x12408a40ad8002) (w 0x50417b412d826e 0x12412541358002 0x4bc0898115002e 0x5400082f70052)) (q (w 0x45200ac0ad0026 0x2fc08940ad80ca 0x5409a81328277 0x4c073800105ee) (w 0x4ca009c00105ee 0xf6c1d040158282 0x52615182b6826b 0xb020aec13d0261))) (q (q (w 0x15c170415f827a 0x16419c405780ba 0xc8a02ec2dd05ee 0x15e02b82db00b2) (w 0x40c20980250019 0x3fc0898115002e 0x53c009401781f6 0x53e0ad801280b3)) (q (w 0x5ae073803f0225 0x5fe05b80dd02d1 0xc640b5c11d02d5 0x1640a78075068e) (w 0xa7203ac001066e 0x82c15c414f81e2 0x3dc07a83808303 0x61e15182c281eb)))) (q (q (q (w 0xf620c6c05705fd 0x9c208418f81fe 0x61c0cb83c8804f 0xfd20a4c37d0292) (w 0x3f408941878556 0xbc04640f781ee 0x1c05e8026805f 0x6460628276804f)) (q (w 0x36a057c07f015d 0x6d416a403d807a 0x4ca0cac1b705a6 0x83a045c08b010a) (w 0xae415b81e1032e 0x15c02d82d8832f 0x5c160405b83ce 0x65411c40178282))) (q (q (w 0x5be0b781f4832b 0xcf20ccc0e70795 0x3b413e415582aa 0xe0018004833b) (w 0x1608f80eb0071 0x47e1bf82790019 0xfd204ec09d05d9 0x3940b241a3828a)) (q (w 0x9e402f800c8357 0xaa41fa41b3822a 0x6ac00e814c836b 0x48c0a281670166) (w 0xb0a059c14d02ae 0x38c05c4123832e 0xd0a071c16702ca 0x4841f1419783fe)))))) (q (q (q (q (q (w 0x65e0cb82dc8357 0x1d202fc05f058d 0x42402d4075845a 0x96025802480b7) (w 0xfa025c0e70269 0x9bc19e403f823a 0x4260008341059e 0x4d619c81f90679)) (q (w 0xd0a0a3c11d028d 0x3740844135826a 0x2b607780ac8213 0x1a4005804900d9) (w 0x44c067813080db 0x6de207806c8263 0xcca0dcc3df06a9 0xe20ddc00100b2))) (q (q (w 0x7fc1a482df0532 0x27417c41bd83f2 0x6fe0ea829c813b 0xb9a0e0c065040d) (w 0x27604e80a9014a 0xd441a583b7068d 0x70e01a83ee8153 0xd1a0e3c0fb07d9)) (q (w 0xa9c0df41cf877e 0x16e02d818c837f 0xbb416f809705f1 0x28605082d6812f) (w 0x2820c6c1a70625 0x26c18140a18136 0x26e04e834d05de 0x9240d483cd0451)))) (q (q (q (w 0x5ec1ee402d805a 0xb6405382e6813b 0xbda04bc0970142 0xcdc19d8219038a) (w 0x28600082eb067e 0x32053c19106cd 0x1fe03f817b80fa 0x32c1de802902f5)) (q (w 0x62c060825a834f 0x6440bd80a68317 0x77c0f2814e814f 0x6460ef82a482f7) (w 0x6fa0e2c3d50681 0xb20eac22901da 0x9840da402d8456 0x29c060818b024a))) (q (q (w 0x5b40d240a78286 0xecc0ae40a7814e 0x6340ea40c1827a 0x38e09e80e302c6) (w 0x38c0b480df0339 0x4f40da822b027a 0x6d2071c3b50296 0x4f407180b30306)) (q (w 0xf22071c3b50296 0x6741da80e3014e 0x29e1da814b027a 0x31c071c0ed02b9) (w 0x75c012816e824b 0x4cc06082110006 0x274076813d037e 0xb409280b30456))))) (q (q (q (q (w 0xb605383b50296 0x2ce0d28275031d 0x4f40ae808b02ce 0x52c053802d01da) (w 0x5041fd402d876a 0xed411582a30322 0x98c14240a7805a 0x4961518201056a)) (q (w 0x4940f1827507cd 0x50c1e482270292 0x89c1128223057e 0xb61da802d014e) (w 0x7240c482450735 0x29c0b683ce814f 0xcfc17b81af059e 0xbdc05281c5067a))) (q (q (w 0xcf419f819b0666 0xcdc05082230792 0xb400082190676 0xef401480ca8143) (w 0x8a40d480168053 0x2840bd822b002f 0x35406640a5805a 0x50c0d380cb0052)) (q (w 0xb405080f1014a 0xb40bd80168053 0x2cc07940178456 0x5c0a181a70196) (w 0xa601680290376 0x1416e81970145 0x864115833d05ee 0x4aa002c001005a)))) (q (q (q (w 0x1407880170116 0x452002c02d0052 0x53c090837d00e6 0xfca00bc2a301e2) (w 0xbcc10081a9028a 0x1415180170376 0xa7c1b94005805a 0x5cc004800b066a)) (q (w 0x40028175000e 0x354032800c800b 0xf9c08a40078232 0x16c17a400981ce) (w 0xe405c400b80ae 0xa60738118802f 0x2a2016c0870085 0xbe40f781ad0122))) (q (q (w 0xd52021c18504da 0xb7a02bc1cd029e 0x87408a8299058a 0xd541f0834a80b7) (w 0x5b40a580ff0742 0x4199814d06c2 0x19617c829905be 0x1ce0fe812106ad)) (q (w 0xa6416f814b00ca 0x3409080ac80cb 0x52c1a2814d017a 0xd32043c0010666) (w 0x21c1ab81bd0456 0x53405e800d01de 0x4199814b068a 0x340778014810f))))))) (q (q (q (q (q (q (w 0x52c1a2814d017a 0xd3200ac0010666 0xbb404b822b075e 0x2b403e82990696) (w 0xd140068087002a 0x53405e80010666 0x1fc09f40158296 0xccc1a28029017a)) (q (w 0x1fe0a5814d0002 0x419980c50029 0xccc0738407029a 0xdea00ac14b0002) (w 0x36c008836f01ee 0x540e0814d0012 0x21e00083330296 0x21c06280e7000d))) (q (q (w 0x41998345002a 0x6e2003c14b029a 0x1b40fd8103029e 0xd2402681b305be) (w 0x4440878055017a 0xccc1a6834b000e 0x52c0a683450002 0xf7c02b8212802b)) (q (w 0xe8a026c0010666 0x1dc02681f703f2 0x104c057813705da 0x43c0888015018a) (w 0xd24000833300aa 0x5341a6834b000e 0x31400440158296 0x52c0a680010666)))) (q (q (q (w 0x34077805a8013 0x1fc176809b0012 0xccc1a280bd002a 0xd240a5814d0002) (w 0x261a6834b000e 0x5601e803b0019 0xb7c0e881fb03d5 0xfdc078836306aa)) (q (w 0x41998345021a 0x1c1a4814b029a 0xe741ab403d80aa 0x640328121070e) (w 0x5340a580290022 0x13608d80010666 0x7ec02680f700d9 0xf4089829905be))) (q (q (w 0xa41a580070692 0x4199814d0296 0x1c118800906f2 0xd340a680010666) (w 0x3bc0248136800f 0x4fc1c880968013 0x66404b40298726 0x34014807d0092)) (q (w 0x41998345018a 0x7b2014c14b029a 0x39c1f3813b039e 0x52c0a680010666) (w 0x1c1158349045a 0xf601482f9011e 0x20c055802d0485 0x194168838701c2))))) (q (q (q (q (w 0x4400c800f013e 0x48416f8097036e 0x9e418e81190266 0xf405e80e701ee) (w 0x53417c80010666 0x1c11583490296 0x1cc16f400f812a 0xd240a5802d8532)) (q (w 0xf600780070456 0xd41b780ef0259 0xf4013802901ae 0x52c0a680010666) (w 0x39c0a08130804f 0x9c00083330296 0xd240a5802d029a 0x3e00780070456))) (q (q (w 0xd8c1b78029015d 0xb7c17682990722 0x3c168809f0132 0x53417c80010666) (w 0x154049400f8296 0x2bc17680790332 0xe441b1836f018a 0x53417c80010666)) (q (w 0x3e007834b0296 0x45413c814100d9 0x534000833301ce 0x3c003822b0296) (w 0x6041288352801f 0x1a408180c50386 0xccc1a2811f001a 0x2ec13c81150002)))) (q (q (q (w 0x4ec0e7834f0226 0x8b4115814d0296 0x12c1c44027800e 0x31c1a8816d0086) (w 0xd3c01380090092 0xb44073813b022a 0x4199800f0066 0x1d40a5814d05f2)) (q (w 0x1c1a5822b0692 0x1440be83548013 0x1dc1a580010666 0x3e003822b0692) (w 0x4400c802100c9 0x3c1b780bd0232 0xd5c1a881fd0336 0x3fc1c980c7018a))) (q (q (w 0x39c1f380fd0242 0x52c0a680010666 0xd2c115834900ea 0xa6416f811b000e) (w 0x392003c0590012 0x2c40a34009816e 0x4604c83c4801f 0x66115821500b9)) (q (w 0x4416780b70255 0xcec00782eb0032 0x1d40098001076a 0x47401f81da8023) (w 0x3c00880e70182 0xba400583c2801f 0x25405880b50066 0x3c20682cd00c6)))))) (q (q (q (q (q (w 0x564115813d02fe 0x3e00880750026 0x47420a800902cd 0x3c09e8157003a) (w 0x1440ec40098022 0xc6a007c39f053a 0x9ea008c001081a 0x4a00cc19f0192)) (q (w 0x814161402182b2 0xdfc0128036804f 0x4f40738279022a 0x4d2012c11d02d6) (w 0x9408481970072 0xe0407d80298002 0x4ac0c78177012a 0x8bc002402d8582))) (q (q (w 0xb60a2802c800b 0x254030806701f1 0x71c10c812b022e 0x65201ac11d0226) (w 0xd400683a50076 0x76c0bb80dd012a 0xe0407d81a30256 0x44c0e38219028a)) (q (w 0x419a4035823a 0x42a01ac025006a 0xde0ba817102f2 0x11c08382bd005d) (w 0x17c08a80b90092 0xa2006c00d01d2 0x4ac04a81a9038e 0x51408e838102ee)))) (q (q (q (w 0x23400b4029805a 0xe5400c82310046 0xaa4082824d04f6 0x1ac05c40178586) (w 0x5c15e81070112 0x640ca4017822a 0x3ac0e3824d0432 0x2540148285002e)) (q (w 0x33c01b800d017e 0x37401a80bd0702 0x514095811d02ee 0x940aa400d805a) (w 0x64c00640178606 0x5c08a80f501f6 0x3400b4019823a 0x7cc0378122801b))) (q (q (w 0x58400681ab0556 0x4ac0bb8019023a 0x340128152801b 0x36116800c802f) (w 0xf440e380850055 0xcc200cc13d02ba 0xa6409482db02a2 0x8e06881650236)) (q (w 0x61c166837504dd 0x40419380d901ba 0x31c1fa82a10046 0x25409e801d065a) (w 0x418d80070022 0xe12008c327045e 0x71c03b832f0432 0x440ae83d101da))))) (q (q (q (q (w 0x1d411783250646 0x4188831b0642 0x4c003815b02b2 0x4401280068023) (w 0x54c00683368047 0x400380110046 0x3600e80068003 0x2040004011865a)) (q (w 0xaa409e800e803b 0x5e0048016801f 0xed2011c399000d 0xa60038025802e) (w 0x1600282a90045 0x36a011c0ff078d 0x30c0e94015802a 0x2600480068057))) (q (q (w 0x2016c2470655 0x84197402f835a 0x100a01ac007002e 0x6606384090032) (w 0x11201ac0050069 0x4bc007401f803e 0x5940d080050726 0xcc1904005827a)) (q (w 0x56417d400f859a 0x160028017063e 0x37c07182a90801 0x1022002c13d000a) (w 0x72a019c17502e2 0x94c0d8822d013a 0xcc063801501a6 0x241184015849a)))) (q (q (q (w 0xde13782cc8013 0x6413980150011 0xfc40638085009e 0x57c1cf83f50502) (w 0x100c06e8005027a 0xdc205400581be 0xdd2008c0110042 0x37400b80110042)) (q (w 0x37c1558403012a 0x3c1e14005800a 0x84009805300c6 0x1405880b50016) (w 0x100c04a80dd002e 0x7a002c02f01be 0xc405c80030036 0xe4c0118085013a))) (q (q (w 0x4f40b2812702d2 0x31c03d80c5031e 0x4f4002816507ce 0x55a001c009045a) (w 0xe0018005802e 0xf8a004c145030d 0x105c00182810402 0x1c2005c1290012)) (q (w 0xa54126400f852a 0xa400180068023 0x4f4006807a8007 0x2600680088027) (w 0x2400680330015 0x2600b8157004a 0xb41fa802b0409 0x400880190082))))))))) (q (q (w 0x18c010813d001a 0x60128005002e 0xfd420a81390409 0x4f4006800f0026) (w 0x9400280010012 0x8ac11c840a8003 0x406380270432 0x25409e8005003a)) (w 0xc00b8025081a 0x401a80028003 0xe 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872411 : (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) p1872411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  intro h31 h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h184
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2252,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z666 u79 79) u109 109),(R u126 Z2787 126),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z3971 u79 79) u109 109),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,Z1746⟩,⟨⟨Z194,(R u126 Z2369 126),Z194,Z194⟩,⟨Z783,Z2965,Z783,Z783⟩,⟨(R u90 Z1424 90),Z4038,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R Z1900 u109 109)⟩,⟨⟨Z388,Z2476,Z388,Z388⟩,⟨Z962,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z962,Z962⟩,⟨(R u126 (R u90 Z1533 90) 126),Z4061,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,Z2045⟩,⟨⟨Z546,Z2679,Z546,Z546⟩,⟨Z1218,Z3929,Z1218,Z1218⟩,Z1646,(R u98 Z2154 98)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2266,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z710,Z2897,Z710,Z710⟩,⟨Z1341,(R Z3976 u79 79),Z1341,Z1341⟩,Z1780⟩,⟨⟨(R u65 Z237 65),(R Z2377 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z793,(R u126 (R u90 Z2998 90) 126),Z793,Z793⟩,⟨(R u90 Z1433 90),Z4044,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u98 Z1948 98)⟩,⟨⟨(R u65 Z443 65),Z2525,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1065,Z3866,Z1065,Z1065⟩,⟨(R u63 (R u31 Z1557 31) 63),Z4068,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2056⟩,⟨⟨(R Z560 u79 79),(R (R Z2697 u84 84) u114 114),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u90 Z1264 90),Z3944,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R (R Z1656 u95 95) u128 128),(R (R (R Z2191 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2275,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u31 Z736 31),(R (R Z2909 u119 119) u128 128),(R u31 Z736 31),(R u31 Z736 31)⟩,⟨Z1381,Z4017,Z1381,Z1381⟩,(R u98 Z1829 98)⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u111 (R (R Z2430 u79 79) u109 109) 111),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z819,(R (R (R Z3096 u59 59) u64 64) u188 188),Z819,Z819⟩,⟨(R (R Z1495 u95 95) u125 125),Z4048,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R Z2007 u119 119)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2619 u55 55) u59 59) u179 179),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1158,Z3903,Z1158,Z1158⟩,⟨(R u63 (R u31 Z1566 31) 63),Z4074,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,Z2076⟩,⟨⟨Z614,(R (R (R Z2726 u55 55) u61 61) u181 181),Z614,Z614⟩,⟨Z1274,(R Z3961 u79 79),Z1274,Z1274⟩,(R u98 (R u65 Z1692 65) 98),Z2200⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2329,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z779,(R (R Z2959 u123 123) u125 125),Z779,Z779⟩,⟨(R (R Z1393 u95 95) u123 123),Z4022,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u98 Z1841 98)⟩,⟨⟨Z336,(R (R (R Z2459 u47 47) u64 64) u176 176),Z336,Z336⟩,⟨(R Z825 u79 79),(R (R Z3120 u123 123) u128 128),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u90 Z1527 90),Z4054,(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2021⟩,⟨⟨Z519,(R (R Z2645 u119 119) u123 123),Z519,Z519⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3919 u79 79),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z4110,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,(R Z2112 u109 109)⟩,⟨⟨Z622,(R (R Z2748 u119 119) u125 125),Z622,Z622⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z3966 u79 79),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R u98 Z1731 98),Z2229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2257,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z671,(R u126 Z2793 126),Z671,Z671⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z3972 u79 79),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,Z1754⟩,⟨⟨(R u65 Z227 65),(R u126 Z2371 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z784,(R u126 Z2992 126),Z784,Z784⟩,⟨Z1426,Z4039,Z1426,Z1426⟩,(R Z1903 u109 109)⟩,⟨⟨Z401,(R Z2487 u128 128),Z401,Z401⟩,⟨Z1023,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z1023,Z1023⟩,⟨(R u126 Z1536 126),Z4063,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2047⟩,⟨⟨Z548,Z2690,Z548,Z548⟩,⟨Z1228,Z3931,Z1228,Z1228⟩,Z1649,(R u98 Z2157 98)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2268,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z713,Z2898,Z713,Z713⟩,⟨(R u31 Z1342 31),(R Z3977 u79 79),(R u31 Z1342 31),(R u31 Z1342 31)⟩,Z1792⟩,⟨⟨(R u65 Z238 65),(R u127 (R u111 Z2414 111) 127),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z795,(R u126 (R u90 Z3004 90) 126),Z795,Z795⟩,⟨(R u90 Z1436 90),Z4045,(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u98 Z1950 98)⟩,⟨⟨(R u65 Z446 65),(R (R Z2537 u81 81) u114 114),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1069,(R Z3897 u79 79),Z1069,Z1069⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z4069 u109 109),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2063⟩,⟨⟨Z592,(R (R Z2699 u84 84) u114 114),Z592,Z592⟩,⟨(R u90 Z1265 90),Z3945,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R (R Z1657 u95 95) u128 128),(R (R (R Z2193 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z2299 u47 47) u61 61) u173 173),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z746 u47 47) u143 143),(R (R Z2910 u119 119) u128 128),(R (R Z746 u47 47) u143 143),(R (R Z746 u47 47) u143 143)⟩,⟨(R (R Z1389 u95 95) u123 123),Z4018,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u98 Z1836 98)⟩,⟨⟨Z309,Z2435,Z309,Z309⟩,⟨Z820,Z3117,Z820,Z820⟩,⟨(R (R Z1496 u95 95) u125 125),Z4050,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2011⟩,⟨⟨(R u65 Z452 65),Z2636,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1161,Z3906,Z1161,Z1161⟩,⟨(R u63 (R u31 Z1568 31) 63),Z4075,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,Z2077⟩,⟨⟨Z615,Z2732,Z615,Z615⟩,⟨Z1280,(R Z3963 u79 79),Z1280,Z1280⟩,(R u98 (R u65 Z1694 65) 98),(R u111 Z2203 111)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2331,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z780,(R (R Z2960 u123 123) u125 125),Z780,Z780⟩,⟨Z1394,Z4034,Z1394,Z1394⟩,Z1866⟩,⟨⟨Z342,(R (R (R Z2460 u47 47) u64 64) u176 176),Z342,Z342⟩,⟨Z917,(R (R Z3122 u123 123) u128 128),Z917,Z917⟩,⟨Z1529,(R Z4055 u109 109),Z1529,Z1529⟩,Z2031⟩,⟨⟨Z522,(R (R Z2646 u119 119) u123 123),Z522,Z522⟩,⟨(R (R Z1181 u95 95) u119 119),Z3923,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z4115,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩,(R Z2115 u109 109)⟩,⟨⟨Z628,(R (R Z2752 u119 119) u125 125),Z628,Z628⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z3968 u79 79),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,(R u98 Z1735 98),Z2230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2261,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z701,(R (R Z2802 u86 86) u114 114),Z701,Z701⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z3973 u79 79),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,Z1763⟩,⟨⟨(R u65 Z231 65),(R u126 Z2374 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z787,(R u90 Z2995 90),Z787,Z787⟩,⟨Z1427,(R Z4040 u109 109),Z1427,Z1427⟩,(R u98 Z1936 98)⟩,⟨⟨Z402,Z2488,Z402,Z402⟩,⟨Z1063,Z3317,Z1063,Z1063⟩,⟨(R u126 (R u90 Z1539 90) 126),Z4066,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩,Z2051⟩,⟨⟨Z554,(R (R Z2695 u84 84) u114 114),Z554,Z554⟩,⟨(R (R Z1231 u84 84) u86 86),Z3938,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R (R Z1654 u95 95) u128 128),(R u98 Z2160 98)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2269,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z722,(R (R Z2906 u119 119) u128 128),Z722,Z722⟩,⟨Z1370,(R Z3978 u79 79),Z1370,Z1370⟩,Z1795⟩,⟨⟨(R u65 Z239 65),(R u127 (R u111 Z2416 111) 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z796,(R (R (R Z3093 u59 59) u64 64) u188 188),Z796,Z796⟩,⟨Z1447,Z4046,Z1447,Z1447⟩,Z1958⟩,⟨⟨(R u65 Z447 65),(R (R Z2538 u81 81) u114 114),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z3901,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z4070,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,Z2064⟩,⟨⟨Z596,Z2700,Z596,Z596⟩,⟨(R u90 Z1268 90),Z3946,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2195 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z2300 u47 47) u61 61) u173 173),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z777,Z2912,Z777,Z777⟩,⟨(R (R Z1390 u95 95) u123 123),Z4019,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u98 Z1837 98)⟩,⟨⟨Z329,(R (R (R Z2456 u47 47) u64 64) u176 176),Z329,Z329⟩,⟨Z822,(R (R Z3118 u123 123) u128 128),Z822,Z822⟩,⟨(R (R Z1497 u95 95) u125 125),Z4052,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2019⟩,⟨⟨Z512,(R (R Z2641 u119 119) u123 123),Z512,Z512⟩,⟨(R (R Z1177 u95 95) u119 119),Z3914,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z4076,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2093⟩,⟨⟨Z617,Z2733,Z617,Z617⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z3964 u79 79),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u98 (R u65 Z1695 65) 98),(R Z2220 u123 123)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z2333,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z781,(R (R Z2961 u123 123) u125 125),Z781,Z781⟩,⟨(R u90 Z1421 90),Z4035,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z1882⟩,⟨⟨Z345,(R u111 Z2465 111),Z345,Z345⟩,⟨Z960,(R u126 Z3220 126),Z960,Z960⟩,⟨(R u126 Z1530 126),Z4056,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2040⟩,⟨⟨Z531,Z2647,Z531,Z531⟩,⟨Z1216,Z3924,Z1216,Z1216⟩,⟨Z1643,Z4122,Z1643,Z1643⟩,(R u98 Z2145 98)⟩,⟨⟨Z650,Z2753,Z650,Z650⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z3969 u79 79),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,(R u98 Z1736 98),Z2233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2265,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z706,Z2859,Z706,Z706⟩,⟨(R u90 Z1337 90),(R Z3975 u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,Z1766⟩,⟨⟨(R u65 Z232 65),(R u126 Z2375 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z789,(R u126 Z2997 126),Z789,Z789⟩,⟨(R u90 Z1432 90),Z4041,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u98 Z1942 98)⟩,⟨⟨(R u65 Z434 65),Z2499,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1064,Z3632,Z1064,Z1064⟩,⟨(R u126 Z1542 126),Z4067,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2054⟩,⟨⟨Z558,(R (R Z2696 u84 84) u114 114),Z558,Z558⟩,⟨(R u90 Z1262 90),(R Z3940 u79 79),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R (R Z1655 u95 95) u128 128),Z2170⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2271,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u31 Z730 31),(R (R Z2907 u119 119) u128 128),(R u31 Z730 31),(R u31 Z730 31)⟩,⟨Z1375,(R Z3979 u79 79),Z1375,Z1375⟩,(R u98 Z1828 98)⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u127 (R u111 Z2425 111) 127),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z817,(R (R (R Z3094 u59 59) u64 64) u188 188),Z817,Z817⟩,⟨Z1490,Z4047,Z1490,Z1490⟩,(R (R (R Z1982 u47 47) u55 55) u167 167)⟩,⟨⟨(R u65 Z449 65),(R (R Z2539 u81 81) u114 114),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1156,Z3902,Z1156,Z1156⟩,⟨(R u63 (R u31 Z1563 31) 63),Z4073,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2065⟩,⟨⟨Z598,(R (R (R Z2721 u55 55) u61 61) u181 181),Z598,Z598⟩,⟨Z1273,Z3952,Z1273,Z1273⟩,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2196 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z2302 u47 47) u61 61) u173 173),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z778,(R (R (R Z2934 u59 59) u61 61) u185 185),Z778,Z778⟩,⟨(R (R Z1392 u95 95) u123 123),Z4021,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u98 Z1839 98)⟩,⟨⟨Z332,(R (R (R Z2458 u47 47) u64 64) u176 176),Z332,Z332⟩,⟨Z823,(R (R Z3119 u123 123) u128 128),Z823,Z823⟩,⟨(R (R Z1499 u95 95) u125 125),Z4053,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2020⟩,⟨⟨Z518,(R (R Z2642 u119 119) u123 123),Z518,Z518⟩,⟨(R (R Z1179 u95 95) u119 119),Z3918,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z4077,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,Z2106⟩,⟨⟨Z618,(R (R Z2747 u119 119) u125 125),Z618,Z618⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z3965 u79 79),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,(R u34 (R Z1729 u2 2) 34),Z2223⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R u126 Z2367 126),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z782,(R (R Z2964 u123 123) u125 125),Z782,Z782⟩,⟨(R u90 Z1423 90),Z4037,(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z1894⟩,⟨⟨(R Z348 u79 79),(R u111 Z2470 111),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z961,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z961,Z961⟩,⟨(R u90 Z1532 90),Z4060,(R u90 Z1532 90),(R u90 Z1532 90)⟩,Z2043⟩,⟨⟨Z541,Z2652,Z541,Z541⟩,⟨Z1217,Z3925,Z1217,Z1217⟩,⟨Z1644,Z4139,Z1644,Z1644⟩,(R u98 Z2148 98)⟩,⟨⟨Z652,(R u126 Z2781 126),Z652,Z652⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z3970 u79 79),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2242⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872411 ok1872411)
