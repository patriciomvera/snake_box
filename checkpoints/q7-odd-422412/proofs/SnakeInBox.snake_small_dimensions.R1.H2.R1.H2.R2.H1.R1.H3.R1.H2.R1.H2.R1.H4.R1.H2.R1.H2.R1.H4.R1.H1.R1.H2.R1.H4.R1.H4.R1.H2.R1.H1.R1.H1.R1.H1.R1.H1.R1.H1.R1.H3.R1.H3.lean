import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2577744 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136355683172466) (lf 141838208024582) (lf 141838208024582)) (lf 132504104607913) (lf 1794139) (lf 3522847)) (node (lf 5838921751) (lf 66524816023607) (lf 1013431976714698912) (lf 3359063)) (node (lf 53330676293661) (lf 103916399599773) (lf 1974511) (lf 83572547584016)) (node (lf 102266259734699) (lf 62128917192777) (lf 13872528070709319761976) (lf 138550679928886))) (node (node (lf 352267) (lf 11289668611578937106450) (lf 68725987057755) (lf 3506479)) (node (lf 1269787) (lf 136901614297257) (lf 15973802150) (lf 3490145)) (node (lf 1482925) (lf 35737953509409) (lf 13577380161131920359472) (lf 85772107743256)) (node (lf 12685025453) (lf 63227757748243) (lf 139104664395965) (lf 126456722931776))) (node (node (lf 1187857) (lf 7852204085) (lf 1135030266232520860) (lf 3359035)) (node (lf 14631010459) (lf 1414163272303001642) (lf 136355549880488) (lf 3342701)) (node (lf 127005875364007) (lf 56630687883271) (lf 1666395090623021106) (lf 105563585773596)) (node (lf 131403384971431) (lf 47834326425623) (lf 8658034785) (lf 123159664394326))) (node (node (lf 99516339658901) (lf 1396146674501828630) (lf 1843297) (lf 3195205)) (node (lf 270359) (lf 68723570860085) (lf 68726792478797) (lf 3449251)) (node (lf 15637815465) (lf 7315497035) (lf 139104933028083) (lf 126455514972206)) (node (lf 35737416572945) (lf 53332287348761) (lf 3547567) (lf 131956428636256)))) (node (node (node (lf 319495) (lf 8855234388183685070992) (lf 12765570287955625000986) (lf 3260709)) (node (lf 12215058583) (lf 66524816023593) (lf 194621209362531) (lf 3391835)) (node (lf 123705863938201) (lf 139101174472885) (lf 16040943791) (lf 102264245534736)) (node (lf 1417261) (lf 12396644407632368042000) (lf 136905574121656) (lf 119859250413626))) (node (node (lf 5033517067) (lf 133602945179827) (lf 68725718605853) (lf 3277107)) (node (lf 6107144219) (lf 136901614280857) (lf 62129454243881) (lf 3342691)) (node (lf 56628003282983) (lf 11806492703664302850080) (lf 132507057660081) (lf 1245208)) (node (lf 15906349229) (lf 12470512453668838203410) (lf 139104060407996) (lf 136352327729216))) (node (node (lf 936836693155217544) (lf 12685058227) (lf 6510338139) (lf 3506491)) (node (lf 85837127663781805736280084) (lf 103916399648939) (lf 1630362445917274154) (lf 3441009)) (node (lf 1384489) (lf 5973286983) (lf 16376553650) (lf 123155772080156)) (node (lf 130853696299174) (lf 12617996332616565440534) (lf 8657838145) (lf 133055269191766))) (node (node (lf 1237015) (lf 101717107957911) (lf 106390194929471084095537232) (lf 3342661)) (node (lf 2214830105) (lf 68723839311925) (lf 68726792233005) (lf 3375485)) (node (lf 58827026571307) (lf 7315628109) (lf 138555110105330) (lf 136351119769646)) (node (lf 106114751783085) (lf 53332287332377) (lf 3211535) (lf 128658296356966)))) (node (node (node (lf 4765048839) (lf 32439284441139) (lf 14899970267) (lf 3211559)) (node (lf 84628054252200188107210772) (lf 94300641436780481642561560) (lf 1612345848116297766) (lf 3178845)) (node (lf 106113677861009) (lf 139100905971869) (lf 1974385) (lf 119856431841296)) (node (lf 4094042157) (lf 16174948497) (lf 2072701) (lf 131953878499386))) (node (node (lf 11543904397) (lf 1089973376620331187) (lf 68725987057693) (lf 3424567)) (node (lf 3959644171) (lf 136901614182553) (lf 66528037642281) (lf 3178857)) (node (lf 56628003266567) (lf 106115288670369) (lf 1085498367919390896) (lf 126454038577176)) (node (lf 26941189349415) (lf 6241853525) (lf 25636634718) (lf 1835104))) (node (node (lf 1543675923) (lf 16443187381) (lf 778331) (lf 3350935)) (node (lf 121506572230805) (lf 103366643826842) (lf 130857723322538) (lf 3391859)) (node (lf 3288670217) (lf 7047094345) (lf 66528306159701) (lf 133051376877596)) (node (lf 62125695688749) (lf 14497276054) (lf 3227907) (lf 126458467762266))) (node (node (lf 5838675991) (lf 101167352037526) (lf 106390194929469984315408416) (lf 3162443)) (node (lf 2214797329) (lf 95509714816837451367415836) (lf 139104396091627) (lf 3539325)) (node (lf 58827831861259) (lf 1949904) (lf 2039929) (lf 1490998)) (node (lf 97318524493969) (lf 66526963769369) (lf 3244315) (lf 138553901154406)))) (node (node (node (lf 11275534473) (lf 32439284424723) (lf 14899962010) (lf 3309867)) (node (lf 119307817394325) (lf 106115288719529) (lf 15973810407) (lf 3375457)) (node (lf 1008911880453062800) (lf 1581121) (lf 62129454063665) (lf 131951059927056)) (node (lf 11879686315) (lf 63227757764691) (lf 14020102025498824900668) (lf 1572928))) (node (node (lf 385041) (lf 3825639475) (lf 123709890977949) (lf 3178809)) (node (lf 50031738707979) (lf 33539064487979) (lf 136904835915945) (lf 3391851)) (node (lf 10847144912192706764806) (lf 106115489988768) (lf 63228563054643) (lf 136349643374616)) (node (lf 1360113478899417126) (lf 1761367) (lf 8658067569) (lf 1982578))) (node (node (lf 5570224147) (lf 1499191) (lf 1843423) (lf 3506497)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 1941613) (lf 3342709)) (node (lf 12416524455) (lf 1486237360156401674) (lf 68727597867093) (lf 105564793733166)) (node (lf 62126769446959) (lf 53332287348821) (lf 3350935) (lf 136354072559706))) (node (node (lf 5838659603) (lf 31339772813337) (lf 123709890961569) (lf 3244369)) (node (lf 6509830161) (lf 106115557187741) (lf 138554371817644) (lf 3441023)) (node (lf 102816082665643) (lf 1712209) (lf 66527500640313) (lf 126456051843126)) (node (lf 106114751766673) (lf 136903762043033) (lf 3359007) (lf 138554169589866))))) (node (node (node (node (node (lf 73735) (lf 138554706460786) (lf 73735) (lf 73735)) (lf 132503030800529) (lf 51133398278171) (lf 3178789)) (node (lf 47832446984199) (lf 31339772715033) (lf 1013431976446263456) (lf 3424599)) (node (lf 53330676293657) (lf 139100906021037) (lf 16175194287) (lf 85771570872336)) (node (lf 128654538801323) (lf 53331750363153) (lf 136905641238713) (lf 105565599039546))) (node (node (lf 614411) (lf 11289920813158069854226) (lf 53332555816989) (lf 3522863)) (node (lf 1946378259) (lf 136901614297241) (lf 1908841) (lf 3514795)) (node (lf 12081004712) (lf 11806492703664571351088) (lf 132507192074417) (lf 100065759117336)) (node (lf 11879686285) (lf 63228026183699) (lf 139104597410012) (lf 128655746220096))) (node (node (lf 5436219409) (lf 4094074901) (lf 138553297944732) (lf 3391803)) (node (lf 14631256219) (lf 1414163272303001626) (lf 1925227) (lf 3285391)) (node (lf 100067236446375) (lf 1468220762355195910) (lf 1999091) (lf 1277980)) (node (lf 96768768688294) (lf 12617996333166656897094) (lf 8658034753) (lf 126458199326806))) (node (node (lf 10470228117) (lf 1396146674501730326) (lf 53332555800657) (lf 3227973)) (node (lf 221207) (lf 68723570860077) (lf 68726792478765) (lf 3539321)) (node (lf 15637881001) (lf 6241787981) (lf 136905641320629) (lf 128654538260526)) (node (lf 62126769446953) (lf 66526426882121) (lf 3383707) (lf 133055940280416)))) (node (node (node (lf 581639) (lf 8855301943827497320592) (lf 12765570287955624935450) (lf 3309861)) (node (lf 14362542231) (lf 66524816023577) (lf 1892455) (lf 3440987)) (node (lf 106113677893777) (lf 106115557073053) (lf 1958119) (lf 105562780467216)) (node (lf 3288703019) (lf 12396716465226405969936) (lf 136905573990584) (lf 123157785346106))) (node (node (lf 9887797121270329483274) (lf 133603213615283) (lf 68725987057749) (lf 3309875)) (node (lf 50031738724379) (lf 106115288604825) (lf 66527500755017) (lf 3359079)) (node (lf 56628540153895) (lf 106115557171377) (lf 132506789224625) (lf 117657945423896)) (node (lf 15906218125) (lf 5973385299) (lf 1139544861982818492) (lf 138551351017536))) (node (node (lf 936845489248239752) (lf 12148170901) (lf 6510338135) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 103916399648923) (lf 1630361895557480490) (lf 3457393)) (node (lf 3288670247) (lf 7047028807) (lf 1990834) (lf 126454307012636)) (node (lf 130853629149350) (lf 122610110881943) (lf 3162371) (lf 136353804124246))) (node (node (lf 1677910035) (lf 100617327796375) (lf 106390194929471084095537184) (lf 3162439)) (node (lf 2214830097) (lf 35738221912093) (lf 13429734148749316948012) (lf 3391869)) (node (lf 58827831877675) (lf 7315496973) (lf 136355885498548) (lf 138550143057966)) (node (lf 97318524526737) (lf 66526426865689) (lf 3244303) (lf 131956831289446)))) (node (node (node (lf 9740205152083120300038) (lf 63225610018867) (lf 122060556427418) (lf 3326247)) (node (lf 84628054252200188107210760) (lf 106115288719541) (lf 1612345848116068390) (lf 3244381)) (node (lf 123708011454617) (lf 139100905906333) (lf 62129722695761) (lf 123154966773776)) (node (lf 7315267629) (lf 132506252353681) (lf 68727329366109) (lf 133053390143546))) (node (node (lf 11544002701) (lf 133053122248883) (lf 105181121517887267174711324) (lf 3473719)) (node (lf 6107127819) (lf 9150449853405433594024) (lf 13282196222757367775272) (lf 3211625)) (node (lf 56628540137479) (lf 869298094524989600) (lf 1085498367650955440) (lf 128653061865496)) (node (lf 3288719403) (lf 7852499029) (lf 1958111) (lf 1884262))) (node (node (lf 1812111379) (lf 12685058197) (lf 778327) (lf 3375425)) (node (lf 121508719730843) (lf 103366643761306) (lf 130857723322538) (lf 3424627)) (node (lf 7046832169) (lf 5436416009) (lf 66528306159669) (lf 136349911810076)) (node (lf 35737416622121) (lf 122060287959190) (lf 3260675) (lf 128657491050586))) (node (node (lf 47830433718279) (lf 100617260679318) (lf 123710025212065) (lf 3195211)) (node (lf 4362346521) (lf 95509714830349899516968988) (lf 139104127639725) (lf 3359103)) (node (lf 10994520702001000833034) (lf 15973728464) (lf 66528306077785) (lf 117659958689846)) (node (lf 132503030849705) (lf 66526426767385) (lf 3326235) (lf 131957099724906)))) (node (node (node (lf 106507) (lf 63225878470707) (lf 1810525) (lf 3408175)) (node (lf 119309428072601) (lf 106115288719513) (lf 130857454854310) (lf 3408225)) (node (lf 160532187676712) (lf 35738222010417) (lf 13577380161132188991568) (lf 133050571571216)) (node (lf 12684992683) (lf 63227623530515) (lf 14020102025498824769596) (lf 117660629778496))) (node (node (lf 385035) (lf 4094074931) (lf 139103053766813) (lf 3211577)) (node (lf 85232590957988797898440714) (lf 33539064487963) (lf 136905372803241) (lf 3457387)) (node (lf 100617059377319) (lf 106115221553312) (lf 1666395641519816786) (lf 138548666662936)) (node (lf 97318524510375) (lf 48934106587207) (lf 8658067553) (lf 2031736))) (node (node (lf 3422773267) (lf 31339772796967) (lf 14967070935) (lf 3522881)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 68727060930667) (lf 3252619)) (node (lf 15637749927) (lf 1486246156249423882) (lf 68727597867061) (lf 1425454)) (node (lf 62125695688721) (lf 66526426882133) (lf 3449251) (lf 138553095848026))) (node (node (lf 47832446984211) (lf 66524279136309) (lf 123709890896033) (lf 3260753)) (node (lf 6510092321) (lf 139101174472891) (lf 138554573168812) (lf 3473791)) (node (lf 129204361732267) (lf 62128917192781) (lf 13872528070710125199448) (lf 128655075131446)) (node (lf 132504104607917) (lf 136904298930329) (lf 3408159) (lf 133057014022256))))) (node (node (node (node (node (lf 4764803079) (lf 138555109113976) (lf 4764803079) (lf 4764803079)) (lf 132504104607889) (lf 50033349713947) (lf 3195173)) (node (lf 84023517546404981246148614) (lf 66524279136281) (lf 63229100089443) (lf 3490135)) (node (lf 88521223381137) (lf 139100906021021) (lf 16040943847) (lf 95667175669776)) (node (lf 128655344107691) (lf 62127843385361) (lf 136905641107641) (lf 1523770))) (node (node (lf 2885902347) (lf 11289920815357093109778) (lf 68725718605909) (lf 3211569)) (node (lf 1946378251) (lf 106115288703129) (lf 66528037642343) (lf 3539297)) (node (lf 1368103) (lf 11806492703664571351072) (lf 132507057856721) (lf 102264782405656)) (node (lf 15906250925) (lf 12470404365078758055954) (lf 139104597409980) (lf 131954281152576))) (node (node (lf 114909770817677) (lf 7852236853) (lf 138553499295900) (lf 3440955)) (node (lf 1286173) (lf 1414163272302936090) (lf 1630362445917470794) (lf 3375473)) (node (lf 126455515512999) (lf 1468229558448218118) (lf 16376553650) (lf 117658213859356)) (node (lf 1071953480082866342) (lf 12617996333166656897046) (lf 8657969249) (lf 128657222615126))) (node (node (lf 12080840853) (lf 1396146124410372118) (lf 53332555800609) (lf 3260741)) (node (lf 1288081172622163990) (lf 68723570860061) (lf 68727060930637) (lf 3187075)) (node (lf 1400875) (lf 7315529805) (lf 139104664576181) (lf 131953073193006)) (node (lf 62126769446929) (lf 66526426882073) (lf 3211529) (lf 136354475212896)))) (node (node (node (lf 2617434119) (lf 8855301943827497287824) (lf 12765570287405265141786) (lf 3326245)) (node (lf 1253401) (lf 66524279021593) (lf 57731273482279) (lf 3490139)) (node (lf 123705863938193) (lf 139101174472877) (lf 16040911023) (lf 1179664)) (node (lf 4094009387) (lf 16175079633) (lf 136904768684216) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 53332555767837) (lf 3359031)) (node (lf 3959644179) (lf 136902151184553) (lf 66527500754985) (lf 3424615)) (node (lf 30239724199943) (lf 106115557171361) (lf 1085498367919587536) (lf 119856968712216)) (node (lf 8707709976289488486540) (lf 6241820755) (lf 1139544861982818492) (lf 1753174))) (node (node (lf 936845490254913676) (lf 16443154611) (lf 794719) (lf 3277117)) (node (lf 88521223397517) (lf 102816351084699) (lf 131407546245291) (lf 3482023)) (node (lf 3825541159) (lf 4899528713) (lf 2007157) (lf 128653330300956)) (node (lf 1450033) (lf 14899937495) (lf 3187075) (lf 138552827412566))) (node (node (lf 1677910023) (lf 101167352135846) (lf 106390194929471084095471648) (lf 3211591)) (node (lf 4362346525) (lf 68723839311917) (lf 13429788191944845393964) (lf 3416479)) (node (lf 58827831894059) (lf 15973728464) (lf 138554908754100) (lf 102266795671606)) (node (lf 132503030849709) (lf 66526963769417) (lf 3211543) (lf 133056342933606)))) (node (node (node (lf 92919001391241) (lf 63225878454323) (lf 122060556427418) (lf 3162411)) (node (lf 119307817394327) (lf 101717107974297) (lf 1612345298024710182) (lf 3293533)) (node (lf 123708011454609) (lf 9298010295745849426076) (lf 62129722695729) (lf 126453501706256)) (node (lf 7315365933) (lf 131956429430928) (lf 68727329235005) (lf 136351925076026))) (node (node (lf 139275) (lf 133053390684339) (lf 105181121531399715324264476) (lf 3506487)) (node (lf 6107389979) (lf 9150418326558640242840) (lf 13282196226605859799080) (lf 3342697)) (node (lf 10846928735012546469894) (lf 106115490054320) (lf 1990771) (lf 131951596797976)) (node (lf 3288719399) (lf 6241820693) (lf 1949918) (lf 1917034))) (node (node (lf 5570207763) (lf 16443220149) (lf 15101321435) (lf 3440961)) (node (lf 121506840682637) (lf 102816283967642) (lf 15839617194) (lf 3277173)) (node (lf 7046897705) (lf 58829979623499) (lf 68727329415253) (lf 138548935098396)) (node (lf 62125695688745) (lf 14899929238) (lf 3293443) (lf 131956025983066))) (node (node (lf 47832447000599) (lf 1515577) (lf 123710025179345) (lf 3244363)) (node (lf 6509830169) (lf 106115557187765) (lf 139104396091565) (lf 3383707)) (node (lf 10994736874783114616842) (lf 15973728464) (lf 66528306077753) (lf 119858981978166)) (node (lf 106114751783057) (lf 136904298930391) (lf 3490077) (lf 133056611369066)))) (node (node (node (lf 2885787659) (lf 63225610002451) (lf 53332555817045) (lf 3440943)) (node (lf 6789122479188201341064) (lf 136902151184567) (lf 15571148966) (lf 3440993)) (node (lf 1417385) (lf 35738222010401) (lf 13577380161132188991536) (lf 136349106503696)) (node (lf 11611234445) (lf 63228026216531) (lf 14020102025498287898684) (lf 119859653066816))) (node (node (lf 385031) (lf 7852171315) (lf 139103322218653) (lf 3277113)) (node (lf 120409073885339) (lf 33539064422427) (lf 131957033582760) (lf 3178861)) (node (lf 127005338443943) (lf 178126521466952) (lf 1666395641519816754) (lf 100066027552796)) (node (lf 131403519221931) (lf 48934106587159) (lf 8658067521) (lf 2064508))) (node (node (lf 5570256915) (lf 31339772796951) (lf 1827035) (lf 3547567)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 62129722712141) (lf 3375481)) (node (lf 12416589993) (lf 5436448843) (lf 13724936101522781667380) (lf 117659421818926)) (node (lf 35737416605713) (lf 53332287348809) (lf 3482023) (lf 126458870415456))) (node (node (lf 3691175943) (lf 35737953558569) (lf 1013431976714764496) (lf 3162451)) (node (lf 35736342732825) (lf 103916399665309) (lf 16175194347) (lf 3506559)) (node (lf 129205167038635) (lf 53331750395921) (lf 13872528070710125199416) (lf 131953610063926)) (node (lf 132503030833297) (lf 123159866687640) (lf 3440927) (lf 136355548954736))))) (node (node (node (node (lf 188423) (lf 8855301943827497320616) (lf 12765570287955625001034) (lf 3227941)) (node (lf 118209782161559) (lf 66524816023605) (lf 194620672491619) (lf 3359067)) (node (lf 106113677893785) (lf 106115557138589) (lf 1958123) (lf 100065222246416)) (node (lf 128655344124075) (lf 62128917192721) (lf 136905574121688) (lf 117660227125306))) (node (node (lf 5033385995) (lf 102816619602099) (lf 68725718605901) (lf 3162419)) (node (lf 3959660571) (lf 136902151184565) (lf 62129454243913) (lf 3162467)) (node (lf 30239724216359) (lf 11806492703664571285536) (lf 132507057856689) (lf 105563317338136)) (node (lf 12684992653) (lf 12470512451469814947858) (lf 139104597278908) (lf 133053792796736))) (node (node (lf 114910844690577) (lf 12416622771) (lf 1826911) (lf 3473723)) (node (lf 51131384569883) (lf 1414162721943142426) (lf 1630362445917470762) (lf 3408241)) (node (lf 126456052383911) (lf 5436416071) (lf 16376553650) (lf 119857237147676)) (node (lf 130853696299178) (lf 12617996333166656798742) (lf 8657969217) (lf 131955757547606))) (node (node (lf 12080873621) (lf 101717107957927) (lf 53332287299617) (lf 3293509)) (node (lf 1318945) (lf 35738221977629) (lf 68727060930605) (lf 3219847)) (node (lf 32438747504683) (lf 5436448781) (lf 139104933028021) (lf 133052584837166)) (node (lf 91882494582086001678942224) (lf 66526963769429) (lf 3244301) (lf 138553498501216)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 122610379350171) (lf 3162407)) (node (lf 48929945346069) (lf 94300641405253634983526424) (lf 1612345848116297798) (lf 3539291)) (node (lf 123708011454621) (lf 139101174472861) (lf 1958063) (lf 117657408552976)) (node (lf 7315234859) (lf 15101206673) (lf 1121530463204868280) (lf 128655343566906))) (node (node (lf 10470162573) (lf 102266796671155) (lf 68725987057741) (lf 3408183)) (node (lf 6107127827) (lf 136902151184537) (lf 66528037642313) (lf 3457383)) (node (lf 56628540203047) (lf 106115557105825) (lf 1085498367919587504) (lf 123155503644696)) (node (lf 1433647) (lf 7852433491) (lf 1056863) (lf 1785946))) (node (node (lf 936845490254913672) (lf 12685090997) (lf 6376087639) (lf 3309885)) (node (lf 121506840682651) (lf 103366643826858) (lf 15973843179) (lf 3506545)) (node (lf 3825606697) (lf 5973352521) (lf 68727597867123) (lf 131951865233436)) (node (lf 35737416622125) (lf 122060287959190) (lf 3195139) (lf 123159932829786))) (node (node (lf 3691192343) (lf 101167352135830) (lf 106390194929471083827036192) (lf 3342663)) (node (lf 6509830173) (lf 68723839311901) (lf 13429788193594314162220) (lf 3441021)) (node (lf 58827026554891) (lf 1818832) (lf 138555110105268) (lf 105565330604086)) (node (lf 106114751783081) (lf 53332287234073) (lf 3490073) (lf 136354877866086)))) (node (node (node (lf 11275468937) (lf 63225475784723) (lf 14765744282) (lf 3244331)) (node (lf 101715631349909) (lf 136901614297269) (lf 131407277777063) (lf 3318163)) (node (lf 1008894837687255184) (lf 9298023808193998979228) (lf 62129722499121) (lf 128652524994576)) (node (lf 7315234829) (lf 50033618231379) (lf 14020102025498824900700) (lf 138550948364346))) (node (node (lf 139271) (lf 1482805) (lf 139103322218715) (lf 3522871)) (node (lf 50031738707987) (lf 1531963) (lf 136905372803303) (lf 3359083)) (node (lf 10847144907794660253702) (lf 106115490054304) (lf 64329148424243) (lf 133051108442136)) (node (lf 3154468903) (lf 7852433429) (lf 8658067577) (lf 1966192))) (node (node (lf 3422740499) (lf 9002857885867424759956) (lf 15101321431) (lf 3473729)) (node (lf 121508719763613) (lf 1548349) (lf 15973834922) (lf 3309941)) (node (lf 11879653543) (lf 58829979607051) (lf 68727329415221) (lf 100067235512366)) (node (lf 35737416622097) (lf 1777753) (lf 3326211) (lf 133055537627226))) (node (node (lf 3691175955) (lf 35737953558581) (lf 123709890961617) (lf 3342667)) (node (lf 4362346513) (lf 106115557187757) (lf 131957302050988) (lf 3408255)) (node (lf 10994736881380184383498) (lf 1949918) (lf 66528305946681) (lf 123157516910646)) (node (lf 132504104607919) (lf 123709622509721) (lf 3522845) (lf 136355146301546)))) (node (node (node (lf 221195) (lf 63225878437907) (lf 53332555817037) (lf 3457327)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 130857454854310) (lf 3473761)) (node (lf 1482921) (lf 35738221944865) (lf 13577380161132188794928) (lf 138548129792016)) (node (lf 15906218155) (lf 50033618214931) (lf 139104664527037) (lf 123158187999296))) (node (node (lf 1215997189231296518) (lf 4094107701) (lf 123160135155868) (lf 3309881)) (node (lf 12483526811) (lf 11584825526706189451290) (lf 136355080093864) (lf 3244397)) (node (lf 127005875314855) (lf 56630687899719) (lf 1666395641519685682) (lf 102265050841116)) (node (lf 131403519221927) (lf 48934106488855) (lf 8658034801) (lf 119861129461846))) (node (node (lf 5570453523) (lf 1396146674501828646) (lf 1827031) (lf 3178821)) (node (lf 270363) (lf 68723839311931) (lf 62129722712109) (lf 3424633)) (node (lf 11879653513) (lf 6241755211) (lf 13724936103172250435636) (lf 123156980039726)) (node (lf 62126769446957) (lf 66526963769431) (lf 3514795) (lf 128657893703776))) (node (node (lf 5838659591) (lf 35737953558553) (lf 1013431976714764448) (lf 3342675)) (node (lf 53328528777233) (lf 139100906021045) (lf 16175194343) (lf 3539327)) (node (lf 129205167055019) (lf 62127843418129) (lf 13872528070710125068344) (lf 136351656640566)) (node (lf 106114751733905) (lf 136354006220952) (lf 3490079) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201e38981db0ebd 0x1d660ed81e50eb1 0x1d6438281d90e15 0x1d6601c87148e0b) (w 0x17e2355c6f50d55 0x202632985f98dea 0x202e35686e10c39 0x20363ee84a50fc9)) (q (w 0x1294407c3f10e61 0x204e37a86529023 0x1ff43f083f10e69 0x205e05a80e4902b) (w 0x1f643ca844901f6 0x196e2f0865a9033 0x203e3f7880f0fb9 0x17fc19485df0cb1))) (q (q (w 0x207605082d09037 0x195440fc6e10dbd 0x1b7c37086c89043 0x209605a878a9047) (w 0x1b7c34ec6e10d39 0x209e226846e8dbf 0x12942bd482981f6 0x20b62fc86989057)) (q (w 0x20be2f186f30b61 0x1a62418c6f50db9 0x1bd437948338dea 0x16c441bc699106b) (w 0x190241dc46f1073 0xe1c38a46418dea 0x1a5c305483d8fd6 0x20fe19e811b0cce)))) (q (q (q (w 0x1254357c5dd0d5d 0x20d641a86dc9083 0x211641588438b62 0x18b2423c6dd0af9) (w 0x56c26048319062 0x1bcc37a86c49093 0x1802425c5b10a42 0x1b6c35f484d8bc2)) (q (w 0x13b608d84ed0c0e 0xb4a427c12f0371 0xdd2428c0a102ca 0x764194485386f2) (w 0x1f54211874e90ab 0x216637e85b090af 0x216e2d885e10dfd 0x20440b46018c02))) (q (q (w 0x1d3a42ec44b01f6 0x1a4137485f85ba 0x1fac09f877c90c3 0x3ec07b871290c7) (w 0x11bc2bc852090cb 0x194c34c86c50652 0x189e372862690cf 0x21a608d82230c06)) (q (w 0xc8a435c28104bd 0x9442b7486d85be 0x156c170859890df 0x12c428e48718b6e) (w 0x208c28e487383aa 0x16dc26d84a50b02 0x21d60f681c69047 0x8ba43bc2d71039))))) (q (q (q (q (w 0x67c2d24879848e 0x1b6c331487b8336 0x21fe2b0854690fb 0x48a440c4f1099d) (w 0x1bb434d4883854a 0x1a8c35048858dd6 0xcea444c659110f 0x176c318488b8402)) (q (w 0x18c6416846c8bb7 0x1a64446c6f50d0d 0x190e3768642911f 0x16f43f348918bf6) (w 0x1f3c2e4879c9127 0x1e1405e87ae912b 0x226644686e8912f 0x16c244dc5d90cd1))) (q (q (w 0x216c31b46f98df2 0x16a40d2833890b7 0xaac441489d861a 0x187e2ee861e9107) (w 0x18b244fc50f0b69 0x20c413148a18dea 0x2086410857e9147 0x18d2452c20f0585)) (q (w 0x229e2ff82630bbe 0x17f4454c6e10d05 0x1a0637a86809157 0x188a456c5db0bf9) (w 0x7a419c46238bc2 0x1f2a458c30d115f 0x22ce3cd87730502 0x1dfa45ac14104e5)))) (q (q (q (w 0x22de3bb877307be 0x1baa45cc6810d31 0x177c2ff48bb8dda 0x17fe0ad81228bbf) (w 0x1ddc3cf82810fc9 0x18ec3738604917b 0xa8c137463b8236 0x23060f48122917f)) (q (w 0x7bc3b548c38ed6 0x197c19e48c39186 0x46c2ec860c918b 0x18362b0858a8bb3) (w 0xb3a460c1ef1181 0x231e17b83350332 0x162c2c685630bfd 0x222644483269193))) (q (q (w 0xcd2465c17f0389 0x190c31748cd83ee 0x234613282c3119f 0x1a22469c4590b69) (w 0x12dc3ff48d58dda 0x7dc3ff48d78fe2 0x15842c348d98ed6 0x16ec2db87e491b7)) (q (w 0x16fc2e287e491bb 0x1e7c2e087a891bf 0x17242e187e491c3 0x17043bf48e191c2) (w 0x58409148e38eee 0x6842c5858d04aa 0x239e0fd833891cb 0xfec47248e9861a)))))) (q (q (q (q (q (w 0xa6c08983370676 0x23ae124826c91cb 0x2302476c8c1037e 0x1eb2475c14111d6) (w 0xe743e848ef88a6 0x1d52479c7ed11e3 0x1bca47ac2df05ba 0x1bce2d883271026)) (q (w 0xb743a548f785de 0x18ec14748f98f1a 0x23f624287de91f7 0x1f3a033c24b00cd) (w 0x14ba125c7490152 0x7bc0e448ff897e 0x29c3a549018276 0x1a8c37e49038f1a))) (q (q (w 0x1f842e087fc8dfb 0x89c16748df91be 0x1774365490585ea 0x1f9c21487ce920f) (w 0x6a426949098e92 0x1bd435b490b8336 0xb940b682c48d6f 0x47409082b48deb)) (q (w 0x243e0eb8328921b 0x1914369c6e10da5 0x14ba489c53d1223 0x48415944f989f2) (w 0x4bc3e84915823a 0x1bb431749178eea 0xb3a48cc6d10c5f 0x93c168491b841e)))) (q (q (q (w 0x5e40e3491d848e 0x24863298324923f 0x172a491c15d0245 0x430189258dca) (w 0x5a40b789278236 0x1b4637686d082df 0xc9a48cc91904c1 0x172c00049298ca6)) (q (w 0x18b413045cb8b9a 0x20c42c045cd8bc6 0x6640c245e384c6 0x24b618a83349257) (w 0x24be3ca816d0ed1 0x166a2f0c5e10c95 0x4bc24a464b8a9e 0x24ce32086e89263))) (q (q (w 0x148249ac6df0b01 0x195a49bc38703b6 0x15342d145dd8bba 0x24ee0bf81c69273) (w 0x169a2eec5dd0d95 0x148249ec54d05ae 0x233c12f493f870e 0x250627885a2919f)) (q (w 0x250e3cc82810f75 0x1c4a49cc4d91271 0x15342d349458072 0x1b3435d49478836) (w 0x16a412a85a28d77 0x66c0d081c69293 0x25360ab81c69297 0x16a42d182550ad5))))) (q (q (q (q (w 0x254610d82c2929f 0xcd235cc6ed0d71 0x14a427b49538532 0x25562f082c08a53) (w 0x197c33ec6e50cf9 0x19c6372867092af 0x1c624acc2fb0b4d 0x7644adc76503ae)) (q (w 0x1c144ad495d835e 0x257e26d859c92b7 0x147a4b0c20f04dd 0x1b84356496389b6) (w 0x1b8628583768d5b 0x16d2451c8a30af9 0x18bc34449658a02 0x259e0b687828c5f))) (q (q (w 0x161c2c682510ad9 0x25ae1f2857e92d3 0x82e106811d0415 0x8363d084850f45) (w 0x9d44b6c4a30b19 0x162c0b184bc92df 0x123428e49718b0e 0x14041c6836c891b)) (q (w 0x9bc0ac814492e7 0x93c19c497584e6 0x249432f49778676 0xcda32fc33d0002) (w 0x86449349258492 0x9542b749798422 0x57415a497b8b42 0x16224bec339066e)))) (q (q (q (w 0xa6419b497f8946 0x260e0a2826c9303 0xcda4c2c2f705a5 0x1eaa4c3c33b0342) (w 0x11aa4c4c5bb0b92 0xe1c23748899112 0x1b3e35186ce9317 0x162a1b6c50706d9)) (q (w 0x1c1a4c6c58702c6 0x11aa3abc7570072 0x2646072898f905a 0x264e229807101c9) (w 0x17ea4cac22d0a95 0x20d42bf49978dda 0x26662a788358b62 0x1bda4cdc83908d5))) (q (q (w 0x16c4203899d91aa 0x267e22485bb0842 0x86c204862f04c1 0x2244162462f873a) (w 0x268e05389931343 0xc924d2c3f5079d 0xc924d3c5bd05de 0x25ca410c5c31042)) (q (w 0x12dc299497388b2 0x41c19b49a98b66 0x1a264cb86889357 0x265e05a840b102e) (w 0xe2419e887d0cf1 0xe7c1cb865e8713 0x1bee37d85b08cf3 0x128c29946cd8d9a))))))) (q (q (q (q (q (q (w 0x93412a82ce90fb 0x20b6416846e935b 0x1c824d7c0a701c9 0x72a4d8c70101d6) (w 0x26ce287894d929a 0x223e204888f08d5 0xd6c2eb86510ced 0x1b3c35046778002)) (q (w 0x1b3e11685448d43 0x26d625383810a35 0x39242dc85b04c1 0x26e605489b78c02) (w 0x11aa4ddc8ad04c1 0x392341c6830d3a 0x108c4cd469d905a 0x26f61f8846a905b))) (q (q (w 0x266a4dfc1ff0675 0x55c0a249c18836 0x271637b85b09387 0x1a124e3c6eb0dda) (w 0x1bf61e385b10dfa 0x266a4e4c601102d 0x271c2cb49cb8862 0x273e210899a939b)) (q (w 0x1bda4e8c2f91355 0xcf2375c6eb0dda 0xc3c4d546698cd2 0x1bde04086fc8ddb) (w 0x18b237ec5070b69 0x18b6130846b1066 0x1a12419c5250b0d 0x1bac2ce46858d46)))) (q (q (q (w 0x178437f46eb8b62 0x27562d882c713a7 0x269e352865b134d 0x216a31bc65d0c6d) (w 0x266a4ebc075050a 0xa8c2c541038206 0x276e17282c293b3 0xcd24eec113066d)) (q (w 0x18dc13249df8402 0x278e1eb83cc93c3 0x27324f2c2a10b19 0x1b3436549e78a9a) (w 0x2752366c51b0d97 0x13f42da49e9816a 0x27b604080e493d7 0x123a4f7c8430b01))) (q (q (w 0xa6413649f1894a 0x27d628285b493e7 0x27de2b182290a89 0x1282331c6630679) (w 0xb42424c4991092 0x15842d149f984aa 0x27f605a82c693f7 0x166a4ffc15b0979)) (q (w 0x2d42054a018a9a 0x199e333833c9407 0x15ba502c4510b61 0x281e2a1854b049a) (w 0x184e19e889b0c25 0x16d244dc6df0af5 0x255c19e4a0988ba 0x1a36351868c92af))))) (q (q (q (q (w 0x1a1a4e9c9d30b61 0x20413046879026 0x269e4d3846a9027 0xf42505c9d30585) (w 0x20dc2364a0d80d2 0x11b241bc421140a 0xb5c19a4a059072 0x16c44ce8408941f)) (q (w 0x284617c82d0933b 0xca2509c1250921 0xa742c54a1584fe 0x286628388d2942f) (w 0x256a50dc45b0831 0x16fc415495b8632 0x20a62e488289057 0x21ca40bc451102d))) (q (q (w 0x17144c548738b7e 0x23ae19588ea9317 0x273a444c5c91111 0x113434e49cf8892) (w 0x223e224888e8d3b 0x20da47bc5bd11ed 0x170c4334837889a 0x17562ea800090cf)) (q (w 0x22ebc5d70001 0x174400045cf8b9e 0x62e980008ba3 0x46a2e9c6030235) (w 0x181c08d46038c0a 0x181e304811a8c0b 0xcf208dc60b0235 0x199419e46098cc2)))) (q (q (q (w 0x16c637f85b0867b 0x17d22f7c6a30bdd 0x19742fb45f58d46 0x182e37286a68bef) (w 0x183a32ec6e50cd5 0x1b9430a460f8dca 0x198637386728c2b 0x180a2e7c6e70b9d)) (q (w 0x1b9c30446038dce 0x174636d85d08c13 0x198a302c6db0c09 0x1b0c33d46638db6) (w 0x636180008ccb 0xcf2303c6c30c0d 0x1a5c34a433d8d86 0x175634b85d48cd7))) (q (q (w 0x17ca333c6970ccd 0x19442eb45f38ca2 0x19462de886c8baf 0x23b2339c45313d9) (w 0x11444cb467b8656 0x1a5e07489a28d2b 0x1bda351c5bb139d 0x113c31746a788a6)) (q (w 0x1b0e2dd88368c5f 0x1b6e1f183db0ccd 0x15f2372c0ab13b5 0x14742cc86e78636) (w 0x20bc48388bb0dba 0x20fa37bc6fb138a 0x12b441f46ff869e 0x30416848378956)))))) (q (q (q (q (q (w 0x23b6417865290db 0xcda4cbc6cb0a3d 0x175431549a3862a 0x276e0548672939f) (w 0x17624f6c4ff0b69 0xc2c19c4a1d85da 0x28864768328943f 0x264a511c28910d1)) (q (w 0x83c2a24a258152 0x1bae26d86ea944f 0x283a514c2fb0b51 0x136c4cb4a0f84ea) (w 0x28b60ab826c9457 0x264a517c0a10829 0xe342404a318c02 0x28d64e3859a9467))) (q (q (w 0xcda51bc4590dc1 0x23b41924a3984ea 0x167426c85309477 0x28fe2238964947b) (w 0x26da520c5370b35 0x67c27d4a4380d2 0x2182522c4cf09ae 0x153429d4a47841e)) (q (w 0x292e07889929493 0x293627384e5107d 0x822527c1cd0a41 0x294619d83370342) (w 0x294e0fd82f70671 0x29562eb866f0689 0x148252bc2df0de5 0x16322eec3270bba)))) (q (q (q (w 0x10a42044a59853a 0x9542d44a5b8152 0x28410782d094bb 0x2986369868a94bf) (w 0xbe4531c29b1355 0x299e14d833694cb 0x1b021d3c957074d 0x136c2cb49578bb2)) (q (w 0x13ae35f84ea94d3 0x1572535c2050671 0x29b62bd85810482 0x1512537c08707a5) (w 0xa2408d4a718aca 0xf1c02c83a894e7 0x42c19c4a758786 0x198c349843294ef))) (q (q (w 0x29e622d85b48d27 0x131253dc2050675 0x1ad253ec36906be 0x22142354a7f8bb2) (w 0x153c5344a818b36 0xb5418181829507 0x2a1e17d82d2950b 0x982318c63101c9)) (q (w 0x194c1944a89841e 0x78c14486509517 0x2a3e2bb859a951b 0x293414481e30645) (w 0x16742cd855b0ab2 0x133c0be84fa9523 0x139428d4a9389ae 0x2a5e03483ce952b))))) (q (q (q (q (w 0x9b254cc54d1069 0x24f41924a9b845a 0x15342c4493d906a 0x181430b8174953b) (w 0x2a7e14e83348c2f 0x8d2550c1a70099 0x2a8e1398271048e 0x9d4552c3d70b15)) (q (w 0x15b2553c3251336 0xabc19d4aa9849a 0x2ab61eb899a9557 0xc92557c2af0b19) (w 0xb7c1934ab185be 0x159c14b85889567 0x159c17f85a6956b 0x2ae611982ce956f))) (q (q (w 0x5ca55dc5170b39 0x14ea0b9c5d30c2a 0x12a55ec6f90da6 0x89c16840198032) (w 0x9542b6404b85fa 0x2b0605089b6957f 0x1632561c4b913c9 0x47c2b64ac582ba)) (q (w 0x1b4c37c4ac7897a 0x2b2e0d485a69593 0xb42566c06f01c9 0x8ac2a34acf845a) (w 0x13d42d24ad18ac6 0x2b5617b833495a7 0x102256bc22d1305 0x58425e4ad981c6)))) (q (q (q (w 0x6060cf818095b7 0x79e0f386030c49 0x1896462867106b5 0x19c625d84b70289) (w 0x14ec2a0823d0abd 0x2b7e27985a495bb 0x27e2570c3e11335 0x1a8428f49f9849a)) (q (w 0xf0c007834495c7 0x1b7c235400f878a 0x1826304866c8dbf 0x2b960ef81e30bb1) (w 0x4ae256812b0921 0xcda573c10b066d 0x128c24f4ae9853a 0x2bae0ae8532893f))) (q (q (w 0x8ba576c081102d 0x18a41104aef8492 0x2bce33386d695e3 0x11ba57ac5011411) (w 0x153429f489b9136 0x12e4158858c95ef 0x2be61bc883a8973 0xca257dc45f0b69)) (q (w 0x194c23785810a32 0x1be44178887103e 0x1a842904afd90b2 0xf1257fc3871316) (w 0xe741e14b01873a 0x2c0e2a788208787 0x162a582c20f04d9 0x2ac3174b078ace)))))))) (q (q (q (q (q (q (q (w 0x1784162462f80ea 0x2c2e31b82629613 0x1692586c2ad0b19 0x15b42c44b0f834a) (w 0xe1c571898a9623 0x2c4e12a858895c7 0x3fe21880ff1501 0x10224b6c96d0a41)) (q (w 0x128c2904a818156 0x18540bb4b15920e 0xc1439e46158ba6 0x2c5e21084230f02) (w 0x22224d3c431134d 0x1df258cc2ef0862 0x12c45264b1b83ca 0x16c4344b1d895e))) (q (q (w 0x2b405885d6963f 0xa1c17483249643 0xc94120859a9647 0x74c2e94b2585d2) (w 0xf44934b27839e 0x1752594c0b3015e 0x46a595c0af0166 0xb52596c1cf03a6)) (q (w 0x24a2597c2d30492 0x1762494c82f05ba 0x51c0e54b318512 0x9242d341479366) (w 0x19de01186769367 0x24ae0e4892b0395 0x29b2599c22b059d 0xe3c2404af395e6)))) (q (q (q (w 0x2cde155833a966b 0xa9419b4b3983fe 0x287a59ec3071677 0xc1c19b4a1f83f2) (w 0x2d062e48858967f 0x2d0e0d081a50b51 0x257a5a2c0ab0de9 0x24ce17286f51266)) (q (w 0x25c64b48ac712e1 0x71a563c24d0465 0x7b447f4b47833e 0x11343d84b49823a) (w 0x150c126822e9697 0x138c2cc422f8a96 0x150c126854a969b 0x2d460c68926969f))) (q (q (w 0x9c25a9c503038d 0x56c0a14b558282 0x1c425abc4990942 0x7640eb87d50722) (w 0x1e2c0b687de96b3 0x233e46782c296b7 0x60626b8181099d 0x2d760988129124d)) (q (w 0x11c64b186a108e1 0x1c225afc4311265 0x86c29f4b6183b6 0x2d96304834296c7) (w 0x6e25b3c6d10a7d 0x86c12f4b698c46 0x28560ec8a1496d7 0xb025b6c1fb15a9))))) (q (q (q (q (w 0x179c01541b18362 0x13f40c0402b8ba2 0x16862d08abe8bcf 0xb4255fc54f0af9) (w 0x4945824a85950a 0x188c2f081b90582 0x2dbe09787dc960b 0x21f25b8c4b70935)) (q (w 0xb84160487d86f2 0x121426342118422 0x136c2cc4b7382da 0x2dde242853c96eb) (w 0x1dda5bcc5610a85 0x2041e24b6f96de 0x1e7c07c870a96f7 0x1e44053874e96fb))) (q (q (w 0x2e06218846a96ff 0x2df25c1c0a90e9d 0x25542d8486590ca 0x223a5bec2df12ab) (w 0x15ac2d24b85873a 0x21d62818874970f 0x71a437c86f0a89 0x140c0e24b898a12)) (q (w 0x1b7e36f857e9717 0xb425c6c94b05a5 0xaca5c7c2d50336 0x2e460ac824704ce) (w 0x2e1a5c9c24f059d 0x2ae25cac30309e6 0x140c27b4b978606 0x2e6643d85a50306)))) (q (q (q (w 0x2d222d1cacb0b45 0x2d2627a8acb8a06 0x2e325cdc4f309a1 0x5640e44b8d82f2) (w 0x2e4e1238b92973b 0x2e7e21084230ea9 0x2e863a983f10e41 0x2e8e3ec83f10e59)) (q (w 0x1cfa139c24704e5 0x12225d2c78b0846 0xb42244c5d90d52 0x1f6a354c91d0466) (w 0x2e7e5cf87470862 0x1c6a5d3c54f0fe9 0x16925d4c71f0a9e 0x1a0c5804bab8ac2))) (q (q (w 0x2eb624287788d07 0x13da5d7c2f5066d 0x2e4c5d8c5a502fe 0x15342a34bb384a2) (w 0x24265cf8908976b 0x16925dbc2ad0675 0xf5c23f4bb989ee 0x13e25dec41b1777)) (q (w 0x2e2e5c5850302fe 0x2ece17a8bb3066d 0x247a5dfc089079d 0x16225e0c1a50a12) (w 0x2f162b68bc393fe 0x53c11f83630dfd 0x16642cb851b0322 0x9b237fc5b90a3a)))))) (q (q (q (q (q (w 0x129428e4bc78376 0xcd25e5c1d91793 0x29744a04bcd85f6 0xbfc2d2494189e2) (w 0x1b4c2a04a5d8ace 0x2d2c2e48102979f 0xde4502410388c2 0x2f4e1568bcc97a3)) (q (w 0x10525eac5010a65 0x136c3664bd7817a 0xc442d346cd8b72 0x2f6e0b684c697b3) (w 0xdca5eec6cb0a39 0xdc25efc459071e 0x2b521b7c36f0b66 0x17044024371853a))) (q (q (w 0x1e7a46ec8dd0fce 0x9b2449c9891126 0x142c25e4989853a 0x210437d4be18a02) (w 0x7a40e34841890a 0x1e541f2872497c7 0x1ca41f287ba97cb 0xcdc33d85b497cf)) (q (w 0xf7c1f2872e8cf7 0x1ce41f087e497d3 0xfc43954beb97d2 0xa6419d4bed8f82) (w 0x1f2a5f8c1ef17df 0x9b25f9cbeb17da 0xf543d64bf5849a 0x6fe0df85b497ef)))) (q (q (q (w 0x2fe60f4830d0669 0x9b25fdc94b0669 0x5940e14bfd846a 0x300628485b497ff) (w 0x722601c17b038d 0x301e0b08c0582b6 0x265a604c4bb09f1 0x2b324cbc5c703ca)) (q (w 0xabc4ee4acd81d2 0xf5c2c68bf293bb 0x106c20a89089817 0xabc17c8336981b) (w 0x30462528778981f 0x304e334803b0bad 0x1b82294c1a50a51 0xa6c3b84c1588be))) (q (q (w 0x2cf60838b3c982f 0x2fb260cc1111671 0x41c6074be997d2 0x303e22f83cc97db) (w 0x280a559c5bd1565 0x16e44b14a0388a2 0x306e22e86fc92c7 0x257a325c5b70c95)) (q (w 0x114c5bd495f8b72 0x2c062278b0096f7 0x296a60ec50b0941 0x3a45124a5b88a2) (w 0x2c8e2db8b22944b 0x2e525a0c44d1681 0x16fc5e54b958242 0x51e28781469797))))) (q (q (q (q (w 0x2d5a499c5b91265 0x17145af4c1f8a16 0x2ece0908bb296bf 0x302258cc1011631) (w 0x16fc4224c09823a 0x26662db8998908b 0x2c92571c5c515c5 0x141c5224b258b7a)) (q (w 0x3fe2dd80fe948b 0x226a238c5b908e1 0x114c518489b8b82 0x1bde2db86f688a7) (w 0xf0a4dac5c51369 0x16fc54143c3889e 0x28562e38a14889f 0x2df2518c5bd14ad))) (q (q (w 0x67c27b4a578b7a 0x17442f5803e9507 0x1f9c07787548bd7 0x15be2b7854496fb) (w 0x48a610c195107d 0x12142484c23980e 0x309e4868334984b 0x30a614983090669)) (q (w 0x48c615c2930669 0x30be1498122985b 0x48a618c5030b69 0x9241374c338276) (w 0x30de1d0865e986b 0x140c0a0813b11fd 0x9c40a08bc291ff 0x30ee260849a9873)))) (q (q (q (w 0x30f63f884a51009 0x13261fc459113d 0x184409a402d805a 0x184653f84b2826b) (w 0x162253fc15717f9 0x9341374c41896e 0x13ec2684c438b12 0x1fb42528800988b)) (q (w 0x312614e87ba988f 0x1f02625c4db15c5 0x1f8c626c7cf1602 0x1f242a787cc989f) (w 0x314e0bc887498a3 0x166a5cec5031739 0x45a44cca5b1132 0x48a62ac391071a))) (q (q (w 0x316617b8c5785ea 0x24121b8c1fb06e1 0x28a262dc1210306 0x8044a94c5d89e2) (w 0x317e043826e92a7 0x16a2630c22d10dd 0x117c4b24c6389ea 0x319e116856e98cb)) (q (w 0x2b4a634c39d0a75 0x67c1674c6b8ad6 0x31be08a833698db 0x2932638c4590901) (w 0x141c2684c73870a 0x2b5c0ab8a9a98eb 0x1ef42a787b898ef 0x99c1674c798f76))))))) (q (q (q (q (q (q (w 0x89c09141c38386 0x31f60f48ad498f7 0x31fe3ff854f0ff5 0x19320b9c18d02e5) (w 0x7bc19a464d8c0e 0x2c02641c2ad1903 0x12942be4c8580e2 0x2e260bf8b88990f)) (q (w 0x175a644c45d0831 0x150a052c0a50146 0x44419b4c8b8a9a 0xb4c1808c7a991b) (w 0x7fc63d4c8f85aa 0x8b41674c9183f2 0x32561bc804c9927 0x2ee264bcae50cd1))) (q (q (w 0x326e1288c998ad6 0x22a64ec4d709ed 0x32861fa8c9f87f6 0x328e11682270ad9) (w 0x2e1a652c50909ad 0x1342653cc99034a 0x2a7429e4ca9834a 0x32b609d81c89957)) (q (w 0x31ea25fc4bf09f1 0x32be1378271027e 0x271e2db89c70c95 0x1ba45dacbb50b35) (w 0x22143254cb1905e 0x12ec5884cb388d6 0x32de1ef899a996b 0x293458e83e30af5)))) (q (q (q (w 0x44c19d4cb98b6e 0x1d42f14cbb8556 0x9822f1c28507ca 0xbfc1684cbd8436) (w 0xa7c09d8270997f 0x330e14e856e9983 0x33162c4859f0a5d 0x6b406a8045005d)) (q (w 0x13d40c385310b52 0xbe2b381230302 0x1d1a022c5270b11 0x1142d240d5814e) (w 0x12dc24c4045866a 0x1142b381228a4f 0x11619a81fb13be 0x48a4efc4a31539))) (q (q (w 0x33261848cc7861a 0x29c3a64ccb808a 0x333e2b08588999b 0x80402285011989) (w 0x352022cccb0976 0x13fc24c40d5816a 0x331617d82ce89ff 0xab415384f50245)) (q (w 0xab40914ccb808a 0x334e0228cd1854e 0x13fa66ac2fb0b49 0x140429744ff896e) (w 0x11418685a50b06 0x1166658cd303f6 0x332e040806f0e55 0x334e3b6816d0ef5))))) (q (q (q (q (w 0x1d0c3d884230f5d 0x33662e0883a99af 0x1e1a66dc0a90e7d 0x1dca66ec72500e2) (w 0x332e665872300e2 0x337e07880f50e25 0x1c22670c309066d 0xe438b4ce38072)) (q (w 0x339e0dc816d19cb 0x16c2674c0390e21 0xe438d4b6996d2 0x33b601c871c99d7) (w 0x1bea677c39117a9 0x2041314cf18b72 0x6e40108b5099e7 0x2b360538acc96a3))) (q (q (w 0x29c24a6c17f1299 0x5f45cd4cf58456 0x33de0ec83269737 0x46a67cc21904c9) (w 0x1f0267dc14d0482 0xec2ea4cfd88be 0x313e3428c4e99ff 0x2d8a680c1051289)) (q (w 0x15345524b63873a 0x340e2cd846b154b 0x1e92682c0a71415 0x2f6a382c95d0e0a) (w 0x57c1034d0789b6 0x2882024c04d0092 0x7d419c415f8502 0xb3c13381c4840f)))) (q (q (q (w 0x10a42de88989443 0x7e419c489985de 0x6ac0d2804c9a13 0x342e0928c3a809b) (w 0x1d74686c0390e1d 0x210e421857c8ebb 0x2872687c42b0ccd 0xdec6104a1d85d2)) (q (w 0x2a52688c5210a3a 0x2aec5024a9586f6 0x48a55dc82f0dd2 0x19a20f8c1eb03e2) (w 0x343a689c42f0856 0x14d45fe4d0f885e 0x6e400481389a2b 0x4de00681368273))) (q (q (w 0x215416d82d91661 0x1662598c1d9064e 0x13a68bc51d0aea 0x4e2027c01502ae) (w 0x20aa68cc5d30c1e 0x183c4cd81390766 0x19a42e9862307ce 0x5b459882db0b62)) (q (w 0x21541448287064e 0x34761448a4c9a37 0x11b268fc6bb098d 0xfb45264d218842) (w 0x10c43a24d2387ce 0x1ba4547899a9a4b 0x24864178921105e 0x162a547c0b10b95)))))) (q (q (q (q (q (w 0x18142754d2787f6 0x34a6053874489d7 0x34ae26d8d1f19e1 0x28ea584cb090b61) (w 0x124251dc44d01f6 0xe3c2414d2d906e 0x2ed2697c3fb08b2 0xc2c0914bb59176)) (q (w 0x34ce15581229a63 0x2cf419c833b0616 0x4f40e44d35820e 0x34de687811a827b) (w 0x34d669a8b3d1181 0x33c269cc3071a61 0xe1c6904d3b920e 0x2fcc4cd4d218b72))) (q (q (w 0x34fe03e85ca9a7b 0x144003834f0cbd 0x166c1b3801b076e 0x324072846b08da) (w 0x177c44386e90196 0xb0c32486410bea 0x113417280a70862 0x7d453b401b8b76)) (q (w 0x2d4210863080a3 0x23321b3c5bb089a 0x48a1dbc249048e 0x143409e444d8626) (w 0x29de1bd8c968beb 0x93c12980170139 0x2762118a80802f 0x174a129c3af0abd)))) (q (q (q (w 0xe1c4cb455f8c1e 0x265e22384108c1f 0x169a6a0c3870a3d 0x86c5054d438ac2) (w 0x351e2df8c869a8b 0x28126a4c3871409 0x7645184d4b8846 0x16c432d8aa69a9b)) (q (w 0x12541a584b4954f 0x42c68644958922 0x353e1028cee896b 0x866056821913a9) (w 0x249a6a8c0e304c9 0xb8c6a8812d024e 0x8644ea82c10162 0x16c42f086370422))) (q (q (w 0x8660568a8e8423 0x1dc69f4a8f8ba6 0x354e0fd81229a7f 0x25526aac2a7066d) (w 0x94c2a0495582da 0x1b6424382538a7a 0x355e2e985d90c16 0x21fa6acc21913a9)) (q (w 0xf467f4d5b841e 0x35760b381b899ff 0x12ca6afc20f0a95 0x65428f851d06a2) (w 0x13f429844b38322 0x33fc5964d6189e2 0x2cd608a8b349ac7 0x1f126b2c45913d9))))) (q (q (q (q (w 0x10845da4d6792aa 0x32a25dac0b5114a 0x5b41604ca98332 0x17245008aa69ad3) (w 0x2a9e2428d2a9403 0x35ae41786e91401 0x35b65e1824d1789 0x205c6b7ca470585)) (q (w 0xc9c32985f90c82 0x93c2d24d71816a 0x8a45384d7384a2 0x35de53983289aeb) (w 0x1bca6bcc4850a81 0xa242764d7b85ae 0xca45e4837b1afb 0x1b1443382db05b2))) (q (q (w 0x172441786f30ca6 0x23b647688549aff 0x124a6c0c41b0b4d 0x255c2774d83824a) (w 0xb6c16c828912af 0x20bc32986f30652 0xdec1c08d1a9b0b 0xd842774d1b90ce)) (q (w 0x36260ec86f29b0f 0x20bc32986dd1a35 0x2ee268dc1d90b92 0x93c1364d8b8ace) (w 0x1b9c5e44d8d8492 0x2ff2373c5c3094a 0x47c00b4d8f8276 0x740cb802a802f)))) (q (q (q (w 0x1674035806d06d6 0x22ec4d780cb058a 0x1a6c42685f70bc2 0x7605382e50d4a) (w 0xa7425b81f71305 0x1d442a787548057 0x1eac43587808197 0x794140877c832f)) (q (w 0x1a9432d8889064a 0x1a8c3ce436b88d6 0x13e26c9c7ab1b23 0xbf41b58c239846) (w 0x71c0bc817f05ae 0x3656351877486d7 0xdac168820f10d6 0x1a9431b81c9024a))) (q (q (w 0x273c1124d9788d6 0x2c0400f80af006e 0x19cc13d89cf84ca 0x1e743b78cf30102) (w 0x1a043528637109a 0x83c0cb427b8d32 0x9ec1b58d9705a2 0x18dc0e48125056e)) (q (w 0x273a0cbc46b0d4a 0x1dfc0408673164a 0x65c3d488050fb2 0x213431b86811176) (w 0x1a9434c869b0cb6 0x72409282b708d6 0x11bc0218328832f 0x18d445088870ca6))))))))) (q (q (q (q (q (q (q (q (w 0x1e743ba828119e6 0xdae2018b7a84f7 0x18d42ef86850ce6 0x1eac3c0828119e6) (w 0x1f624e7c27b0842 0x273c6cbc8050842 0x11740e48125032e 0x1a8c3398780832f)) (q (w 0x273c23586a5109a 0x1f6213dc12504f6 0x2f413d88050d46 0x72407381970142) (w 0x9ee1ef87ba832f 0x65e08c8893032e 0x1f624e7c17909f1 0x77408d4d9988ba))) (q (q (w 0xc94193827704fa 0x367601c875a9b37 0x1dd26cfc39d0a7d 0x368e3518da188ba) (w 0x2dec2f9805d0175 0xe0c33480350ce6 0x11bc1d9842f0842 0x207c443857f08d6)) (q (w 0x195432c85f90d02 0x364414083290ca6 0x31415b8da308ba 0x100c3ed45f3839a) (w 0x19cc5bd846b08ba 0x19642fc8681110e 0x1e0414083290ca6 0x17ce0e685f30f56)))) (q (q (q (w 0x9f46c8cb2b0235 0x21341948da58ce6 0x1a9417682e90cb6 0x1f64210846b1112) (w 0x20143bf803708ba 0x17ce0e685f30f52 0x2c9413e82ed1b21 0x22ec19483270ce6)) (q (w 0x1a9434d865b109a 0x117435187ae9b23 0x8b43dc4da78f7a 0x36ae22e87ae9b53) (w 0x39c6d3c27b1b4d 0xc942ca846a9b5b 0x194c34c8daf8afe 0x36c62fe85f9103e))) (q (q (w 0x221c32986dd1b5d 0x8926d7c6351142 0x18a458188210ab6 0x16c168800105ae) (w 0x28400f8009041e 0x2043398cf304c2 0x1c1c1408db11b5e 0x1c7c44980e7056e)) (q (w 0x19ca112c3df0e16 0x89438e48218bbe 0x2c0e0bc8122844b 0xc04647819d01b9) (w 0x36d61ef86a29b67 0x19cc23580c70649 0x22842ef88870ca6 0x66c18b4db78c6a))))) (q (q (q (q (w 0x1ffa18bc2d105aa 0x128c28c81cd0a66 0x207c32985810652 0x1a742fe85f906f2) (w 0x11743ed451981ca 0x20428c80a91b73 0x14663c087550502 0x272a6ccc9db1b31)) (q (w 0x1eac3d4874107be 0x22ec1c88a3c9b77 0x7340ec869b0efa 0x10c41778b1908d6) (w 0x2ea51ec3df0e7a 0x1a8c05dc5d10be2 0x394096803b00b6 0x36bc4d38cf304c2))) (q (q (w 0x28f414080811b62 0xadc1ef851907be 0x17466d483168a33 0x9542f8c6cf0f71) (w 0x17462e8822705a2 0x1a413782cd038d 0x17444d3c0a101ca 0x1a6c42688bb0c96)) (q (w 0x2c6423581cd0d4a 0x224c3a1843105de 0x17463dd83df0f7a 0xb4a51ec45d1211) (w 0x36be0d48b19833e 0xf7c51e88931335 0x73c59288fa947b 0x28ec32986e903a6)))) (q (q (q (w 0x224c046882f11ee 0x10c42e8875b04b2 0x28f4402875305de 0x17466dd80e7020a) (w 0x1f3a47bc91d062d 0x36b43d84a3d88ba 0x2dec3428b40964b 0x1dc413b8d369b63)) (q (w 0x22ec6814d378326 0x340e2fc86990bf6 0x10c6ddc45d0e21 0x194c34c832708de) (w 0x53c69b4dbd905e 0x194c37483270b32 0xf742c5854d105e 0x35ac2108dbd07ae))) (q (q (w 0x7243ad4d379476 0x36f60e68125036a 0x34da6dfc0391b75 0x1d6a6e0c2d105ae) (w 0x41469b4dc39b7e 0xc406e4d3781ce 0x2c926e2c0610063 0x216a69bc8931a6e)) (q (w 0xc26e3c0810636 0x1d6c603858d0132 0xc609181051b7e 0x301c41e812f0eb5) (w 0x9942c684b90976 0x1a8c361863707ae 0x39c09180310b62 0x83c59281051126)))))) (q (q (q (q (q (w 0xb5c0828dc50102 0x9f45948dbe8063 0x5e43ad885b136e 0x370410780810062) (w 0x39c4498b25020a 0xb5c16982e905da 0x5fc60440319a6e 0x794487877d0eb6)) (q (w 0x20bc3298329039a 0x524303863d051e 0x368a487c571011a 0x5e43ab4b2987ae) (w 0x2ca42c5824d0246 0xb4c0188707121e 0x34dc16b82ed05d2 0x41444980e71b82))) (q (q (w 0x7841944031964a 0x2b02487c27d03c3 0xc43b8808101ce 0x28746cd40319126) (w 0xdf448786690cce 0x281432983dd07b2 0x34de210882f0d46 0x26ee04089bb0ce5)) (q (w 0x1c1c3ba80430d85 0x26dc32980810652 0x39c05e80a1105e 0x194c04085cc8087) (w 0x173616b83250ee2 0xb4c06e819d0245 0x28ea06ec20f0b9a 0x374168819d85ae)))) (q (q (q (w 0xac404b80e70086 0x224c01882750552 0xbc2018c105164a 0x18241a240438c9a) (w 0x1736300867285e3 0x182607387810142 0x1ffa326c3870ffd 0x72409181f30c1e)) (q (w 0x1dac0928189032a 0x172c2ea8d9b0ba6 0x9dc01b803904ca 0x2cc057865b04fa) (w 0x26dc2d8885b0bb6 0x41438f80e70df2 0x36c26d1c20f0102 0x200c2c5839d07ae))) (q (q (w 0x368e6d1822b049a 0xe5c1a3837d0ccd 0x2dec1e38d9b08de 0x17e445486530d32) (w 0x11aa6d8c0810bfa 0x1a044438b7b0806 0x2cac6cd86530cb2 0x19666d88673006e)) (q (w 0x1ffc0f283870bb9 0xf5c2c684a30976 0xbf418081230cb2 0x1f6c6d182d105ae) (w 0x1e04082871f01ce 0x224c59280310c12 0xc0416845dd88ba 0xac404b80dd0246))))) (q (q (q (q (w 0x18242ee82750552 0x2c9444980e70062 0x11ac1de89b68063 0x17e446a86990812) (w 0x31ea04bc4210bf6 0x2d5409d8d6d03da 0x1a43ad8271134e 0x8b405080e50072)) (q (w 0x28404b87ae81bb 0x39c38682a301ba 0x290c13740979126 0x39c05080bd012e) (w 0x25e15181051126 0x9c40ad8db318f5 0x162c2c480950132 0x163204ccca30546))) (q (q (w 0xbf418080950bfe 0x264168826f04da 0xc459282a3012e 0x7ac0e340318f7a) (w 0x26613b8b2c812f 0x1cf22eec2ef1ad5 0x9dc2e945cd8b9a 0x224c2ee87428c13)) (q (w 0xc4073845d1212 0xf5c07f4659964a 0x3fe2c4858d0a9a 0x1f6c4d3c0811371) (w 0x1d5444980e708ba 0x196601886590f02 0x290e2c586d315ed 0x223c20483d70d16)))) (q (q (q (w 0x11740604d9b873a 0x1be41eb8a429b47 0x8b43a8839d0d46 0xbbc1688747041e) (w 0x162a521c2a305ae 0x36ce1518db19946 0x9bc12a80950b15 0x3706151831705a2)) (q (w 0x2424521ca431ad5 0x368c44980e708ba 0x2a46cd4dc58f7a 0x83c3aa8db91b37) (w 0xc46e286589b93 0x2aa42c54031964a 0x2aa634183d70cb3 0x162a592c45d0f39))) (q (q (w 0xc43cc4dc5955a 0x372e552853e8063 0x9d434286d3078a 0xe7442d88590df2) (w 0xc601887b09b9b 0x373e040824b136d 0x1d5a6e8c0390e31 0x26140508dd38ce6)) (q (w 0xcd40b081230332 0x1534126859b05ae 0x177c1eb8aaf0b16 0x20bc42c899b0dd2) (w 0xe438f4dd5855e 0x1d6c4848dd51baf 0x37542008dbe9bab 0xb5c6414dd58eb6))))))) (q (q (q (q (q (q (w 0x1534126859b0246 0x266c37483d70b16 0x1741e24dd9905e 0x162c31c83d70b96) (w 0x230411b824d0522 0x4940a680090392 0x19cc1328261003e 0x15c410783190102)) (q (w 0x1e042188dd8846f 0x1a1431b82370e7a 0x31f442c85b10bbe 0x41c04680e71baa) (w 0x126a11bc2af0222 0x71231cc7f111ae 0x1dac46c88cd0592 0x9940928639025e))) (q (q (w 0x1f6c4ed85fd0bb6 0x2043ff8755041e 0x16ec2e2878108ba 0xabc08380e7046e) (w 0xf7c4c789da846f 0x1a6413d846a8c73 0xe438148d78bf2 0x18046ecc9db1bab)) (q (w 0x1d5c46e8ddb9b7e 0x32dc3ec4ddd8eb6 0x1d4a6f0c0e71bbf 0x39c6f1c9db196e) (w 0x242446e8de111ae 0x266a46bc10701ce 0x242446b8de1916e 0x237408380e70772)))) (q (q (q (w 0xf7c38e4237846e 0x8de22e823691af 0x376e3ab8ddb0eb5 0x11b446683870fa9) (w 0x17e4681869905ae 0x316460380fe9bcb 0x19cc05082d105ae 0x39c3a387111bca)) (q (w 0xe1c55d847081ff 0x3024557874f07ae 0xcbc62c874d180e 0xb54168817f05ae) (w 0x19cc4ed80a10e06 0x41c07380ff0c02 0x316207fc2af0222 0x23644668bd50976))) (q (q (w 0x18c41bc83870ffe 0x1d5438f87db0152 0x41c073808101fe 0x3fe0d782af0222) (w 0x1dc2197c3871455 0x8dc6ed890901fe 0x3fe07381070222 0x3fa238caad155d)) (q (w 0x24ec60440ff88ba 0x1d6c46c88cd18b2 0x16ec2e287ff1bae 0x3fe157811101fe) (w 0x192c2cd85590751 0x294168867f05ae 0xf1401b80a10146 0x213434088bb0ce6))))) (q (q (q (q (w 0x11ac35286990d36 0x1f643a3871107be 0x18046f143a98102 0xee46f080e70752) (w 0xea648488dd01ce 0x1d543c086390fb5 0x39c48483a9100a 0x8dc07f845d11ba)) (q (w 0x31ea07fc111020e 0x2abc11bc3710976 0xe1c1eb87d50753 0x1c4441c846d08d6) (w 0x1d3c6cd87fa8c63 0x1c0c6cd871a8c73 0xf5c1d486389277 0x16ec14d846b1a42))) (q (q (w 0x2a7a1d4c22d041e 0x166c1c382d7149e 0x128c11b854d0c72 0x16ec14d8aaf142e) (w 0x1a7c483822d041e 0x1a7e1d4869b1176 0x293e56a81991309 0x9c42c4815b18f6)) (q (w 0x37434f80950ada 0x24ec1d486a5109a 0x83c11682270c62 0xa6c088810701ce) (w 0x315c16840dd8b76 0x254557815b0182 0x41c137826d118e 0x2a7429f43a98536)))) (q (q (q (w 0x1a2c3ff86d3046e 0x2a46cd84090b8a 0x200c3aa87db073a 0xea4107822d01ba) (w 0xa6c08380e71212 0x376018845d01fe 0x1d6c63e89010245 0xea611382378072)) (q (w 0x1c6c1ef80a91709 0x18c638e87030e22 0x18c234fc39d14b5 0x8b446e89090752) (w 0x26e43ec43a988ba 0x18c249dc3df0ea6 0xb4417a8a07046e 0x1a9442680e50142))) (q (q (w 0x9bc034893b08d6 0x8de1d488dd1212 0x8da318c0a91321 0x41c07380dd08ba) (w 0xc407f829b0222 0xe1c1ef87fc8063 0x1dda06ec46d08d6 0x1ec211bc45d1b9e)) (q (w 0x5e46ce40318062 0x1746c880ba9277 0x2ca43398b7b1b8e 0x1a6434086a5109a) (w 0x22ec2cd83d708d6 0xf5c2a6846b0d36 0xd4603858d0b12 0x48c01c875b006e)))))) (q (q (q (q (q (w 0x24ec10782b70456 0x264455686589323 0x196638680c50836 0x1d6c6038aad0b19) (w 0x24ec11581230072 0x106c55488029277 0x20422e87db1276 0x1e6432c87810e3e)) (q (w 0xb4c449841b01ce 0xc408c80d7019e 0x1f6249dca070cb3 0x17cc1ef845d1a6e) (w 0x39c4498119032e 0x1174341879c832f 0x17ce3d487a707be 0x2042f981971b39))) (q (q (w 0x224c018841b01ce 0x39c1dc893b1bc2 0x196401888930836 0xf7c140862c832f) (w 0x1eac3c088050102 0x224c1078659032e 0x89407380310836 0x117422041978cb2)) (q (w 0x65c2f9c105044b 0x33c16841978062 0x65c112862d81ae 0x14c44ad41978062) (w 0x7340918179033e 0x194c236832906f2 0x98431a88a1110e 0xb4c3b8820f0102)))) (q (q (q (w 0x4643cc80d7019e 0xc4449841b01ce 0x65c15882a904ea 0x110206bc0310be6) (w 0x35c3168317081e 0x35e0cb80310552 0x11ac18bc03911ad 0x18d40e488870eb6)) (q (w 0xca22f9c08104c2 0x1d6c32d8b8b1636 0x22dc23580390d4a 0x4142f9876f0e0e) (w 0x224c20d80e70772 0x83c48a82750062 0xacc0b1815d1722 0x8940cb80d7048e))) (q (q (w 0x103c47b40d78062 0x35c159c62d0882 0x371206bc031032e 0x224c20d80e70546) (w 0x36b401880d71946 0x103c6e085d0832f 0x18b415984410232 0x224c01880e7032e)) (q (w 0x41c11240d781ae 0xc63d8803101ae 0x162a06bc5b90fc1 0x1084341419787fa) (w 0xace2108a34844b 0xe4425d82030a65 0x11062a682b28407 0x2ea2e8cac90a7d))))) (q (q (q (q (w 0x2c05d45f380ba 0xf141e3805d003e 0x1a6442686811326 0x1f5232cc0710d4a) (w 0x8ca450c75b1b12 0xc140678ab71a86 0x1b446cf871a91af 0x15844e2803911ef)) (q (w 0x24563ad887b0a9a 0x18343838dcd0e35 0x245409182b10072 0x162a48ac20f0eb6) (w 0x30249dc5670552 0x16cc018845d11ae 0x245404087569323 0xb4c6e189159276))) (q (q (w 0x26e61eb8305020a 0x24ec158860d0465 0x2a7633c853e946b 0x2cc01e86d10ea2) (w 0x2aa64db89c50152 0x67c55dc43f0b51 0x2b26169812308ba 0x26e258dc0390e15)) (q (w 0x264456448d791ae 0x235c51a81230606 0xf5c2d980311276 0x26e6416873c91af) (w 0xb4a51ac3ad0d25 0x8ca48ac305122a 0x13c425e4ac996f2 0x159c2c48b570306)))) (q (q (q (w 0x2b2408f812114ba 0xb4c6df89150136 0x1d6c2d98305020a 0x67c4e085a88137) (w 0x270621f8d42922b 0x2704119843f156d 0x80c4504a5d88ba 0xc0c17f8ac98246)) (q (w 0x11742d98a5d05ae 0x16cc52e80309653 0x2e160ec87fa94bb 0x2c5c3a880811b99) (w 0x29745bc899b0846 0x39c04d81191652 0x264410785b30062 0x41458d409b91ae))) (q (q (w 0x276c211898e9323 0x1e744c88741131f 0x26c4c8c0e70ede 0x1ec43ad845d11ae) (w 0x13c41ca836e8137 0xb3c2d4819f0306 0x235e18281050c5a 0x5600a82b1013d)) (q (w 0x27e34683bd0811 0x60a52ec45d10d9 0x48c4c6859f099e 0x29741818da305aa) (w 0x167e1eb893b0b66 0x2c024d3c9a70e91 0x16cc56448ab9156 0x2e141934ac988ba)))))))) (q (q (q (q (q (q (q (w 0x17e445486531602 0x2c5e04086730bfa 0x1df2594cd890e9d 0x2a44448b1703b2) (w 0x80c43f8b290846 0x1d6c2d98ac90246 0x264417f830305ae 0x1ec43ad845d01ce)) (q (w 0x235c08c859f14ba 0x26e2d980310136 0x3340d684d917b9 0x10a066c30505a6) (w 0x21540dc823f029a 0x16c4379865b0c46 0xadc07380cd02ca 0x3360c480c50b22))) (q (q (w 0x1d6c10587051ba2 0xdba0d6c58d0946 0x13d42d4841b17a2 0xe1c425459f860a) (w 0x1c140d6870b0f4a 0x128c3ad80e70b3e 0x8fc68841ad8b1a 0x1bcc32d86c510aa)) (q (w 0x1c6438585b1105e 0x52425d87050072 0x1d6c07381ad18f6 0xa8c2c684a3020a) (w 0x17461ce85d09097 0xf5c1ee83d91095 0x16cc018875b128a 0x212a4c8c09b020a)))) (q (q (q (w 0x20f420e83c7067e 0x20ec4cd868500d2 0x12ec0ad885904e2 0x370c0d68c7b1586) (w 0x41415180e70b1a 0x27141c388f6835b 0x3344ef884b9076 0x1c1458d8dd101ce)) (q (w 0x39c2cf875b0416 0x1d6c4258dd0819b 0x82c57c85328417 0x56c0ab85890a9a) (w 0x9c46df80cd18f6 0x39c2d981ad012a 0x83c08282a30eb6 0x4143ad8945045a))) (q (q (w 0x26c2d980311322 0x16340cf85fe819b 0xb3c04a8ab70b52 0x334137826d0c5a) (w 0xa8c2d98031060a 0xdec61b40cd8136 0xf401d85210a7e 0x20bc4e286c50da2)) (q (w 0x16cc5cd41ad83b2 0x7f427a85308417 0x1f54299c39109eb 0x15343ad85b3035a) (w 0x11742c684a30b16 0x80c0d687d48b3f 0x1e743eb859f18f6 0x83c3ad845d0b66))))) (q (q (q (q (w 0x128c2c5854d045a 0x2b620d6c2a30b1a 0xd942318aa9077a 0x83c0ec851d0a42) (w 0x216434683dd045a 0x366a2cfc82f0d8a 0x212e3a087a70846 0x167c3a784230c71)) (q (w 0x162c2a6820f0eb6 0x8b41eb858d0946 0x83c2d9884b0a66 0x167c5c14533845a) (w 0x8b4107884b136e 0x1634251858b0a9a 0x80c00a806907ae 0x16cc0d6853318f6))) (q (q (w 0xa8c1eb80670eb6 0x1e7200ac3d907ba 0x1f8a033c45d1142 0x153400a87cf0ba2) (w 0xa8c22e83d70b16 0xb4a0d6c22d041e 0x117448a85338182 0x31ec10180668b3f)) (q (w 0x20fa033c2d70606 0xdec17582e7085a 0x228441d899b0702 0x31ec0a482030faa) (w 0x11743a385b30b3e 0x16cc3e7879d00ce 0x19e08c845d01ce 0x108c3688d9f0ea1)))) (q (q (q (w 0x83c216c99b138a 0xa8c2c5854d045a 0x17462a6842c8b3f 0x10b42a6843f0b4d) (w 0x17445e1442d88ba 0x16cc63d8caf0406 0xa8c138822d041e 0x1744181842c8ba3)) (q (w 0xc4073859f012a 0x1ec4116820f0b66 0xc407381ad00ce 0x26c06681190b66) (w 0x2a140be812280cf 0x16340ad80c105aa 0x9bc13680951276 0x26c15180cd00ce))) (q (q (w 0x19e2d9803108ba 0x4144a285c91635 0x3362e487988137 0x4940978b710f41) (w 0x276c2fe85db04ca 0x6b610785b30102 0x1dbc16ac4f518f5 0x1e941c88203035a)) (q (w 0x16cc2e485c50e82 0x4bc5b887dc885b 0x17f42ed8265024a 0x16cc3bb808113b6) (w 0x80c16a8749041e 0x1e7c2e387e10722 0x39c04d8119085a 0x117444a85b30062)))))) (q (q (q (q (q (w 0x33606687b08137 0xb561ce887f0f4d 0x3943b78069117d 0x1024347884d13b6) (w 0x1d0421180a905aa 0x235c3d882d58b92 0xc403388950136 0x1d6c22e80e70b66)) (q (w 0xec69f88c480cf 0x102420583ab06ba 0x28144cd88d5069e 0x2a421189b7138a) (w 0xd7401e8c128137 0x102420583a30756 0x28144cd88d5069e 0x10b60548423138a))) (q (q (w 0x19e22f80670f59 0x36fc6db81050e8d 0xf7c140808104c2 0x39c3ec87750f3a) (w 0x216c1408cec89eb 0x23843ad87570102 0x4143ad8b1b041e 0xa043a9459f80ce)) (q (w 0x2044db885b0152 0x26e231cc20f0ba3 0x238422f8639116e 0x212e1ef898e8c73) (w 0x22563d487410ede 0x13d42cf88e10c72 0x23843ad845d01ce 0x1fda27ac20f00ce)))) (q (q (q (w 0x1c6a2cfc7fd09e2 0xe401e803b153a 0x169c2a6857b06a2 0x207c369841b083e) (w 0xf7c37c899b1076 0x1d6c6e18ced0c73 0x235e0738105060a 0x23de3a9842d1001)) (q (w 0x1fd63fa842d0e99 0x117448accd71335 0x8b447b83df1323 0x235c3ad80e71b56) (w 0xc410784f5045a 0x13d603388e10b66 0x167a46bc3df15c5 0x183e26c871d0c1e))) (q (q (w 0x23de38d8ae30ff5 0x20ec38383870ef9 0x183e30783df02be 0x1ea438588d70f49) (w 0x130c27887050c1e 0xb3c26c819f0306 0x41431683050b52 0x57a307c75b01ce)) (q (w 0xca246bc5b31b7a 0x29762d9865b1b7a 0x2974371849f0b01 0x33cc092812f0fa2) (w 0x1d1c1ef82811b6e 0x16cc3ec87750f3a 0x2a1604d8752893f 0x10a54ec75b0efe))))) (q (q (q (q (w 0x17440e981cf047a 0x16440af88351476 0x26e41ef898f0502 0xadc54e85d187be) (w 0x127c44a89b98eb6 0x1d6c22e80e70c1e 0x16cc018806711c2 0x4146e1460f89ea)) (q (w 0xa7c14a8122912b 0x2aa61818c6c953b 0x1f641ef88951321 0x19c470845d01ce) (w 0x9d44308b00912b 0x23dc42c88350d0a 0x152c26c8ced07be 0x67c0c184f10e0a))) (q (q (w 0x169c16785a90a9a 0x39c082862d060a 0x27c4db462d8eb6 0x39c04fc99b10b2) (w 0x1c163a980a90846 0x108c47bc0a9013d 0x2a7654e826e9323 0xf12318c4230c61)) (q (w 0x266c4db86850806 0xf7c564c8591587 0x2aa454e806915b3 0x153420d86de962f) (w 0x67458dc5a50b52 0x2b64034826f04ea 0x39c3828b1707be 0xc0c5548b1a833b)))) (q (q (q (w 0x1a41378a9d04ea 0x1ea43a083df0c62 0x183c44a862d033a 0x19c47080e709ea) (w 0x269a0cec5b30062 0x1ddc01c8713020a 0x1d6a27ac8e101ce 0x2cb46bd460f9a02)) (q (w 0x106c2a685530b4e 0x1b4c204853f19fe 0x26dc37c868d00f2 0x8b43f1839d10b2) (w 0x92c3e7875b041e 0xb9c596462d88ba 0x33fc13a8329064a 0x194c034807904de))) (q (q (w 0x18b4173c82f136e 0x13d430787490496 0x6743cf87cf0fca 0x117407385b30062) (w 0x19e03388e10eb6 0x24820cec09b0e89 0x117c3d644f585de 0xb4a033c0670c1f)) (q (w 0xc0c0cf85a3081e 0x1c1609082328c5b 0x2c6244ac183059d 0x2f420b49a78606) (w 0x36643a94ad98876 0x251c4cd4b178efe 0x269c5c34947906a 0x269e1688123045a))))))) (q (q (q (q (q (q (w 0xf7c4a34b198606 0x2c62594c7fd1637 0x10843ea4b19823a 0x10843884b718ffe) (w 0xbbc3ff4b838e3e 0x2a43ea4b858e9e 0x10b43fd4b8b8e9e 0x1f6a5c8c74f0faa)) (q (w 0x2a7227ac74709ea 0x9d42c64a9d98f6 0x2f4605a809e9737 0x1c225eec0391705) (w 0x1d5c01c80811392 0x1d6c6df8c138eb6 0x30de03380e70f5a 0x1d6c61b85c91289))) (q (q (w 0x1e2404d873e986f 0x35ac3ed4c6d8eda 0x1d6c63688f517a2 0x1eb44498909046e) (w 0x328e05389b6846f 0x34063ba87470102 0x2f4405a84230b99 0x1d6c2e48c6d1a02)) (q (w 0x356c3f145cd88ba 0x17ec32189510586 0x92c3c58aed05ba 0x17343bb87490f9e) (w 0x8de22e87ad046e 0x19c0738c37020a 0x1e54425873e8b9b 0x11743ad849f1392)))) (q (q (q (w 0x1804576484b8102 0x212c3c587cf1a03 0x27a425c45d11c2 0x1dd469bc0b50846) (w 0x212c3bb876d0e7a 0x41422e88e10f5a 0x19c07385cd186e 0x17346ce870a8b9b)) (q (w 0x1dbc04d8b248e17 0x6b416a484b8e82 0x2c942e287a50e82 0x414425889311c2) (w 0x17343cf876f0e16 0x6b63d6875b01ce 0x19c16acce30eb5 0x1c2e47b873e8b9b))) (q (q (w 0x1174425c789174a 0x173408287ad01ce 0x2e0c5e845cd80ce 0x238601c8dbf1127) (w 0x1d6a449c8930e21 0x14fa592c45d11c2 0x4943698b690572 0x159c1ce8bfd0df2)) (q (w 0x169c38d8c378a9a 0x356e6b882d71a86 0x24ec25d844d005d 0xa8c2d9858d0b16) (w 0x9bc10789d4805f 0x256c0d9802f012a 0x2f4420d8d5b039a 0x39c01c8dbf016a))))) (q (q (q (q (w 0x46459282a30eb6 0x6b403387ad01ce 0x21844d7402f8b9a 0x6c08ccd03041e) (w 0x23d45e887470fb6 0x35bc4d7444d9212 0xc9c32985f90c82 0x282a47ac0a705ba)) (q (w 0x80c4c1895b841e 0x7645ac87d51352 0x11743ad85b3039a 0x1d1c16e80a711ea) (w 0x30dc3a848f588ba 0x35c416b8d430b4e 0x30de0b689d4964b 0x26a44c1874d041e))) (q (q (w 0x1d3c1c882031ac2 0x108c59281cd03b2 0x23d405a8bd10836 0xbc082844d11eb) (w 0x1d6c07385b308ba 0x6b415180670f5a 0xc4c631402f8b9a 0xbe01787b0964b)) (q (w 0x2e7c5e884f50fb1 0x13d607388e1020a 0x20a2631c13f17f9 0x4945a84d5b86f2) (w 0x1fc03c862304e2 0x16c413a828900d2 0x33b41ef8835136e 0xb5c16c85a70a9a)))) (q (q (q (w 0x2d45e8841b0de6 0xb645964d719b7e 0x1e40d98cff1612 0x75c38880b5136e) (w 0xd1c53a41d79ae2 0x24a6494874694eb 0xca4539ccff14e5 0x1e432d82d905b6)) (q (w 0x35c64db85b10de6 0x2d45e884230ea6 0x5b458449299252 0x14c427887d31af7) (w 0x2d643ea82dd014e 0x73422e85b30e8e 0xc6c5844b5983b2 0x1b740b685811b23))) (q (q (w 0x33bc417874d0946 0x1d3c1ef83911ac2 0x2d45e884230ea6 0x24a40e681d916b2) (w 0x173427a81d7020a 0x6b43d6875b01ce 0x2c22017c45d005e 0xb7c51884f58366)) (q (w 0x256c17345cd816a 0x1c4c082874905ba 0x1e2c3e780b50072 0x1d6c073845d005e) (w 0xbe0d680670f5a 0x1e6401785c90f61 0x2043ba402f88be 0x128438a40678f7e)))))) (q (q (q (q (q (w 0x83c1328125025e 0x16c4050863705a2 0x3ec2e485b3136e 0xe438787070102) (w 0x2e0c6b541058eb6 0x172416b83050e3e 0x1d6c01c8105035b 0x2bc32f410581f6)) (q (w 0x27c1a7835d07b2 0x1b0c35182e7933e 0x3586388871f1706 0x9bc2d3820f15ed) (w 0x39404f80690836 0x213437c86d3073a 0x83c6e54af78b62 0x28407182d11602))) (q (q (w 0xf401d8d6115ee 0x1b4c4548711073a 0xa8c4ca871b0df2 0x41401c81ad0e1e) (w 0x117407d85c90eb6 0x1c7c1828946820b 0x1c741ef82810d46 0x33a401c870f0e0e)) (q (w 0x251a0d6c0fb0b92 0x1c7c182871d04ea 0x297c31c4d618d46 0x35844ca871b15ee) (w 0xf7c351871f060a 0x367438787110e3a 0x1d6c22e8105035a 0x1b3a082c0fb0b92)))) (q (q (q (w 0x264438141ad8ac2 0x11746ce870f0e22 0x41608280fb0b92 0x1fc231ccaa90245) (w 0x2aa62d987ff0a4e 0x1c1631c87050245 0x26dc5b482d710a1 0x214607d85c90de6)) (q (w 0x214431b831b19e5 0x3ec2e485b11ad6 0x17ce2f98b7a9ac3 0x1a6442686810ce6) (w 0x3442340c46b0d4a 0xbb452e814d0c22 0x2284428890705d2 0x3ec2e485b10df6))) (q (q (w 0x76428883d907ba 0x11743ed85710eb6 0x344629387d49143 0x18dc05d805b1aa1) (w 0x3ec2e485b1136e 0x16e01d803d056e 0x1dd43ad8067025e 0xf226ccc0c508ba)) (q (w 0x2ec02e837b05e2 0x1be44db8a051152 0x344406280fb0b92 0xf741ec8d990fa2) (w 0x16cc01e803b0d02 0xadc07d85c90eb6 0x11740338775018a 0xf5c231896c8177))))) (q (q (q (q (w 0x16a46a1870485e3 0x4bc062805a88c7 0x118a02dc45d0eea 0x228449d84b9060a) (w 0x118e22e87d107ae 0x1be44db88a90be5 0xf401d84630be7 0x31415b80fb0b92)) (q (w 0x106c3ad845d0eea 0x1f44688875b00b6 0x16cc03380bb00b6 0x27a02dc45d0eb6) (w 0x20ea05dc0fb0b92 0x107433483dd0702 0x38c2eb80bb083e 0x1e407d85c90076))) (q (q (w 0xbf409140bb80fe 0x7f4016446385a2 0x8e45958b2c805b 0x214431b826519e6) (w 0x3ec2e485b1136e 0x1dc401e812f03fb 0x1c1604087708d03 0x12cc6d246818d02)) (q (w 0x49c2e582770d62 0x213448380af14ba 0x1bec4db88510de6 0xf407d85c90b62) (w 0x15c4259c1d90076 0xa3a358c75b0d02 0x215431f823f029a 0x2144379865b1656)))) (q (q (q (w 0x3ec2e485b1136e 0x23435888a183b2 0x1ac63ad803d0ae2 0xbb46b08da514b9) (w 0x3ec2108d6b05d2 0x25b62e485b1109a 0x266c1eb893b0465 0x106c55b82329a23)) (q (w 0xb445548b791a22 0x7f46de86f305ae 0x16cc4db80a112da 0xf434080fb0b92) (w 0x149c3bc41fd8eb6 0x16cc35881fd0efa 0x7f63ad805b0d02 0x16cc05d85270ef9))) (q (q (w 0x1d6c34080810ef2 0x16e3d6805b03fa 0x204428809919e5 0x2662e485b10c6e) (w 0x1bcc13b82eb0ba5 0x2646de8a5d024e 0x26dc0518cff0b96 0x3ec2e485b30b62)) (q (w 0x1d1c040803b007a 0x1d6a051c45d0eb6 0x26da05dc08110a2 0x7f604080fb0b92) (w 0x76405d812f0965 0x2ee04085710eb6 0x7f40578cff0131 0x149c3a540998eb6)))))))))) (q (q (q (q (w 0x4bc0fe80a91716 0x16cc05180bb0132 0x1cf204cc45d0eb6 0x172404c87751322) (w 0x26602d845d01f6 0x1d1407d85c90135 0x2643b9845d0f7e 0x17ca02dc75b00b6)) (q (w 0x3ec2e487d907be 0x204062845d056e 0x266c454836a8133 0x9ec04086f9136e) (w 0x1d6c01e803b0132 0xf1204cc0fb0b92 0x19a433c85d700f2 0x169c2a6857b06a2))) (q (q (w 0x22a420d841f083a 0x1be44cd883b103e 0x1a8c3c083050147 0x17243ad803d0076) (w 0x1dfc22e877501f6 0x26602d8099116e 0x6d45938d3f04c5 0x16c40af82e90c6e)) (q (w 0x3ec2e484211242 0x235c58540bb8076 0x7f607d85c90b62 0x281446a835d0815) (w 0x2314175c41f138a 0xf9c0fe80e31a7e 0xec07d85c907da 0xc144a3845d0f7e)))) (w 0x3ec2e480bb0f9a 0x1f2c459845d0f7e 0x16c3ad80990ee6 0x133)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(7,846849518089057878094811643976),(10,104090668604352883427053548587082089621560463238307608422108553248),(11,6973684499365963677840),(12,7674638260566769148044),(13,4612122900030191566877),(14,58654781771952103278267403828126228496),(21,616566985941803192001534238888),(22,8892267487368991449233),(23,67708074011062905016098910),(24,5111756547286994776383318823518295),(33,37478951172067865624117276),(34,139104932995265),(36,594274090083935937877033230476),(37,842273747780214938),(38,1067467472507240593),(39,7674606734820158677137),(40,869298093920854161),(45,41376744876041981678243829843594297409),(51,981902378725490711),(75,1071952930192834705),(76,2497987029667466841896397735283457711953133633),(77,316941969976580748794872987677),(78,104575662488404121520398365),(79,316941969976585272188394012698),(81,2821300181224150717438269373605520131378724870),(82,224852074258438),(101,9298248970029465772060),(102,15033958529),(106,119857236893723),(107,1080987064529297504),(110,58491062446367912084334588903823769617),(127,2810217881051074586471355560354883032390025303),(129,436899747295928345),(130,4523507236474838870349373038641217),(140,22746671148628404251474769641616310564174478704669),(141,222104838832168),(149,13208413748962376736809),(154,14462490573459618586630),(155,10847144907794660253719),(156,747804643539490373091471999016),(158,1071983716719780009),(163,126456052441258),(175,38690090763108074094198816),(183,32340684347767820887670790),(185,18438258805648117498970122),(192,130857655812270),(203,9187577550176100221080),(206,35560013260086639237343740471540047904),(214,1139547611231379639),(216,94902890714777104454901799),(223,122057670385831),(225,56826413437437686773571754),(235,189339731855504315676795601731862599457303157463703584),(240,96718788228417968478093329),(243,33851841631294956146851856),(248,98967926202513),(254,552157831106414669540056555542),(257,1121528814339694737),(259,869298093920878737),(261,1139539913307807917),(262,8634112159971199967296),(264,316950432457173936011221524522),(268,213858971246598),(274,21270183518514639380424786163018235926),(279,16308977846),(283,2776747707274395035569368374853987140444364832),(293,1008926173768187931),(297,921139219441970303187357696050),(313,833266548525547670),(317,136345952133207),(345,38690238436157450376405052),(362,102266259505210),(371,11693407027267310170057436754331479543531115200518),(373,38689205319406831163146266),(376,7464543283898689413105390367481904),(395,9150233632238566301743),(407,316950433158366406686995251217),(414,220457719136328),(435,37782510941179011878092822),(438,15772401872),(439,208),(440,9187564022332975931565),(452,3542153209056254820368),(467,34457559077345613054541842),(468,1544941102567052540277514684666128163985867182873669984288),(475,1085473625216540847),(481,12618090910408166268998),(534,316947410253463009658507886621),(544,74051429380882192640204860),(550,188591534372193599330317597180250151510072559720161312),(551,114852565094406983399596124),(553,576508583206928409),(561,6899884018870319816858),(568,5050894453823810428616916492582944),(580,4206317070397085155368),(582,911162558709718156508953706535),(586,891425031574052344718489354278),(591,22655762208476760515379398106768511357373819248672),(602,7896075746796993429551),(604,1121523315305160857),(607,5111781311226268831380319266767016),(629,33853944816841031007174696),(630,37480722275684918531293224),(634,38689094485802407510269978),(636,76171219038350535755694252),(639,16712081639),(652,1544933618308099001458222472941427092105761786491012767776),(659,136905372844263),(660,130307833077937),(665,981888085410529436),(687,162181455118376),(695,1135043461848137906),(719,9335169524304802873450),(720,134706416558269),(721,139104597278893),(728,28992077918),(741,213856219643910),(742,316950432457318056697459499040),(743,216055242899462),(744,189339731398254639941012391396071602593191883916566560),(745,213308745809960),(746,222652312666118),(747,224851335921670),(748,224853617901608),(749,3449143),(750,5050636941741833947609647978643485),(751,3514655),(752,3547451),(753,38690090808156164995727385),(755,132506923253934),(757,207175479537516550),(759,3514649),(760,134152969445490),(762,127005405601961),(763,3547421),(764,3383583),(767,128105185640615),(768,19261292638),(769,216057524879400),(770,218256548134952),(771,220455571390504),(772,14314966166514163875880),(773,3187043),(774,1139547611231617208),(775,1826902),(776,36271648864101102147436584),(777,162183602864200),(778,32038674276311596202786826),(779,32038452888361113923944458),(783,3481903),(785,3547439),(786,3911088087781599674378),(787,3186995),(790,76473561169208987493032109),(791,2332704912893443004169322554957849),(792,316941969976580766935808188438),(795,3547447),(796,9335119957225138176168),(797,172077059768360),(800,3383611),(801,3416379),(805,14020088512500852293692),(806,9298239945236414078993),(808,11806479192865622130736),(812,7159923350020503271276245617442841),(813,3547457),(814,3187015),(815,3099395317538511470598),(816,3219787),(817,218258695880776),(818,3285329),(819,222656742391880),(820,224306009833544),(821,3318109),(824,1121528814004191399),(825,1288077325875019802),(827,477423346976440326),(829,67102504260587319712932000),(830,3187027),(833,21269980649851854681295169527417667606),(834,3514711),(835,2842945),(836,2842911),(838,3514715),(841,37480131907821365445066780),(842,3394610777814538125334),(843,3210003717241516040217),(846,38689205292379183065022486),(847,12765709912188457246749),(848,3023201),(849,563003285842886688),(851,576509136654090295),(852,8929070911222122463386),(853,3383655),(854,3449191),(855,3481959),(859,3383659),(860,3416427),(861,3481963),(865,563003285842821152),(869,24764219486),(870,4612194984016132948048),(871,134156727574711),(872,3416435),(873,3449203),(877,1824024375511933004),(879,2596448045819348736855267885908000),(880,1892574),(882,11585118278274758623261),(883,7627097171416228316220263823319101),(885,38690238422652149052440636),(886,1139516820946133145),(889,4722789856972772868128),(890,94905289007684416478355482),(891,309521584107542002496432750657),(892,28186771550),(893,28455207006),(894,1925342),(895,63145794036037720617211347521329856569),(898,12214525975),(901,30907715274839433682184922111112855584),(939,100067236249654),(940,126453501706287),(942,117659422294102),(1018,40213893342616941440632325605832384544),(1027,8264925050529462878257),(1028,2629919),(1029,2941231),(1030,9150621011627119288416),(1031,9150621011629736509529),(1032,69518842983037269615321177),(1033,1396163716999209010),(1034,9150666047626010296409),(1035,1288079525166710806),(1036,708176663915671775896394014742),(1037,10589007594799472443424),(1038,103366643826715),(1039,3449209),(1040,1932092072589000730),(1041,309521583996834513706558095408),(1042,1008908577555570715),(1043,12987084341976047943712),(1044,1585320401054597185),(1045,13872496542763753201752),(1046,38689205319406831901343773),(1047,27717009502),(1048,3088695),(1049,9187577559523492823249),(1050,4722911482202540408888),(1051,36573880323514957748928556),(1052,23690477662),(1053,4722803383716452892704),(1054,8855473062466563088465),(1055,3099395317540793450536),(1056,38689869460746878073749542),(1057,4722911482203211546680),(1058,4464634545523806421080),(1059,15200693644017212915768),(1060,136355549921511),(1061,37222805907832087949388834705303355424),(1062,3547423),(1063,11142297321521979711530),(1065,15973728337),(1066,96718788444595699400957984),(1067,8855419025868775497821),(1068,28723642462),(1069,4722789852024635015190),(1070,86441775180671684853588023),(1071,8855139778499468304443),(1072,101167352135703),(1073,8855198355534348337206),(1074,123158188392481),(1075,8356652372349728772538716756770848),(1076,34456378341592113233592338),(1077,11437526296992653131814),(1078,981888085410594972),(1079,1135043461848178866),(1080,14020088512500382261301),(1081,13577348635934796931113),(1082,132502896615594),(1083,102816283074587),(1084,102266998014131),(1085,139104596893867),(1086,1085498363892015185),(1087,139104933011634),(1088,139104396099819),(1089,106115288629401),(1090,3121505),(1091,3514721),(1092,240188780772721979183956623392),(1093,1085473625417785504),(1094,3383643),(1095,316941969902793790644325449754),(1096,2580767),(1097,41875103789083866580131266701490913296),(1098,8633923006042299809964),(1099,86322065391674),(1100,4612208486017445404701),(1101,299616552193190518950048956448),(1102,1139531664957218976),(1103,1818799),(1104,2085283030376048381149775841469260956398960646),(1105,316949224343213723158590046230),(1106,1414228693312036890),(1107,1292563883072208918),(1108,3449175),(1109,10588949062300115591190),(1110,2547999),(1111,869298093920985248),(1112,1139516820342284448),(1114,1040432131183337622),(1115,9150593984536427307062),(1116,2892119),(1117,3416445),(1118,9150593972441799458873),(1119,1121496924475826326),(1120,106114953126063),(1121,9298028306845622304814),(1122,213310893555784),(1123,869297544769192109),(1124,9187573042176412975271),(1125,8781708627814328426662),(1126,1085473625686343855),(1127,18136064262251954405949466),(1128,18136064257745605194104854),(1129,1949921),(1130,3416411),(1132,9298028305192797995054),(1133,1139547611231748312),(1134,138555109933185),(1135,136355549806721),(1136,343041682508610334717622459257330331934752),(1137,1117015865105063990),(1138,1121520015226888345),(1139,1085473625686253728),(1140,1139543209829310624),(1141,8523265060698026549423),(1142,38689795615202894808473632),(1143,1753183),(1144,8486484121853924925523),(1145,8929260079443331440723),(1146,852710757960301057979694282044508928207155925982176831765225870319648),(1147,316941969976585272188394012701),(1148,8486340029205837258813),(1149,36269877760486248263516184),(1150,8634085096041432768608),(1151,74962293209700666021634215),(1152,1071962826468614313),(1153,1035930179346415643),(1154,869297544702107818),(1155,3481969),(1156,1135030266030686301),(1157,130857655836845),(1158,1116994424628682904),(1159,96718788228417418722279441),(1160,3039547),(1161,1418697662014439474),(1162,554663029812980025527135567904),(1163,8486484158686758821927),(1164,1670866251771428886),(1165,103366643761203),(1166,102816753819802),(1167,1071959527463968941),(1168,2596457950850820294415752003813408),(1169,101716906614956),(1170,869295895300432032),(1171,1918659564040838266886),(1172,2765589156764294634314476652055532608344678432),(1173,1071985366658310310),(1174,623980117333645621126086623388),(1175,9150422825756194070571),(1176,13208332681418425950255),(1177,309519165923766777377276010522),(1178,13023977843318680387640),(1179,111225898279992692725637137),(1180,139102985822317),(1181,1139547609419391129),(1182,53174251825758666165099982740552876064),(1183,111225898279992692725645329),(1184,1139543212648267957),(1185,136352327213111),(1186,123154966773807),(1187,5131915133868734696876834755641376),(1188,139104060407989),(1189,130854568714413),(1190,1071985916481233065),(1191,1139547061408858332),(1192,11585073225236054728730),(1193,1085473625686335657),(1194,38689574254271261716135983),(1195,37480832969660159670714408),(1196,1139544860908855483),(1197,6604510890821396422682),(1198,1080943079768596527),(1199,14020088508102268911676),(1200,101167351906355),(1201,13577366650333239574576),(1202,1974494),(1203,7084387452663326171179),(1204,1135044011537268952),(1205,113643749955257344492765209),(1207,136903694032953),(1208,9298280542513844240600),(1209,1974497),(1210,1035928531555958934),(1211,106115020226720),(1212,17833685210871661313736710),(1213,136355885326525),(1214,74960522106096258303393944),(1215,136905573728361),(1216,869298094457823392),(1217,8486331036855090659496),(1218,869297544030929050),(1219,106115221528736),(1220,1121502422369714342),(1221,106389641527148872540094481),(1222,136905573990569),(1223,2596388618048149642768378994360349),(1225,1288077324331466777),(1226,16308986039),(1227,14765744223),(1228,4612231017210527285304),(1229,4722803383716721393696),(1230,4722789871818260496410),(1231,563003285842837578),(1232,1292566082363932698),(1233,623980117333645621125818089628),(1234,1121520017173307542),(1235,626472620216036571570293244058),(1236,9187564043226112983216),(1237,869298094524833945),(1238,134702725243050),(1239,10551960980964577091606),(1240,702645114417455128),(1241,1139544860908757171),(1242,13577312604388663763017),(1243,576512431497625622),(1244,23112760187260974114656941369957813434142259945504),(1245,3209985700644520198170),(1246,871548477747684348347361263641),(1247,869295894494970001),(1248,76473745663671872041484444),(1249,126455716888743),(1250,27918336094),(1251,4612231017210527318076),(1252,4722789871266356789270),(1253,38690238350587407785787421),(1254,4722929496601989464156),(1255,5111763979158876888362070366871723),(1256,869297544769020057),(1257,21140340830),(1258,4722789853673566847002),(1259,38690090763120168722120729),(1260,1121530462130856089),(1261,10551947485560401297437),(1262,1121520015226929305),(1263,136901546647657),(1264,1950088878576943126),(1265,14899929177),(1266,1121523865061089449),(1267,9039481125596708978780),(1268,4722789871266356936746),(1269,16175161566),(1270,16175128798),(1271,4722911475605470642232),(1272,13208413754460270772294),(1273,869295345343209638),(1274,15772475614),(1275,136905506611381),(1276,134702725243034),(1277,1139547611231781084),(1278,1414180314733232170),(1279,131957033582759),(1280,7707932181309709835173263485403168),(1281,1558296054712582203),(1282,4722803383716721328160),(1283,16913465587),(1284,1949915),(1285,4722789854223926706202),(1286,14497275927),(1287,106114683740217),(1288,869297544366366874),(1289,1612380482799722594),(1290,96718234826095207838384153),(1291,1121530462130938039),(1292,1925345),(1293,14698602650),(1294,1842040971433844776),(1295,869289846577012881),(1296,589316285113278448538756702378),(1297,2454453832017956928785391987032082),(1298,1288079527045734425),(1299,16376553523),(1300,1139540462862344379),(1301,38690238422652149052342320),(1302,828762948696940713),(1303,122060556427291),(1304,4612109392530448449568),(1305,1085491220154384544),(1306,37480131907820815689252892),(1307,1892577),(1308,106115489857593),(1309,576514082979938360),(1310,123160268374106),(1311,1974367),(1312,940873120095320660024565923891),(1313,1526528702752518745837412971161094031096031433615185813536),(1314,16913400043),(1315,101167351095319),(1316,1666466560019808338),(1317,1288077323928805393),(1318,37783101318056363772248104),(1319,869297544769151130),(1320,72542670448848202592682128),(1321,1085473625619144864),(1322,3763460089243790032902),(1323,4612109392530448465962),(1324,1121523865061171383),(1325,1558314196654506013),(1327,103366642786331),(1328,3039579),(1329,869298094457725081),(1330,869297544701911193),(1331,869298094457749657),(1332,114852675792886373922201692),(1333,1085473625686147217),(1334,7627107077052457967525339046019156),(1335,999917878961954969),(1336,139104529850546),(1337,36572404376805883993489426),(1338,56831352556529929865878990329846833225),(1339,279803768429039432424491483185),(1340,15973703895),(1341,1085473625417711761),(1342,1630361895557636173),(1343,73146875104243433854083241),(1344,104575551798932480008347677),(1345,131957302050987),(1346,41209232242179483131341682585404563488),(1347,1139516821147566234),(1348,1396214294534086678),(1349,15200693613226860347424),(1350,96718677800186443045756969),(1351,2176950012070290743302),(1352,63144820487807105951007829197584867388),(1353,1135039063466533051),(1354,111225898334040836526579789),(1355,122060287959063),(1356,9039481123396746149944),(1357,1094477526137757862),(1358,6899906536868456636566),(1359,1121502422705299632),(1360,7674696811761380884625),(1361,1089973376687325334),(1362,136901546647641),(1363,37783175123059703584374826),(1365,1121502421899804825),(1366,8006463442074871758880),(1367,1121523865061171353),(1368,96718788498638895130804256),(1369,11806479192865622065184),(1370,1139547610493149365),(1371,1139547609687875765),(1372,8929070911221921120426),(1373,9335115473969026138268),(1374,4722888963654916227154),(1375,113643749973274493660758072),(1376,698128317295099926),(1377,8701470661936543192640310300901398),(1378,1121523865061040297),(1379,134706416238771),(1380,316941969976580766939499200534),(1381,9150670557827942441133),(1382,10551960980966120595481),(1383,1094478076094898330),(1384,136905506644149),(1385,1139544862318100653),(1386,869297544769175725),(1387,73450729886136926427529384),(1388,139102919286941),(1389,131957033582769),(1390,921139219441970303187357958226),(1391,1139544861915447469),(1392,38689205319407381590048793),(1393,279807093454717274161278091281),(1394,1842034374364004401),(1395,869298094524833937),(1396,1121502422705299616),(1397,8892402627796627038377),(1398,10551947485560669921312),(1399,103916332564659),(1400,14757656497436332810258),(1401,62476312257366017395436919340032163912),(1402,1974491),(1403,2821300190530004274086736405132960814827044890),(1404,7711315536895518900256),(1405,1949911),(1406,2596448044912654372142095438118944),(1407,2596428235151942711924780267995153),(1408,12618090910408166268950),(1409,842272098110234792),(1410,1072111691360620170398830813226),(1411,1139547609419415733),(1412,4722789854223926640666),(1414,1121523865061171369),(1415,1139544858761240749),(1416,9298280542513306992820),(1417,1121523863249158325),(1418,15680781871742624333872),(1419,708176664100121222027733032992),(1420,76473708517959602951004314),(1421,5131915133868734696876834688532512),(1422,37783396483989687744757812),(1423,34456378341592113233592347),(1424,224854087524358),(1425,11806479223652350337056),(1426,1139543211641249949),(1427,1747432393037717551),(1428,344406966260102866437926060712011770560544),(1429,222657211752454),(1430,1819489987075645487),(1431,102816485294234),(1432,8296297848208766695446828498149408),(1433,1094478076094881962),(1434,1013431976714576017),(1435,869291496448458905),(1436,869287647553724561),(1437,869298094323531929),(1438,106115020071065),(1439,869295895300276381),(1440,28723388481),(1441,139102986313901),(1442,94905289007702009469853725),(1443,1071987015254663341),(1444,9335169526511208620205),(1445,1835103),(1446,114852675792886373519163437),(1447,1990837),(1448,6125438744705404038538038238920710),(1449,132502963740842),(1450,1040432681274695830),(1451,130857387344046),(1452,42041358730315560154746997982466809903),(1453,8634085135073625366571),(1454,31131758528153741401669642),(1455,309519165923789295375412863002),(1456,6862837375892594237487),(1457,111829918476942290041921591),(1458,3173218324833016274950),(1459,1878064824006098994),(1460,4722789847626051567654),(1461,11437499272096421175334),(1462,1085473625619234989),(1463,8486511180284925698087),(1464,9298239996914467348573),(1465,109412029912708484048576559),(1466,114852675792886373922201660),(1467,13651113095330943262770),(1468,16980582643),(1469,1540279456911474743),(1470,1135030261869674529),(1471,1080966175620202523),(1472,871548477895258300936769241117),(1473,9298140877039728304144),(1474,9298239962829606625341),(1475,9335169527061367193780),(1476,129205167063215),(1477,1080983767806246939),(1478,1071959527396843674),(1479,102816283992218),(1480,40214015190587591514503620668154044448),(1481,102816753819818),(1482,9335169527061300076717),(1483,76473487157030168680571050),(1484,9335151511013456052395),(1485,136904768684089),(1486,1085469226834452649),(1487,1135026963334570077),(1488,9150287705671201398812),(1489,9150566928848098377817),(1490,8264979100320718872634),(1491,8929278042715825545322),(1492,9298248963432396005392),(1493,1139547611231781052),(1494,8486321992267675230262),(1495,869297544769216672),(1496,626471413208682846405227020459),(1497,76473413397078220452782240),(1498,8458542304514384256673518287552571),(1499,1121502421899878560),(1500,9335151511563211866284),(1501,1013431976714305625),(1502,1013431972687224921),(1503,999917878961946776),(1504,1067482316853862573),(1505,9187577558973266985127),(1506,623997044361407791257462669479),(1507,6789226075725338370219),(1508,111225898316026438285582384),(1509,111225640025577860217970735),(1510,1139516821147680944),(1511,1896078671618916402),(1512,316941969976585272188394233888),(1513,9335174003719671251113),(1514,132506722107568),(1515,999920078253678749),(1516,1139544860908757149),(1517,13355929156955920621615),(1518,9298140877039728304175),(1519,15973752977),(1520,16040927400),(1521,1071962825931727018),(1522,9150422813659485626426),(1523,136349643120727),(1524,1008923974476701785),(1525,1117015863091470423),(1526,1121502422637977753),(1527,869295345208991904),(1528,869295345141883040),(1529,1117015867252736089),(1530,1103483076057931942),(1531,14899396694),(1532,1139516820946280621),(1533,8781519474980711424173),(1534,8929061902373466046630),(1535,96768768655403),(1536,15772401839),(1537,1071985915743035565),(1538,1071984816231407785),(1539,130857521504425),(1540,76171514199768713148104873),(1541,8560298174177856389209),(1542,9298167941522405933149),(1543,1769687),(1544,8486321995566612815926),(1545,3772978849047096969316284928548896),(1546,1892567),(1547,106115288473654),(1548,106114214731921),(1549,1925339),(1550,1892518),(1551,15503638702),(1552,32946327979816186408239144),(1553,623994626362167560323345014956),(1554,13208386729564038815782),(1555,74960522106096258035064984),(1556,1139516820879220912),(1557,869298094457921712),(1558,7121289989798959087784),(1559,869296445190406312),(1560,16175055023),(1561,824257699600760999),(1562,851281496925184150),(1563,38689574254270711356317722),(1564,75264635363083714307678358),(1565,9150666055327893749926),(1566,9298276032309361516649),(1567,1843375),(1568,1121530463808970936),(1569,9187523484988258820246),(1570,9298240007917838631082),(1571,9150675058121249792105),(1572,106115288719480),(1573,2535581007247682065363910395166737),(1574,846818694760842776950768074774),(1575,1062225701984066208323351543830),(1576,9298249001915302977622),(1577,132503701938349),(1578,1085482419967197336),(1579,869298644482097320),(1580,106115557187752),(1581,8633945524040772264110),(1582,9335137998014611202235),(1583,968375087236792473),(1584,9298276039460415545527),(1585,73148535320217816925634729),(1586,1974487),(1587,9298276039460415529140),(1588,13651113095330339184727),(1589,76473708765689468830515373),(1590,36225235863982563876974370896912703520),(1591,1013416031648415889),(1592,123709823778976),(1593,309519165997517736970058792977),(1594,15839617194),(1595,73450729886136926427553966),(1596,138555110080629),(1597,842273747646120104),(1598,869297544769167533),(1599,9298249016208954138736),(1600,869298094524981417),(1601,1121502422705234089),(1602,12618090910408166268953),(1603,113643749955257346237980728),(1604,1794202),(1605,1990773),(1606,869298094524801169),(1607,6899906535768945041562),(1608,7121285486199533084817),(1609,1094478076094898346),(1610,792721505079361617),(1611,34155253799430815851380785),(1612,626472622208523650349258932396),(1613,5132063722038993922395282962063532),(1614,1080994768358834346),(1615,1121520016837755031),(1616,136904298930327),(1617,4722789853672358780950),(1618,15772016810),(1619,626472622208523650349258932401),(1620,130857655738541),(1621,111834825837838182355058738),(1622,1071957328440713385),(1623,8523238036351483216022),(1624,73448811159008441052921916),(1625,21270183533375360128731592733323919392),(1626,76171514204273958687506601),(1627,38690090776634818378260512),(1628,62476251402708055010567876863376916520),(1629,1013416030842986649),(1630,11437499272096421175318),(1631,1139513522210095258),(1632,824254950418882710),(1633,76171292622637906039046322),(1634,1139516821147631786),(1635,1139516821281865896),(1636,139101174472872),(1637,117659959230487),(1638,1053928081825685531),(1639,1139547611231748280),(1640,136902151184556),(1641,8633913996085943459883),(1642,1139544861982597307),(1643,123159933321309),(1644,4464548966684519170080),(1645,837755298705260571),(1646,963872585039691799),(1647,123154966257689),(1648,1139516820946329760),(1649,102264245534767),(1650,128652524994607),(1651,91282533105681783916453926),(1652,119856431841327),(1653,133050571571247),(1654,136349106503727),(1655,132506721845393),(1656,233104854622302),(1657,1396163716999208998),(1658,139104529899701),(1659,96718788444595699669393440),(1660,11437247068317056942099),(1661,1819518574713471015),(1662,123160268374102),(1663,27179474962),(1664,38689094625429389792698400),(1665,47691105124375790901730169724059746336),(1666,4722789854223926706205),(1667,109412398870107956040917039),(1668,869298093786661009),(1669,9150666055327893749799),(1670,117657408553007),(1671,1824026575072108616),(1673,1837537373954220104),(1674,6863017558368784269427),(1675,63145794043468081231188187460934246448),(1676,6125540256393235927987932551790632),(1677,20106865613480553542905673684426809376),(1678,2535600816102142037683230346780724),(1679,1914089222441812010),(1680,871547570758171732196060299281),(1681,309521583996843517607345029160),(1682,7895909093815544946774),(1683,1121530462734844057),(1684,963856087936098331),(1685,4612194984015730294826),(1686,7261402250730260869058943500255270),(1687,1121520013012050065),(1688,869298644012302493),(1689,869296444989079705),(1690,106114617417881),(1691,316941969976580766387864338461),(1692,106115557032093),(1693,202868284858462),(1694,5030592243526353851597226603413536),(1695,213858702778378),(1696,111225898279994891748900881),(1697,1139547611231649980),(1698,38689869402176441069002778),(1699,13872496542763753201720),(1700,38689795628729639024984081),(1701,38689205319406831364472861),(1702,37783101250491923128770592),(1703,132506721984657),(1704,1396146124410372123),(1705,1085473625149415592),(1706,1121502422705283232),(1707,61479310120983581885907971940762877992),(1708,117572758747376360807022598),(1709,1585381974309797953),(1710,11142099159290017587238),(1711,1990707),(1713,292762566370123794),(1714,16175128801),(1715,4746613724280399624857861874925615),(1716,11585037196439035723823),(1718,623997044361407791257462661287),(1719,94907466065759236446699543),(1720,21270102336879719739152788799166349338),(1721,139104060121269),(1722,139104529866933),(1723,8194885800190508127147162564132896),(1724,13651108587333000773682),(1725,38689574254271261716111386),(1726,2515318405289453831147565816905772),(1727,168800160858396484364797680693365744992288),(1728,139104597016669),(1729,1612380482799722566),(1730,174245177351904053046626769187506653364256),(1731,13429788193594314154028),(1732,38689795615202895076909088),(1733,76473745650166568704188588),(1734,103916131229862),(1735,73146875104243433854066857),(1736,316941062212160767459408035866),(1737,76170370280882236046180384),(1738,65893172346843405939556384),(1739,9298276025712023183453),(1742,1425425),(1743,13651113095329869389874),(1744,122607761047606),(1745,14966554779),(1747,9298276028459258667040),(1748,102816619585650),(1749,1826906),(1751,130304678666394),(1752,76171514087150681561948339),(1753,76171514087150681494806681),(1754,4612231007314721300512),(1756,138553431392346),(1757,122605210910736),(1758,15972311079),(1759,122605210910767),(1762,616567890828094202489462292512),(1764,188591534360996947497835846227729796056202949033648160),(1768,131951059927087),(1769,86444911500994322106679322),(1770,85771571027996),(1771,138548129792047),(1772,708148855891274656407001358368),(1774,343045836467987231051182038920871734337568),(1775,5030577362251948010346156128919584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577744,get4 s2577744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172422e89b9093d 0x2a1205dc0fb0eb6 0x127c2d980bb0a32 0x3ec3ad85c908ba) (w 0x1dfc2e885188177 0x1d6c2d9849f0176 0x117415b80fb0b92 0x1efc0ce87728177)) (q (w 0x117402d80990176 0x41407d85c90eb6 0x225c21087bc80b7 0x9bc6d983d71336) (w 0x3ec2e489b700d2 0x26605082a3056e 0x181a05dc421013d 0x39459587db05da))) (q (q (w 0xa3c034863d0c7e 0x2da4092814d04e2 0x2154169823f02ca 0x1bcc32d884d05ae) (w 0x96407d85c90b62 0xe74173419d83b2 0x1fec21086c30d46 0x17240ce87d50ffe)) (q (w 0x31ec231428f81f6 0xa3c1c88203005a 0x15c404685b30132 0xa8c4ca803b007a) (w 0x2663ad87ad08ba 0xadc44b8af70f71 0x1eb4147c0a1060a 0x38c57b42e78546)))) (q (q (q (w 0x1ee43d787b71142 0xf412c80fb0b92 0xdae182845d0eb6 0xe44101802d0245) (w 0x89c2b8836b0b66 0xa8c046830505a2 0x2645bc82e70f5a 0x672016c0fb0b92)) (q (w 0x23dc3a84099807a 0x28043ff419d8fae 0x17244e288bb170a 0x260c5218dc885cf) (w 0x163417384b70976 0x6744cd809907ae 0x1d6c0468da3132a 0xa8c2b880fb0b92))) (q (q (w 0x41402d802d173e 0x1f3204cc45d005e 0x2e7c04c87450bba 0xb422e80fb0b92) (w 0x266017810500b6 0x266c4db801510c1 0x134024419d8546 0xbc42d4882906f2)) (q (w 0x1bcc483869905ae 0x3ec2e486fb105e 0x106c3ad81d90a22 0xb5c00a82d08093) (w 0x3ec2e486f31336 0x1246d7803285cf 0x172437982d70b52 0x106c3ad81d901f6))))) (q (q (q (q (w 0xa8c3ad81d905ce 0x26a400a89828093 0x7344cd83910406 0x16cc0ce82e71716) (w 0xa8c22e80fb0b92 0x1174017804919ae 0x10b43a240159b46 0x54024c7c90f7e)) (q (w 0xbc0168099035a 0x41407d85c90eb6 0x260a00ac45d00b6 0x2ec3de402d98f6) (w 0x3ec2e480a1112e 0x2ca204cc2b70f5a 0x18e463d8c6b11da 0x9d414f8295170e))) (q (q (w 0xc1407d85c9051e 0x2664ca80990f5a 0x369a05dc04b18cd 0x2cb46bb410581f6) (w 0xfb41f383650cce 0x273432d82e905da 0x16c4159899b140a 0x1f2c3e68c510842)) (q (w 0x172405d81050f7e 0x2ee04c845d01f6 0xf7c57b80e31601 0x22a43dd87af0f72) (w 0xa7c11687ad0df2 0x2ec18289a705a2 0x17243ad80990096 0x1ee2025c45d01f6)))) (q (q (q (w 0x26543a187af085a 0x3ec2e4875b0133 0x16c00a845d0096 0x12e50e8d12802b) (w 0x105a02dc24d0245 0x1a8c3c040bb888a 0x1e142e687bc820b 0x2d43b6419d8f5e)) (q (w 0x1ebc5e88784835b 0x3ec2e4819c851f 0xb9e27b85a8833b 0x16cc14781810836) (w 0x1ebc6808784851f 0x3ec3d6845d0ee2 0x1632174c0150b92 0x11740ce42f18976))) (q (q (w 0x1c320cec0150eb6 0x56c5fe43058072 0x2bda1b5c58d0c1a 0x1ee43c287af016a) (w 0x1174151831316f2 0x1edc16b8d888627 0x3ec2e48203051e 0xa3e3ad85b308ba)) (q (w 0x48c030831101b5 0x1ebc5e8841b051e 0xc1418980c30f0a 0x3ec2e4875b08ba) (w 0x543d6802f033a 0x3ec11b40c385d2 0x1e2206dc0150186 0x2e7c07d85c90e16)))))) (q (q (q (q (q (w 0x117407d85c9089a 0x34dc381419d8546 0x1d6c67180390e22 0x8de22e80fb0b92) (w 0x23d407d85c91095 0x1d6c2d9845d046e 0x67415180fb0b92 0x543d680c301b6)) (q (w 0x1e542108cb68187 0x3ec2e487970f12 0x1e042e6877481b7 0x20120cec0fb0b92) (w 0x354211bca3102be 0xf401d81b512f2 0x17242d889b70c6e 0x74c0e7808101f6))) (q (q (w 0x36c0ce8237051f 0x3ec2e4875b08ba 0xa040fe40db8f5a 0x6763b687950102) (w 0x26dc0af80b50fb1 0x20414780fb0b92 0xb5c27a86f283fb 0x26dc03f803b0146)) (q (w 0x22dc3bf8775016a 0x1d6c22e819d03fa 0x36c3d680fb0b92 0xb5c18d894681b7) (w 0x1e246da8794833b 0x10845e841fd8f2e 0x35c211bc7d9100a 0x172451887db016a)))) (q (q (q (w 0x29d4687428f81f6 0x174c08d854f0cfa 0xa1c34286dd0af6 0x20bc41d84a30856) (w 0x33bc4908a3b1682 0x17243ed87d505be 0x3642174c3df01f6 0x1b7425185810366)) (q (w 0x2d43ff882f19de 0x73c0e982e90d46 0xf7c14781cd03b2 0x17240fe88e1046e) (w 0x28a0e7c45d01f6 0x2d02051c03d0076 0x74e07d85c91586 0x14745b4892f0b3d))) (q (q (w 0x23ec26c8155029a 0xb6c16c83290b52 0x1bcc32d86c505ae 0xa3e3ad85b1105e) (w 0xa3a174c92f0fed 0x1d6c0e78259011a 0x3ec2e48bd10836 0x358a147c45d0fb2)) (q (w 0x26dc584807905b2 0x24bc05a80fb0b92 0x1ff41c885310b3e 0x1f6414781cd03b2) (w 0x172422e81d70b66 0xa3e07d875b039e 0x1a4c33783ad001d 0x1a1432d83811662))))) (q (q (q (q (w 0x16c441d8d7f06c6 0x3ec2e4899b1682 0x96407d8d1b07be 0xd6426443118b22) (w 0x1f4c01d867502da 0x16a414484f10c0a 0xb6c16c83291b0a 0x196c35d836305ae)) (q (w 0x1bec41d86f30836 0x3ec2e4899b0b62 0x31418887d50b22 0x3ec3ad85c91252) (w 0x10ca188c45d07be 0x9041d98b2d0cd6 0x1b741b1857b0b02 0x128c4cd882f1076))) (q (q (w 0x2d643ea80c519de 0x164418881cd03b2 0x1d6c2e4845d03ae 0x48a188c3df01f6) (w 0x9c4026824d009e 0x9d42d385a904de 0x196c379832905ae 0x674584404d8b62)) (q (w 0x1a41bc804d0366 0x2f440e9883b0836 0xa3c1ef8311016a 0x11740e7878503ae) (w 0x3ec2e4875b005e 0x5406180db0f5a 0x17b4042401588be 0x5600a87b0805f)))) (q (q (q (w 0x1362e181d902bd 0x1482027c1250941 0x16f42e64085963a 0x36e2e38d888187) (w 0x169a0cec12516d1 0x73e20d84651532 0x73c2c0887d08d1 0x20bc4a388870dba)) (q (w 0x73e1ef85b310b2 0x16a20e9c2b105e1 0xe742a041d78876 0x10843e9428f8436) (w 0x16cc26742f18ff2 0x86c0d88b6a8623 0x2dc05c85d48363 0x2e622f879a816f))) (q (q (w 0x18942c5836113cd 0xf5c1ee83d9004e 0xe74580899f0812 0x108442c868d0d0a) (w 0xc4e31d8290804f 0x29b21acc5630b11 0xd1c1a584690842 0x173c36b866d068a)) (q (w 0xe7c01e803b19fe 0x221c36e83c5072e 0x216441786a70d0a 0x1e621a2c3df0102) (w 0xe6432f4015802a 0x10ce0b689e88817 0x11162a08911058d 0x1032226c16d13f9))))))) (q (q (q (q (q (q (w 0x48a231c0b306ae 0x3bc39f449f8332 0x13d60978c248967 0x48a28cc1991571) (w 0x158e17d8c990402 0x1fda2cfc30d18d5 0x17363fc87f3008a 0x1e522e8c3df1069)) (q (w 0x17763c68791190e 0x174204dc0ef0135 0x3e438145ed8a9a 0x1143dd45f381de) (w 0x4841848bb88c0b 0x18e61008d528c4b 0x2eac4e0862d1771 0x9542a2462d8ac2))) (q (q (w 0x2d143ec463b8492 0x1e543fb88050ea6 0x1d4c05386f48c7f 0xc52335c795100a) (w 0x16ec3ff46758c76 0x5b43f946798b8a 0xbd459d467d8f22 0x1ac669989d08d03)) (q (w 0xcda1e8c3d707a1 0x20a600a82a50c76 0x212e08f81210411 0x1e42428c11114f5) (w 0x32c43f1486196c2 0x3514401487d9a8a 0x134c26c859d0f02 0x16cc05a8b0902ca)))) (q (q (q (w 0x26ba269c82f0dd2 0x17845da48a181de 0x48a459c5b1138a 0x2ce446bc68114a6) (w 0x41c19c48f58222 0x29c38148f785f2 0x23ee5bf81db0e12 0x2446278805b0b49)) (q (w 0x2c22494cd290f0d 0x1d0c2e0892f814e 0x1e143da87bb02da 0xb5c18780450f62) (w 0x26460d4812292db 0x4441c889770a62 0x1214222499f8b66 0x5b4053821b073a))) (q (q (w 0x1d543ed87f11006 0x16ec3cb87810ff2 0x31042c583d71336 0xc5412a80e70cea) (w 0x117c3d6875b1bba 0x54083890901ce 0x16ec502444588ba 0x6a429883791bae)) (q (w 0x39c0838909088a 0x543ad85b30676 0x17cc6ee444588ba 0x111415782a51a62) (w 0x1d6c4b6899f0f5a 0x267c4a2801508be 0x48a222c0150eb6 0x37146ee4675967a))))) (q (q (q (q (w 0x375c18a85bb04aa 0x1eb433a89090be6 0x117c22e875b12da 0x111410281a10656) (w 0x11141028945002a 0x26da222c0150eb6 0x3bc05387b70b8a 0x1dc43c287430102)) (q (w 0x34c24b6c30f0f62 0x26c3ea499f967a 0x1c224d4c77d0e9e 0x44450283871126) (w 0x144c2ce489381ce 0x266c234858116fa 0x1b74374863f07be 0x16c441788870bc2))) (q (q (w 0xcec555827510b2 0x267c48489a91126 0x1eb44b6867905ae 0x3bc375874c88d3) (w 0x144e22e890916fa 0x1f4c3ed86e912bd 0x144c6368bd1105e 0x68433a89091352)) (q (w 0x25b416b867908d2 0x11a622e845f0f5a 0x5b405a85b91611 0x1e2c3f087cf0fce) (w 0x11144b684690fbe 0x1eb400a875b05ae 0x73a222c45d08be 0xcd413a87bb0b82)))) (q (q (q (w 0xd143eb41cf808a 0x153410d812f0a86 0x5b441a885b16d2 0x9d42e083df0102) (w 0x1eec3b887850f6a 0x11a60e680450dda 0x177c58b83df1229 0x117422f87ad10b2)) (q (w 0x170467645138be6 0x81423485130dd7 0x11743d6875b039e 0x117c00a8045088a) (w 0x11a60888944839f 0xce20e7c1cf0f61 0x144e59e81071aa6 0x7f44cd83df046d))) (q (q (w 0xce415780e711ba 0x117c3d6845d066a 0x11744708c6c846f 0x16ec6eb48e18be6) (w 0x242411b820511c2 0x117422f87ad0a26 0x543ad81cf0f62 0x17b43dd41cf888a)) (q (w 0x3e45e845139772 0x17443ca87d90e3a 0x22742d2841b0a9a 0x237c28981a503f2) (w 0x1bb419c8275055e 0x2c5a2f6c7ad020e 0x39c42c85df1636 0xcd419c8275055e)))))) (q (q (q (q (q (w 0x1c1c04d8710933f 0x26e650283870e06 0x6942d489e78836 0xcdc07381110412) (w 0x1d6c4cf845d1352 0x17cc4f349e9802a 0xcc428981f9113a 0x267c4f48275055e)) (q (w 0x543ad845d1352 0xcdc0888dd08a27 0x144c2e288df055e 0x1eb400a875b0bda) (w 0x73c222845d08be 0x279e0fc89448bdb 0xd122f6c5ed0f61 0x1c7426d844f1792))) (q (q (w 0x2e0c38b87070e22 0x1bec483871f0e32 0xe433c882f0dd2 0xabc0e6812303f2) (w 0x2cf408389ab0672 0x27a60fc8122868b 0x8dc19b88e1054a 0xd1448489a91126)) (q (w 0x117422f87ad0cf2 0x20a4157856e868b 0x86c07387e3066e 0x16e410889b7041e) (w 0x1f9c0b68081016a 0x1ddc3c587e10f9e 0x73c2f683450fbe 0x543ad845d088a)))) (q (q (q (w 0x179c0e7c45f0f5a 0x1116077898e868b 0x522f6c95b10f9 0xd1422f87ad12da) (w 0x152462387ea9053 0x4bc2c0854d1876 0x174465e820f024a 0x20442d8cf307be)) (q (w 0x16cc3b887850f76 0x20bc36e85b10c6e 0x237c22f87ad0f62 0x8222a4c275055e) (w 0xcdc19a81111952 0x15243ad487d8b66 0x73c1a2882910fa 0x3e40fe4549802a))) (q (q (w 0x32a409141fd8e12 0xce44adc5b31053 0x5459e81071a62 0x32c45be496d839e) (w 0x1cfa269cbd109a6 0x134e269876d0136 0x1e243a380671141 0x9244858314931f)) (q (w 0x21642ef898f09a6 0x1eb43ad85b30cf2 0x24241a281cf08be 0xb5c22e854912da) (w 0x92c2dc85ec89a7 0x1ddc3c587e10fce 0x25b4484834509a6 0x134e16b845d0a92))))) (q (q (q (q (w 0x224c19b82a512b5 0x1eb433c82371352 0x8de22e890908be 0x1d242dc82e50bd9) (w 0x1e2c3f087e70496 0x117448482370eee 0xd142a4896d09a6 0x73e00a875b039e)) (q (w 0x41c4e88a531105 0x266c10285f2846f 0x169c1ef841b133e 0x17cc44a824d162e) (w 0x177c10281fb0c72 0x11417d8859133e 0x28404f4345846e 0x17cc20d82d11b7e))) (q (q (w 0x23d462e820b1222 0x8dc17d875b068a 0x18121a2c015039e 0xd1600a83450b82) (w 0x1efc3e585c10135 0x11741a287450ee6 0x8dc22f80450eb6 0xd163d88015039e)) (q (w 0x36fc04f80f90e39 0x3e46a4409f8ba2 0x117c04f87c70e1e 0x169420d80a10a9a) (w 0x6940fc889d150e 0x237c13a88830332 0x41c5f689d111ee 0x212c28c409f85f6)))) (q (q (q (w 0xcdc19a81110412 0x134e17d82af0c5a 0x1dcc28cc09b0f7d 0x117428985498e8a) (w 0x134c46f845f05f6 0x540e7875b013e 0x220c43e409f868a 0x1ec2105c2fb0416)) (q (w 0x541a2820b013e 0x8dc00a409f839e 0x16ec04d420b839e 0x1d143e687730f7e) (w 0xabc19b809b8062 0x73c04f8c590b66 0x5422f845d0eb6 0x20454442378416))) (q (q (w 0x1dc444a8275068b 0x16cc07f8a53066e 0x540e7809f18b2 0x1d6c37c85db0a92) (w 0x237422f820b08ba 0x3652105c09f046e 0x1e0445b870701f2 0x3e469042379026)) (q (w 0x1f343df87c70e1e 0x7e4167820f046e 0x1ac42ed88870332 0x23dc13a86f910b2) (w 0x316459e8bed13a2 0x5422f845d039e 0x8de105809f0cf2 0x444269c0311a19)))))))) (q (q (q (q (q (q (q (w 0x17b62d983370a27 0x9d444a8345182d 0x7e42f989b8868b 0x3fc4d48339068a) (w 0x1be42ed89090b66 0x73c62c82370bda 0x117433c845f0eb6 0x15241058015013e)) (q (w 0x117c1058679046e 0x3fe04f875b08ba 0x216c2a68a2718f1 0x82e04087bb0ba2) (w 0x8de2d984d311ad 0x23d404f875b08be 0x37721a2c015039e 0x1d12269c5f3013e))) (q (q (w 0x22dc26985198a32 0x27c484875b1336 0x134e22f85f308ba 0x16cc59e882911ed) (w 0x3fe07f81cf002a 0xcdc2e8c1a10245 0x17b615786811556 0x82a289c5b30a25)) (q (w 0x27a419d877104ea 0x17b4340867909a6 0x1d6c04f83450a26 0x117c00a81cf01fe) (w 0x82e17b8d08839f 0x117c07f81cf0a91 0xd1433c875b08ba 0x263a04fc7b1013e)))) (q (q (q (w 0x117c42c85df1826 0xaac37685f308ba 0xb5c45240ff9832 0xe743fd89c110fe) (w 0x17ec32188d5013a 0x1f545c5874f15da 0x3fc2e287910efa 0x1bb42f9845d008a)) (q (w 0x5404f8c190556 0x1d5a04ec45f0f5a 0x21642ef898f1bb2 0x1eb42f9875b08ba) (w 0x30643ad86eb08be 0x5404f82ab0dda 0x3764388409d813a 0x21641c385df0e0e))) (q (q (w 0x3fe2f9845d1076 0x73e2f9845d1722 0x1fec04088ab1bb1 0x73c2e2877d0faa) (w 0x10b20e7c5f308ba 0x1efc3e387c90b8a 0x2abc1eb81cf0e8a 0x17cc22e845f1382)) (q (w 0x2c5a0e7c2fb0dda 0x216407f85df07be 0x3fe2f9845d1352 0x73c686875b11be) (w 0x2745e6820102c2 0xaac376875b08be 0x251400a809f1832 0x5404f8c190eb6))))) (q (q (q (q (w 0x41c04d8314813b 0x16cc100833b066a 0x26e155811d023e 0x19e43ff82b30fa9) (w 0xd16159871e839f 0x134e07c83871075 0x73c26983450e21 0x1624557854d07ae)) (q (w 0x26ac5db82d702c2 0x3064155845d020e 0x58423841cf8cf2 0x16cc4708031176e) (w 0x73c48485f30cf2 0x306422f845d0136 0x73e22f8c191a1a 0x1f5438c80f915d9))) (q (q (w 0x22cc5d444718efa 0xe438f871d068a 0x1c441ef84d2868b 0x7f423883450fb2) (w 0x1eb416b88590bbe 0x7f633c89d11356 0x1d5c28c867901fd 0x26c33c81cf03fa)) (q (w 0xaac3ad845d08be 0x27400a809f1832 0x41c01883148137 0xc62d9833b066a) (w 0x27c60c809b1289 0x1c2204dc0150eb6 0x36fc01c87031a6e 0x21442f9875b013b)))) (q (q (q (w 0x5404d829b0dda 0x21442f9875b0132 0x26c14d845d0dda 0x1d6c02286eb002a) (w 0x26c00a829b10a2 0x1f2c2e08048813f 0x17cc3ad8045013e 0x7ec0918d7510a2)) (q (w 0x11743768cc9066a 0x117c04d80150536 0x3fe5e8870a813f 0xa6c3768cc91575) (w 0x7f62e28dd0839f 0xcd410481a5039d 0x332419b8111013e 0x5404d829b08ba))) (q (q (w 0x2762f9809c813f 0x343414d8bcd0dda 0x804022875b0dd6 0x27c60c809b08be) (w 0x26404e41cf802a 0x1bb460c85f308ba 0x5404d809f0536 0x5404f8c1903fa)) (q (w 0x30643ae875b039e 0x26600a845f013e 0xa6c6648469066d 0x2643af80150136) (w 0x27460c8944813b 0x26604c875f002a 0xa6c59e8d311355 0x36fc07f8d0c813b)))))) (q (q (q (q (q (w 0x214411b809f8be6 0x26c04e89090536 0x117404c801508be 0x1d446bd8026839f) (w 0x95461a854300d2 0x7e416b80b50246 0xcdc39f87470e8a 0x2df407785f30676)) (q (w 0xa6c22f809d01ce 0x26422e80150136 0x6c1728118804f 0x1e243a387db0233) (w 0x1f3408c878683fb 0x9c0fe80ff0e8a 0x26c04e89090536 0x117404c801508be))) (q (q (w 0x9c28985ec804f 0x9e00a845f0132 0xb5c15988b30195 0xcdc39f87470ea6) (w 0x4660738b7d01de 0x8de6ef809d01fd 0x1e1c17288b30091 0x8dc3a287cd0f7e)) (q (w 0x274484829b0232 0x26400a845f0136 0x2942013c02708ba 0x144c19d868113d2) (w 0xa6c22f81cf004e 0x9e04c80150136 0xe438f88b30e11 0xb5c0ab8bfd1b7e)))) (q (q (q (w 0x41c4e889ab0676 0x12660c811f0536 0x15b404a8a9b1345 0x55c52c858904e2) (w 0x47408f829b02c2 0xcec2898314813b 0x47c14d809d153e 0xea404f409d823a)) (q (w 0x16cc018815704da 0x242408e811f0536 0x117404e8c190be6 0x30640248d0d08be) (w 0x5404d845f004e 0x7ec19a40278132 0x19e44288dd68063 0x26c14d80270b76))) (q (q (w 0x1d6c3d88099002a 0x9e2b38196802b 0x12607d80f50e4d 0x26639689c90e49) (w 0x26e1f080711591 0x1e7439380490f36 0x117423081af002a 0x26c6df409d88be)) (q (w 0x1c0204fc45f1a1a 0x42c04f81198072 0x6bc00a829d066e 0x1eba04fc30f08c2) (w 0x12d419b41cf8136 0x73c3e5894704ea 0x6bc00a8bf3061e 0x28c39c41cf88c2))))) (q (q (q (q (w 0x2fcc0e7872b0e5a 0x11840d78015013e 0x27e187845f08ba 0x27c051c0f50e51) (w 0x27e23081af002a 0x7fc0fc80270245 0x9e54f8337022e 0x73e3ec86310ea5)) (q (w 0x26c3a38ca30f11 0x108c07f40998132 0x26403887210e5a 0x1d1441687be846f) (w 0x11845f98237068b 0x45c648886c8753 0x269a238c335066e 0x251c39c44b59582))) (q (q (w 0x1c44a387ca89a7 0xa4c14c84b509a6 0xea417d847104ea 0x2621d4c46117e6) (w 0x117423081af002a 0x1c8469b872c8133 0x5404c8cdd00e2 0x117c22e8461035e)) (q (w 0x33241b583d7068a 0xea414e82fb0612 0x5422e845f013e 0xa740138461035e) (w 0x117c0d780150752 0x9e230845d013e 0x26607a80ef0e41 0x6bc00a809f004e)))) (q (q (q (w 0x81408b402788c2 0x27204fc337066a 0x42c6844027804e 0xd161f88794813b) (w 0x34321b5c297160d 0x48c04e83a988be 0x12d622f8786813b 0x1e1405a89930e51)) (q (w 0x6bc00a809d0c02 0xfc4402409d88c2 0xa4c04e44d38e76 0x1184484899a813b) (w 0xd1439245138802 0x5422f8bf2868b 0x2742898461035e 0x2e8a04ecdab053a))) (q (q (w 0x14662308bf308b6 0x242422d8d250f99 0x10c43a9454988c2 0x54051809c8bdb) (w 0x1c0204ec461035e 0x2d4302c0391326 0x541d4860119c6 0xaa1d4c461035e)) (q (w 0x285c52c81fb00b6 0x18b65ee846a80b7 0x42c31cc3a91b7d 0x1ac604e833701ce) (w 0xdba0fec90903f9 0xcd43588117008e 0x6bc00a809d066e 0xea428c409d88c2))))))) (q (q (q (q (q (q (w 0x6bc00a83d714b2 0x262c5b843a988c2 0x1ac6235845d1706 0x5841d486ed9072) (w 0xcd407381ff0402 0x27604e8299066e 0x11ac1eb805b17e5 0xcd423087bd0842)) (q (w 0x1cec1f087cc80b7 0x8b42b68a168753 0x1ac446383d717e6 0xcd402d884b0412) (w 0x27422e845f0f5e 0x16e23081af002a 0x117402d810b08e1 0x11840d78015066e))) (q (q (w 0x8143db405b813a 0x17b62f6880488e3 0x108439d809b0f99 0x117c5f9846b0f5e) (w 0x5402d829d08ba 0x16e41c8461035e 0x2c4422f8bf30dd9 0x8040ab81611536)) (q (w 0x47c14c833503fe 0x11840d7801500b6 0x6bc00a80a3013a 0x2fc05d405b88c2) (w 0x117423081fc813b 0x24245568a168177 0x242469e845d08c2 0x6bc00a830704aa)))) (q (q (q (w 0x117422f805b08c2 0x205c04780c883fb 0x1cac3c387451252 0x11840d7801501fe) (w 0x15342cd86f10bee 0xf5c1d48a171a06 0x11840d7801508d6 0x14c2047c05b05ae)) (q (w 0x743a240c998aa 0x3fc39587cd0f0e 0x23c23081af002a 0x2ec19d81170082) (w 0x48c18581a11212 0x16c23081af002a 0x1060fe845d08be 0x2fcc3d78d390a25))) (q (q (w 0x117422f8041011f 0x16c23081af002a 0x23a020c05b18b2 0x6bc00a845d08be) (w 0x16c020829d08c2 0x11840d780150146 0x7fc0858bb68083 0x2ee085833a811f)) (q (w 0xbe431c80ff83fe 0x7f6020829900b6 0x55c0b08a9b1621 0x1efa289c299023e) (w 0x6bc00a872d15c2 0x285a2fbc4611212 0x11061eb83a90882 0x1cec3e68a250ea9))))) (q (q (q (q (w 0x17dc220899a8c73 0x5422e845f1212 0x11840fe82d7035e 0x242469e405b80b6) (w 0x7f402d845d08be 0x16e23081af002a 0x7f607c80f50e01 0xa6402d809901fe)) (q (w 0x11840d780150082 0x16e14c888a8083 0x362220cd8d17f9 0x26c3ce406580ca) (w 0x104024872708ba 0x11840d78015004e 0x9e01380410172 0x26da020c08b04dd))) (q (q (w 0x36603880b9945e 0x3622fbc50106e9 0x3664cd80f50836 0x362358c10b130d) (w 0x214c41d40d981ea 0x1eba378c5010ddb 0x312a385c0d90842 0x2e0c17887d503b6)) (q (w 0x2b9a3aec5910842 0x2f84667475f861e 0x20a61fe860c8ee7 0xa74416c22d0081) (w 0x21f628586ec90a7 0x26c4cd870b0fb5 0x3d418c802701b2 0xf8406c470b87c2)))) (q (q (q (w 0x45a06cc319004e 0xcd40fc81a503ae 0xecc579488b866e 0xe041b1881f1127) (w 0x266c37c84a5108a 0x4842cf48a599b2 0x22ae27e88808b3f 0x1bc618c80270de1)) (q (w 0xf12459c3e101ea 0x22a41b18381146a 0x1be441d87d5018a 0x22cc04d82371336) (w 0x234385859101b2 0x8de03883e101ea 0x1bf4459cc5b0add 0x9c0d7822d10a6))) (q (q (w 0x8dc1dc808d0632 0x261c085875c91af 0x31ec3ed89090a02 0x260c04d899b0dda) (w 0xa7406c86fd10fa 0xc640138461035e 0x21f611b83e101ea 0x1ffc3ea82250ff5)) (q (w 0x153c42287d0844b 0x1f6c3eb87d90a16 0x1bc4112809b0dda 0x9c46b887d01b2) (w 0x1c41f080f50632 0xb44050845281b3 0x89617d80f5045a 0x250419b80cf013d)))))) (q (q (q (q (q (w 0xb44091829318b6 0xbec022859f18f6 0x2a1c5418a28813f 0x26dc4cd80a10836) (w 0x364112809f0dfa 0x9c23081af046e 0xf8407a808d0632 0x10ec173409f80e2)) (q (w 0xcdc19a81ff022e 0x10ec5eb40d9823a 0x1f5432c898a844b 0x31404d82250e22) (w 0xcdc0ff8201022e 0xadc38582fb179a 0xf8404f8299046e 0x23418c802708c2))) (q (q (w 0x33c04e409f81ea 0x48c4c38a1b0822 0x1184503829d169e 0xcd40ff8116813b) (w 0x47408f8315066e 0x33c0698ae8844b 0x281c1128a1b0822 0x11843d6809d0532)) (q (w 0x27c0468319004e 0xa7425e8588813b 0x1a644de863e81a7 0x24242fd85f90c86) (w 0x2ec112423788c2 0xfbc1d340bb83fe 0x1024235805f07d2 0x190c46a8699089a)))) (q (q (q (w 0xd9c2fd85f906ba 0x108407a88170d2a 0x1d743264225816a 0xd9e237846b1706) (w 0x1c44384844d0e2d 0xd9c35285e10072 0x1e5c05a87da874f 0x22ec072859b08a7)) (q (w 0x11ac352869b109a 0x1ac454f890905ae 0x29641eb83a703f2 0x8a4091854d17c2) (w 0x16d44c180d3041e 0x11840d789650dc2 0xc6401386fd00d2 0x18fe1f88cec88df))) (q (q (w 0x2e82326c0f5074e 0x8dc4cd83451142 0x193409186b11212 0x1b844c1820f0452) (w 0x23423081af12ca 0x9c37e809d01ea 0xc1c09142378632 0x1936358810b066e)) (q (w 0x27407a846f046d 0x348438e423780d2 0x134c1f88ba3102a 0x512237c08d08c2) (w 0x6bc11b82710dc2 0x1f1211bc319004e 0x1efc3e68787044a 0xc6401386e0844b))))) (q (q (q (q (w 0x1a560858a1e8cb3 0x8dc14e826910dd 0x7434a87448d37 0x108401c846b0e1e) (w 0x1f343c3812317e6 0x3d404684610f7e 0xc640138964803b 0x1bb607182c68d63)) (q (w 0x721b3c46f06cd 0xc64013869b07aa 0xa74149809d013e 0x1404604401d846e) (w 0x278c1d342378402 0x1bf42a5820f046e 0x1c2211bc319004e 0x39401c8711016a))) (q (q (w 0xd9c352884d074f 0x1a411282370d62 0x27429a809f01ea 0x2ec18c80270dfa) (w 0x1184046801d0532 0x27628084f8803b 0xc64013801d17ed 0x47c2b7401d813e)) (q (w 0x8de1498cc2844b 0x721b3c29d18c1 0xc1c615401d932a 0x4845288209022e) (w 0xc6401389f488df 0x6bc32c898289f3 0x24ca378c29d0d37 0x1d0c385c431014e)))) (q (q (q (w 0x1e143de87b70f6a 0x14ac29183748ebb 0x2a7c2c48c1d01a6 0x9ac11a8249049a) (w 0xc64013829d0de2 0x18041d34375803a 0xc6401386fc874f 0x180633587f68a57)) (q (w 0x1c6c38e89990e3d 0x1d72335c63f0072 0x1ac433581230d2a 0x14ac34d82750526) (w 0xdb21bac375003a 0x6bc4f5846f008e 0x23418c802708c2 0x9ac6c683371856))) (q (q (w 0xdd4134801d046a 0x11bc085875c808f 0x363419b80470d62 0xdd4134826b046a) (w 0x740468461035e 0xa746218b10808f 0xdd60d7867086db 0xdd46b684970b69)) (q (w 0xa74137827106da 0x1d4a335c319004e 0x19c63ca88050036 0x2a8a316c8390c59) (w 0x1fea34dc01d008e 0x512378c7ff1332 0x13e60d7869b09f2 0x1ac434dc50b1091))))))))) (q (q (q (q (q (q (q (q (w 0x1d7600e80470cd6 0x11be137846f0469 0x20ec41a83871751 0x11bc13a8ced0de2) (w 0x11c33584610c7e 0x1ac400e808d01ea 0x10c461e446f835e 0x207c41a85810196)) (q (w 0x20ac3a5463f8df2 0x5b43fc40cb8196 0x514138487d8f2e 0x1bc246bc1af1143) (w 0x18fe23585ed0c7e 0x29c2f689330fed 0x134c1f888151742 0x1a5441c863f068a))) (q (q (w 0x235c13a82930246 0x1ac427c875d08de 0x23423080470cd6 0x1ff2023c01d01ea) (w 0x1fbc3fb82e9154e 0x318a237c8051002 0x2be45ea44f9823e 0x47c07a8bfd02b6)) (q (w 0x11c14c8201003a 0x1c2426d8b728bdb 0x1c5c38c871b0e3e 0x271441e86b90072) (w 0x18b460d846f19b2 0x23423080bb178a 0x6bc27c85ed01ea 0xa6400e811f17fa)))) (q (q (q (w 0x2964676446f808e 0xa6408f8bfd02b6 0xfc414c80bb07ae 0x234230804708de) (w 0xdc40164047803a 0x324456a40bb853a 0x231c091446f98f6 0x1bc43fe44f988de)) (q (w 0x89c25e8b108bdb 0x20aa316c29d1306 0x1c7441e87191752 0x1bc623789828cd7) (w 0xa4c09186950c7d 0x216444386f104ea 0x262c3db463f8c5a 0x221c36e863f0cd6))) (q (q (w 0x18b441d8859105e 0x3d43588659035e 0x32d231fc047003a 0x266a378c299023e) (w 0x262417c82cb181a 0x11842898bc5153e 0xa6408f8319004e 0x2422165c6b10cb2)) (q (w 0x7fc19a82f90822 0xa6423080390cd6 0x1b744cd841b1076 0x19ae18c8027105e) (w 0x18fc35886590596 0xb2e07a801d008e 0x1ac432c862d0f75 0xfc4023801d035e))))) (q (q (q (q (w 0x15b42c540478596 0x1eec14c811f07ae 0x7416583f1008e 0xc61868030803b) (w 0x48a023cd670f0d 0x11a165ccc91116 0x152c10780d905ae 0x222a023cd750596)) (q (w 0x25ec20842cb861a 0x1584165812301b2 0x2ee206cc6fd0a86 0x18c43e842cb961e) (w 0x1294449456d8e96 0x1b741bd8381108a 0x266c417883b10ae 0xe9c3af81cf0ada))) (q (q (w 0x11846ba80d916f2 0xc6401385350b22 0x9a42a5463f80d2 0x1ac407a808d0c7e) (w 0x2b7a31fc659003a 0xf54023475d861a 0x1f1421987be808f 0x2f0a219c6fd0f0e)) (q (w 0xf5421948398ac2 0x9bc10786fd008e 0x1ac404f808d08c2 0x18fc00e8319004e) (w 0x10ce25289ee808f 0xf543e187c70f96 0x11c13a829d1117 0x1ac404f86590c7e)))) (q (q (q (w 0xcd2023c319004e 0xb5c136898302ae 0x190c22682c5041e 0x2e8c05a88170bf6) (w 0xd1417487f701b2 0xf5c23081af0c1a 0x312437e8d7500d2 0x2fca06cc319004e)) (q (w 0xf5c230860d07a6 0x3646248319004e 0x23402383f10cb2 0x11e358801d01ea) (w 0x51206cc56b0eb9 0x162c2b38bfd02b6 0x159c11a460d94b2 0x2452069c98301a6))) (q (q (w 0x2a7c18785a10822 0x47c5fe8bc302ae 0xc64013846101a6 0x1cfa069c1af01ea) (w 0xecc3348b21014a 0x215c2b68381108a 0x26dc3af803d039e 0x20ec4cd8363074e)) (q (w 0x73e03483d4814b 0x266c20d8411014a 0x34c18c80270f5a 0xf459040d381ea) (w 0x19a41e78069136e 0x1ae45ed84cb06c2 0xba43fb89c5090a 0x2fcc1a2880f1002)))))) (q (q (q (q (q (w 0xfc430683458dfa 0x34c1eb83e907de 0x23418c802708c2 0x3602069c1af01ea) (w 0x3d44cd856b198e 0x34c14e82990526 0xfbc1f88344874f 0xa741d383d707d2)) (q (w 0x6bc023865901a6 0x23418c802708c2 0x1ac400e809f01ea 0x28a2069c995008f) (w 0x6640d28c8f019e 0xf3a1a2cc7b022e 0x2f340cf82cf04d2 0x329c64c8b8717e6))) (q (q (w 0x9c40ab8c7a874f 0xd121f4cbcd04de 0x2a7c14e898309f2 0x2a1a1a2c2fb15d2) (w 0x28a21f7c0cf0306 0x45c1f784f789ee 0x11841a2811d03fe 0x2ba437e8c5b0dc2)) (q (w 0x222a1a2c2fb153e 0x67c13a82cf04d2 0x329c64c8b87179a 0xbec37e8c5b068a) (w 0x6bc18c80270dc2 0x2a7c56d8a58868b 0xd141eb86e105f6 0x27c04686b101a6)))) (q (q (q (w 0x7418c8027008e 0xf5c37e8c5b074e 0x11c17d80d3068a 0x6bc04f801d0d62) (w 0x23418c802708c2 0x11e37880ba803b 0x2b8c384870b0e05 0x2d7c381409f89b6)) (q (w 0x27c0ed88fb0e12 0x25543c2409f9bae 0x34e07c870c8177 0x8220cec16d0339) (w 0x6c3a74345834a 0x2da21d3c7ff0f22 0xcca1f7c16d1a16 0x6c3814333862a))) (q (q (w 0x1ed40e6819c89f3 0x2cf419d8bfd0f0a 0x10c46ea419d820e 0x147a2b6cdd71336) (w 0x274c3004085810a 0x212c12a8a9e8b43 0x183600e81188c03 0x24da31fc2491305)) (q (w 0x29fc19d46f1894a 0x34323aeca510e17 0x7fc1994317862e 0x260a199c11f023a) (w 0x260c4928857846a 0x74394488b8666 0xb5c05d87b49127 0x235e10789ab0177))))) (q (q (q (q (w 0x1c5c38c84db1791 0x23d601c88e18e3e 0x260a47bc82f0d8a 0x242e0d788d791ae) (w 0xe438489550e2d 0x55c136820f1223 0x41c4d5833b05ae 0x244616b8910922b)) (q (w 0x235a485c9151215 0x41c0d7833b03fe 0x2456114812291af 0x242a492c1af1306) (w 0x224c295865911ae 0x1fc400d874a91af 0x244454f490b8f1a 0x12f452c493383f6))) (q (q (w 0xf5c04f8ce4926f 0x48c49983a7126e 0x260c10782290a56 0x196446b85f3035e) (w 0x7ec4888334813f 0x260c10782290246 0x244632c852b035e 0x1bc438f84f90e11)) (q (w 0x20bc3628911074e 0x83c485809f0ce2 0x235c2f981af1306 0x23dc338409f8cb2) (w 0x9b404a820f14b2 0x5840ab875904e2 0xcdc19a81cd0402 0xe9e08f811d062a)))) (q (q (q (w 0x196429585f3013e 0x249204fc8d71126 0x44419b833b0342 0x235c04f81110666) (w 0x2dda04fc8930cb2 0xcce3fd87f318fe 0x2dd227cc4db174d 0x1fb43f486718a9e)) (q (w 0x67246bc7eb0fe2 0x67604f88930a56 0x254104837504e1 0x285c2c48c2b066e) (w 0x215c12681210492 0x19640d783a71306 0x17cc04f88930a56 0x29bc18b4375833a))) (q (q (w 0x17cc1ba856d07ae 0x6744498319004e 0xc5c088888a862f 0x6bc449809f033a) (w 0x23d43ac409f8cb2 0xc5e14d8728833b 0x1ca204fc01d013e 0x27c00e830f14c6)) (q (w 0x26dc52389d486eb 0x18aa2b6c16d074f 0xe9a111c22319fe 0x3bc05386fd05d2) (w 0x6bc5bc87950ea6 0x9c449829b06ea 0x2e21d3c09f0632 0x15c4052899b0836))))))) (q (q (q (q (q (q (w 0x22945bf40a587be 0x3234672488b9206 0x2754161816d05ae 0x222e2d885e11116) (w 0x294034826f041e 0xa6c1ba859107be 0xc6401385351126 0x196435883a7013e)) (q (w 0x24a42b640a58a56 0xa6c1ba80a50f8a 0x2292052c52b1126 0x1e443c6878707be) (w 0x27c29a8591014a 0x29632c86b1074e 0x15b629a85911115 0x15b43c888a50f19))) (q (q (w 0x317c1078a6f07ae 0x164432c852b014a 0x14d4449829b06ea 0xe9c04f8319004e) (w 0x3bc3a140a58d62 0x2961ba80a5074f 0x15b64d788170e8d 0x48a3fac7f50fa5)) (q (w 0x261c184888b82ae 0xb1a47bc3370676 0x5b4071806912c2 0x10b43c449038ada) (w 0x1fd4481873f0f26 0x16c42f088590bbe 0x26dc0508418885b 0x33940b686ec8feb)))) (q (q (q (w 0x9c410788f70222 0x17843fa806904de 0x9c14d842d0b62 0x2941ba87850632) (w 0xe9c295809f1126 0xcbc380409f86ea 0xcdc19a810b039a 0x27b439a829d05f2)) (q (w 0x9c04f89f50e66 0x29600e873b0632 0x10c44cd8aa51399 0x1cd426d80a50e42) (w 0x9c4fa873313da 0xa7400e873b0632 0x1bf44af8732814b 0xb5c17c87210862))) (q (q (w 0x144c4178a9f0dd2 0x2654023862d0e6a 0x6bc39d8739014a 0x27c00e8319004e) (w 0x25452c8224814b 0x31dc137815b0676 0x6bc1168a9b15ae 0x294112c29b0cb2)) (q (w 0x2546d8432f813e 0x2f1419d898904e2 0x11c316811f0a26 0x1eec04f829b035e) (w 0x29632c80a5065e 0x26439c82f915d1 0x2fb43a1432f81ce 0xdd44e8875286eb))))) (q (q (q (q (w 0x294077832f0536 0x22ca052c09f003a 0xdd64fa832f845a 0x89604f82251125) (w 0x2b5423781cd0339 0x14ac41786c50246 0x6bc4c1822712ca 0x196404f88930536)) (q (w 0x10b618c8027014a 0x21c33583df1a19 0x224c0528571013e 0x1ac432c8225085a) (w 0x1c5c612871a8863 0x235c19986f1094a 0x4940ab833505ae 0x10c41378271041e))) (q (q (w 0x1ac421688930536 0x1b4441786e90d8a 0x14ac37c86ad138a 0x2960528659044a) (w 0x10b40528111137d 0x258a052c8930536 0x29943a14225907a 0x27c44980a501de)) (q (w 0xb65b6802c814b 0x2844db80691141 0xb41048199150e 0x39c5e681af0cb2) (w 0x27c05282fb066e 0x296437e8ca6885b 0xbec19b83e9012a 0x2a6c0b0811d023e)))) (q (q (q (w 0xc64013860d02ae 0x27c5e6842d0402 0x35043fe442d814a 0x44439444318e3a) (w 0xbec00e8337085a 0x7418b80a5013e 0x1cd41f087c6803b 0x1c941f08786813f)) (q (w 0x1c841f08744814b 0x2c443008588862f 0x11be2a78844885b 0x1ecc3dd84330f6d) (w 0x180618588e68a57 0xca306c9ed008d 0x111c00a40338356 0x6ae22c8b34802b))) (q (q (w 0x118a101c5010405 0x1142cf446388a2 0x36609080d88b3f 0x215232cc2971885) (w 0x16e454a466b8b8e 0xae25d802a8d63 0x3482376c5bf1791 0x48458c46f18892)) (q (w 0x21560908c6a8feb 0x2bfa222c4490889 0x3bc00d48938b8a 0xace2dd82b28037) (w 0x372318c4490c61 0x112434140dd8896 0x1a0e14e8b108897 0x212064c5010191)))))) (q (q (q (q (q (w 0x171c54840858b6e 0x57e2e1815e9143 0xaca459c5b91455 0x3bc31842b38892) (w 0x18c648281228893 0xcce3fe83330fd5 0x14741c384db0e2d 0x31fc4b548e78a42)) (q (w 0x23de39a87fd0f8e 0x29fa481c19f0245 0x12143d9490b9096 0xc244258c2a9223) (w 0x24ce0ff8bee924b 0x1d3249bc29319c1 0x25064aa8a0b0156 0x31ca4a3c4db0fbd))) (q (q (w 0x14842ad8559051a 0xa362bd85810a3a 0x2f3224dc50b0935 0xe8452a495b8532) (w 0xf141e3803d0076 0x21142bd8071095e 0x1b743f28beb0e5e 0x258637c88a9105e)) (q (w 0x743f2854f08d2 0x263e085894492db 0x1c4a4cfc46917e5 0x15ec25180391a9e) (w 0x1f9c41786dd0a9e 0x25b43f0899f003a 0x1f943e087e70fc6 0xe45d4496d803a)))) (q (q (q (w 0x1814063844e933f 0x30f406587e911ae 0x37444228a371ba2 0x1ba4426899f0af6) (w 0x31e41785b10dba 0x374442289f50eb1 0x343467580c7133e 0xf9408c40c799da)) (q (w 0x31e67680c71a1a 0x45408980cb92ca 0x25b6073896d021e 0x1b3c4bdc97b05a1) (w 0x29c05c878b045a 0x1d244db80a10496 0x1cbc038898f1347 0x744b687c101ce))) (q (q (w 0x25ea234c01d08d2 0x1c2436780b9045a 0x9ba05cc0390e22 0x337411682d1065a) (w 0x2a405380b900d2 0x37542ef86050142 0x43c08a811310b2 0x3434073896d08d2)) (q (w 0x1ec205cc469022a 0x158c4ad4469803a 0x2e1c5438903033e 0x1814686456385f6) (w 0x1b3e05088590bbe 0x39c0d78c5b0ac6 0x2e42348113022a 0x256e0538ce28ac7))))) (q (q (q (q (w 0x177c68686051baa 0x44c2b1896d90b2 0x39c234810f022a 0x25ee00e89448ac7) (w 0x1c44db8c1b0495 0x25ec088810b0e5e 0x743e0856301ce 0x7343768cec931f)) (q (w 0x2a1c4818299179a 0x1b146e886050142 0x216441787590bbe 0x2e1c26c81af124a) (w 0x343417d81af124a 0x158c07389f513d6 0x263c08981150172 0x177c4ad86048ac7))) (q (q (w 0x25b24adc8591baa 0x43c08a81130ac6 0x268a2b1c0e7131e 0x444085872f00e2) (w 0x158c07380390e26 0x3024c7c01d0f82 0x67c51489a3886e 0x324c4d3c2d10306)) (q (w 0x6bc4b682fb045a 0x43c08a81131432 0x2e40738563131e 0x14740d984c68173) (w 0x1a0c26d84850946 0x1b8462d87e10fba 0x1c44d7878b0c1a 0x444085872f0e92)))) (q (q (q (w 0x241c35d85df12f6 0x6bc3ef86fb10b2 0x1f9c3e080b901ce 0x158e37e801d0fc6) (w 0xbec5e68c9105a1 0xa7405080a70f16 0x1cbc03889b70e92 0x158c4bd81110216)) (q (w 0x743e080b901ce 0x232404a882c8ac7 0x8b454d826f118e 0x1c44d7460d853a) (w 0x42c3978749105b 0x21642ef897b0222 0x1f04073860d0f16 0x158e00e80b90ac6))) (q (q (w 0x18b40ad808b04e1 0xa740d78047085a 0x158c05c88e5022a 0x45408780e712b6) (w 0x1b842b180b911ca 0x11e2b181151a1a 0x1b3c5438a4f0305 0x4540738a19035e)) (q (w 0xa742b1804711ca 0x43c073896d0172 0x158c08a80b911ca 0x43c073896c808f) (w 0x23940238853022a 0x1c5a023c0b90ac6 0x2e60b6867d03b6 0x10b626d86cb0dd9)))))))) (q (q (q (q (q (q (w 0x26622b1c3ff0905 0x241c042460d977a 0x18344e346cb99e2 0x1c462788588c1b) (w 0x1b3e3e08bf30e5e 0x214e4f789991879 0x256e4cc8a4b0e75 0x2ea44ad8a4b0e6d)) (q (w 0x194050883518a2 0x120c24083d70886 0x177c19b829304ea 0x18e43ed444390b2) (w 0x1ccc07887168c73 0x31c37e86391166 0x3c4302495b86f2 0x2843d687290e1a))) (q (q (w 0x33b4221895b00ca 0xa640d782090346 0x177c19c81cd0526 0x20bc36e88f710b2) (w 0x74367833704ea 0xa6419c89e9008e 0x19602383370526 0x68e38880f10e59)) (q (w 0x1cdc3e48a250ea1 0x3c607887028887 0x110c4e384290e42 0x18e467680c70346) (w 0x48a0d1c8590bbe 0xbd40d184439266 0x19416b82f705f2 0x18e6023801d0d9e)))) (q (q (q (w 0x1f8c3f38909138d 0x192c6eb495b8fca 0x25ee21487428c97 0x20bc374864b0f5e) (w 0x1a7c3ec464b9bae 0x33ac32587cb0ea6 0xbe44e288d51bae 0x11c31c8a6705ae)) (q (w 0x299c17a82f70886 0x212221c0470c72 0xb84241863986f2 0x18341eb8be507b6) (w 0x6bc3ae43db9332 0x1a7e14c81228c97 0x68c183830b0c96 0x11c00e86cf0886))) (q (q (w 0x158a032c06505ae 0x1b3c0238065071e 0x242c5284065803a 0xa6c0d1c33b035e) (w 0x110e2218065008e 0x1ebc3de897b138d 0x24cc3dd867505ae 0xcdc19d81a10886)) (q (w 0x1ee403280470536 0x744b087c080cb 0x136c52287de8887 0xa6c19b82d70b32) (w 0x153c41786e90886 0x1f943f187e70fc2 0x1d52221c047003a 0x3a43a2464b81d2))))) (q (q (q (q (w 0x26c4325899907ca 0x6644c280bd018e 0xce413a82990412 0x19402381af066e) (w 0x11fa104cced0886 0x271c20d83ff87fe 0xbe406389b10c96 0x11c676820905ae)) (q (w 0xa4c4f440c78886 0x82649983370672 0x11c063893318b2 0x271c3dd40c78f72) (w 0xb5c208841b0f7a 0x1ee4221c29b066e 0x31e0328047018e 0x1f9c3f0854f12c1))) (q (q (w 0x1b3e00e87e50f82 0x120c1f582e10c71 0xf6c1eb872b0f0e 0x25aa170c60d1332) (w 0xb843e6873b133e 0xce413a81cd11ee 0x20bc36e86c5066e 0x31c0d142e199da)) (q (w 0x192c4b641a3808e 0x1a7c306830b0e76 0xb5c0d182750526 0x31c3678ced05c2) (w 0x106c0d541a3808e 0x26ba0d5c2d7138e 0xc1c170c7550c96 0x1cec3cb812300e2)))) (q (q (q (w 0x177c0d081ab0f9a 0x192c41641ab90b2 0x1f3439d87970eaa 0x9d434f860d0d2a) (w 0xb5c0d589770676 0x1b3c42c85df0412 0x11c0d18933018e 0x6ae07489ae8347)) (q (w 0xffa0d1c1a30f75 0x1c40d587510872 0x1f8c39b87c90f26 0x194023801d0346) (w 0x31e06388590bbe 0x11c063844300c9 0x7ec61740658f72 0x16c063c3370672))) (q (q (w 0x26c407480f08347 0x34e4065c0cb01e3 0x194102804700b6 0x1940d1801d0f62) (w 0xe4c06541a3808e 0xcec34f86010ac6 0x743d881a312ee 0x26ba065c065008e)) (q (w 0x106c51940eb81d6 0x3ac3a841a3938e 0x375c0d187930e36 0x214418a801700d2) (w 0x68462b88590bbe 0x743d8805b0676 0x32c14d833705ae 0xcdc69c804700ca)))))) (w 0x19402d80cb0536 0xa6c4288ced008e 0xbc0650196 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,846849518089057878094811643976),(10,123160269013145),(11,41875712504036637903923485177197346863),(12,7674638260566769148044),(13,563003283695091741),(14,7121267441558950232111),(19,67404366528360639111888943),(21,75264524651099022461124785),(22,596756619291466620428480790696),(23,118477903405421912725274630),(24,1139543209829400749),(25,15906078861),(32,963871487609421976),(33,37478951172067865624117276),(34,139104932995265),(35,549710062095325684419030401071),(36,105563317608481),(37,37782510950181813489213480),(38,36574175430877293685628960),(39,15973802023),(40,869298093920854161),(45,1085473625350676640),(51,981902378725490711),(66,911161652310523858267926855728),(71,1121502421430018193),(75,1071952930192834705),(76,85772108308513),(77,38689205319406831834234905),(78,9298244509318241452204),(79,8855401009271242760281),(81,10201341985),(82,7896044216647773003834),(91,1824007880823758854),(92,594281947880267333963476230187),(93,70729134154455574674554927),(97,37782400260706323283697696),(99,8892199941622461694112),(100,8892393589807892365464),(102,15033958529),(105,9664471073),(106,119857236893723),(107,1080987064529297504),(108,9335169527061300125869),(109,4169387534761486311456),(110,7140022271285145518106149774426129),(120,85772108693537),(127,869295894494945425),(129,436899747295928345),(130,76169041687463665823301664),(140,83572547772440),(141,222104838832168),(149,13208413748962376736809),(154,14462490573459618586630),(155,10847144907794660253719),(156,747804643539490373091471999016),(158,1071983716719780009),(163,126456052441258),(175,4464535439940503601184),(183,32340684347767820887670790),(185,18438258805648117498970122),(192,130857655812270),(203,9187577550176100221080),(206,61149599567608199878102809868119703599),(213,10551960980964375732246),(214,837769592356388891),(216,6369444173129812637842476311650351),(223,122057670385831),(225,56826413437437686773571754),(231,14899929111),(233,1121528812863299737),(235,1139540462795194525),(240,96718788228417968478093329),(243,33851841631294956146851856),(248,98967926202513),(254,83572548182049),(257,136905372278929),(259,869298093920878737),(261,869297544030847121),(262,8634112159971199967296),(264,316950432457173936011221524522),(268,213858971246598),(273,4206100871776381034514),(274,61149356153906950567452909233089814576),(279,16308977846),(283,9298253493974353764530),(293,1008926173768187931),(297,921139219441970303187357696050),(313,833266548525547670),(317,136345952133207),(326,511845826933355506030479619962059104657425),(327,111829881506892948957519927),(345,563013731606028348),(357,9335151511563211866289),(362,102266259505210),(368,708177870553815887912485724182),(371,9335133493865227976876),(372,9150639005139001606187),(373,38689205319406831163146266),(376,9298212975316300472413),(386,1179695),(392,15839617247),(393,36270136028414079079350296),(395,7895909108658951888924),(407,623996742166819333809060110510),(409,7505115550093248009750285254524978),(414,220457719136328),(418,8855504605810728960144),(428,1121529913448792245),(435,9298253493974487998647),(437,1139547609419407541),(438,76171514204269011489185942),(439,208),(440,9187564022332975931565),(442,5111781311830473432707066165125294),(452,3542153209056254820368),(467,10469777441),(468,9298122867041077305433),(475,1085473625216540847),(481,12618090910408166268998),(488,14429634649),(500,76471679376112044857458838),(503,337599989653229967978709403604707795402799),(517,284752506234715910802440798214),(534,316950433453541338962274795568),(536,7464540824944162680326647521746992),(537,38690090848697360352739384),(544,8929075414271926919334),(546,38689205305894383684870173),(548,4722803382067185033238),(549,2596433184796295188168745448374294),(550,11585037213481465954351),(551,114852565094406983399596124),(553,1135026965348057115),(561,1558304301049856011),(564,8265010640363866275887),(567,37783396492999085888618584),(568,106114751537264),(580,4206317070397085155368),(582,911162558709718156508953706535),(586,891425031574052344718489354278),(589,15571148966),(591,98967926169768),(601,837755299107913761),(602,122608029450298),(604,1121523315305160857),(607,5111781311226268831380319266767016),(617,9298275989428407902297),(629,33853944816841031007174696),(630,37480722275684918531293224),(634,108203104088588605979025455),(635,76473413581743947922235564),(636,73148645725928042867335277),(639,16712081639),(649,76171513983567890065268905),(652,9150589446846235230297),(659,136905372844263),(660,130307833077937),(661,74962256289160678764904504),(665,981888085410529436),(676,9298163401634934923350),(687,162181455118376),(689,74961702850856957110386840),(694,86446239585475346231984150),(695,1135043461848137906),(719,1139543762806513837),(720,5111781309108729834334202631012399),(721,139104597278893),(728,28992077918),(741,213856219643910),(742,8633945489401927565418),(743,216055242899462),(744,103915929870504),(745,213308745809960),(746,222652312666118),(747,224851335921670),(748,224853617901608),(749,3449143),(750,7626800101776549144912080545464376),(751,3514655),(752,3547451),(753,38690090808156164995727385),(755,132506923253934),(757,207175479537516550),(758,623996742129952822722942402616),(759,3514649),(760,134152969445490),(761,85771571437601),(762,127005405601961),(763,16175055056),(764,3383583),(767,128105185640615),(769,216057524879400),(770,86443804561210571946721306),(771,220455571390504),(772,14314966166514163875880),(773,3187043),(775,1826902),(776,36271648864101102147436584),(777,162183602864200),(778,32038674276311596202786826),(779,32038452888361113923944458),(783,3481903),(785,3547439),(786,9335151511563211907253),(787,3186995),(790,41875732786451682312077987517155360936),(791,2332704912893443004169322554957849),(792,7121285486199063265448),(795,3547447),(797,16309002421),(799,69520208325863988654358696),(800,3383611),(801,3416379),(806,869295894427836561),(808,11806479192865622130736),(812,1121523862846480534),(813,3547457),(814,3187015),(815,3099395317538511470598),(816,3219787),(817,218258695880776),(818,3285329),(819,222656742391880),(820,224306009833544),(821,11806425149669892284448),(824,940873120095347694268727517244),(825,1288077325875019802),(826,869289297358069913),(827,477423346976440326),(828,138554572284001),(829,67102504260587319712932000),(830,8855491099955487432747),(832,869297544567718041),(833,76171514204269011489185972),(834,3514711),(835,2842945),(836,2842911),(838,3514715),(841,37480131907821365445066780),(842,106114483200145),(843,3210003717241516040217),(845,16644964583),(846,38689205292379183065022486),(847,869296445190471852),(848,3023201),(849,563003285842886688),(851,576509136654090295),(852,8929070911222122463386),(853,3383655),(854,3449191),(855,3481959),(856,13577366650333038387277),(859,3383659),(860,3416427),(861,3481963),(865,563003285842821152),(869,309521583996775956465504911408),(870,4612194984016132948048),(872,3416435),(873,3449203),(877,1824024375511933004),(879,2596448045819348736855267885908000),(880,1892574),(882,11585118278274758623261),(883,7627097171416228316220263823319101),(885,1116971881082921007),(886,13577348635934797389872),(888,106390084321065885076029457),(889,4722789856972772868128),(890,94905289007684416478355482),(891,309521584107542002496432750657),(892,28186771550),(893,28455207006),(894,1925342),(895,63145794036037720617211347521329856569),(898,12214525975),(901,599221316547938017277639991456),(939,100067236249654),(940,126453501706287),(943,1139516820946133137),(953,9335174031210951671976),(1018,9335169496821240537242),(1027,8264925050529462878257),(1028,2629919),(1029,2941231),(1030,9150621011627119288416),(1031,9150621011629736509529),(1032,69518842983037269615321177),(1033,1396163716999209010),(1034,9150666047626010296409),(1035,1288079525166710806),(1036,708176663915671775896394014742),(1037,10589007594799472443424),(1038,103366643826715),(1039,3449209),(1040,1932092072589000730),(1041,309521583996834513706558095408),(1042,1008908577555570715),(1043,12987084341976047943712),(1044,76473745663671871773016216),(1045,13872496542763753201752),(1047,27717009502),(1048,3088695),(1049,9187577559523492823249),(1050,4722911482202540408888),(1051,36573880323514957748928556),(1052,76473745663680668939780263),(1053,4722803383716452892704),(1054,8855473062466563088465),(1055,3099395317540793450536),(1056,38689869460746878073749542),(1057,4722911482203211546680),(1058,4464634545523806421080),(1059,15200693644017212915768),(1060,136355549921511),(1061,1080963428250927248),(1062,3547423),(1063,11142297321521979711530),(1064,1085473625417654417),(1065,41875712474297663772867697827912548408),(1066,9335169527061702738093),(1067,599232499111769452597506064552),(1068,28723642462),(1069,4722789852024635015190),(1070,86441775180671684853588023),(1071,8855139778499468304443),(1072,8855274904080005603375),(1073,8855198355534348337206),(1074,123158188392481),(1075,8356652372349728772538716756770848),(1076,34456378341592113233592338),(1077,11437526296992653131814),(1078,981888085410594972),(1079,1135043461848178866),(1080,14020088512500382261301),(1081,13577348635934796931113),(1082,132502896615594),(1083,102816283074587),(1084,102266998014131),(1085,139104596893867),(1086,9298212957725321977899),(1087,139104933011634),(1088,139104396099819),(1089,106115288629401),(1090,3121505),(1091,3514721),(1092,240188780772721979183956623392),(1093,98967926177959),(1094,3383643),(1095,316941969902793790644325449754),(1096,2580767),(1097,279805884528897659532103385105),(1098,8633923006042299809964),(1099,86322065391674),(1100,4612208486017445404701),(1101,299616552193190518950048956448),(1102,1139531664957218976),(1103,1818799),(1104,7708107968796173888456230609363004),(1105,316949224343213723158590046230),(1106,21270163250965454835942610633312895008),(1107,1292563883072208918),(1108,3449175),(1109,16980517099),(1110,2547999),(1111,869298093920985248),(1112,1139516820342284448),(1113,4612194984015461744688),(1114,1040432131183337622),(1115,9150593984536427307062),(1116,2892119),(1117,3416445),(1118,9150593972441799458873),(1119,1121496924475826326),(1120,106114953126063),(1121,9298028306845622304814),(1122,213310893555784),(1123,869297544769192109),(1124,9187573042176412975271),(1125,8781708627814328426662),(1126,1085473625686343855),(1127,18136064262251954405949466),(1128,18136064257745605194104854),(1129,1949921),(1130,3416411),(1131,63143441566239147381290725659529494588),(1132,9298028305192797995054),(1133,1139547611231748312),(1134,138555109933185),(1135,136355549806721),(1136,61149599567608196705190767746540240912),(1137,1117015865105063990),(1138,1121520015226888345),(1139,7464506133608252709602844006424624),(1140,1139543209829310624),(1141,8523265060698026549423),(1142,38689795615202894808473632),(1143,1753183),(1144,8486484121853924925523),(1145,8929260079443331440723),(1146,61149599567608196705190767746540240943),(1148,8486340029205837258813),(1149,72542412068313880431288347),(1150,8634085096041432768608),(1151,74962293209700666021634215),(1152,1071962826468614313),(1153,130304208887976),(1154,869297544702107818),(1155,3481969),(1156,1135030266030686301),(1158,1116994424628682904),(1159,96718788228417418722279441),(1160,126451555590243),(1161,1418697662014439474),(1162,1094475326778867880),(1163,8486484158686758821927),(1164,1670866251771428886),(1165,103366643761203),(1166,102816753819802),(1167,1071959527463968941),(1168,2596457950850820294415752003813408),(1169,101716906614956),(1170,76473413397076021429518480),(1171,1918659564040838266886),(1172,963872585308356635),(1173,1071985366658310310),(1174,623980117333645621126086623388),(1175,4722789854223926640669),(1176,13208332681418425950255),(1177,869295344739156113),(1178,13023977843318680387640),(1179,1139516820879220896),(1180,139102985822317),(1181,1139547609419391129),(1182,53174251825758666165099982740552876064),(1183,111225898279992692725645329),(1184,4746470123235842543263971713368111),(1185,136352327213111),(1186,123154966773807),(1187,8634085101539662078048),(1188,139104060407989),(1189,130854568714413),(1190,1071985916481233065),(1191,1139547061408858332),(1192,11585073225236054728730),(1193,1085473625686335657),(1194,38689574254271261716135983),(1195,37480832969660159670714408),(1196,1139544860908855483),(1197,5111781311527983705351631355494460),(1198,1080943079768596527),(1199,14020088508102268911676),(1201,13577366650333239574576),(1202,1974494),(1203,7084387452663326171179),(1204,1135044011537268952),(1205,113643749955257344492765209),(1207,136903694032953),(1208,9298280542513844240600),(1209,1974497),(1210,1035928531555958934),(1211,106115020226720),(1212,17833685210871661313736710),(1214,74960522106096258303393944),(1215,136905573728361),(1216,869298094457823392),(1217,8486331036855090659496),(1218,869297544030929050),(1219,106115221528736),(1220,1121502422369714342),(1221,106389641527148872540094481),(1222,136905573990569),(1224,130304812941480),(1225,1288077324331466777),(1226,16308986039),(1227,14765744223),(1228,4612231017210527285304),(1229,4722803383716721393696),(1230,4722789871818260496410),(1232,1292566082363932698),(1233,1139534415615197339),(1234,1121520017173307542),(1235,42041582007676574257497674213775204508),(1238,134702725243050),(1239,10551960980964577091606),(1241,1139544860908757171),(1242,13577312604388663763017),(1243,576512431497625622),(1245,3209985700644520198170),(1249,126455716888743),(1250,27918336094),(1251,4612231017210527318076),(1252,4722789871266356789270),(1253,38690238350587407785787421),(1254,4722929496601989464156),(1255,5111763979158876888362070366871723),(1256,869297544769020057),(1258,4722789853673566847002),(1259,38690090763120168722120729),(1260,1121530462130856089),(1261,10551947485560401297437),(1262,1121520015226929305),(1263,136901546647657),(1264,1950088878576943126),(1265,14899929177),(1266,1121523865061089449),(1267,8265010637068351307823),(1268,869293696008650897),(1269,16175161566),(1270,16175128798),(1271,4722911475605470642232),(1272,13208413754460270772294),(1273,869295345343209638),(1274,15772475614),(1275,136905506611381),(1276,134702725243034),(1277,1139547611231781084),(1279,131957033582759),(1281,1558296054712582203),(1282,4722803383716721328160),(1283,16913465587),(1284,1949915),(1285,4722789854223926706202),(1286,14497275927),(1287,106114683740217),(1288,869297544366366874),(1289,1612380482799722594),(1290,96718234826095207838384153),(1291,1121530462130938039),(1292,1925345),(1293,14698602650),(1294,1842040971433844776),(1296,589316285113278448538756702378),(1297,2454453832017956928785391987032082),(1298,1288079527045734425),(1300,1139540462862344379),(1302,828762948696940713),(1304,4612109392530448449568),(1307,1892577),(1308,106115489857593),(1310,123160268374106),(1311,1974367),(1312,940873120095320660024565923891),(1314,16913400043),(1316,1666466560019808338),(1318,37783101318056363772248104),(1319,869297544769151130),(1320,72542670448848202592682128),(1321,1085473625619144864),(1322,3763460089243790032902),(1323,4612109392530448465962),(1324,1121523865061171383),(1325,1558314196654506013),(1327,103366642786331),(1328,3039579),(1332,114852675792886373922201692),(1333,1085473625686147217),(1335,999917878961954969),(1336,139104529850546),(1337,36572404376805883993489426),(1339,279803768429039432424491483185),(1340,15973703895),(1342,1630361895557636173),(1344,104575551798932480008347677),(1347,1139516821147566234),(1349,15200693613226860347424),(1350,96718677800186443045756969),(1351,2176950012070290743302),(1353,1135039063466533051),(1355,122060287959063),(1357,1094477526137757862),(1358,6899906536868456636566),(1359,1121502422705299632),(1360,7674696811761380884625),(1361,1089973376687325334),(1368,96718788498638895130804256),(1369,11806479192865622065184),(1370,1139547610493149365),(1371,1139547609687875765),(1372,8929070911221921120426),(1374,4722888963654916227154),(1375,113643749973274493660758072),(1378,1121523865061040297),(1379,134706416238771),(1381,9150670557827942441133),(1382,10551960980966120595481),(1383,1094478076094898330),(1384,136905506644149),(1385,1139544862318100653),(1386,869297544769175725),(1388,139102919286941),(1390,921139219441970303187357958226),(1394,1842034374364004401),(1396,1121502422705299616),(1397,8892402627796627038377),(1398,10551947485560669921312),(1399,103916332564659),(1400,14757656497436332810258),(1402,1974491),(1405,1949911),(1406,2596448044912654372142095438118944),(1408,12618090910408166268950),(1409,842272098110234792),(1410,1072111691360620170398830813226),(1412,4722789854223926640666),(1414,1121523865061171369),(1417,1121523863249158325),(1418,15680781871742624333872),(1423,34456378341592113233592347),(1424,224854087524358),(1425,11806479223652350337056),(1426,1139543211641249949),(1427,1747432393037717551),(1431,102816485294234),(1433,1094478076094881962),(1435,869291496448458905),(1438,106115020071065),(1439,869295895300276381),(1440,28723388481),(1441,139102986313901),(1443,1071987015254663341),(1444,9335169526511208620205),(1445,1835103),(1446,114852675792886373519163437),(1447,1990837),(1448,6125438744705404038538038238920710),(1449,132502963740842),(1450,1040432681274695830),(1451,130857387344046),(1453,8634085135073625366571),(1454,31131758528153741401669642),(1457,111829918476942290041921591),(1458,3173218324833016274950),(1459,1878064824006098994),(1460,4722789847626051567654),(1461,11437499272096421175334),(1462,1085473625619234989),(1463,8486511180284925698087),(1466,114852675792886373922201660),(1467,13651113095330943262770),(1468,16980582643),(1469,1540279456911474743),(1471,1080966175620202523),(1472,871548477895258300936769241117),(1473,9298140877039728304144),(1475,9335169527061367193780),(1476,129205167063215),(1478,1071959527396843674),(1479,102816283992218),(1481,102816753819818),(1482,9335169527061300076717),(1483,76473487157030168680571050),(1484,9335151511013456052395),(1485,136904768684089),(1486,1085469226834452649),(1487,1135026963334570077),(1490,8264979100320718872634),(1492,9298248963432396005392),(1493,1139547611231781052),(1494,8486321992267675230262),(1495,869297544769216672),(1496,626471413208682846405227020459),(1497,76473413397078220452782240),(1499,1121502421899878560),(1500,9335151511563211866284),(1501,1013431976714305625),(1503,999917878961946776),(1504,1067482316853862573),(1505,9187577558973266985127),(1506,623997044361407791257462669479),(1507,6789226075725338370219),(1509,111225640025577860217970735),(1510,1139516821147680944),(1511,1896078671618916402),(1512,316941969976585272188394233888),(1513,9335174003719671251113),(1516,1139544860908757149),(1517,13355929156955920621615),(1519,15973752977),(1520,16040927400),(1521,1071962825931727018),(1522,9150422813659485626426),(1523,136349643120727),(1524,1008923974476701785),(1526,1121502422637977753),(1528,869295345141883040),(1529,1117015867252736089),(1530,1103483076057931942),(1531,14899396694),(1532,1139516820946280621),(1533,8781519474980711424173),(1534,8929061902373466046630),(1535,96768768655403),(1536,15772401839),(1537,1071985915743035565),(1538,1071984816231407785),(1539,130857521504425),(1540,76171514199768713148104873),(1541,8560298174177856389209),(1543,1769687),(1544,8486321995566612815926),(1546,1892567),(1548,106114214731921),(1551,15503638702),(1552,32946327979816186408239144),(1553,623994626362167560323345014956),(1554,13208386729564038815782),(1555,74960522106096258035064984),(1556,1139516820879220912),(1557,869298094457921712),(1558,7121289989798959087784),(1559,869296445190406312),(1560,16175055023),(1561,824257699600760999),(1563,38689574254270711356317722),(1564,75264635363083714307678358),(1565,9150666055327893749926),(1566,9298276032309361516649),(1567,1843375),(1568,1121530463808970936),(1570,9298240007917838631082),(1571,9150675058121249792105),(1572,106115288719480),(1574,846818694760842776950768074774),(1575,1062225701984066208323351543830),(1577,132503701938349),(1578,1085482419967197336),(1579,869298644482097320),(1580,106115557187752),(1581,8633945524040772264110),(1583,968375087236792473),(1584,9298276039460415545527),(1586,1974487),(1588,13651113095330339184727),(1591,1013416031648415889),(1592,123709823778976),(1594,15839617194),(1595,73450729886136926427553966),(1596,138555110080629),(1597,842273747646120104),(1598,869297544769167533),(1599,9298249016208954138736),(1600,869298094524981417),(1601,1121502422705234089),(1602,12618090910408166268953),(1603,113643749955257346237980728),(1604,1794202),(1605,1990773),(1608,7121285486199533084817),(1609,1094478076094898346),(1610,792721505079361617),(1611,34155253799430815851380785),(1612,626472622208523650349258932396),(1613,5132063722038993922395282962063532),(1614,1080994768358834346),(1615,1121520016837755031),(1616,136904298930327),(1618,15772016810),(1619,626472622208523650349258932401),(1621,111834825837838182355058738),(1622,1071957328440713385),(1623,8523238036351483216022),(1625,21270183533375360128731592733323919392),(1626,76171514204273958687506601),(1628,62476251402708055010567876863376916520),(1629,1013416030842986649),(1630,11437499272096421175318),(1631,1139513522210095258),(1632,824254950418882710),(1634,1139516821147631786),(1635,1139516821281865896),(1636,139101174472872),(1637,117659959230487),(1638,1053928081825685531),(1639,1139547611231748280),(1640,136902151184556),(1641,8633913996085943459883),(1642,1139544861982597307),(1643,123159933321309),(1644,4464548966684519170080),(1645,837755298705260571),(1647,123154966257689),(1649,102264245534767),(1650,128652524994607),(1651,91282533105681783916453926),(1652,119856431841327),(1654,136349106503727),(1656,233104854622302),(1657,1396163716999208998),(1658,139104529899701),(1659,96718788444595699669393440),(1660,11437247068317056942099),(1661,1819518574713471015),(1662,123160268374102),(1663,27179474962),(1666,4722789854223926706205),(1667,109412398870107956040917039),(1668,869298093786661009),(1669,9150666055327893749799),(1670,117657408553007),(1671,1824026575072108616),(1673,1837537373954220104),(1674,6863017558368784269427),(1675,63145794043468081231188187460934246448),(1676,6125540256393235927987932551790632),(1678,2535600816102142037683230346780724),(1679,1914089222441812010),(1681,309521583996843517607345029160),(1683,1121530462734844057),(1685,4612194984015730294826),(1686,7261402250730260869058943500255270),(1687,1121520013012050065),(1690,106114617417881),(1693,202868284858462),(1695,213858702778378),(1697,1139547611231649980),(1698,38689869402176441069002778),(1699,13872496542763753201720),(1701,38689205319406831364472861),(1702,37783101250491923128770592),(1703,132506721984657),(1704,1396146124410372123),(1706,1121502422705283232),(1707,61479310120983581885907971940762877992),(1708,117572758747376360807022598),(1709,1585381974309797953),(1710,11142099159290017587238),(1711,1990707),(1714,16175128801),(1716,11585037196439035723823),(1718,623997044361407791257462661287),(1719,94907466065759236446699543),(1721,139104060121269),(1724,13651108587333000773682),(1726,2515318405289453831147565816905772),(1729,1612380482799722566),(1731,13429788193594314154028),(1733,76473745650166568704188588),(1734,103916131229862),(1735,73146875104243433854066857),(1737,76170370280882236046180384),(1739,9298276025712023183453),(1742,1425425),(1743,13651113095329869389874),(1744,122607761047606),(1748,102816619585650),(1756,138553431392346),(1757,122605210910736),(1758,15972311079),(1759,122605210910767),(1768,131951059927087),(1769,86444911500994322106679322),(1770,85771571027996),(1771,138548129792047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68417a85130245 0x47c0b0868280cb 0x3ae32683148197 0x92414e88e50081) (w 0x6bc2348a5101d6 0x32c57480650342 0x5c023829d0676 0x95401585888083)) (q (w 0x215a015c29d0492 0x1040158683096e 0x2ba419d80650196 0x11c0d78017053a) (w 0x21142ba8520802f 0x14ac3db87b306f2 0x1eb43dd856317ce 0x1c2a015c82f0d8a))) (q (q (w 0x11c19b82fb126e 0x5c19b8cc9002e 0x3641654041808e 0xa6419c856b0246) (w 0x11c00b89370082 0x5c02082991992 0x23a402d81228083 0x5c49b80410197)) (q (w 0x222c5fe4041808e 0x2ba419d82fb061a 0x5c49b8041053a 0x11c4c04017808e) (w 0x3ae28583ee8083 0x1bf44f787df101a 0x1f943f08bf30f16 0xd7430941a3839a)))) (q (q (q (w 0x5b44b184c90272 0xdfc41f413989b6 0x156c2ac84b1095e 0x1e3c4b5828d1166) (w 0x1e5c3c88be50e12 0x1b143c387250f2a 0x4e2104c82f0dba 0x12c425284af0ab2)) (q (w 0x1b144f78835187a 0x187c4e286b9105e 0xde445941398df6 0xf5c1f284830e76) (w 0x1234683428d8272 0xa3440287ef09b6 0x20bc362816d16d2 0x10ca146c9c50d72))) (q (q (w 0x1fdc39987e907ca 0x136c376428d851a 0x1f2c3e187c5062b 0x20bc362828d0f9a) (w 0x21cc4388488851b 0x375c1edc4db1a0e 0x1ae441786e90d8a 0x199a1f7c48b138a)) (q (w 0x12bc08d808506fe 0x27bc2ad85590962 0x1c5c39983e512d6 0x3ac3fb87f90f8a) (w 0x1b743628259051a 0x2161048dd1105e 0x30bc0c481f90dfa 0xa6c1b381a3039a))))) (q (q (q (q (w 0x11c19c833704ea 0x31c00e80170082 0x31da020c0470082 0x104195878506ea) (w 0x1ed2063c1af002e 0x3ae2d88b0502da 0xcac0e682d7018e 0x1e12063c6fd0082)) (q (w 0x11c063833b06ce 0xfbc09c41a3802e 0x2143f287df17d2 0x2fa4411408584b2) (w 0xa343ee87e50fbe 0x156464a86ca8273 0x1f14399896b0ab6 0x1ba436e86c507b6))) (q (q (w 0x122c4e286b9105e 0x1a5c3aa41398272 0x8263e6887d0e76 0x96404281390b41) (w 0x62413a8535003a 0x30bc1858209034e 0x5c1b381a30532 0xb5c063833b0536)) (q (w 0xb12042c0470082 0xc2c042867d16fe 0x190c14c82d7185e 0xcec1b381a3138a) (w 0x5c0208047018e 0xb144388b1e810b 0x1ed426d895502da 0x2714321882f0dd2)))) (q (q (q (w 0xb1411e8b1e8273 0x21f439d896b12aa 0x1eec09c87cd0ff2 0x14d412c81d503a2) (w 0x1b7414d827505ae 0xd9c4e28643105e 0x5c02080470676 0x31c0d180850f6e)) (q (w 0xb5c07540858dfa 0x104023833b039a 0x31e0d1808513d6 0x1ed44aa820f046d) (w 0x21400b89eb05ae 0x5e02080c70346 0x1f4a020c2fb0175 0x102042c9551282))) (q (q (w 0xcec0ab89f3041e 0x11c00b8299066e 0x324c24f83388083 0xaa05dc93705f6) (w 0x7419c87b1039a 0x1b8402383370536 0x11c49b8041198e 0x24dc06586fd002e)) (q (w 0x232a00bc047002e 0xb3a015c13b0a12 0x5fc3184041978e 0x1f8423787dc808f) (w 0x1e2a063c7e70fc6 0x2bc2065c78707be 0x214c62340018002 0x29c4c940eb93de)))))) (q (q (q (q (q (w 0x1fc417288d68273 0x1cd45bf89928347 0x1bfc2be41a78f8e 0x7565a388fe83a3) (w 0x1342104c0170eb5 0x3ac2f642378a12 0x7dc4bb812281d7 0x1d2a02dc05b0eb6)) (q (w 0x20ec4e5883d0216 0xd9e45287e6851b 0x39c3f8828d0fb9 0x1f9c1ef87cc851b) (w 0x5c44f875a86eb 0xf9618588ae87b7 0x1f943f3842d0fbd 0x33b21f7c7e10fba))) (q (q (w 0x45441786c5033a 0x9b20cec01d07de 0x6743ad43ef9426 0x136c3da43ff839a) (w 0x110e2388dd0885b 0x734091893311e9 0xb5c46b882f0d8a 0x1ba419b82f705ea)) (q (w 0x11a61ff87bb105e 0xf6c07583d7181d 0x11a623487bb04ea 0x534014823f02e5) (w 0x131426385990afa 0x1adc45d881f0922 0x1b1436386c90d56 0x136c242854f0a3a)))) (q (q (q (w 0x1d843b38763094a 0xa63b287690ed6 0x5ce15b81cd08d2 0x1f843f386710fbd) (w 0x2dd438b44698fc6 0x37440ed871f1752 0x67400e8469022a 0x1c72234c82f0dd2)) (q (w 0x1f943fe811503b6 0x67419a82d708d2 0x2034421419d803a 0x1f8c3f087e70a9e) (w 0x11c6252875888d3 0x11c428e84f90af9 0x11c641786dd0d8a 0x1226248801116c9))) (q (q (w 0xfac290837f13e2 0x30f438f848507e6 0x200c3fc87f10e76 0x1ab441786c508e2) (w 0x2ea4643437f8df2 0x37441bf81db0e2a 0x45441780eb0dba 0x9d400e83b908d2)) (q (w 0x1f9408a8cec86ff 0x5cc1ed819d06fe 0xbdc34f437f803a 0xdfc4bb83390676) (w 0x5ce37e875b02e6 0x5ce0b986fd065d 0x1ecc3da83150f6d 0x20bc3628315839a))))) (q (q (q (q (w 0x1edc63c8b74865f 0xcbc19a82d70f6a 0x1ef43dd882f0dd2 0x15f425287b2865f) (w 0x20bc36e87b718f2 0x1eec197837f84ea 0x704482856e865f 0x31842da822d1536)) (q (w 0x5ce0b98c01065e 0x67619d819d0eb5 0x734014801d018d 0xfdc3dd82b7045a) (w 0x8b40ce8a6f07ae 0xf6c0b9829b18be 0x31f409d8c7a8053 0x21c1388029018f))) (q (q (w 0xf6c0b9829b18be 0x55c42b40298dfa 0x47c31f417397fa 0x6741ff833702e6) (w 0x1edc69d8314833b 0xa3218ac1af1186 0x239c4a3428d901e 0x1b1414684a50dda)) (q (w 0x68c3a5428d905e 0x26bc3a641a38f1a 0x68c37684db0f1e 0x16c4426828d021e) (w 0x39c41786e90d8a 0x242a88b648347 0x27c424884dd070a 0x121437685210a7a)))) (q (q (q (w 0x1fe43f88c3d0e3e 0xee403481a31006 0x1be4356882f0d8a 0xa364e286d10666) (w 0x1fe43f88c3d1849 0x6fc551432f9006 0x7341ed820f051a 0xd0a146c02903ea)) (q (w 0x2c84248834b0cde 0x1e442428841006e 0x1fec3f987eb0e32 0xe164db86f90d5a) (w 0x4941c281a3065d 0xa34137826d00d2 0x6740fa83b901ce 0xf6c0e686f90d5a))) (q (q (w 0xa40ce867b0052 0x10c461f87e48347 0x1fdc41784db0d8a 0x7d40d188050ffa) (w 0x68e014819d039a 0x2d9211ac2490469 0x16641b183470ab2 0x2c26d895f0d9a)) (q (w 0x9b409284930f6a 0x1ba41dc84a5046a 0xb5c37c86ad105e 0xeb40928d2c851b) (w 0x83c10a8abd04da 0x166427084e3090a 0x1fcc1998791138e 0x235c14687fb18fe))))))) (q (q (q (q (q (q (w 0x1be437486d10d5a 0xa3616b882f138a 0x1be4356823507dd 0x1fe43f88c3d090a) (w 0x20fa11ac8030ffe 0x49424884a9094e 0x155453e816b0882 0x16642ce84c70aae)) (q (w 0x121437486af0d76 0x1fdc4178cf109b6 0x20043fe87ef0f2a 0xcd416b8235051a) (w 0x9c211ac3db0052 0x6740d18087037e 0x67601483db046a 0x6760ce8c4906fe))) (q (q (w 0xb5c0d1cc8b0b31 0x136c37681cd066a 0x1a4170873a837f 0xcdc1388113021e) (w 0x2c140dc82d7024a 0x1c7a11ac84d0c46 0x7340ed833b022a 0x21f43f38235051b)) (q (w 0x6fc3da42358f2e 0x1b142d8801d046a 0x2e0a11ac82f0dd2 0x2d3c18a42e1870e) (w 0x317c1078d04862b 0x1f9c2698366865f 0x6ac0538d6e86cf 0x2134197873b06ff)))) (q (q (q (w 0xd9a197c5b10bc2 0xcbc3aa8107021e 0xcec19a80e705ae 0xcbe29a8797062a) (w 0x16c42f0884d06fd 0x83c00d87de86cf 0xd9c3998c5f0226 0x1f7c1f8898a8037)) (q (w 0x42c08787330e2e 0xb5c00d874d020e 0xc5419d833501ce 0x1d6c19781bf0f1e) (w 0x1a6436286e9046a 0x67401483db105e 0x5b4582401b8f66 0x6e00d87b68053))) (q (q (w 0x20bc36e8c8b0af9 0x129400d8275033a 0x6e3dd87b70f66 0x363a0cec84b02e5) (w 0x293437f41bf823e 0x6e37e801a846b 0xb9418ac0a70585 0x2594370801a865f)) (q (w 0xd9e1498b3e8037 0x33141bfc26907a9 0x329c08e8ad51206 0xbec62d8c99170e) (w 0x6c10485b50a0e 0xa4c0164209932a 0xbec4a988550246 0xb600d8209132a))))) (q (q (q (q (w 0xbec65381bd1209 0x2e1c48181c28413 0x70e5e68c2b0532 0x36402381ef0055) (w 0x16d410481c28057 0x6c016802b05f6 0x7dc5a48c2c8057 0x27cc091404792a6)) (q (w 0x324c53881c102f2 0x11c01585b5045a 0xae00d82fb005a 0x1f7c10780a7186d) (w 0x4544c187490f16 0x5cc0ce811f0ebe 0xb63ad801d0662 0x24dc0b9832b194d))) (q (q (w 0xb6015801b005a 0xfcc03684dd16c9 0x6ac5ed89f107d6 0x1ee43a184850866) (w 0x1ed43d987bb0e52 0x21642ef87850f6e 0x1be435689c50d72 0x169c23c83cc808f)) (q (w 0x6c61587b10ad6 0xb43ad8017003a 0x1f7c4068c2481b3 0x5ce3f087e30fba) (w 0xa40b688fb1611 0x45416a819d99ca 0x1be409286ad02e6 0xcb418784410b62)))) (q (q (q (w 0x7400d80d905ae 0x11a06cc02b0eb6 0xcec18782750536 0x6c01680d90672) (w 0xac3ad80170772 0x35642e9402d8dfa 0x9b411f84df041e 0x4a4098857d0dda)) (q (w 0x2da440f8907024a 0x16c437c86fb0052 0x1f943ef880d02da 0xa63c587e10fba) (w 0x33b43ac89e31089 0xcd4165854d0886 0x11e3ad801b002e 0x260a06cc4370821))) (q (q (w 0x4540234129945a 0x734165854d0052 0xac3ad801d066a 0x8ec11140298036) (w 0xdfc2a5404780ae 0x1d6c00b80290263 0x24ba014c6fd005a 0x1e2c3ef874902da)) (q (w 0xb540ce85b082e7 0x740b981150eb6 0xc3c19686fd0eb6 0x6c015802905ae) (w 0x36404287848053 0xc3c0948173041e 0x7419b833b05ae 0x4c400d802b0eb6)))))) (q (q (q (q (q (w 0xa4016875b002e 0x1ca40748742802f 0x227c37e80168037 0xa61df848e802f) (w 0x1ff43e383df0fc1 0xb606587948057 0x3092042c1ef0675 0x259400b40cb824a)) (q (w 0xa6405d40178dc2 0xbec19c8337194e 0xc3468440bb926e 0xce429485a88263) (w 0x5ce21e830f0902 0x2382020cc7b0081 0x1fa20cec4a5127e 0x6760ce87f1044a))) (q (q (w 0x1b7439b84a5157d 0xfc440784d3102a 0x1ca20e0c0eb105e 0x1e9a0e1c7990516) (w 0x1e843d287ab08de 0x1cc423787368413 0x82414587350e76 0x3472104c4610382)) (q (w 0x36c0e086f7047e 0x204439b87270a9e 0xf9c1f684d3102a 0x5c3ad820907e2) (w 0x136c37f422388c2 0xf9c26988150e66 0x1ba42bc857707e2 0x20bc0e082090d8a)))) (q (q (q (w 0x12411141c188c2 0x70600b81c11802 0x702104c3f10e51 0x11bc3de41c1940e) (w 0x88e3db87b90f66 0x1472112ca6f0f35 0xdec2bc82891842 0x36c433866b047e)) (q (w 0xf7c1eb822503b2 0x194c3ad83ed07ce 0x19a211dc82f0d8a 0x12c427289c7143a) (w 0x148428f8c47187a 0xf5c112432b83b2 0x119c195422587be 0xfb41f3823b08ca))) (q (q (w 0x89441786c50eb6 0x29bc0154225802e 0x70423082250057 0x742112c22307ae) (w 0x1e8c252854f09b6 0x7463d087ab0f4e 0x1ac43f68c970dd9 0xf9c2b9854f09f2)) (q (w 0x136c37b423b87da 0x29bc3e187c5094a 0xf7c1eb8b230476 0x8ee41786c50ca6) (w 0x74411d8a6f06e9 0xf5c00b84611802 0x1ba436e86c507ce 0x3ec0e8423b905e))))) (q (q (q (q (w 0x1ba436e86c507ce 0x5c11d8c01105e 0x88c1eb82250056 0xae50381c108c2) (w 0x16aa0e0c0170f31 0xb5c0e8cbcb09b2 0x1bcc362854d0836 0x76441788451336)) (q (w 0x1cc414588ec8447 0x704015875b0446 0x82600b80490412 0x241c41589391795) (w 0x195432b841b103e 0x88e16b83271112 0x1b142a6841b03a1 0x1d6c41788451336))) (q (q (w 0x1d6c0ec87b30446 0x1eb2015c1c10056 0xf7c1048bf7010e 0x1edc0e080fb0056) (w 0x70628381808057 0xaa0e8c3cf0f59 0x10ec20a402b913e 0x88e07d87a08413)) (q (w 0x1eea112c0fb0f31 0xb6c2ec402b8056 0xcae4b2802a8477 0x782198c39d1af1) (w 0x7cc65641e18512 0xe16145896a86ff 0x9ba1e7c13b0389 0x140c1bf43db852a)))) (q (q (q (w 0x20bc329893c86ff 0xfbe12689b287d7 0x1b821d0c3a10815 0x43c0b943f3888e) (w 0x1ef453487b482e7 0x2fa1ffc5af0f6e 0x286c205c4110872 0x23bc4ca8b4b088e)) (q (w 0x10c622887ae882b 0x10dc4cb4415882a 0x15ea221c4311696 0x111c377881f13c6) (w 0x265a228c4a50b5e 0x153c22883ff0836 0x25c21ffc7b70f7a 0x1ecc1ff87bb07ea))) (q (q (w 0x23bc20a8b4b0f72 0x13ea1ffc4310886 0x133c0cf8411086e 0x2d2c223850709ae) (w 0xfcc51f843107fe 0x111c04483d487e7 0xf345a583f707e6 0xfd41e643f3888e)) (q (w 0xfce1f988ee87ff 0x20ba177c2ef12bd 0x16dc3ff441587e6 0x16e43fe44318b7e) (w 0x2d420444438b6e 0x111e40b868907e6 0x1cba228c3f310b1 0x1e720fec1fd19be)))))))) (q (q (q (q (q (q (q (w 0xfcc518446781f6 0x11be1f9899a88d3 0x1e62238c6870651 0x8045db448d81e6) (w 0x12c61f98920895f 0x2792233c4670f9d 0x10c440244b78976 0x13261f98a048863)) (q (w 0x2eda268c3f31a99 0xaac04244dd83de 0xfcc45380e4810b 0x13e60ec832289c7) (w 0x13ee3d885c10f75 0x5b417485c10fbd 0x138a289c2b70eb6 0x81c0fe452980de))) (q (q (w 0x217c3d2452b81ce 0x155e1f986f28aa3 0x1c1a218c4430861 0x2c0a221c715025e) (w 0x156616982d10456 0x1df22b1c2250f61 0x1f9a2b7c7eb025e 0x1be206bc67901ae)) (q (w 0xfcc0af457387e6 0x15de07d87e482bf 0x522d0c3f31339 0x1b7a2d5c5b3038e) (w 0xfcc07245af87e6 0x11ae1f9846a81cb 0x101a204c3f30811 0xfcc236440787e6)))) (q (q (q (w 0xf1e1f983c688db 0xf121e4c3f30791 0xfcc20643c587e6 0x17b61f98866881b) (w 0x26ba300c3f31331 0xfcc42d460d87e6 0x18c61f989d68c27 0x1bda31cc3f31069)) (q (w 0xfcc2d8463f87e6 0x192e1f989c48b63 0x2752326c3f30df5 0xfcc4db465587e6) (w 0x3e1f9800e8caf 0x295a337c3f31075 0xfcc540467187e6 0x19ee1f986cc8cf3))) (q (q (w 0x2af2341c3f31081 0xfcc44d468787e6 0x1a5e1f988448d13 0x271a355c3f31399) (w 0xfcc44946b787e6 0x1b261f98a0a8d8f 0x3362365c3f31599 0xfcc67846cd87e6)) (q (w 0x1b7e1f98d2a8d9f 0x842377c3f312a9 0xfcc6a5421187e6 0x1bde1f98b688de7) (w 0xbaa37cc3f317a1 0xfcc58442eb87e6 0x30e1f980c28df7 0x13204dc3f30135))))) (q (q (q (q (w 0xfcc013404d87e6 0x36e1f980da804f 0x229237fc3f31a89 0xfcc00e470b87e6) (w 0x3ae1f980ea803b 0x256a219c3f30865 0xfcc2b6471b87e6 0x6ae1f981aa8adb)) (q (w 0x27ba395c3f31701 0xfcc4e5474b87e6 0x5e1f980168eb3 0xcaa3aec3f31965) (w 0xfcc015432b87e6 0x1d861f98afc8057 0xfaa3b1c3f31391 0x12ec58643eb87e6))) (q (q (w 0x1d9634283c687e7 0x2a7a05fc0bf0831 0x235420447679296 0x205c66d47698bf6) (w 0xa9c55c476b81ca 0x2c0a3e1cbcd05f6 0x2f345e987c3054e 0x1f1622b84828f87)) (q (w 0x1f2614b8bf50b15 0x147a1b9c50b06e5 0x1a64362846d06d2 0x17432f47ed86f6) (w 0x5340dc480f875a 0xed4029865e9023 0x18460aa8610876b 0x39240fc8111a31)))) (q (q (q (w 0x14e035809100a6 0xf4e00a83f907a5 0x5a411c84d0b61 0x1054374482d94b2) (w 0x228241ac59d105f 0x16c420a865b0dd2 0x194a41dc5bd05be 0x2106191883d882a)) (q (w 0x1952421c5091299 0x170c1f5484582da 0x214e2e2809a87d7 0x1e7242cc5b31959) (w 0x504250485b9602 0x9e013879e90bf 0x168223dc47b06dd 0x13c1324867873a))) (q (q (w 0x1632027c5b30bb6 0x7cc0ae801507fa 0x21c62d984bb0a5e 0x1032444c6850785) (w 0x93c2d3488b873a 0x159c6b9858a9127 0x14bc23a8ac49137 0x11d62d984bb0a5a)) (q (w 0x1eda296c4590199 0x332450c7990b8e 0x48a066c8a1071a 0x17dc45048a58336) (w 0x48a066c52d019a 0x2ae2296c2b10552 0x86c3c848a19726 0x6540c782c4914f)))))) (q (q (q (q (q (w 0x22be10d88ce831f 0x11fa459cc010eb5 0x992461c43d021a 0xf343d648cb8436) (w 0x14fc5308408919f 0x2a2a46ac20f0142 0x2c9466b48d7882a 0x21c409184c90836)) (q (w 0xde422f845d1136 0x14041bb838d0f62 0x15341ce86869137 0x117441987ad0f5e) (w 0x1ee4242837708be 0x13c429287b511b6 0x140406687b31136 0xe361c8838d10ca))) (q (q (w 0x1dae2b6876b0f11 0xe361b784ff0719 0x247a419c83d0649 0x1b4c2b9483d83da) (w 0x105436248658a7a 0x123a46dc5211137 0x5ec04b48e1867e 0x16cc46081c8812f)) (q (w 0x239e07989929183 0x196c426832510ee 0x1a141e4487781e6 0x23b6417859891d3) (w 0x192a477c1d911ad 0xa6464048f596ce 0x23dc020833491ef 0x16cc480404198fa)))) (q (q (q (w 0x241617a80409207 0x14c2028c2f900a1 0x3162485c3910a02 0x1084235491f966e) (w 0xaae15589d09243 0x2f8a127c24f1625 0xa9c1ac492f82f2 0x24e600a83fc86b3)) (q (w 0x23b249ec6bb0c99 0x152a476c4db0b72 0x2a432b493f8456 0x251e1c3846c9283) (w 0x2282477c5c711dd 0x25360cc81a51756 0x362a4aac17f1949 0x251c387495b8242))) (q (q (w 0x25b66b98b8692c3 0x211a09ec5030279 0x96c24a4847882a 0x25c6142863884b7) (w 0x60a4bdc6ad0ae5 0x13c66b98b9309e2 0x12424c0cc0718b1 0x273c5a9497b92f6)) (q (w 0xa94466498b8a06 0xeac011865e931f 0xbac33c8a0300b2 0x195c22880070d1a) (w 0x1324237834f014e 0x1c0b58926869f 0x190c32b82c50042 0xf7433443ab8c96))))) (q (q (q (q (w 0x2c043ba465f87b2 0x265e0ae849e8cf3 0x1e024ccc339066e 0x22e4580499b808a) (w 0x114245cc3e1104e 0x90c49347658eca 0x2440a880030322 0xe049832900a6)) (q (w 0x1aaa029c2df1069 0x261c06642438a9e 0x135627984d4906b 0x1a1a279c84b0669) (w 0xc92493c39d090a 0x33432540038006 0x132e49e84ca930f 0x24f61e18067078d))) (q (q (w 0x26763ca82810f05 0x1e424cfc38f18e1 0x1e7a4d4c7d5016a 0xda427549ab8092) (w 0x26c64f085b0935f 0x33446e859f11bd 0x26de10d86549367 0x2e624dcc1d90371)) (q (w 0xa1438e49bd899a 0x19419d49bf8e02 0xcba032c29d15d2 0x16e4228432f9122) (w 0x4e0a880129123 0x28820a8c2931209 0x31f40f4817905ee 0x5b437b49058b66)))) (q (q (q (w 0xb0c16c85d29383 0x18224e2c0e31a7e 0x271432b86130432 0x3342d885e112f2) (w 0x64c4d746098632 0x97c15c832492f3 0xc64066814b029e 0x27160378762935f)) (q (w 0x271e21e81090901 0x22a4e4c4590029 0x21924e5c3f51a4e 0x327c49c49cd890a) (w 0x1b444c349398796 0x1eb41ce88e50a7e 0x115422b87af0116 0x1143db49cf8f72))) (q (q (w 0x5422f808a93a3 0x24e42c5854d139e 0x24e61168269041e 0x15cc0b086d31955) (w 0x1ed4066849f090a 0x25540e588c10392 0x16cc25087b31272 0x9ac1348227041e)) (q (w 0x1ed224fc22d0f72 0x16d428585071222 0x1ee4107854d0a7a 0x1ec2488c49f045a) (w 0xf5c4e5836f1ab6 0x114444389110b16 0x9a613480cd0f32 0x244647283ff0115))))))) (q (q (q (q (q (q (w 0x16ec2e289d10f79 0x244648887b1003a 0x24444c386d104d1 0x127c44f849f0eb6) (w 0x127e00e894484d3 0x1c0438988530e31 0x7f401c8dbf1a1a 0x45c06785a89273)) (q (w 0x293c5e68a51068a 0x26aa4e5c303008a 0x126024872f01e6 0x1c02079c8fd0fb9) (w 0x7644b148fd87c2 0x273e61f875a9357 0x1f4a42dc85b0f35 0x1f824e8c7d716ee))) (q (q (w 0xe744e8409f813e 0x171400e453f8a7e 0x274e1508cb493a3 0x274c1388caf1ad9) (w 0x89c11681230542 0x743d849d384d2 0x24141b8875b01ae 0x1d6c648893886e3)) (q (w 0x241400a8b6d15aa 0x1f8c30087e69273 0x545f9801d0fca 0x24e413a875b11ba) (w 0xdc6482822d06e2 0x15f4263855302dd 0x1aec036806b10e6 0x193432b86c50dba)))) (q (q (q (w 0x1f7c079880d082a 0x1f943f1872f0fc2 0x39c61d875b003a 0x26cc26c80bb0142) (w 0xa744b68b950fea 0x4742d9827504ce 0x167c482801505ee 0x272c5c340bb845a)) (q (w 0x2ec56a81a51922 0xbdc08e8227045a 0xdc205dc905002a 0x1d6a05dc0bb08be) (w 0x324413488df093e 0xa644a9833507d2 0x89c17d812311ee 0x32444a243718176))) (q (q (w 0xcd41b888dd003a 0x1fd4020875a8feb 0x7422e871a8083 0x48c0f783ce8e37) (w 0x1d6a1e7c2270b66 0xb2417c83cf0e36 0x2ec116804105ae 0x8da020c37111ba)) (q (w 0x1a7c020423782fe 0xdc44e980bb044e 0x54461940418176 0x316c27f8a928177) (w 0x2ec2d98123028a 0x27941e583fc82a3 0x54137815102b6 0x1044c488c70176))))) (q (q (q (q (w 0x27443ad4151853a 0x114113c7b70f62 0x262446380bb02a2 0x720a8c041053a) (w 0x1d6c164c7bb0b82 0x2ec0a883718f62 0x106020826d118e 0xa6414989050245)) (q (w 0x1060a8804106e2 0x1f1a0a8c54f108d 0xf7c34c845f12c2 0x23340fa846f082a) (w 0x24dc6b98c2901ce 0xdc62d4841b0b82 0x2bea1e7cbf90245 0x504460469f8b66))) (q (q (w 0x16be2e085ae8e37 0x14ac1e782750a9a 0xf3c14d869f17e6 0x16942d4841b06e2) (w 0x240c091437191ee 0x14ae1868309079f 0x226c376437186e2 0x16cc25087b30f6e)) (q (w 0xa4c46684d90b82 0x30a40e683710a56 0x6ec2d98c9c8d3f 0xa4c614869f119a) (w 0xdc429588f70246 0x14ac0f48b468a57 0xdc63dd85b306e2 0x17ca295c06901c9)))) (q (q (q (w 0x39c14d833b03ea 0xf9409140998132 0x39c2f9cbf106ce 0x1d6a04cc75b0132) (w 0xd3c3a245f38be6 0x8a437287508d3f 0x14ac13746e5841e 0xe7442685e10dca)) (q (w 0xf7c235888f0d4a 0x14ae05a82930d3e 0x1a4401822907b5 0x1f344478449073a) (w 0x2d429583750eaa 0x1eec46e8b3d08be 0x117c5f4444986e2 0x1eec46e846f0a57))) (q (q (w 0x2641e7844906e2 0x1c43e644498eb6 0x2d4170869d08be 0xcd439d84d311b2) (w 0x17cc1838b3d0216 0x100422484211212 0x237404c83cf0526 0x1e42224c75b06e2)) (q (w 0xa4c18388cd1122 0x10842358887079e 0x26446e84490f2e 0x17ce020875b06e2) (w 0x8a413780690ed5 0x12d234ec2930082 0x296c34e8793073a 0xf3c20085f30e7e)))))) (q (q (q (q (q (w 0x1a6444686a5109a 0x11243cb842108d6 0x1d6c1b8809911ba 0x117c01640998082) (w 0x26602084490132 0xf3e0f485b317f5 0x484460826710dd 0x1cdc227873284cf)) (q (w 0xfc440a86e90842 0x23fc075841509a6 0x5ec13a829b04ce 0x71c19a8141033e) (w 0x23742d9894b1182 0x7a409083710f76 0x1c6a04cc75b0132 0x16cc3b344498242))) (q (q (w 0x754460444f83d2 0x67c47f80ea83ab 0x146446081c704ce 0x11241e782750536) (w 0xdc43dd809911ba 0x4840d785b3089e 0x169c3f340eb83d2 0x2034295874a84cf)) (q (w 0x9d414d871b0fca 0x48446f87e1079e 0x752075c44f01d6 0x3ac0f481210b66) (w 0x67419940eb889e 0x19342b989070da6 0x7340fa81bb188a 0x30ac1b887bb11be)))) (q (q (q (w 0x93412482291872 0x9bc5aa820f076e 0x1ec407585b304e2 0xe1c6dd419d8526) (w 0x1f520eac4a50a42 0x193448381d508ba 0x75422e87d083ab 0x6bc3dd809911be)) (q (w 0x7d40fb81cd0f62 0x302c58a86ce83ab 0xa6e06b83a9013e 0x223459e8a5b0e7d) (w 0x1bc445c86990e4a 0x1c243c3839d070e 0x1e443c987970f12 0x2e7c59e829a8667))) (q (q (w 0xa6e06b84c90cde 0xb8438886f90e1d 0xa6e06b829b070e 0xdc61ce8421088d) (w 0x23643ea87fb0f8e 0x35c0e683330536 0x1ec40d7804113ee 0x7d40fb80690526)) (q (w 0x117422f80e7033a 0x2540cb429b83aa 0xa6c1b585670796 0xa6e0ce829303aa) (w 0x1d1a199c45d0ad9 0x17e434c872b08ba 0x195a199c3df0666 0xccc6dc43cf9252))))) (q (q (q (q (w 0x1d6439f4333879e 0x39c1998797005a 0x1043dd809911ba 0xcd418387b1035e) (w 0x674034829b1852 0x2541fe43338526 0x9540ce8333142e 0xcce149829b066a)) (q (w 0x1f6c3eb85190eb9 0x285c3dd809911ba 0xf2c04385490c76 0x95419983b908b6) (w 0x30a419a82d7060e 0xa4c3d881af0536 0x16cc42f80e7033a 0x23ac5e181d48133))) (q (q (w 0xcec19b8d8d04aa 0x6bc149809900b6 0x3ac091405b81d6 0x16e2d9890100b6) (w 0x26602d80150115 0x9c40ad83fd13c9 0x48c02d80150132 0x1f7a04cc45f053a)) (q (w 0x1c467e40eb8dde 0x7e419d419d902e 0x177c0ce80e703fa 0x1cbc05a82c30c92) (w 0xa7400a845d0f9e 0x756020805b0f16 0x1d6c16b89e7153d 0x1f7a12ac05b0132)))) (q (q (q (w 0x17ec32186f50622 0x6a4053860d0fce 0xcd43a480e7061a 0x25140fc86950676) (w 0x16c020878b0eb6 0x754107826f00d2 0x75614e809904aa 0xcd418581a90191)) (q (w 0x7441a801503f6 0xa7402d875b03aa 0x7e46e840c98132 0x32406b830d153e) (w 0x1d6c0ea801d13a2 0x1e2a04cc09900b6 0x1b22064c01d01d6 0x3ae034826f041e))) (q (q (w 0x1ec20cec8230339 0x16c3ad80990592 0x1d6c375801c8133 0x30a40228205128a) (w 0x81461541d58eb6 0xe4162871f05ae 0x3d44c985fb0c86 0x1cec3e6845310fa)) (q (w 0x1ec400e85bb0f2e 0x543ad845f03aa 0x179c020809900b6 0x1e2a0eac04100b6) (w 0x95617485130b82 0x10fa0eac45d03a9 0x169c3af819708b6 0x35c1848567124a))))))))) (q (q (q (q (q (q (q (q (w 0xa4c02d801511be 0x1be214dc1d50132 0xd4430842c98842 0x56448e812285d3) (w 0xa8c1fd858c8623 0x4540fa833a8667 0xf3e27f87b68797 0x10fe1a3834b0a35)) (q (w 0x31640bc8cd10669 0xbec0324449838e 0x16c2da406595d2 0x1b1a227c50f187e) (w 0x1dfc45b8c3b1822 0x7d40f7895b0e0e 0x1ddc0e488c1039a 0x9c4063826e896b))) (q (q (w 0x18b423d8a28818f 0x19608e80650dc2 0x1e2c3a480a70cad 0x39c08a810b08f7) (w 0x23c08a847a89a7 0x1f7a047c33b01ce 0x1e2c3f088071382 0x20b40478ca10eb6)) (q (w 0x142c4e1898302b6 0x7400b829d0a0e 0x9ac09280690eb6 0x24cc2e8833a811f) (w 0x23e04785b484d7 0xcec22081a11229 0x262414e893315d2 0x5c034801d09a6)))) (q (q (q (w 0x134e2b082ca88f7 0x39c6ea832f0c19 0x43c107806919c6 0x134c24f832f9bae) (w 0x2a7c4258bfd0dfa 0x11ec00b8989053a 0xcba24fc75b011e 0x1bf4064801716f2)) (q (w 0xa7424f82d70882 0x11ec00b8989041e 0x1eda197c75b011e 0x10b64178599085a) (w 0x10b43cb86ef0ff1 0x1bf42c48ccf0a9a 0x294416b844102c2 0x11ec1978ae90676))) (q (q (w 0xa740478989041e 0x6e2047c75b002e 0xb04323861f051a 0x6e643e87970ffe) (w 0x1c6438b84db0345 0xb0432086e90072 0xb0a0d1c8610172 0x186c3218d69199a)) (q (w 0x68c671828d99ce 0x17420d1c115021e 0x6e40d1833b02ae 0x68e107812505ae) (w 0x1f320dcc9a5002d 0xa34172873b0272 0x339c31085df1baa 0x39c08a810f19c6))))) (q (q (q (q (w 0x239454f8ae9039a 0x68c3708d6c85cb 0x4943ad82e50492 0xa74137820f04e2) (w 0x68e04781b9002e 0x1f1c38781db0519 0x19242ef860483b7 0xa3405c88fb057e)) (q (w 0x2ba205cc0f103b6 0x1932078c10f061e 0x2a7c0e68ce70c3e 0x4943ad80b905ae) (w 0x6e4472826f041e 0x3c414e808f04e2 0x48a078c0170346 0x4544998131126e))) (q (q (w 0xcec0ab8a508373 0x6e40788ce283b7 0x3c637e875b0346 0xcec49982490ba1) (w 0x27a20d1c29d15d2 0x1bf406441b982ae 0x9c40dc833505ae 0xa74047826f041e)) (q (w 0x3263ad80f1002e 0x32412686e11785 0xa74047826f04e2 0x740788945002e) (w 0x2ba2047c44f0eb6 0x2f7a064c93704d6 0x45419d81290a16 0x322078c29d0796)))) (q (q (q (w 0x18c12b40c9853a 0x27a20dcc5670612 0x24443ad426b83fe 0xcd418681230276) (w 0x32408881b904d6 0x9bc07880d70ebe 0x326047829d1312 0x3c63db85bf0f75)) (q (w 0x2ad425e89f512b5 0x68c08a80d70492 0x6e604780f10192 0x9ae18681f9153d) (w 0x35c13581b90245 0x3c406481a3022a 0x2ddc3fd41b9811e 0x218c5e188390a9a))) (q (q (w 0x6ac0348271182a 0x19142ef86d3034e 0x1bf416187f30c92 0x1e4439a874f16fe) (w 0x444073820f04b2 0x68c08a80d70216 0x7fc19a82d70192 0x23c078829d0372)) (q (w 0x1f8c079853c834f 0x30545e188390a9a 0x6ac3e0806904e2 0x19142ef86d31326) (w 0x1bf405382c30c92 0x17143c587490e5e 0x7fc19a82d7034e 0x45408580d70372)))))) (q (q (q (q (q (w 0x83c0d180e70222 0x23c078829d0192 0xfd405c8ce28193 0x44c4a240b9822e) (w 0x83c092875b0172 0x141c13881db04de 0x279416b830f0b6a 0x4ec0ab815b066a)) (q (w 0x171414c80c904e2 0x328408b40b9811e 0x27941878095812a 0x55c0ad81db066a) (w 0x2e414c80c90276 0x68e5bc8bfc8173 0x2e614c811f0172 0x68e14c811f0345))) (q (q (w 0x9bc10789131ad1 0x15343fd8485012a 0x20e44f282d7061e 0x1d6c0ed83351786) (w 0x55c09f815b10c6 0x1bf43f981a30276 0x32412c80b90f22 0x16e43de40958532)) (q (w 0x23c04a80b98f6e 0x4ee44f8d9c812b 0x1c620abc5bf0e3a 0x23c04a81570276) (w 0x37443ad40958192 0x16fc6ce871c8277 0x111a09dc44f0276 0x4ec047415780e2)))) (q (q (q (w 0x1dcc42b413b8192 0xa7449285b50a16 0x25609d80950192 0x252064c5670c49) (w 0x1edc2dc87bd113e 0x5a047c965011e 0x3ac32b409591ba 0x23c22c81d481d7)) (q (w 0xd9c08584f28277 0x6720adc293060e 0x1f3c0ad874901d2 0x743c5872f08ba) (w 0xa6c04c875b002a 0x23c09d845900b6 0x1534079886480b7 0x4a416587e3041e))) (q (q (w 0x2a7c370850718ee 0xbec00b801d053a 0x1d6c02d80410b6a 0x17143db401d889e) (w 0x7600e808f8f62 0x274c04cc0bb04d9 0x25414e822718fa 0x7602d8041003a)) (q (w 0x31f406382690131 0x3c400b4095853a 0x116402d8095002f 0x16fc6e84095803a) (w 0x116400b409999da 0x234c00e4017803a 0x31e13482708177 0xdb2094c29d1312))))) (q (q (q (q (w 0x4ee14e8d6d092e 0xfa45e681a500c9 0x25422c82690276 0x4a405d801d053a) (w 0x2f12032c05b002e 0x142c62d889505f6 0x2ec03288c70dfa 0x7414e809508b2)) (q (w 0x19602d80170252 0x231c1378ca11191 0xa740948065045a 0x259402d801d002e) (w 0x5c22c8040802f 0x206c473401780b6 0x10607e88d6803b 0x260c151808b12e9))) (q (q (w 0x1e9a02dc11d0a16 0x3343d187a1139a 0x22e0f9813c80cb 0x20aa04ac121172d) (w 0x301c2c640bb87be 0xf7c23541298562 0x31e063826c8277 0xe3209ec29b0199)) (q (w 0x3a409c415b808a 0x4e62de8ab081d3 0x3320cec5c719ed 0x17144a341a399a2) (w 0x6ae2dd8920834f 0xcaa013c13d004d 0x17143f6413d8b82 0x7562e181e08373)))) (q (q (q (w 0x13c20edcbc1046d 0x6844a641e18242 0x26e07a809a83e7 0x24f2113c47510e1) (w 0x17243b0422d8772 0x9ae2e484b0846f 0xc9a136c4b50ef9 0x10c2146c319019a)) (q (w 0x15c409e41a38346 0xa4e2df8432827b 0x14a121c5b70485 0x3d442940538b7a) (w 0x21e04383d28533 0x16ba14dc4a50bc5 0x36f4679429d87be 0xc9e1718b4c85cb))) (q (q (w 0xcae38e85bf0e31 0x1f743f180f312f5 0x1b4429f88f2865f 0xf84351436791ea) (w 0xea4210872c86db 0xee4413846d07c2 0xea61f78122871b 0x184a0d5c9350355)) (q (w 0x1cbc3f2828500de 0xf4e14086128797 0x1e521e5c3cb0eed 0xf921f4c7250516) (w 0x27143c54107820e 0xf963e787770e5e 0x24aa216c1c90029 0x70c3dd44318b66))))))) (q (q (q (q (q (q (w 0x11062bb87a88867 0x1ff2223c99d0ed9 0x113e3be87a50502 0x10b21a7c423069d) (w 0x6a44fd442d8b66 0xa0409c41a99a86 0x8ac17a886c88db 0x11ee2b28bd888eb)) (q (w 0x200a24bc3b9119d 0xb1416382df0436 0x12c60408778893f 0x185a25ac4a31b05) (w 0xb0c16080250316 0x2d0c23986e089e3 0x1eb422b88ce88e7 0x5c4588c1e88af))) (q (q (w 0x120c1bc88db019a 0x13fc3db847308b2 0x12f2239c4a3039a 0x11ce08e847302b6) (w 0x6840d28bab0f71 0x86c48c8b6289e7 0x1c843a3873d00ea 0x1dc431787288a0f)) (q (w 0x161c2a685070f5e 0x10f420d8275055e 0x5c2398b43086e 0x141e27984730b1a) (w 0x7342c682751081 0x3343cc82dd08e6 0xe7410d88f48a27 0x10f428987470e7a)))) (q (q (q (w 0x161c2a68b43086e 0x55a289c0cd08e6 0x1d1c1ce87210036 0x2d0c21b843d0836) (w 0x55e23985130666 0x2ae20d80ab10cd 0x2ac39680410f39 0xccc2c6827502ae)) (q (w 0x73428380cd0a26 0x2d0c21b84f308e6 0x1e74066801c8083 0x1e7416980fd0142) (w 0x6640e687890e5a 0xccc0d08b43086e 0x11cc2c68275002e 0x367c48d8782803b))) (q (q (w 0x1a2c32d86d30652 0x6c05484090d1e 0x6640e6801d073a 0x161c2a6843d0836) (w 0x33419981a11686 0x11cc2c68275002e 0xb3c1ce88d48037 0x6c39f874705a6)) (q (w 0x10dc21e841b0332 0x2d0c23985870a9a 0x25439f401b8342 0x3b42388408803b) (w 0x66404a40ab8152 0x3f60d081a51756 0xb52055c41b0155 0x1e0c0abc1f903d2))))) (q (q (q (q (w 0xe7407e81cd0156 0x10f40d28bab003a 0x6c0d081991686 0x740ab80cc803b) (w 0x11cc5cd801b01fa 0x7404a8788803b 0x66427980410036 0x10dc0d081a51756)) (q (w 0x115a00dc7ad1686 0x6e00d801d8772 0x1e2405480b50e7d 0x3064091404181aa) (w 0x3f63b480e48157 0x55e3a180ed0f31 0x254216ac16d0df5 0x17ec3218cbd141e))) (q (q (w 0x1e72199c5fd0bb6 0x1dd222bc72d04fe 0x146c3db41ad835a 0x1cb2238c4d906f2) (w 0x1efc3ce87d9070a 0x2041e94385819a 0x26542a58771041e 0x3343d687990f76)) (q (w 0xc940ce844e87a7 0xe743d74473819a 0x3343d687b911ea 0x15344d28017041e) (w 0x67c16782690b46 0x104422c83030b52 0xcc43f5426988b2 0x1f1c3fd87d50fe6)))) (q (q (q (w 0x168c134856a89e7 0xc0c29942698242 0x9a421e8437033e 0x1ee449387b28a0f) (w 0x11dc3d788cf0f6a 0x9d45f0858c88ef 0x16d424180e70cd6 0x30fc3ad865b08b2)) (q (w 0x16140a280c68907 0x120c2794513823a 0x15cc10786d300ca 0x47424b805b0b62) (w 0x10dc2a684770b6a 0x144c00b80cd04d2 0x141c5c385a5187e 0x116437083030242))) (q (q (w 0x23d202dc4590dfa 0x1eb41ce886714be 0x144c3d783cd0f72 0x2b4c4f6854d1862) (w 0x106c21b805b10aa 0x5c066845904d2 0x10f44d1405b8606 0x2b3c0cf85a900cb)) (q (w 0x16e181805b1926 0x1d02134c489091d 0xa14145873d002e 0x11de12888928607) (w 0x1c82241ccc11539 0x8ac4cc43038606 0x2eba244c2d105a6 0x35742e94497854e)))))) (q (q (q (q (q (w 0x141e13b827d164e 0x1312289c07b19f1 0x12421aec35d06ca 0x1aaa262c155029a) (w 0x12143c645198b76 0x2eb43bd452b8f1e 0x14fe287875a8a67 0x1dda2a4c3df0cdd)) (q (w 0x5b4427456b9376 0xd4e1a983b48adb 0x1c321dac2f51665 0x10322bbc79901ee) (w 0x192a2c4c39d016a 0x19bc627436786ce 0x26c38945b788a2 0x16f638787110e02))) (q (q (w 0x20043ec8c850e71 0xf8408145bf8f96 0x1f8426887e68b87 0x1a141e245c78f16) (w 0x1cec03887628b93 0x16ec2e645d18fb6 0x16622e6c0cd0b82 0x8d22f3c3230a2a)) (q (w 0x8d614382890af2 0x31122bcc3d716f5 0x25cc3a445f383b6 0x2bac2c646058b76) (w 0x13443cc46118976 0x217a30dc7bd0f6e 0x8a42a546218a1a 0x18960cf88748453)))) (q (q (q (w 0x18b662c898f0245 0x314c4c58503180e 0x18ee48f83388c5f 0x332a317c5910c5d) (w 0x190605080e5182a 0x1ca43b8806f04c5 0x17f42ed81c9024a 0x243425f82750c82)) (q (w 0xedc508850302c6 0x58c00b862f056a 0x16444c582f9119a 0x6ae1f881aa876f) (w 0x39c31783b7022d 0x23340bc8cd0876f 0xedc6048c59038e 0x48a1dbc5910a06))) (q (q (w 0xcec4bb8a5302c6 0x6ac0a8873687e3 0x1d4c037894082a3 0x1ec40a887390efe) (w 0x334409188dd08ea 0x14407384a3002e 0xfc413a83b70222 0x1644200898b02c6)) (q (w 0x1440bc8b5280a3 0x1444c088cc80a3 0x14628185911316 0x1ddc39785e30fc9) (w 0x39401b821882a3 0x145c6918688806f 0x14242f942198a2a 0x115400a43b782fe))))) (q (q (q (q (w 0x10066aa899887e3 0x28e2281c81d0cad 0x9e408d451785ae 0x195c02c840c84f3) (w 0x166228868d015e 0x1421b2c36509d9 0x5fc4d6405183ee 0x17ce22c8c0089db)) (q (w 0x1bca317c2471169 0x90441941018202 0x19065728a1d11da 0x343c33383e708dd) (w 0x7741c1837d0236 0x10543298b2303aa 0x20cc15d861286fb 0xe0e18c80cd0cae))) (q (q (w 0x198c10b839b0a81 0x255c35e86bf0b96 0x64c0a9851509de 0x1bdc1a580230016) (w 0x1b4432686af184a 0x121426583610c96 0xd2e2a788ec842f 0x14821b0c43d08fd)) (q (w 0x23121cdc57d0642 0x842277c41d083e 0x152c3dc421182da 0x1ce402287348a97) (w 0x184a322c5c10b8a 0x191439d464784ea 0x326c5dc46458b76 0xb3453881228c93)))) (q (q (q (w 0x71c0e4831102b2 0x143c17d8335125e 0xed42b28bb0859b 0x7dc0f781e90246) (w 0x2ee20f4c2fb059a 0xb360fb82fb12aa 0x237c228882104d9 0x6ec050837708b2)) (q (w 0x26b42b382d1037a 0x39c166824d09da 0x7dc0f781231766 0x6f600b87ad05f6) (w 0xcc08b8c550031 0x48c48e8477019e 0xcd44418339173a 0x5fc324896d05f6))) (q (q (w 0xcd400b87c31142 0x30fc17d81e9037a 0x640bc80948033 0x251200cc01703d2) (w 0x1d6c6e8875b0b8a 0x1df42e287768067 0x6643548334837b 0x7a600b82fb012a)) (q (w 0x15ba136c6450e5d 0x17142718125093a 0x126c5b742cd802e 0x6f416684e3024a) (w 0x1d6c00b8ccb0cae 0x642cf81e90142 0x21ec2c1899901ce 0x4840cf8b87055e)))))))) (q (q (q (q (q (q (w 0x2540cc833504ea 0x1aa20dec2fb002e 0xcd40de810f1346 0x67c4cc81991452) (w 0x48417d8017012a 0x6642b08c26812b 0x6f617d801710f6 0x261422c81730181)) (q (w 0x25f20f4c095037a 0x5c19b833903e6 0x309a0f9c12105f6 0x5c5148d43068a) (w 0x7a2166c11d05f6 0x454166843709aa 0x25400c81bd03e6 0x1224032889c83d3))) (q (q (w 0x19604a82fb0226 0x7a4022890d16d9 0x1dfa032c01700ca 0x7a62b5829d1376) (w 0xed638e80f90fc9 0x1c1c2bf88311025 0xed44a280f907be 0x1694107854d03d2)) (q (w 0x28420d82cf11be 0x266413a82af034a 0x294c244820b113a 0xbec3d683370672) (w 0x1d6c03280950242 0x1d5a07cc019002e 0x1eb46af81e99376 0x4440738019012a)))) (q (q (q (w 0x82e00b827501f2 0x28a420d829d1289 0x82c0508a87033e 0x643ad80650f5a) (w 0x9d407c811101ce 0x261405081e88417 0x15342a3887b041e 0x5c04a87ad0416)) (q (w 0x3e408880e70032 0x1d6c1578ced04ea 0x7a607c81110032 0x237c38e80dd0fc9) (w 0x37409d894481bb 0x374c46f85f90d32 0x28420d875b002e 0x6944c28a291756))) (q (q (w 0x7a45e680310332 0x1eb407c80e70222 0x19404a801905f6 0x1ddc318872e81bb) (w 0x11bc3f240f988de 0x33c08b40f981f2 0x2f3401881f9059a 0x26140f980650032)) (q (w 0xc604a80dd037a 0x4740908b790569 0x5c04a80dd0062 0x2514019846e8063) (w 0x1142c683d708f2 0x57400c875b0836 0x48c5e981ff02c2 0x2ae44cc80e70062))))) (q (q (q (q (w 0xce17d8b79002e 0x4540cb40658ace 0x91c5e68337068a 0x335400c8033023e) (w 0xce02282fb00ca 0x45a04ac2a704ad 0x5840ff858f08f2 0x2540918bd302ba)) (q (w 0xb3c20080cf00c6 0xbec032803305a2 0xa6438c40338062 0x18e67480390e02) (w 0x1d6c03188d31289 0x116408b4063808a 0x13340318411017a 0x643d682d1112a))) (q (q (w 0x5c55c89991452 0x2f4c0ff82fb16f2 0xc40198ab70246 0x2de40198959158e) (w 0xa6c38a4033802e 0x1c0438e832b0886 0x18e00b8dd10072 0x643d6875b0eae)) (q (w 0x1964b980170066 0x2e4c5dc84cd0b69 0xcdc4be82511ae6 0x1164032811514d6) (w 0xcc01882fb002e 0x1f5414987d880cb 0x219c2da840f0fa2 0x151c050841b0f72)))) (q (q (q (w 0x237c4ac8bb9099a 0x35cc5c98247123a 0x25f413a81e104a2 0xbec00b87ad066e) (w 0x1945f980310032 0x11bc1e540958066 0x140c10783ef0836 0x332c00b88df05f6)) (q (w 0x2540738bf3002e 0x542067c0650066 0x2dbc3ee87e1094a 0x3e206ec8df0fca) (w 0x106c27b40f9802e 0x39c5f986fd01f2 0x19401888df012a 0x3e610787ad0066))) (q (q (w 0x18c0ff86470669 0x1c8c14c8da080c7 0x83c07c80630efa 0x33c09188df05f6) (w 0x332c03280dd0062 0x1eb401980190eb6 0xbec6658503002e 0x19446f809501ce)) (q (w 0x332a031c0170066 0x4c42740cf802e 0x2a1c2e781650bca 0x138c050801f0072) (w 0xf1402a834d000a 0x1a140488093078e 0x18cc31a861f0bde 0x1ddc397828504c6)))))) (q (q (q (q (q (w 0x39c3f28b6f0fba 0xcc5f980950eb6 0x6400b87ad00ca 0x28242de4005819e) (w 0x17042f184a31a9e 0x1d6c0978501000a 0x643d6806500c6 0x58c0f081228027)) (q (w 0xbec1028d4f066a 0x1c74009871480ab 0xcc018801900aa 0x643ad803900c6) (w 0xe402a87008027 0x18c3ad80310026 0x2bd43ba40138032 0x18c47187230136))) (q (q (w 0xcc00287ad00ca 0x2ee2002c013002e 0x4e44a8c99049a 0x127202ac5c1104d) (w 0x7fc19a815902c6 0xcc260806385f6 0x141424c4065800a 0xcc0918cf50026)) (q (w 0x1417d80190062 0x4e002806300ca 0x4c10281e10669 0x6417d80630246) (w 0x33a2009c0050062 0x251408c86eb0136 0x1eb408b875b15b2 0x359401980130032)))) (q (q (q (w 0x28dc0024063800a 0x237c01c85bc80cb 0x6401980630eb6 0x45c56c801300ca) (w 0x1d6a009c01300ca 0x342c19c81cd0dee 0x5940ae800511be 0x26f419c801903c2)) (q (w 0x25f41288d731726 0x4c19b8033002e 0x1d6a002c06505f6 0x220c19b8111060a) (w 0x1400c82fb0062 0x19f42e28b5a800b 0x4e3ad8255008a 0x171438e80450e31))) (q (q (w 0x6601c87130b82 0x21f2018c5c50b99 0x334009878b0b76 0x4e3da816d035e) (w 0xce3da816d0f09 0x7cc00ec3f70039 0x2284115815d0246 0x1466283370672)) (q (w 0x33400b803305f6 0x16e43db403382ca 0x25cc3db40639bae 0xcc4b980b880cb) (w 0x874109816e8067 0x98c1308127025a 0x12bc24b8122812b 0x248a067c0cd14a6))))) (q (q (q (q (w 0xbec19b83391726 0x33452980cf11ba 0xce42698ab881bb 0x35c46f82fb12b6) (w 0x5c019801301ba 0x2ae2019c165019a 0x237c17d895b16f2 0x376066801701ae)) (q (w 0x33422c83ff0009 0x466037872881f3 0x37408a80f900c5 0x26401980cd02ca) (w 0x59406680dd022a 0x45467140dd8066 0x33406e80138026 0x37601987b502da))) (q (q (w 0x1ed40b680130199 0x16ec3f840138066 0x8e430140f98fba 0x9940aa84950d66) (w 0x1fc409784f5090a 0x5a43dc809509fe 0x1142b885110f6a 0x1c4a04ac0cd01ba)) (q (w 0x26fc38e81130b82 0x98413a8bcd040a 0x28407285fd0bb6 0x33145438045041e) (w 0x1c4a089c0e7019a 0x25410281518b76 0x33417a8ad1066a 0x25635685db01ba)))) (q (q (q (w 0x48c10084bb0139 0x23740668b6d012a 0x37400980390226 0x98204ac1650066) (w 0x25413a832d1236 0x59400980cd0bb6 0xcb416940958066 0x27601980cd02ca)) (q (w 0xcd20a8c1510e3d 0x544102820318ae 0x394050809d16da 0x33446e80950bfa) (w 0x4c01c811301ce 0x25cc0b2803301ba 0x16ec4cd401381ba 0x5c4b9877711c6))) (q (q (w 0x31943d64033819a 0x37401980130102 0xce13680cc8027 0x13d2018c0310fbd) (w 0x1e0204ac84f1016 0x33400b87770b76 0x2564bf8094813b 0x1eb206ec0810139)) (q (w 0xd6429180dd15f6 0x176c13280950f72 0x274427812f0c3a 0xa9c1268c4101f2) (w 0x73410788dd0246 0x25606681fb0402 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,435608955239042172246866945141269950808074),(2,139102583791803),(7,103375185313602399407587400),(9,128651517878315),(10,123160269013145),(11,1581239),(12,9335061413726100922415),(13,9335174021313803460781),(14,15101255833),(19,8265145753304180457519),(20,108202698242201286385262615),(21,74962256289212361784426593),(22,9150593984536695742522),(23,118477903405421912725274630),(24,128657893892202),(25,123155503915032),(27,14352854951277199802385),(32,119859250954267),(33,37478951172067865624117276),(34,139104932995265),(35,4206132398073284255767),(36,123158188458017),(37,37782510950181813489213480),(38,4464621008333423632416),(39,15533198964176602939414),(40,596757829361011390874142089307),(41,563009333223759931),(42,12987052816778656350240),(44,576510785048805395),(45,1139534413333717165),(49,1135039057157431343),(50,1843312),(51,981902378725490711),(66,869290946692645017),(67,9187487473233670029465),(69,132506654728361),(71,16107962497),(74,5111763974925607130132890230579242),(75,1071985915675910289),(76,1117024658647949359),(77,576514084724989977),(78,138553498542134),(79,8855446079355061403737),(81,10201341985),(82,7896044216647773003834),(85,869293695672983697),(91,1824007880823758854),(92,16913399937),(93,113643491678320666228826199),(95,122060489048220),(97,4612095881731566329888),(99,1121499123901980838),(100,9335174029561348759733),(101,13208620921142909927527),(102,1572993),(103,1121528810917068929),(105,9664471073),(106,119857236893723),(107,138554573062273),(108,139103322226907),(109,508942496047685664),(114,157232310468630),(116,1288077326143430681),(117,55617339787097661344317466),(120,16644964481),(121,8634112177563386011744),(124,1135033564968001638),(126,3394610782210772647958),(127,869295894494945425),(128,4722803382066648457245),(129,436899747295928345),(130,76169041687463665823301664),(131,869290946961055897),(140,10200997911),(141,222104838832168),(148,9187550524177672118425),(149,13208413748962376736809),(152,1139516820207960209),(154,14462490573459618586630),(155,10847144907794660253719),(156,11806479192865622130720),(157,106390195037559124419862560),(158,1035949972367810657),(163,126456052441258),(168,1135030261064409104),(171,12886179873),(173,139104932995288),(175,544971292731113504),(183,32340684347767820887670790),(185,9335106467319795687581),(192,130857655812270),(199,1414190210337841178),(206,11806425149670160719904),(209,1135039059909247105),(211,12987016787981905428497),(212,1139547611231649965),(213,2596457950851078562343032459624473),(214,981886985562406939),(216,6369444173129812637842476311650351),(220,15200626076826045120544),(223,8929061902373466005673),(224,15772106926),(225,105563317805113),(231,14899929111),(232,122060287426646),(233,1121528812863299737),(234,11806461178465904492561),(235,1139540462795194525),(237,129205167055021),(243,33851841631294956146851856),(248,98967926202513),(254,123155504037921),(257,136905372278929),(259,869298093920878737),(260,1139532766213546138),(262,8634112159971199967296),(264,38690238395604160391561263),(267,21270163236108662985882585866734747686),(268,20771641892937597656682705808196436000),(273,1035933474257379361),(274,12885696545),(275,9187564045974892101801),(276,16308953269),(278,103371201177185291808202822),(279,16308977846),(282,517290344743233387603466977292448157933625),(283,36574175444400737622622240),(285,15089729419809256800296),(289,563016481593196636),(293,1008926173768187931),(295,136904768463029),(297,921139219441970303187357696050),(301,59822521210098784730594229708680224808),(307,9003020035245688717408),(308,886396504000112936418603008072),(309,37783396411922745173442592),(313,833266548525547670),(316,14905225946975600705561),(317,136345952133207),(326,1441187618913386528),(327,111829881506892948957519927),(329,544997684231733304),(332,508960090314432537),(334,36574286124867380379582496),(341,869297543762387097),(345,563013731606028348),(356,38690238350585758451458080),(357,9335151511563211866289),(362,4722848401019082498074),(368,76170370064718250629636177),(370,11438053230243750535217),(371,9335133493865227976876),(372,36271648864106050285371436),(373,4722803382066446860314),(375,114852565058373786924490781),(376,9298212975316300472413),(385,702645112874147868),(386,1179695),(392,842274846687944858),(393,36270136028414079079350296),(394,1414163272303001629),(395,7895909108658951888924),(403,114852675792886373519155245),(407,599233709661082659456545456166),(408,111829881547431942942285874),(409,710635919714376543991970873366),(414,220457719136328),(418,8855504605810728960144),(421,4612231017211802509372),(423,4722803382065238900765),(425,230281330858954635311359008774),(430,1630361895557537869),(432,9335065933273478987933),(434,37480722275687667310362664),(435,4908922549543367785345734207529010),(437,1139547609419407541),(438,4612122917624860639257),(439,208),(440,309519770017737215012013080598),(441,15503966416),(442,9298167937122211668057),(446,2596457950850820235854112367050769),(447,132503433502889),(449,2398342472750273396758),(450,931005870987166365753912754266),(452,3542153209056254820368),(454,7140032168157253376597763792961568),(461,62481180045574414184449226366842839073),(464,34759827421229969580310534),(467,10469777441),(468,1139531664017686696),(469,2596413366571885129873384928395282),(475,1135039063264813231),(481,12618090910408166268998),(482,1540279456911474710),(483,1540279456911376406),(484,1540278906820018198),(487,16711999600),(488,14429634649),(489,1117026312613527739),(493,824258249557745814),(498,554663030920027894568438202400),(500,9150422813657874776121),(501,76472675203001665288863776),(504,122610244763801),(505,1121528812863496361),(515,1558296054712647754),(516,1558296054712647706),(517,1013431976647409819),(518,1558295504352788506),(522,3383424),(534,1008928923890008217),(536,1053964920834875558),(537,136352327991353),(543,13577380161132188737607),(544,1117015865776078881),(545,8486322008206566809616),(546,38689205305894383684870173),(547,9150449853955188408377),(548,75264413790487296104325288),(549,2596433184796295188168745448374294),(550,11585037213481465954351),(551,9150666030035837517881),(552,3506304),(553,1135026965348057115),(555,8043645190834743615543),(561,1558304301049856011),(563,1008926176184057889),(564,562985691509030944),(565,12987084341976316444704),(566,96718677800160054364004384),(567,576514084792107040),(568,13577884632466953601128),(569,6490985163970653630572395663581216),(570,8966099510657031774364),(573,1139544311152943261),(577,6899906538517992513686),(582,12885172249),(591,777502515926371432365142917146),(600,1035927976699158551),(601,837755299107913761),(602,1612416770911297606),(603,1121528812863414441),(604,1121523315305160857),(607,5111781311226268831380319266767016),(610,1612345298024603689),(612,576514084792041504),(613,576519582752784426),(616,4612194960923368480800),(617,76473745663680669208248497),(622,1121502421832769696),(625,2066283055127843782678),(629,33853944816841031007174696),(631,1747449987975569480),(632,6368939076971017257972522568499240),(633,7505090788874315469965556129333298),(634,108203104088588605979025455),(636,96718788444595699669467183),(637,16644833409),(639,16712081639),(643,960732746783178471124440047654),(649,11437373171306787553299),(651,106113609998393),(652,563013732344275036),(659,136905372844263),(660,2066283055127843782681),(661,8634112156672665083962),(662,136901614207129),(665,8634112154473641828406),(671,1957934),(676,4722911471756710117408),(677,1458290),(680,8855301932278463569979),(683,576496490458251296),(684,8965964399368870363290),(687,162181455118376),(689,15033958433),(694,91277847448039477437923375),(697,3440768),(699,12886081569),(700,1540350375411466295),(708,12765664862997775466555),(719,1139543762806513837),(720,576511335945879578),(721,139104597278893),(725,1008928923890040985),(727,36574286124867380446691360),(728,3539072),(731,4908897787115657044928363512463382),(735,846825949201222249091968204888),(737,436899747228819481),(739,623994323613987603633131610144),(740,1932092624492707862),(741,213856219643910),(743,216055242899462),(744,623987671865387383174747086880),(745,213308745809960),(746,222652312666118),(747,224851335921670),(748,224853617901608),(749,3449143),(750,7626800101776549144912080545464376),(751,3514655),(752,3547451),(755,63144820487807105766540395606845128760),(757,207175479537516550),(758,1020099166546597742856454406176),(759,3514649),(760,134152969445490),(761,15772426415),(762,127005405601961),(763,16175055056),(764,3383583),(767,128105185640615),(768,563016481593032760),(769,216057524879400),(770,1085453280761323548),(771,220455571390504),(772,160950038792278780001248165894),(773,3187043),(774,1288061931168702486),(775,1826902),(776,9187564047073933918377),(777,576491542320398358),(778,32038674276311596202786826),(779,32038452888361113923944458),(781,9298239982617259008032),(784,15503646895),(785,3547439),(786,132507057381549),(787,3186995),(790,72844901917263208792785049),(791,8523229028602338467990),(795,3547447),(796,576527280542253112),(797,869297544232173721),(799,37783396497502685851615297),(800,8295822478326691569783517565222944),(801,3416379),(805,3408000),(806,3473536),(808,11806479192865622130736),(810,576493191252230170),(811,70370891874326),(812,1121523862846480534),(813,3547457),(814,3187015),(815,1837521980254511180),(816,3219787),(818,3285329),(819,222656742391880),(820,224306009833544),(821,11806425149669892284448),(823,576514084523606048),(824,562985691509047338),(825,1288077325875019802),(826,869289297358069913),(827,477423346976440326),(828,846816880043501910492797386774),(829,563012083009781840),(830,8855491099955487432747),(832,869297544567718041),(833,4722884455657577693222),(834,3514711),(835,576524531696156754),(838,3514715),(841,37480131907821365445066780),(842,106114483200145),(843,544999334170386520),(845,16644964583),(848,3023201),(849,563003285842886688),(851,576509136654090295),(853,576529479565672540),(854,3449191),(855,3481959),(856,13577366650333038387277),(859,563016481593065532),(860,3416427),(861,3481963),(865,563003285842821152),(868,576493741612089370),(869,1288061932712206361),(870,544988887132012576),(871,28455182449),(872,3416435),(873,3449203),(877,1824024375511933004),(879,563012083009732650),(880,1892574),(883,7627097171416228316220263823319101),(886,13577348635934797389872),(887,4722848401019082522671),(888,106390084321065885076029457),(891,576487143736950822),(892,38689205310399632579715104),(893,576493741612023834),(894,1925342),(895,4722884429816101527578),(898,12214525975),(901,2596455474971368998528150712025120),(933,576527279736946744),(939,100067236249654),(945,576510784042172438),(946,576509136654090262),(994,1013428677844271264),(996,1121515066753458342),(1028,2629919),(1031,28110587807869520008265734),(1032,11142090152090762821673),(1033,1396163716999209010),(1035,1288079525166710806),(1036,708176663915671775896394014742),(1039,6125540257300004097690147737665578),(1042,1008908577555570715),(1043,12987084341976047943712),(1044,76473745663671871773016216),(1045,13872496542763753201752),(1049,576496490458316832),(1051,36573880323514957748928556),(1053,37783396483980339681173563),(1054,1085498364630786221),(1055,3099395317540793450536),(1057,129205167055017),(1058,4722848400468722704410),(1060,136355549921511),(1061,1080963428250927248),(1062,3547423),(1063,11142297321521979711530),(1064,1085473625417654417),(1068,1004403334030155945),(1069,846816881224440323224990384150),(1070,86441775180671684853588023),(1071,130857387352239),(1075,4722884447410435317786),(1076,34456378341592113233592338),(1077,11437526296992653131814),(1083,1072112597870823700802581233689),(1084,102266998014131),(1085,139104596893867),(1086,9298212957725321977899),(1087,139104933011634),(1088,139104396099819),(1090,3121505),(1091,3514721),(1092,15827824379233628250182),(1093,12765664862997775466522),(1095,316941969902793790644325449754),(1099,86322065391674),(1100,4612208486017445404701),(1103,1818799),(1104,8929070911222122463402),(1105,316949224343213723158590046230),(1106,103915929821352),(1107,8855274888140710928435),(1108,3449175),(1109,16980517099),(1110,2547999),(1111,34758831188952601950732314),(1113,15772401710),(1115,9150593984536427307062),(1117,3416445),(1118,9150593972441799458873),(1119,1121496924475826326),(1121,9335065933273478963345),(1122,213310893555784),(1124,9187573042176412975271),(1125,11437499272096353927190),(1127,14899937366),(1128,18136064257745605194104854),(1129,1949921),(1131,576496490189815840),(1133,576522881690370096),(1134,138555109933185),(1135,136355549806721),(1136,13208337187768711700553),(1140,1932092074401251350),(1142,563013732679901244),(1143,508942495779250208),(1144,8486484121853924925523),(1146,576524531696025650),(1148,8486340029205837258813),(1150,5608458770086332391440),(1155,3481969),(1156,1135030266030686301),(1157,132506990280849),(1159,96718788228417418722279441),(1163,8486484158686758821927),(1166,102816753819802),(1174,623980117333645621126086623388),(1175,1071962826737049773),(1176,13208332681418425950255),(1181,1139547609419391129),(1183,16308986037),(1185,136352327213111),(1186,123154966773807),(1188,139104060407989),(1189,130854568714413),(1191,1139547061408858332),(1197,9335174029561348718773),(1198,1080943079768596527),(1199,14020088508102268911676),(1201,13577366650333239574576),(1202,1974494),(1203,7084387452663326171179),(1204,1135044011537268952),(1205,113643749955257344492765209),(1207,136903694032953),(1208,4722911482202137485337),(1209,1974497),(1210,1035928531555958934),(1211,106115020226720),(1212,33853944816850376856051752),(1214,74960522106096258303393944),(1219,3408064),(1222,136905573990569),(1223,8892199941622327533721),(1224,130304812941480),(1225,1288077324331466777),(1226,16308986039),(1227,101716906614955),(1231,123709823385745),(1232,1292566082363932698),(1235,42041582007676574257497674213775204508),(1236,1080983769819512859),(1237,111225787599529898595065903),(1238,134702725243050),(1239,6491138615640113003696900110884896),(1240,576490992228941846),(1242,13577312604388663763017),(1243,4722884429266077171738),(1244,11142342363015744405542),(1245,3209985700644520198170),(1251,9335065933272942092441),(1252,14966702233),(1255,1843246),(1260,1121530462130856089),(1261,10551947485560401297437),(1262,1121520015226929305),(1263,136901546647657),(1272,13208413754460270772294),(1275,136905506611381),(1276,134702725243034),(1279,131957033582759),(1281,1558296054712582203),(1283,16913465587),(1284,1949915),(1286,14497275927),(1290,96718234826095207838384153),(1292,1925345),(1294,1842040971433844776),(1297,2454453832017956928785391987032082),(1298,1288079527045734425),(1310,123160268374106),(1312,940873120095320660024565923891),(1314,16913400043),(1316,1666466560019808338),(1318,37783101318056363772248104),(1322,3763460089243790032902),(1333,1085473625686147217),(1335,999917878961954969),(1337,36572404376805883993489426),(1339,279803768429039432424491483185),(1340,15973703895),(1342,1630361895557636173),(1350,96718677800186443045756969),(1351,2176950012070290743302),(1353,1135039063466533051),(1355,122060287959063),(1357,1094477526137757862),(1360,7674696811761380884625),(1369,11806479192865622065184),(1371,1139547609687875765),(1372,8929070911221921120426),(1379,134706416238771),(1381,9150670557827942441133),(1384,136905506644149),(1390,921139219441970303187357958226),(1398,10551947485560669921312),(1399,103916332564659),(1405,1949911),(1408,12618090910408166268950),(1425,11806479223652350337056),(1431,102816485294234),(1438,106115020071065),(1440,28723388481),(1444,9335169526511208620205),(1448,6125438744705404038538038238920710),(1450,1040432681274695830),(1451,130857387344046),(1454,31131758528153741401669642),(1461,11437499272096421175334),(1468,16980582643),(1469,1540279456911474743),(1473,9298140877039728304144),(1475,9335169527061367193780),(1476,129205167063215),(1478,1071959527396843674),(1479,102816283992218),(1487,1135026963334570077),(1490,8264979100320718872634),(1501,1013431976714305625),(1503,999917878961946776),(1509,111225640025577860217970735),(1511,1896078671618916402),(1517,13355929156955920621615),(1520,16040927400),(1526,1121502422637977753),(1529,1117015867252736089),(1535,96768768655403),(1537,1071985915743035565),(1538,1071984816231407785),(1539,130857521504425),(1541,8560298174177856389209),(1543,1769687),(1546,1892567),(1553,623994626362167560323345014956),(1554,13208386729564038815782),(1560,16175055023),(1561,824257699600760999),(1564,75264635363083714307678358),(1565,9150666055327893749926),(1566,9298276032309361516649),(1567,1843375),(1574,846818694760842776950768074774),(1577,132503701938349),(1580,106115557187752),(1583,968375087236792473),(1588,13651113095330339184727),(1591,1013416031648415889),(1594,15839617194),(1597,842273747646120104),(1598,869297544769167533),(1601,1121502422705234089),(1604,1794202),(1609,1094478076094898346),(1628,62476251402708055010567876863376916520),(1629,1013416030842986649),(1630,11437499272096421175318),(1631,1139513522210095258),(1632,824254950418882710),(1634,1139516821147631786),(1637,117659959230487),(1639,1139547611231748280),(1641,8633913996085943459883),(1643,123159933321309),(1661,1819518574713471015),(1663,27179474962),(1671,1824026575072108616),(1673,1837537373954220104),(1674,6863017558368784269427),(1675,63145794043468081231188187460934246448),(1679,1914089222441812010),(1687,1121520013012050065),(1690,106114617417881),(1699,13872496542763753201720),(1704,1396146124410372123),(1707,61479310120983581885907971940762877992),(1716,11585037196439035723823),(1726,2515318405289453831147565816905772),(1731,13429788193594314154028),(1737,76170370280882236046180384),(1739,9298276025712023183453),(1748,102816619585650),(1758,15972311079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25410280190199 0x25cc06680130062 0x68c0fc80628033 0xc600c80cd066e) (w 0xc404ac11500c5 0xc600c80cd01ae 0x8c41538c6f1095 0x376066801709a6)) (q (w 0x3c2089c1150131 0xc400c81af01ba 0x5c00e897c81bb 0x33408980cd000a) (w 0x27741fa8bbe8227 0x14165824d0226 0x64066801701ba 0xb2a06ec03108b2))) (q (q (w 0x134c0668017158e 0xc400c80dd11be 0x33400b82328033 0x1443c4031848e) (w 0xcd400b850115f6 0x237a06ec019019a 0x5c06e823316f2 0x640668335048e)) (q (w 0x4545bc809881bb 0x3740188973019a 0x640668339066a 0x4544b980628063) (w 0xe441b74099819a 0x26406b803902a2 0xc406680190672 0x1c2405388d08033)))) (q (q (q (w 0x5c01c87570e06 0x2bba018c1af019a 0x5c05c809985f6 0x26205cc019019a) (w 0x2e206ec0cd002e 0x37400c40b992e6 0x80c4c8890a81bb 0x237401c8151040a)) (q (w 0x92406e8113819a 0x1e5a06ec0b90032 0x35a0aac78b0b76 0x37406680170132) (w 0x54200cc0190172 0x18143aa40998072 0xe405381510216 0xabc019806f09c6))) (q (q (w 0xce419a80e704ea 0x55404e88dd019a 0x14a205cc09d025e 0xb4407380330142) (w 0xcd40678275055e 0x237400c80cd0172 0x1d2205cc09d025e 0x262067c7550b76)) (q (w 0x26606680b9040a 0x33c05389a10d95 0x33417a830702aa 0xcc08982d7013a) (w 0x237427f80f90132 0x21440a840138026 0x33400982af0072 0x392009c97311ba))))) (q (q (q (q (w 0x11427d40338666 0x4e4b980cd0026 0x331204cc45901b1 0x16cc0668173134e) (w 0x3340b980be813b 0x25419b40b98b66 0x4c06b80cd0346 0x33e00980f0812b)) (q (w 0x5842c6847905cd 0x4c19b8335012a 0x25606780cd055a 0x36606681ff0609) (w 0x1c24037821b0061 0xe422187010e0e 0x18c43f82fb0f72 0x32ec08a810f0a16))) (q (q (w 0x25416b80d90676 0x640668017055a 0xc12018c0cf0026 0x48a04ac0cd022a) (w 0x33c00980cd0192 0x2f8412740c98062 0x3240d18123066e 0xc40678013019a)) (q (w 0xe3c5504031812a 0x18c08a81f90672 0x4c41824063819a 0x110c2944095819a) (w 0x1d5c01c80410e02 0x2e40d780cd002e 0x6bc19a8275013a 0x39c18689dd02e6)))) (q (q (q (w 0x33404a81150a16 0x33c01880630032 0x16a200cc0130b66 0x641a2801b08f2) (w 0x18c1868095022a 0x6bc0668031023a 0x4c04780cf0026 0x234c009808e8033)) (q (w 0x12643d940138032 0x6e00b87708033 0x1ef2018ca190025 0x114031c7b10b76) (w 0x4a04ac031019a 0x70204ec45f0dfa 0x4c04e8005035e 0x25401880d7019a))) (q (q (w 0x2765bc87b8812b 0x25446e88ab11bd 0x23a009c0130062 0x4c4e74031808a) (w 0x1d6a022c08f0027 0x4c27d408f8be6 0x2e62a187b8812b 0x33400980310129)) (q (w 0xc60f785f48027 0x114009897300c5 0x2902022c5b10027 0x105436485a10dd2) (w 0x293468b40638026 0x4c19182870512 0x3262d9892e812b 0x236a066c01309f1)))))) (q (q (q (q (q (w 0x64c27540cf8026 0xe742a7868681af 0xb7c16140d98026 0x139435540dd816a) (w 0x13c2078c013084e 0x3e60a7821b04ee 0x26dc10d81b71361 0x15143dc410b8026)) (q (w 0x44e29a8568821f 0x209a08ac0130651 0x4c23541318026 0x5562b087b882a3) (w 0x15ea0acc0130b01 0x4c2be415d8026 0x5ce009851e82c7 0x165a0cbc0130a35))) (q (q (w 0x4c2ce41a38026 0x6f6009851c836f 0x166a0f0c0130b31 0x4c19241e98026) (w 0x7e6009852083e7 0x25a20fdc8c90f71 0x4c23742018a6a 0x81650387b88407)) (q (w 0x1ee2105c0130c25 0x4c447422b93ee 0x8ce00986a68463 0x105211cc535129d) (w 0x4c31c42478026 0x93e00985728493 0x1142128c0130c95 0x4c32642558026)))) (q (q (q (w 0xa6e009865484db 0x1ee2153c0130cad 0x4c337422f845e 0xad60098682855f) (w 0x1322165c0130d0d 0x324c3dc42cd8026 0xb9e54d87b8859f 0x25aa17dc535170d)) (q (w 0x333c3dc43058026 0xc3656887b8860f 0x155a191c0130ddd 0x4c37b43258026) (w 0xcae00986f88653 0xbaa196c0130889 0x4c37d42eb8026 0xcde009890e8667))) (q (q (w 0x26a1a2c0130895 0x14d455c409b8026 0xd6600985dc869b 0x1c2a1c8c0130dfd) (w 0x14d42cf43b58026 0xfbe41487b88797 0x6fa1fac0130e95 0x4c01541bf8a6a)) (q (w 0xffe00987628057 0x1682200c5590f71 0x4c433440f8026 0x10de29a88a0882b) (w 0x1ee2221c01311ad 0x26543dc4445927e 0x114600989b68897 0xa1d5c0130755))))) (q (q (q (q (w 0x4c43b40038026 0x11be00988a288d7 0xd3a23bc0130995 0x4c09d434f8026) (w 0x11e600987648277 0xe32164c0130591 0x4c075438d8026 0x10fe009843e81d7)) (q (w 0xcbe0098535065d 0xc9a244c01311e9 0x14d427943278026 0x6a60d487b8892b) (w 0x20ca23dc47b0f71 0x4c42244978026 0x127600989708937 0x1ee224fc535093d))) (q (q (w 0xf4c3dc447588ea 0xf9600983e487a7 0x1742238c01308e1 0x8a43dc44af8026) (w 0xb5600982d48453 0xd9e29a801306cd 0x16fa0d5c0130355 0x4c2f344bb8a6a)) (q (w 0x4c29a85b68993 0x16600980588997 0x1902080c0130201 0x4c1be44cd8026) (w 0x134e009854886fb 0xe6a10bc013042d 0x4c108439b8026 0xafc0c5828c8027)))) (q (q (q (w 0x9dc12e85d305b6 0x8462f0865b04fa 0x1e7a12ec5510f21 0x91c374428d8b8e) (w 0x9b42428d1e857f 0x1f3c1ef87d889ab 0x13b616f81e089c7 0x13ce3c782b50f19)) (q (w 0x8546b482450911 0x3092244c0450bc2 0xba40de44f7894a 0x13d43b6417382e6) (w 0x29da0dec78f0f1a 0x13d43b742e98702 0x13e636a825289eb 0x13d63d084f50f45))) (q (q (w 0x93a27dc21b0935 0x222a281cb011152 0x172c059851b8046 0x1b34101834709de) (w 0x1a34281807900fe 0x143c0451d84aa 0x43e107810e8a3f 0x1244290c6af04d9)) (q (w 0x1ad412d82528923 0x9f430385d90daa 0xde4166425b84ee 0x13a627481b68a47) (w 0x4de130813704bd 0x1ec21d3c3a70f61 0x39c535852981a6 0xc3e2b183a7061e))))))) (q (q (q (q (q (q (w 0x42a29ac3df0525 0x43a085c0e101be 0x26c3ba410f8a9a 0xe641d982ca8a87) (w 0xd461a888e08a8b 0x1802007c39d001d 0x140c3ed87d9050a 0x4143bb454780ea)) (q (w 0x16cc2608018820b 0x130647e87128033 0x7ca2a4cd970fc9 0x23a412a45518502) (w 0xafe15f895e8aaf 0x65a2acc4db09a9 0x9d4075456186f2 0x159617482cc81d7))) (q (q (w 0x15a63c888ef0f05 0x1ea21bac3751009 0xdc462456b9032 0x114c210842f0f12) (w 0xabc1d88b830bbe 0x15be1668255054e 0x1214127821b179d 0x15ce3da87b30f0a)) (q (w 0xe1c4b186a10de1 0x1ed409782b48af7 0x48a2bec7710f66 0x153c1ba4107820e) (w 0x24a0acc16302b2 0x2461b1809106a6 0x1852049cb3d020d 0xb7418a4107831a)))) (q (q (q (w 0xd4e2828b56862b 0x15fe397806f054d 0x7ce072880903e5 0x210c5c68b2f0245) (w 0x1f3a2c0c50902fe 0x160e101878b07fe 0x40e2308bf30205 0x118615783dd0add)) (q (w 0xf12183cc07060d 0x11640fe456f901e 0x39c156833b03fe 0x163e22c804883fb) (w 0x123439441fd83fa 0x58422c842c891b 0xac408e81fb0b1a 0x13742b1442d83fa))) (q (q (w 0x7f421683fb002a 0x16cc18341fd81ce 0xb843ff43078562 0x1a6409886a30406) (w 0x1a8c3de42e1848e 0x301c2c683d70f62 0xc1c00a82b10b66 0x116400a81fd0f5e)) (q (w 0xc1e1fe83f28563 0xfce60582e11289 0x2a4125831702a1 0x92e12382a70d32) (w 0x1ebc07f8ccb1212 0x116400b82ad03fa 0x92a18bc45f0562 0x5c0fe87af1996))))) (q (q (q (q (w 0x242422f82b108b2 0x5841f9424b88b2 0x1d6c12582f9066a 0xc1c15681fd0f5e) (w 0xc5c22f82b108b2 0x320c17c81168497 0x116418b824b09ba 0x302c17041178562)) (q (w 0x16cc3d881ef180a 0x13020f7c307055a 0xb841c6809f070e 0x1d6c4a282470d32) (w 0x7be18387ad03de 0x7bc0ff80ff1259 0x47408f845f022e 0x116415881fd0f5e))) (q (q (w 0x117c15683ef055a 0x1eba07fc4590562 0x11643f381178136 0x117c3e682b10e76) (w 0x1a8c2e341ef813a 0x117c15883fc83ff 0x7fc013424b88b2 0x11a405241ff8eb6)) (q (w 0x7fc04f81d90b8e 0x1e5a013c75b004e 0x1eb442c8027095e 0x16340fd816105ce) (w 0x47422f82a1096e 0x116415881fd0f5e 0x9e125809d01fe 0x1eb204fc8850345)))) (q (q (q (w 0x197a052c45f06da 0x80c1598a1d01e2 0x52405287270e6a 0x117c3d6898d0a9a) (w 0x136404f40a58842 0x18441bc8227071a 0x15342d98421014a 0x92c22f87ad131a)) (q (w 0x7f415880ff013a 0x11643d887af03de 0x108c18f8564813f 0x10e0ef81e30086) (w 0x76c052c8430245 0x194c23940f1888a 0xde41b740ff848e 0x5860058a548293))) (q (q (w 0x155c1ee801f015e 0x68e1ce8503054e 0x12ac247834902b9 0x300c0d28c7483b7) (w 0xf7c02a41ef82f6 0x3ae075849680ab 0x3920fdc3e10261 0x1a6a0fec261115a)) (q (w 0x25d20ffcc0f07f2 0x12143f94227835e 0x26a410d81fc8497 0x43c10541fd8f22) (w 0x1164461410f8492 0xab622c89c68543 0xd3a04bc509012d 0x1e42eb40ef81de)))))) (q (q (q (q (q (w 0x29c19942b1800e 0x1e3c23687f68567 0xb9e3fc877b0f46 0x309217cc45d0821) (w 0x14dc2e443078a42 0x1d424e820b04aa 0xd8c4074317850a 0x80c00f800b068e)) (q (w 0x1a6407a867303f6 0x1d41e285df048e 0x174a07ac2550d0a 0xc9422182ed0512) (w 0x7ee12386531646 0x9616080250585 0xb6c35786d304b5 0x9b41278443090a))) (q (q (w 0x1fcc0af8469064a 0x9fc03781fc84b7 0x9b660a87ac80df 0x182213fc0210c2d) (w 0x194c31b8171135e 0x96c123804508a2 0x7fe0ff87f30fd6 0x1cd40ff82db092d)) (q (w 0x1eb40fe807d00de 0x1e4410d89a91376 0xb8c0c781b680df 0x7f64b387a2836f) (w 0x178465e831d0581 0x86c12780450bb6 0x96e0bf835283ff 0x116c161c0b50f5d)))) (q (q (q (w 0x1a404087ad07aa 0x114412785db04ca 0x4943c2821b02ca 0x61a18fc50d0942) (w 0xc7e12c831f06a6 0x18840c385050301 0xc7e18f87710303 0x60618f8181045d)) (q (w 0x1ec4080837906e5 0x192080c7430f5e 0x16c3de842905de 0x5c3cc87430202) (w 0x26c3d840658f5e 0x1b844e484590e52 0x1ca2080c26d0c42 0x106c3d682ef8b86))) (q (q (w 0x105c22d83f10f62 0x1ebc44b841908aa 0x5c3cc82b70202 0x28464441018c42) (w 0xfc4370431f9326 0x177c310831f0e52 0x2724394431f84aa 0xc7c3d78a2500ca)) (q (w 0x91c12a86e90bbe 0x5c0ab87430c42 0x5f43da810104da 0x141453c40658302) (w 0x13fc21981f28203 0x317c16b8a9300d2 0xc441688cbf04de 0x4043d780c10152))))) (q (q (q (q (w 0x5c3cc87ad02ae 0x4fc091818118f6 0x18840c185050942 0x2262054c74300ca) (w 0x22043dd87bd0a9e 0xca2080c50509fe 0xe7408087b703b2 0x1ebc0ab831e8203)) (q (w 0x5943a180a90202 0x1d6c00b87990896 0x14142508181024a 0x2a603286210306) (w 0x186030829504ad 0x70c0d589730f61 0x1ef4030848d0e52 0x13fc44087bb0226))) (q (q (w 0x141424c84a3002e 0xa5c068825680c3 0x2a4c4248ab70ace 0xbf4168889700c2) (w 0x4fc63d81230152 0x1940c185050942 0x60415b844b0c42 0x13fc12d895a80c3)) (q (w 0x50c61d406585fe 0x2a60bf85051102 0x148a068c52506dd 0x2524298841b061e) (w 0x11640dd87b101a2 0x212461884990942 0x19405481830a1a 0x6040908061023e)))) (q (q (q (w 0x12840bc85fe80cb 0x142c054cb570932 0x196030818100ca 0x6602884490031) (w 0x11bc1eb8a0d0f59 0x250c2a785af053a 0x52433d40518f76 0x642b18051079e)) (q (w 0x1ec4210848b088a 0x6ec1bb811f0f6a 0x126425084a3024a 0x60412d80a916ae) (w 0x28243d780610ee2 0x22200cc0650f7a 0x1461ea83cd07ee 0x640308c3f16ad))) (q (q (w 0x2043d640198a16 0x4bc132806907aa 0x14fc12785db0b66 0x112c2a58771041e) (w 0x1bf2030c0190f66 0x85c26a40658b66 0x1943da857d0113 0x1d6c09782590b22)) (q (w 0x14043db40a98f66 0x1ecc068c7b50ab2 0x59405487bd0dfa 0x2a603080190b66) (w 0x1ecc3de806501a1 0xa8c17788ce81a3 0x1ec4063841b0b0a 0x21ec17d81450b52)))))))) (q (q (q (q (q (q (q (w 0x4740cf819b00b6 0x5c3cc85b30242 0x184054877101a2 0x60a02dc1650032) (w 0x143c2d9805b0dfa 0x143c032818680b7 0x117c028405b80b6 0x1eb408b872880a3)) (q (w 0x18622f89c908ba 0x1ec2032c05b06ed 0x186032845900c2 0x27c102800507a5) (w 0x19622f81790246 0x1943c280b50535 0x2e43d7820f049a 0x1840b2845d0a96))) (q (q (w 0x2a602d837700cb 0x37c58084650829 0x14b42c640b981c2 0x7243da89ff02f6) (w 0xe5456e81f1090a 0x24ec333815b0dae 0x1ef41eb83dd0f76 0xabc269841d083e)) (q (w 0x1ca405c82cd0d86 0xe7404d86850da6 0x1ebc3d68255049e 0x117422f83790f62) (w 0x2a444f836f08b2 0x18402d80190f66 0x115420584188033 0x104421d80be80b7)))) (q (q (q (w 0x2a6453877c80c3 0xb4a05fc3d7055d 0x2d52068c1990342 0x106c1f540e18c5e) (w 0x44e13982708203 0x45e3ce80b50f05 0x79a017c5cf005d 0x21ac16c82db0296)) (q (w 0x34a09fc55102be 0x39c19c80d383ea 0x12cc06a88ae8287 0xc2c0cd81c5024a) (w 0x25dc19d812304ea 0x21416b85b30c76 0x34c00b877101ce 0x145c10540d3802a))) (q (q (w 0x1dc206ac21b0722 0x1ec2085c0170216 0x5c02880a38146 0x2aa0a2c01d00a3) (w 0x1460288b3d0d2a 0x1460288145074d 0x14a2055c017045d 0x1f72028c14500a2)) (q (w 0x265c0e541458446 0x1442b1415b8392 0x5f607387c482f7 0x15da0bfc45f14dd) (w 0x5f4028817b071e 0x158a0bdc0510ac6 0x1234028817b07ee 0x13240b1405180a2))))) (q (q (q (q (w 0x5f622f83d482f7 0xf5c22f8a97054d 0xb8c274833c8303 0x60e14883130c7a) (w 0x60c11f824103d1 0x5440a683d907ba 0x1a6465e82650276 0x17f42fc88bb0bb6)) (q (w 0x4c20a6c21b0bf6 0x344c32f83c7068e 0x3d41194131885e 0x2be05782a681eb) (w 0x26004800b0569 0x1eb20a8c14f1021 0x1ec422f872907c2 0x33fc14182788307))) (q (q (w 0x2e34107875b0416 0x15fc05780a1171e 0x117c3e080750b66 0x27e42c541878312) (w 0x11640c14199923a 0x3a41b186928307 0xe641a381030a9e 0x31341c287d90f12)) (q (w 0xf141e3885b0996 0x1a142ef81831602 0x1eb412386dd04aa 0x1eb400b807108be) (w 0xc5c33c40e988be 0x95434284bb1996 0x1eb40c180e90207 0x2c043ec40e988be)))) (q (q (q (w 0x5c3b88075062e 0x60c3d680e90092 0x3a622f82550d0a 0x80c14581010f99) (w 0x1f043df879b0d46 0xa080c45f0f96 0x1f641458993003e 0x117c0c18b0110b6)) (q (w 0x60c00b810100e2 0x95434285df0bde 0x1eb20d0c2470ca6 0x117c0c181a10206) (w 0x142a387708207 0x40c3d68049002e 0x117422f818301d2 0x5c0c1810081d3))) (q (q (w 0x40e16d881e8203 0x1f643ce828b0005 0x17bc2ef8653003e 0x95412382a70136) (w 0x40400b818300e2 0xc142a685f08007 0xa2c6d4846b0dc6 0xe22e80028203)) (q (w 0xf142048073016d 0xb7c2ae83970766 0x4043c54073848a 0x176408d86d900e6) (w 0x1a340a98191048a 0x92422184970d0a 0x60c3e7825507ea 0xa2c22f87c101d2)))))) (q (q (q (q (q (w 0x5c001879f0fca 0xe00b804908ba 0x117c3d6809b0fb1 0x1ce14287708093) (w 0x60c665810f0ee1 0xc074807308be 0x147c3b740498092 0xa1403a810e80e7)) (q (w 0x60c02487e50eee 0x117c00187ad01d2 0xe394845908ba 0x1265a0851d1111) (w 0x2c00f83630add 0xa9c1018685068e 0x132c3e7825508f2 0x117c22c80758a06))) (q (q (w 0x11740c1860f00e2 0x406115800281d3 0x6a42f8841b0b05 0x175c098410f82aa) (w 0x160c22984030f9e 0xf1402e801f110e 0x1a141e3800b054e 0x36a45c7405d84aa)) (q (w 0xa9c050810f00ba 0x9c0c181010246 0x1c422e84590006 0x102013c0e90c1e) (w 0xa9c02e841b08f6 0x1c40c1830d0b06 0x3a422c81018006 0x106c0d4410f8c1e)))) (q (q (q (w 0x1dda02ec58300ba 0x242098c7cf030e 0x80c157854308ae 0xf1c00581310136) (w 0xa9c2f78685003e 0x48c02e802704aa 0x183c038809f021e 0x11640c1800301d2)) (q (w 0x30cc063400b88ba 0x3c32e84ee804f 0xabc34283c3068e 0x2a007c2550406) (w 0x117c03a400b8b1e 0x1eb40c1845d00bb 0x1c600b845f1996 0x1eb40c180f50a85))) (q (q (w 0x1d6005801708be 0xf9408081310245 0x1eb4001809f00ea 0x2c038801708be) (w 0x149a001c45908ba 0x28c001400b8b66 0x118c2e5400388b2 0x1ca203ac4ef00e3)) (q (w 0x217c00a40038006 0x56a048c5b30006 0x58204dcb5501c2 0x155c057801f0692) (w 0x24445b80810ce6 0x117c12a85df0916 0x31e30784e3073a 0x22f43cf82e50885))))) (q (q (q (q (w 0x38602286370b66 0x1dda063c45d018d 0x50404d40e181c2 0x26e00180150b66) (w 0x2043ba800f01c1 0x117402e80690136 0x26e063848b0c1e 0x31e0cc8b8d0245)) (q (w 0x14ec10d839d0f11 0x231430584870a7a 0x162c251854d0d62 0x24ec15484530402) (w 0x1b4412386c50006 0x7bc09140e984a2 0x13fc4d481ad01d2 0x122c2d984c30b02))) (q (q (w 0x28422e80030972 0x3a622f87ad054e 0x99410d81a30f11 0x18dc0d68431024a) (w 0x117c3d682a7008a 0x31e2d980c681eb 0x1eb41ec83dd01d1 0x1f3a074c3d708be)) (q (w 0x3a407a4101904a 0xa9c05080c70202 0x12e4048848b002a 0x1174001809b07ae) (w 0xbac33b888a8137 0x38c074c2550d1a 0x38e03f80790986 0x197c2778355080d)))) (q (q (q (w 0x1dec23185d70b96 0x19c3bb83dd01c6 0xef4040807900fe 0x954346845d0136) (w 0x26e22f80910f5a 0x204033800f0eed 0x1eb404d845d00ba 0x26e245845f0122)) (q (w 0x3e665e831b01f1 0x1eb204dc5630135 0x17f2087c45f04f6 0x20410d8aed009e) (w 0x4c600c84d6809f 0x4c20a0c0811195 0x2041b841318b66 0x6fa0aac8b706ea))) (q (q (w 0x69a0adc003053e 0x2cc2e585eb09de 0xa9c05783490682 0x1a6434283c900ba) (w 0x1db412382550102 0x540d787910f1a 0xcc2059c39d0006 0x48c3fb83db041e)) (q (w 0x56c22f87ad07be 0x2b2a0b0c003002a 0x60e00180150c4a 0xa8c2c684b50f91) (w 0x29244ec41878006 0x64600183d70776 0x68c17582b10cbd 0x1a42b541a1801e))))))) (q (q (q (q (q (q (w 0x1eb427183df02c2 0x94436882550bbe 0x15d4221416188be 0xbc41b38c25039a) (w 0x49425f85491b26 0xf6c08983a9041e 0x1a412786ad0b66 0x80c20d87ad00ba)) (q (w 0x540ad87b302c2 0x117c04d845d0006 0xbc419541a78262 0x644242852b0fa6) (w 0x1eb41eb818706d6 0x93c35682510da2 0x3094178418788be 0x19641d481250946))) (q (q (w 0x1a420d83db0226 0x69c0c3805d0406 0x1eb412786ad0246 0x56c22e87b308be) (w 0x26c0988003002a 0x68434684628323 0x1fa43c680b504aa 0x26c0d3c7d111e2)) (q (w 0x117422f87ad0262 0x60e04d81828357 0x121461289df0a75 0x117c3d6839d0f6a) (w 0x93c35682510da2 0xc1518d15024a 0x4c40c187af0242 0x60e0d5819108ba)))) (q (q (q (w 0x106c16b82df04cd 0x14ec20a80eb0a9a 0x9441ce81010da2 0x1e7c3c580f30f9e) (w 0x26c3d6845d0306 0x26b20c1c13108be 0xa8c4ec80270032 0xc1eb83df0f76)) (q (w 0x1174241806900ba 0xc00a860f0033 0xc00a85b3107a 0x52013c1830f62) (w 0x61404d8003028e 0x12c20a3c0270262 0xbc423084310196 0x106c2d4845d1216))) (q (q (w 0x14c42518379059a 0x16ac0cf819b0a5e 0x93c0a386ad03da 0x26c00180150b66) (w 0x117c01387ad0262 0x51e1478a3c8197 0x1ddc07982510da2 0x4c404d80cb0f16)) (q (w 0x32e22f80270f5a 0x177c07280a1018d 0x12c40d140c784aa 0x1c1406340e58fa2) (w 0xc00a87bb03a6 0x60e1eb845f0f5a 0x61622f87ad07be 0x19c03c80750ef5))))) (q (q (q (q (w 0x1a3434287ad16f6 0x8b419f83410782 0x61403ac05d0406 0x9c3d6845d01ca) (w 0x26c12a86850196 0x60a0c2c13108be 0xe740708b7b0ae2 0x6143bb845d0f9e)) (q (w 0x117c3d682550d0a 0x582013c0cb004e 0x11743d681a7030e 0x540ad809b0246) (w 0x32e22f81310006 0x30e42a484f705e1 0x9341d48125092a 0x106c1ed8113041e))) (q (q (w 0x32c02e820300d2 0x93c3568123052a 0x69c001801502b6 0x117412886d10f5a) (w 0x26c22f8131004e 0x1e403f80708197 0xe74195807189de 0xb4271856b0fee)) (q (w 0x1fe3d683dd07be 0x14ac3e983bf07fd 0x49424883070926 0xa8c2c68d150946) (w 0x177c00183d700fe 0x93c35682550d1a 0x4c422e87ad034e 0x32c090809b08be)))) (q (q (q (w 0x12142a682ca80ff 0x1f643fb85a3073a 0x1e8a089c41b1b2e 0x1f52090c7d30092) (w 0x13da024c7a50092 0x12429a869719f6 0x12142a283510cce 0xd8c12786ad0242)) (q (w 0x12622e8203055e 0x22fc2a6820f06cd 0x44c090c2a31872 0x17410180690092) (w 0x69c065818900fe 0x117400180150f5a 0x117c04d8131004e 0xc00c801480ff))) (q (q (w 0xa8c25e858c8033 0xc1eb83df0f76 0x3c3e840cb823a 0x12409087ba801f) (w 0x32c02e8069001e 0x1fc30780190312 0x9c001801508ba 0x3e3d881310136)) (q (w 0x36f400f81b90741 0x19cc0a081330a82 0x2a424a40198436 0x1e3a00fc2510da2) (w 0x1f4c3bd87a310ba 0xcac03883fe8093 0x117c3d6839d0166 0x1e2400c877480bb)))))) (q (q (q (q (q (w 0x16cc024848500ba 0x95434685df048e 0x94436880450c6e 0x117400f87ad01ca) (w 0x26c0988027001e 0xe04157401988be 0x117400f801907ba 0x1eb4098809b004e)) (q (w 0x1e2a00cc45f001e 0x643bb80f3028e 0x4c404d82510da2 0x6622f800f0f5a) (w 0x16cc0408129018d 0xa4063401f8006 0x1ab42c3898d0946 0x31a2013c3d7049e))) (q (q (w 0x14cc01387750a9a 0xc00a87bb003e 0x117c3d682510da2 0xf7c013c3d708ba) (w 0x1eb422e80e50032 0x26c007813108be 0x1a1422e80e500ea 0x1eb4098809b04aa)) (q (w 0x7a014c45f001e 0x1f3c1ce80e10af2 0x64014877708ba 0x954342800f0f5a) (w 0x158c22f8003002a 0x2e7c118400f88b2 0xe743bb88b71156 0x117c00780170f5a)))) (q (q (q (w 0xcc5d280fc8033 0x1eb41ce80190102 0x66020845f001e 0x1dd403380330f11) (w 0x2e2422e80410032 0x117c69a84ff03ee 0x6600780170006 0x1ddc0d6851b0341)) (q (w 0x40200fc2550d1a 0x7c04086730346 0x7e3d682550bbe 0x1e1200dc01b001d) (w 0x117c3d6801b009e 0x117c00283b68037 0x6c3d74029801e 0x6622e80190052))) (q (q (w 0x7d44bb80970245 0x39c2948003010a 0x6622c800f0032 0xe7411881550059) (w 0x534339401b8f5a 0x1dd403387890fb6 0xc2400dc9090036 0xc64046898f09fe)) (q (w 0x1ec422f80170f5a 0x3c0018d350082 0x2c1e5801a8053 0x23402080290246) (w 0x1ec400b87ad0632 0x22c00780031a6a 0x5e41a6400b88be 0x2c62c862d131e))))) (q (q (q (q (w 0x3c00b80030116 0x7c03380f48017 0x643d8848b002e 0x41200dc45f001e) (w 0x1eb43a1810f065a 0x117c0078005002e 0xa62bd8706803f 0x5c18c877d00e6)) (q (w 0x2841eb81988067 0xcc04080fd068a 0x117c3d6839d003e 0x73434081110f6a) (w 0xc15282f5066a 0xe1c166401f801e 0x44400f87d50e22 0x1448480030d02))) (q (q (w 0x10da00fc45f001e 0x5c63e82f702f2 0x7c0914033801e 0x7e00780030cea) (w 0x2c00d80330062 0x117400780190f62 0x50c22e80d28017 0x3c00187b10016)) (q (w 0x2e00189c908b2 0xe741ff80e30ae5 0x1ebc3d887850ee2 0x117c00780170f5a) (w 0x16aa00cc45d0016 0x7d41038977114a 0x540738529010a 0x294611401b8006)))) (q (q (q (w 0x16cc0fb862d023e 0xcc22f800f000a 0x9a018c003002a 0x1ec407282030276) (w 0x141db82470d32 0x640188003002a 0x5c3d6800b0036 0x7a005c45f001e)) (q (w 0x1ec400589090556 0x117c0028031076e 0x3c00d80190066 0x116422e8003002a) (w 0x812007c2290017 0x2c1bf81231692 0xf7c16483b48033 0x1edc35183b4803f))) (q (q (w 0x1e243c68795005a 0x9e22f800b0f16 0x6942d4837505c1 0xc00a845f03d6) (w 0xb403281c6805b 0x48c2d9832b0836 0x541ff80691982 0xb7c3d8800b0006)) (q (w 0x1eb405a80eb05ae 0xc00a8019004e 0xba404a402d88be 0x9041d985950702) (w 0x134c09d83b50526 0x1f6427187d50176 0x1b7401687cf0fa2 0x22ec32986990d8a))))))))) (q (q (q (q (q (q (q (q (w 0x117c3d68987048e 0x2c048800f0032 0x1e92016c003002a 0x1e743d087a9003e) (w 0x64013802d0f3e 0x1eb40018015001e 0x3e005809108be 0xcac20d81a90f79)) (q (w 0x27c09187ad0592 0x3c3c2822b08be 0x3e3d787b10016 0x158c007800b045d) (w 0x660498002801f 0x3e00580ab001d 0x1d4a00fc00b0889 0x22dc1ef884d13b6))) (q (q (w 0x1eb4101804509c6 0xb6005809c804f 0x2c2d9894b059d 0x304068403182f2) (w 0x16cc0918179038e 0x117c1e94033803e 0x2c1e940418016 0x52024c45f001e)) (q (w 0x27c00780030066 0x1df2019c00b0092 0x19c3bd87810052 0x9542ef82a70ce6) (w 0x7ac024802d01e2 0x71c0508225039a 0xc420087ad18a6 0x16cc09181790602)))) (q (q (q (w 0x3c019801f08be 0x7e0058003002a 0x3c00f809f0081 0x11d200fc7b10016) (w 0xa600f800f0016 0xa4091809f004d 0xc00a80c9002e 0x14484801b0016)) (q (w 0x2e22f800f003e 0x6600182ab0031 0x7c00c800b0f61 0x11740018015001e) (w 0x2e2af81368007 0x1dd2001c4590005 0x1ddc3b6873d01de 0x5610d813e801f))) (q (q (w 0x1e5422386010f2d 0x7941c385ec8033 0x7e00186e08037 0x1e5422382370f15) (w 0xa60b6881e804f 0x1e4334823b0755 0xffc175841d0702 0xa243bd832b09a6)) (q (w 0x2d414088bd050e 0x11a40af8780805b 0xce2ea86188063 0x78c005404182ea) (w 0x1e02005c2db05b2 0x2c2a84015802a 0x12616e82b28017 0xc00f813d0f75))))) (q (q (q (q (w 0x1760018964809f 0x1144032cbff0eb5 0x178410d80b5089a 0xc0304067808a) (w 0x1ce001813c80e3 0x10a017c21f005d 0x15441ac83e70aa6 0x1db4223802702be)) (q (w 0x194c36e8073004f 0x1e2c3c88789048e 0x1742c8801f0f2a 0x1d603c80e88087) (w 0x5d2015c0030055 0x172c30c82110cd6 0x1dc01082db0baa 0xac3bf84510722))) (q (q (w 0x1ff440c80b5000e 0x91c32980450fb2 0x9a2015c2550bbe 0x107429c853703b6) (w 0x84501840d0536 0x1a3412386dd0046 0x1fe12786ad04aa 0x1642f4866106b5)) (q (w 0x35f201fc5eb007e 0x23bc5e582d905b6 0x1d403f803f01fe 0xffc175801b000e) (w 0x1dd40d6877d094a 0x7c12386c50ef2 0x11440da8064807f 0x494006814b151e)))) (q (q (q (w 0x7341c182d905b6 0x57c140855110d6 0xac039803f0436 0x93c2ed82470ca6) (w 0xd7c33b400d803e 0x1c20a858900f2 0xac0be87ac8057 0x1f3c08083ff00d2)) (q (w 0x164412a868d001a 0x1c402184c300ba 0x1e440138788801b 0x91c36e86530f2a) (w 0x17ac19b8608804f 0x13ec228816b02e2 0x1dfc05a807d00ee 0x194c3ec87f71032))) (q (q (w 0xfe12a85df048e 0x10e227806f0ef9 0xba02cc003113d 0x113401d802d0516) (w 0x2402c875b11de 0x1dec3bc877507fe 0xfc02180450bc2 0x340278591004e)) (q (w 0x17aa016c05d003e 0x1ed4547845102e2 0x78c16c807d00ee 0x1342a8826103be) (w 0xb410d815f0502 0x9c01f80430036 0x91c3298591009e 0x174006824f0bb6)))))) (q (q (q (q (q (w 0x87c5ae401b803e 0x113401d84df05b2 0x1d6a013cbcb01b6 0x13dc013802d80b2) (w 0x1e2c3f287dd0fc2 0x1b1400d87cf0fbe 0x178412786ad048e 0x7c02e800d008a)) (q (w 0x6e01487e8801b 0x57c140804d0015 0x194c3f587790436 0x2e12785db048e) (w 0x3600180610019 0x25e2013c0d703c1 0x2c8c0f481e10512 0x153c16f813908d2))) (q (q (w 0xa63c587e50fce 0x1f646cb80b500c5 0x106c17c402f900a 0xbc26784d900a6) (w 0xbe3ca880505be 0x58c12184ad0095 0x111c26c83ed0aa2 0x1cc26780190eda)) (q (w 0x194c3cb878d0a9e 0x2a3a01fc2470dba 0x7540ee82d900fa 0x542a880f9093e) (w 0x153c27640158f02 0xc426c8165002a 0x1cc0d784cf09ae 0x130c017803f0382)))) (q (q (q (w 0x176c12386e90ca6 0x7c02285e1049e 0x91c32986e90052 0x13f428884c3001a) (w 0xfb411a8162802b 0x1b1436e86e907ce 0x12942a782470d2e 0x1e543c887970f1a)) (q (w 0x3400a8a448053 0xbe62f87ac802b 0xb34270837d0715 0x199468781fb0486) (w 0xfe314862b0c4e 0xf9c41b835d0599 0x640b182ed0096 0x96414085510256))) (q (q (w 0x14f402f803f0442 0x1b4c35c8b2303b6 0x144432d86dd0d5a 0xb2c123824f130e) (w 0x14ac01480450a9e 0x1e543c787970f1a 0x19c33f83a48033 0x49403b83af0bb2)) (q (w 0x150429e82d905b6 0x4ac0e6820b1026 0x86c140855116d6 0x1b4c03987810062) (w 0x93c32d86370d5a 0x20143fc8045090a 0x3400a80190fe2 0xa240134029803e))))) (q (q (q (q (w 0x125c374842f050e 0xb7c123846904d6 0x1de40ed883e804f 0xa1c14483270a66) (w 0x1ab4217842b0502 0x125c01386dd0dd2 0xb7c123824f04d6 0xa43dd80730a9e)) (q (w 0x3400a80190a22 0x4f44024027803e 0x1a41e840298006 0xa04105823702b2) (w 0x30f401487810436 0x91c36e88050ffe 0x136c4da8d128053 0x1fdc3fe895f099a))) (q (q (w 0x91c37486c50fde 0xfe10c87f28063 0x1fac41f848503b5 0x10ac0c9803f0696) (w 0x2c8c13581e1085e 0x4e40a780310a9e 0x1ab401482df08d2 0x93c32986dd0dd2)) (q (w 0x7c00c8027048e 0x20fa00cc015001a 0x53c53e8027875a 0x1adc59181db064e) (w 0x1ba435686b9092e 0x11a416586530dba 0x91c127898705be 0x1f943ee87e70a9e)))) (q (q (q (w 0x6407987df0f16 0x3600f800d002a 0xae42638d8708ed 0x176436086d904a6) (w 0x93c36982d905b6 0x5ac0c984c6802b 0x54c0a583068033 0x121424b8443002a)) (q (w 0x1c01185d4802b 0xaec15c82a708ee 0x46c36c8253043e 0x1b4c16c82db0bb2) (w 0xd42ea4023849e 0x79c01b806d00d6 0x32f2014c11b0ba6 0x25cc00640318232))) (q (q (w 0xde10f83aa806b 0x1bb40fc819506c9 0x129414382890636 0x1b9c3db403f84ba) (w 0x169c2d4854d09b2 0x130c3d9803f087a 0x19ac459403f85ae 0xa2021c00304ba)) (q (w 0xa8439a84ad12ba 0x15341eb8d4702c6 0x10c21e85a707d6 0x91c36e86530f66) (w 0xb6416b82550bbe 0xfaa014c44305b6 0x1d0c21e81091776 0x1b1416e803f0052))))))) (q (q (q (q (q (q (w 0xa600182470dba 0x158201fc27f0091 0x8e4240804389b2 0xfc181843d021a) (w 0x7940ec81df0e02 0x1b1439a8731094a 0xa241458287048e 0x87c020403f8006)) (q (w 0x6cc0c58021000e 0x177c024860d062a 0x10602285e104aa 0x1eb405a802b102d) (w 0x11fc04c83f70f5e 0x1043a1843d0212 0xa424b8325007e 0x177c01a87bb0986))) (q (q (w 0x3400f82550d1a 0x7e2014c0030f0a 0xde43d987b7094a 0xc6c3948743055a) (w 0xb7412386c50516 0x4600881348057 0x13dc2428603091e 0x1d34252866b03c6)) (q (w 0x16b201fc25d11f2 0xf5c2a6847d0086 0x1ecc25282931a8e 0xc401f843d0f6e) (w 0x91c36e86c50ca6 0xb5c12786ad0bb6 0x110c16d82d905ba 0x1eda018c0030056)))) (q (q (q (w 0x11fc3d983d70526 0xc43a1843d0212 0xae00182dd0056 0x764301801113e1) (w 0x1cc424284f70032 0x102008c7330e6a 0x1d0c0538315006e 0xa2414380450bc2)) (q (w 0x8e200cc325092e 0x1ecc3db84a508e2 0x4400c843d055a 0x1544143828b0512) (w 0xa40158497064a 0xd43dd800d0f0a 0x1ab412386c50ca6 0x7c4c386b9049e))) (q (q (w 0xfdc3d640118f7a 0x1e54268808e8033 0x10fc24740298ffa 0x29f42aa8669094e) (w 0x121415f88ed099a 0x53c01487f709b6 0x125c48386af0d76 0x1ff416f86cf08d2)) (q (w 0x1eb2014c7ef0f2a 0x139c08d86db02fe 0x111c1f4828909ca 0x1b740b1863f1646) (w 0x91c25283d70ca6 0x153c3c687910d2e 0x83c36d802e8057 0x145408d84f102ba))))) (q (q (q (q (w 0x64c16f87eb09a2 0x83c65c802e8063 0x134441584f10762 0x1b743b8803109d6) (w 0x9d40a780450bc2 0xda424b82870502 0x1ba40f081930d6e 0xa42a782df048e)) (q (w 0x76c013402f88d2 0x136c3f584850596 0xda40c98729005e 0x53c143828b03c2) (w 0x1adc36e86e90d5a 0x91c1278469092e 0xa401582df0a9e 0x4400f8035001a))) (q (q (w 0x8243a0400d8f32 0x1e0c0508117014e 0xb0c3c240118006 0x9e00180a10832) (w 0x1bf2014c003039d 0xb6c511402b8006 0x36c477849b05b2 0x9643ef80590eb6)) (q (w 0xbe15387ad00f2 0x23bc16c82db14e5 0xbc61f875b01b6 0x1eb403c802b0f6e) (w 0x34153804f0052 0x9c3c287bb00ba 0xc0e782a6801b 0x1eb433987708053)))) (q (q (q (w 0x3412a85df0052 0x604351400d804e 0x360068798804f 0x10d434880090b95) (w 0x118c06c8545043e 0xac3ef80f30662 0x1a34369888b06be 0x3b412a824f082a)) (q (w 0x11043c5801f028a 0x1443d6839d01f6 0x3ec2338101001a 0x37c0064029801a) (w 0x106c4cf870c805f 0x1443d680e7082a 0x3401787af01ee 0x158c00640298052))) (q (q (w 0x164c19086ec8063 0x5ea01ac82b0526 0x1eca01bc2870ab6 0xe4c2fb403f803e) (w 0x7e2020c0030aee 0xf5c1bc82930642 0x39c21e83610902 0x1edc3de8003094a)) (q (w 0x10412386c502ae 0x34018803f0f76 0xf8c11988688087 0x20ec0db8037067e) (w 0x1e1416f8a8d01ba 0x1b74329840f073e 0x1142f082470dd2 0x65c2c9839a806f)))))) (q (q (q (q (q (w 0x109401a83e30712 0x3dc3d68037084e 0x91c36e86c501f6 0x10c3db84a500a2) (w 0xa43dd802f0082 0x1ebc006803f0062 0x3402d8030801b 0x78c08a400d8f32)) (q (w 0x2b45ae402984fa 0x19c43f8402f8162 0x334c36f87808063 0xd6299877b0efa) (w 0x354409780130fe1 0x176c01a821b09f6 0x7c0308013849e 0xd63da8003002e))) (q (q (w 0xbcc01bc5d50c9d 0xf401d8057042a 0xffc22682d5031e 0x1dd40d684d5018a) (w 0x5b418c8779001e 0x5c08580450bc2 0x245c6a8400f803e 0x3c10d84fb089a)) (q (w 0x17840098591006a 0x5c12780450bb6 0x1d6c11787b5003e 0x1bf4001889f002e) (w 0x11c153400f8006 0x3a009c49b05aa 0x1564044400f80ba 0x3e0078784806b)))) (q (q (q (w 0x84c01a834102dd 0x99427984a9043a 0x1db43c6812f037a 0x93c35685db0f1e) (w 0x46400e87ac806b 0x6200ec00f0102 0xa9a00cc1190102 0x10e4209401d803a)) (q (w 0x2d405387af0e86 0x1dc201fc0030142 0x1e1401f8017003a 0x354117401d801e) (w 0x7402887ad0102 0x1e1401f80170ee2 0x640e8401d801e 0x177c153867300d2))) (q (q (w 0xc3c2803f04aa 0x64073801c8033 0x3e00b800f0ee2 0x8542448405058d) (w 0x233a00bc0450bc2 0x6bc04340038006 0x7602887ac8033 0x994289808316a1)) (q (w 0x84083403f825e 0x355a020c78d109e 0x10410d82db007e 0x36c01488ef047e) (w 0x188c123865303b2 0x93c36980450c6e 0x5dc02b8032807f 0x98c0108007031a))))) (q (q (q (q (w 0x4bc4278b6b04be 0xb640938d568043 0x1e3410d82db16d6 0xce0ec80cd0042) (w 0x860ec80210199 0x144c13280070b95 0x59c6ab85d3025e 0x9f413b80250582)) (q (w 0x86c00e8033063a 0x18dc5068264800f 0x4bc3d683f9008a 0x1fc401f873b0067) (w 0x194c2b884d1142a 0x172a020c21b048e 0x9942898083004a 0x30c3ea40258a0e))) (q (q (w 0x6c4328404389a2 0xb7c32d86370bc2 0x1260078798808f 0x13e2025c24b0fd5) (w 0x240b78607043a 0x67413b89b9031a 0x15a409784a50952 0x6f43c787830f22)) (q (w 0x964007878d0a56 0x11431182470ca6 0xac12786d30d5a 0x14545ed4009805a) (w 0x1e8c10684f50ada 0x13e12c87a10f4a 0x1fa4399803f0065 0x24027821b0fe6)))) (q (q (q (w 0x1ab412886b9005a 0xac0228623049e 0x28543fb8571001e 0x91c32987f3009a) (w 0x1ae40168009009e 0x188c12786ad04a2 0xce007802b008a 0x4bc2b6831b16d5)) (q (w 0x245a01fc21b0646 0x4b426c80b703ae 0xa44dc81730236 0x2c47c81d911de) (w 0xb6416d803f0fd6 0x5b427d832305ae 0x2410d804f0066 0x1b143298259001e))) (q (q (w 0x11431b8623048e 0x94435c824f0d5a 0x262c8802d0056 0x188c007804f0f05) (w 0x1ae412786ad008a 0x2e016802b04a2 0x5bc2a0823d0595 0x20c03d89b90782)) (q (w 0xd409789310952 0x14ac0de878f0f22 0x11431182590f1a 0xac12786d30d5a) (w 0x82014c00b005a 0x1fcc3f480070502 0x18dc31182470ca6 0x93c36980450bc2)))))))) (q (q (q (q (q (w 0x1644005802d0056 0x1e004801d0052 0x5b401f84b103fd 0x2400e8029000e) (w 0x11431b862304b2 0x26aa003c00b005a 0x1e3c3c887970292 0xb401582470d8a)) (q (w 0xb9a004c0070016 0x96400787f30082 0xb401582470ca6 0x8600480070016) (w 0x86c0b6803f0061 0x4bc012801c8053 0x1fa4010804705be 0x2410d80290ff2))) (q (q (w 0x1784016800b000e 0xac02286230c6e 0x3c0064007803e 0x1c12c822e8013) (w 0x1fcc26887f8800f 0x1e02e80068017 0x45c01382c90f59 0x3c3c187ab0f3a)) (q (w 0x7f2006c00f0f3e 0xb640814021801e 0x11406d88ef0c46 0x1c3b8402583b2) (w 0x83c0348226804f 0x190c00882c7054e 0x842ac89870f56 0x3c3c187a10f46)))) (q (q (q (w 0x9c3db802d0056 0x436b82528023 0x601e803b19fe 0x3c3c280710c35) (w 0xf401b4029805a 0xd5c26f821f05e6 0xb5424d801701de 0x45c3ce847709aa)) (q (w 0x1e8c010879f041a 0x3c3c187a50f42 0x5e014802d0056 0x2bc1d180570a81) (w 0x36c368823f0002 0x14ac2b48789130e 0x15c4003800f0f22 0x6016802b0012))) (q (q (w 0x1f4c07483470685 0xaf41978493019e 0x46c19484a902da 0x19b412786ad16ba) (w 0xec01e8cff0b9e 0x1eb400c87328043 0x126c153807900d6 0xb4004821f015a)) (q (w 0xb6c010801a8033 0x76406d88ef047e 0x114311802d000e 0x54401182c48043) (w 0x1fcc02589a9002a 0x6401087eb0cfa 0x11432186b90c46 0x242b8800f130e))))) (q (q (q (q (w 0x4016802b004e 0x164400ac029002e 0x46c2aa8666802f 0x5a428c89b506f6) (w 0x36c11f84c50842 0x1e242ac84db1356 0x1e443c6852b0ad2 0x1b1435680430f1e)) (q (w 0x91c127828d002a 0x34016802b001e 0xba006c0170052 0x4c19482d905b6) (w 0x1ecc0ec80db02da 0x1edc3da87990f0a 0x4e0168007001e 0x26400f800d0056))) (q (q (w 0x12140a88022801b 0x56022862302da 0xb6416d801b0f6a 0x11406d88ef0c46) (w 0x15c4003800d0002 0x7642c8802b0012 0x600f802d0092 0x23bc00580150fe1)) (q (w 0x15c400884d101b6 0x1e14016802b0012 0x92005c7b70002 0x7643c28ab310fa) (w 0x122c12386530092 0x1c3db80010016 0xac009802d0056 0x3c2b14001803e)))) (q (q (q (w 0x34bc38640078002 0x1c02480f7091a 0x40738009001e 0x25bc067400180ba) (w 0x2003c1d911de 0x2fb40004009817a 0x600280008017 0x161d3800b0145)) (q (w 0x2420d83a70599 0x263d88c8905f2 0xe00e80bf0005 0x335c003800b0f31) (w 0xabc16687bb07ae 0x1ca412a888700aa 0xc00487af0532 0xe4386838f0f62))) (q (w 0x1743db836f06f2 0x40028204800f 0x1ebc00385630172 0xee412a80090d0a) (w 0xde41c787b10006 0xb401c836f0e1a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h79 h95 h97 h103 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577744 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4165,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1226,Z2276,Z3467⟩,⟨(R u15 Z531 15),Z1401,(R Z2485 u128 128),Z3716⟩,⟨Z793,Z1534,(R u127 (R u103 Z2840 103) 127),Z3895⟩,⟨(R (R Z1070 u69 69) u81 81),Z2028,(R Z3096 u59 59),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1256 u17 17),Z2332,Z3542⟩,⟨Z618,Z1429,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3762⟩,⟨(R u82 Z910 82),Z1623,(R Z2884 u55 55),Z3918⟩,⟨(R u82 Z1113 82),Z2080,Z3222,Z4073⟩⟩,⟨⟨Z353,(R u18 Z1303 18),(R Z2378 u106 106),Z3589⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R Z1469 u31 31) u61 61),(R (R Z2699 u100 100) u114 114),Z3817⟩,⟨Z961,Z1766,(R (R Z2938 u59 59) u61 61),Z3946⟩,⟨Z1168,Z2185,(R u63 Z3270 63),Z4115⟩⟩,⟨⟨Z497,(R (R Z1364 u31 31) u59 59),Z2435,Z3633⟩,⟨(R u15 (R u7 Z729 7) 15),Z1507,Z2761,Z3861⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z2992,Z4028⟩,⟨Z1199,Z2230,Z3339,Z4137⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1231,(R Z2299 u61 61),Z3493⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1412,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨Z816,Z1539,(R u127 Z2847 127),Z3902⟩,⟨Z1076,(R Z2033 u39 39),(R (R Z3119 u123 123) u128 128),Z4055⟩⟩,⟨⟨(R u1 Z213 1),Z1265,Z2339,Z3559⟩,⟨(R u15 Z622 15),Z1436,Z2654,Z3774⟩,⟨Z924,(R Z1631 u31 31),Z2901,(R u97 Z3927 97)⟩,⟨(R u82 Z1120 82),(R Z2089 u33 33),(R (R Z3227 u125 125) u128 128),Z4077⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1319 82),(R u63 Z2385 63),Z3595⟩,⟨Z694,Z1478,(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨Z970,(R u34 Z1801 34),(R (R (R Z2963 u105 105) u113 113) u125 125),Z3952⟩,⟨(R (R Z1180 u71 71) u95 95),(R Z2196 u59 59),(R u63 Z3274 63),Z4121⟩⟩,⟨⟨Z512,Z1370,Z2456,Z3641⟩,⟨(R u15 Z778 15),Z1513,Z2773,Z3873⟩,⟨Z1027,(R u34 Z1922 34),(R (R Z3012 u106 106) u114 114),Z4032⟩,⟨Z1210,Z2236,Z3384,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1236,(R (R (R Z2323 u101 101) u105 105) u125 125),Z3500⟩,⟨Z588,Z1420,(R (R Z2616 u55 55) u59 59),Z3742⟩,⟨Z820,Z1545,Z2859,Z3908⟩,⟨(R u18 Z1087 18),(R u103 Z2047 103),Z3177,Z4061⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R Z1283 u81 81),Z2345,Z3575⟩,⟨(R u15 Z632 15),Z1440,Z2665,Z3793⟩,⟨Z936,Z1649,(R Z2909 u128 128),Z3934⟩,⟨Z1130,(R u34 Z2128 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u97 Z4086 97)⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1329 82),(R u63 (R u15 Z2398 15) 63),Z3613⟩,⟨Z704,(R (R Z1496 u95 95) u125 125),(R (R Z2748 u113 113) u125 125),Z3835⟩,⟨(R u18 Z982 18),(R u34 Z1811 34),Z2968,Z3958⟩,⟨Z1186,(R (R (R Z2220 u99 99) u105 105) u123 123),Z3321,Z4127⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z1392 u95 95) u123 123),Z2461,Z3661⟩,⟨(R u15 Z782 15),Z1525,Z2781,Z3879⟩,⟨Z1043,(R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103),Z3071,(R u97 Z4037 97)⟩,⟨Z1214,Z2242,Z3445,Z4157⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1247,(R (R (R Z2328 u101 101) u105 105) u125 125),Z3524⟩,⟨Z604,Z1425,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3758⟩,⟨(R Z827 u79 79),Z1606,Z2878,Z3914⟩,⟨(R u82 Z1103 82),Z2067,(R Z3199 u61 61),(R u97 Z4066 97)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u18 Z1290 18),Z2359,Z3581⟩,⟨Z638,Z1452,Z2682,Z3803⟩,⟨(R Z941 u17 17),(R (R Z1656 u95 95) u128 128),Z2932,Z3938⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,(R u63 Z3266 63),(R u97 Z4098 97)⟩⟩,⟨⟨(R u1 Z421 1),Z1341,(R u127 (R u103 Z2416 103) 127),Z3618⟩,⟨Z718,Z1501,Z2753,Z3849⟩,⟨(R u82 Z998 82),(R (R Z1874 u33 33) u39 39),Z2977,Z4019⟩,⟨Z1191,Z2224,Z3328,Z4131⟩⟩,⟨⟨(R u15 Z525 15),Z1397,Z2474,Z3691⟩,⟨(R u15 Z786 15),Z1529,(R (R Z2804 u102 102) u114 114),Z3883⟩,⟨Z1051,Z2011,Z3091,Z4044⟩,⟨Z1222,Z2259,Z3460,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4166,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1227,Z2283,Z3488⟩,⟨Z532,Z1402,(R Z2486 u128 128),Z3719⟩,⟨Z796,Z1535,(R u127 Z2841 127),Z3896⟩,⟨(R (R Z1072 u69 69) u81 81),Z2029,Z3112,Z4050⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1259 u17 17),Z2333,Z3543⟩,⟨(R u15 Z619 15),Z1430,Z2647,Z3763⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1628 u31 31),Z2892,Z3923⟩,⟨(R u82 Z1114 82),Z2083,(R (R Z3224 u125 125) u128 128),Z4074⟩⟩,⟨⟨(R u7 Z363 7),(R u18 Z1305 18),(R (R Z2380 u102 102) u106 106),Z3591⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R (R Z1470 u31 31) u61 61),Z2700,Z3823⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1768 u33 33) u39 39),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),(R u97 Z3948 97)⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2191 u59 59),(R u63 Z3271 63),Z4118⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R Z1366 u31 31) u59 59),Z2446,Z3635⟩,⟨(R u15 (R u7 Z735 7) 15),Z1509,Z2762,Z3864⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),Z2995,Z4029⟩,⟨Z1200,Z2231,Z3341,Z4138⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1232,(R Z2300 u61 61),Z3495⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1413,Z2594,Z3737⟩,⟨Z817,Z1540,(R u127 (R u103 Z2849 103) 127),Z3903⟩,⟨(R u18 Z1077 18),(R Z2034 u39 39),(R (R Z3120 u123 123) u128 128),Z4056⟩⟩,⟨⟨(R Z270 u2 2),Z1268,Z2341,Z3560⟩,⟨Z628,Z1437,Z2655,Z3784⟩,⟨Z926,Z1643,Z2904,Z3929⟩,⟨(R u82 Z1121 82),(R u34 Z2119 34),(R Z3228 u125 125),Z4078⟩⟩,⟨⟨(R Z402 u71 71),(R u82 Z1322 82),(R u63 Z2388 63),Z3596⟩,⟨Z695,Z1479,(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨(R u18 Z971 18),(R u34 Z1802 34),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z3955⟩,⟨(R (R Z1181 u71 71) u95 95),Z2203,Z3317,Z4122⟩⟩,⟨⟨(R u15 Z513 15),Z1381,Z2458,Z3642⟩,⟨(R u15 Z779 15),Z1514,(R Z2776 u50 50),Z3874⟩,⟨Z1032,(R u34 Z1924 34),(R (R Z3015 u106 106) u114 114),Z4033⟩,⟨Z1211,Z2239,Z3385,Z4154⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z1239,(R (R Z2324 u101 101) u105 105),Z3506⟩,⟨Z590,Z1421,(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨Z822,Z1546,Z2871,Z3909⟩,⟨(R u18 Z1089 18),Z2057,Z3194,Z4062⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R (R Z1285 u73 73) u81 81),Z2354,Z3577⟩,⟨(R u15 Z633 15),Z1442,(R Z2671 u50 50),Z3794⟩,⟨Z937,(R Z1653 u95 95),(R Z2910 u128 128),Z3935⟩,⟨(R u7 Z1132 7),(R u34 Z2134 34),(R u127 Z3260 127),(R u97 Z4092 97)⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1331 82),(R u63 (R u15 Z2401 15) 63),Z3614⟩,⟨Z707,(R (R Z1497 u95 95) u125 125),(R (R Z2750 u101 101) u125 125),Z3837⟩,⟨(R u18 Z983 18),(R u34 Z1812 34),Z2969,Z3959⟩,⟨Z1187,(R (R Z2221 u99 99) u123 123),Z3323,Z4128⟩⟩,⟨⟨Z521,(R (R Z1393 u95 95) u123 123),Z2465,Z3663⟩,⟨(R u15 Z783 15),Z1526,Z2788,Z3880⟩,⟨(R Z1044 u17 17),(R u103 (R (R Z2008 u71 71) u101 101) 103),Z3085,Z4039⟩,⟨Z1215,Z2243,Z3449,Z4158⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z1248,Z2329,Z3538⟩,⟨Z610,Z1426,(R (R Z2642 u113 113) u123 123),Z3759⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1617,(R Z2880 u55 55),Z3915⟩,⟨(R u82 Z1107 82),Z2074,(R Z3200 u61 61),Z4068⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R u18 Z1293 18),Z2365,Z3582⟩,⟨Z643,Z1453,Z2691,Z3806⟩,⟨Z948,(R (R Z1657 u95 95) u128 128),(R (R Z2933 u59 59) u61 61),Z3939⟩,⟨Z1156,Z2172,(R u63 Z3267 63),(R u97 Z4100 97)⟩⟩,⟨⟨(R u1 Z423 1),Z1343,(R u127 Z2420 127),Z3619⟩,⟨Z720,Z1502,Z2755,Z3854⟩,⟨(R u82 Z1000 82),(R (R Z1875 u33 33) u39 39),Z2978,(R u97 Z4021 97)⟩,⟨Z1192,Z2226,Z3333,Z4132⟩⟩,⟨⟨Z528,Z1398,Z2476,Z3692⟩,⟨(R u15 Z787 15),Z1530,(R (R Z2805 u102 102) u114 114),Z3884⟩,⟨Z1053,Z2025,(R Z3092 u59 59),Z4045⟩,⟨Z1223,Z2268,Z3462,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z4167,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1228,Z2294,Z3489⟩,⟨Z536,Z1404,Z2499,Z3722⟩,⟨Z814,Z1536,(R u127 Z2843 127),Z3900⟩,⟨(R (R Z1074 u69 69) u81 81),Z2030,Z3113,(R u97 Z4052 97)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1260 u17 17),Z2335,Z3546⟩,⟨(R u15 Z620 15),Z1432,Z2652,Z3764⟩,⟨Z917,(R Z1629 u31 31),Z2897,Z3924⟩,⟨(R u82 Z1115 82),(R Z2086 u33 33),(R (R Z3225 u125 125) u128 128),Z4075⟩⟩,⟨⟨Z394,(R u18 Z1306 18),(R (R Z2381 u102 102) u106 106),Z3593⟩,⟨Z671,(R (R Z1471 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z1769 u33 33) u39 39),(R (R (R Z2960 u113 113) u123 123) u125 125),Z3950⟩,⟨(R Z1177 u95 95),(R Z2193 u59 59),(R u63 Z3272 63),Z4119⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R Z1367 u31 31) u59 59),Z2448,Z3637⟩,⟨(R (R u15 Z747 15) u31 31),Z1510,Z2767,Z3866⟩,⟨Z1023,(R u34 Z1917 34),Z2998,Z4030⟩,⟨Z1202,Z2233,Z3352,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1233,(R Z2302 u61 61),Z3496⟩,⟨Z565,Z1414,Z2598,Z3739⟩,⟨Z818,Z1541,(R u127 Z2850 127),(R u97 Z3905 97)⟩,⟨(R u18 Z1081 18),(R u103 Z2045 103),(R (R Z3122 u123 123) u128 128),Z4059⟩⟩,⟨⟨Z287,Z1274,Z2342,Z3572⟩,⟨(R u15 Z630 15),Z1438,Z2656,Z3787⟩,⟨Z934,Z1644,(R Z2906 u128 128),Z3930⟩,⟨Z1126,(R u34 Z2122 34),(R Z3229 u128 128),(R u97 Z4082 97)⟩⟩,⟨⟨(R Z403 u71 71),(R u82 Z1323 82),(R u63 (R u15 Z2392 15) 63),Z3602⟩,⟨Z699,Z1490,Z2730,Z3830⟩,⟨(R u18 Z972 18),(R u34 Z1803 34),Z2965,Z3956⟩,⟨Z1182,(R (R (R Z2217 u99 99) u105 105) u123 123),Z3318,Z4123⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z1389 u95 95) u123 123),Z2459,Z3644⟩,⟨(R u15 Z780 15),Z1515,(R Z2778 u50 50),Z3875⟩,⟨Z1038,(R u103 (R (R Z2005 u99 99) u101 101) 103),(R (R Z3016 u106 106) u114 114),Z4034⟩,⟨Z1212,Z2240,Z3424,Z4155⟩⟩⟩,⟨⟨⟨Z184,Z1242,(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨Z598,Z1423,(R (R Z2620 u55 55) u59 59),Z3747⟩,⟨Z823,Z1551,Z2872,Z3912⟩,⟨(R u18 Z1094 18),(R (R Z2063 u100 100) u102 102),Z3196,Z4063⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),(R (R Z1286 u73 73) u81 81),Z2355,Z3578⟩,⟨(R u15 Z634 15),Z1444,(R Z2673 u50 50),Z3800⟩,⟨(R Z938 u17 17),(R (R Z1654 u95 95) u128 128),Z2912,Z3936⟩,⟨(R u7 Z1135 7),(R u34 Z2135 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u97 Z4094 97)⟩⟩,⟨⟨(R u1 Z415 1),(R u82 Z1332 82),(R u127 Z2411 127),Z3616⟩,⟨Z712,(R (R Z1499 u95 95) u125 125),(R (R (R Z2751 u101 101) u113 113) u125 125),Z3847⟩,⟨(R u18 Z985 18),Z1860,Z2971,Z3960⟩,⟨Z1189,(R (R (R Z2222 u99 99) u105 105) u123 123),Z3325,Z4129⟩⟩,⟨⟨Z522,Z1394,Z2466,Z3665⟩,⟨(R u15 Z784 15),Z1527,Z2794,Z3881⟩,⟨(R Z1046 u17 17),(R u103 (R (R Z2009 u71 71) u99 99) 103),Z3086,Z4040⟩,⟨Z1216,Z2255,Z3456,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1251,Z2330,Z3539⟩,⟨Z612,Z1427,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3760⟩,⟨(R u82 Z906 82),Z1618,(R Z2881 u55 55),Z3916⟩,⟨(R u82 Z1108 82),Z2076,(R Z3201 u61 61),Z4069⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u18 Z1297 18),Z2371,Z3585⟩,⟨Z654,Z1455,(R (R Z2696 u100 100) u114 114),Z3810⟩,⟨Z950,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2934 u59 59) u61 61),Z3944⟩,⟨Z1159,Z2174,(R u63 Z3268 63),(R u97 Z4102 97)⟩⟩,⟨⟨(R u1 Z424 1),Z1344,(R u127 (R u103 Z2422 103) 127),Z3620⟩,⟨Z722,Z1503,Z2756,Z3858⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),(R Z2990 u50 50),Z4023⟩,⟨Z1196,Z2228,Z3335,Z4135⟩⟩,⟨⟨(R u15 Z529 15),Z1399,(R Z2482 u128 128),Z3697⟩,⟨Z789,Z1532,(R u127 Z2834 127),Z3885⟩,⟨Z1058,Z2026,(R Z3093 u59 59),Z4046⟩,⟨Z1224,(R (R Z2271 u100 100) u106 106),Z3463,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1230,(R Z2297 u61 61),Z3491⟩,⟨Z548,Z1407,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨Z815,Z1538,(R u127 (R u103 Z2846 103) 127),Z3901⟩,⟨(R (R Z1075 u69 69) u81 81),Z2031,(R (R Z3118 u123 123) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z212 1),Z1262,Z2337,Z3553⟩,⟨(R u15 Z621 15),Z1433,Z2653,Z3765⟩,⟨Z922,(R Z1630 u31 31),Z2898,Z3925⟩,⟨(R u82 Z1119 82),(R Z2088 u33 33),(R (R Z3226 u125 125) u128 128),Z4076⟩⟩,⟨⟨Z399,(R u82 Z1316 82),Z2382,Z3594⟩,⟨Z681,(R (R Z1473 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1800 34),(R (R (R Z2961 u105 105) u123 123) u125 125),Z3951⟩,⟨(R (R Z1179 u71 71) u95 95),(R Z2195 u59 59),(R u63 Z3273 63),Z4120⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1369,Z2453,Z3639⟩,⟨Z777,Z1512,Z2768,Z3868⟩,⟨Z1025,(R u34 Z1918 34),Z3004,Z4031⟩,⟨Z1205,Z2235,Z3375,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2306,Z3498⟩,⟨Z569,Z1418,(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨Z819,Z1542,(R u127 (R u103 Z2852 103) 127),Z3907⟩,⟨(R u18 Z1083 18),(R u103 Z2046 103),(R Z3123 u128 128),Z4060⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R (R Z1282 u73 73) u81 81),Z2343,Z3574⟩,⟨(R u15 Z631 15),Z1439,Z2664,Z3789⟩,⟨Z935,Z1646,(R Z2907 u128 128),Z3931⟩,⟨Z1129,(R u34 Z2125 34),(R u63 Z3235 63),(R u97 Z4084 97)⟩⟩,⟨⟨(R Z404 u71 71),(R u82 Z1325 82),(R u63 Z2394 63),Z3603⟩,⟨Z701,(R (R Z1495 u95 95) u125 125),(R (R (R Z2747 u101 101) u113 113) u125 125),Z3831⟩,⟨(R u18 Z981 18),(R u34 Z1810 34),Z2966,Z3957⟩,⟨Z1184,(R (R Z2219 u105 105) u123 123),Z3319,Z4124⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z1390 u95 95) u123 123),Z2460,Z3651⟩,⟨(R u15 Z781 15),Z1516,(R Z2779 u50 50),Z3876⟩,⟨Z1039,(R u103 (R (R (R Z2006 u71 71) u99 99) u101 101) 103),(R (R Z3017 u106 106) u114 114),Z4035⟩,⟨Z1213,Z2241,Z3437,Z4156⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1245,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3521⟩,⟨Z603,Z1424,Z2627,Z3756⟩,⟨(R Z825 u79 79),Z1552,Z2875,Z3913⟩,⟨(R u18 Z1095 18),Z2065,(R Z3198 u61 61),Z4064⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1288,Z2358,Z3579⟩,⟨Z637,Z1447,Z2678,Z3801⟩,⟨(R Z940 u17 17),(R (R Z1655 u95 95) u128 128),Z2922,Z3937⟩,⟨(R u7 Z1141 7),(R u34 Z2137 34),(R u63 Z3265 63),(R u97 Z4096 97)⟩⟩,⟨⟨(R u1 Z420 1),Z1337,(R u127 Z2414 127),Z3617⟩,⟨Z713,Z1500,(R (R (R Z2752 u101 101) u113 113) u125 125),Z3848⟩,⟨(R u82 Z997 82),Z1872,Z2972,Z4017⟩,⟨Z1190,Z2223,Z3327,Z4130⟩⟩,⟨⟨(R u15 Z524 15),Z1395,Z2472,Z3670⟩,⟨(R u15 Z785 15),Z1528,(R (R Z2802 u102 102) u114 114),Z3882⟩,⟨(R Z1048 u17 17),(R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103),Z3087,Z4041⟩,⟨Z1217,Z2256,Z3458,Z4160⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z1254,Z2331,Z3540⟩,⟨Z615,Z1428,(R (R Z2645 u99 99) u123 123),Z3761⟩,⟨(R u82 Z907 82),Z1620,(R Z2883 u55 55),Z3917⟩,⟨(R u82 Z1109 82),Z2077,Z3221,Z4070⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R u18 Z1299 18),(R (R Z2377 u102 102) u106 106),Z3586⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R Z1468 u31 31),(R (R Z2697 u100 100) u114 114),Z3813⟩,⟨Z952,Z1754,(R (R Z2935 u59 59) u61 61),Z3945⟩,⟨Z1162,Z2179,(R u63 Z3269 63),Z4114⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),(R u127 (R u103 Z2425 103) 127),Z3632⟩,⟨(R u15 (R u7 Z726 7) 15),Z1504,Z2757,Z3860⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),(R Z2991 u50 50),Z4025⟩,⟨Z1197,Z2229,Z3337,Z4136⟩⟩,⟨⟨(R u15 Z530 15),Z1400,(R Z2484 u128 128),Z3706⟩,⟨Z792,Z1533,(R u127 Z2837 127),Z3886⟩,⟨Z1064,Z2027,(R Z3094 u59 59),Z4048⟩,⟨Z1225,(R (R Z2273 u100 100) u106 106),Z3465,Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
