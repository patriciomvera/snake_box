import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548871) (lf 7315234829) (lf 66526963769417) (lf 3342675)) (node (lf 25840603750411) (lf 35737953558553) (lf 131407277777123) (lf 10939990040)) (node (lf 87421443301523) (lf 7047159881) (lf 1085498367919390896) (lf 113261375242286)) (node (lf 88521357598865) (lf 114912858316945) (lf 3326217) (lf 16643981408))) (node (node (lf 4764917767) (lf 1450033) (lf 14967087315) (lf 3359079)) (node (lf 96217938911367) (lf 1400987) (lf 66528037642281) (lf 524316)) (node (lf 6715326495144419672198) (lf 58829174300683) (lf 133605831098546) (lf 15369420854)) (node (lf 15302197410) (lf 133605092925651) (lf 3490079) (lf 16643981418))) (node (node (lf 92919001325703) (lf 131953275027600) (lf 1810645) (lf 3539313)) (node (lf 1204243) (lf 1876169) (lf 9150666052578913616040) (lf 10604027934)) (node (lf 119307817394313) (lf 15906513101) (lf 136905641238745) (lf 16643981376)) (node (lf 127005875364007) (lf 14564368595) (lf 3326259) (lf 127005875364007))) (node (node (lf 11476770955) (lf 1396146674501828630) (lf 133056209641634) (lf 86871082516496)) (node (lf 14161436819) (lf 118210990497927) (lf 16040911055) (lf 14362632278)) (node (lf 1302683) (lf 8781650092566125297806) (lf 1958111) (lf 131955220676686)) (node (lf 11342766217) (lf 122610110881943) (lf 3227973) (lf 11342766217)))) (node (node (node (lf 1335431) (lf 1360113478899417102) (lf 136903762043093) (lf 3490135)) (node (lf 43433863667727) (lf 66524816023605) (lf 1071984270166999238) (lf 10201096216)) (node (lf 100615985504407) (lf 14564270279) (lf 7852679251) (lf 15369355310)) (node (lf 319523) (lf 132505178579089) (lf 3490065) (lf 16107044965))) (node (node (lf 10134610055) (lf 62126769446959) (lf 14967005339) (lf 3539303)) (node (lf 6420178585566483398790) (lf 21475369008) (lf 132506789404873) (lf 868380)) (node (lf 7896026205551489900678) (lf 13758980235) (lf 13724904574675183108148) (lf 133053121708086)) (node (lf 56628540203047) (lf 14430134419) (lf 3260709) (lf 56628540203047))) (node (node (lf 110512261177481) (lf 12282388627) (lf 1826975) (lf 3252619)) (node (lf 5570224147) (lf 1630279) (lf 7181459531) (lf 131951999451166)) (node (lf 7969822190145161576596) (lf 8707854109071898132620) (lf 136905574121688) (lf 1876035)) (node (lf 8486322024707362447522) (lf 16443449557) (lf 3506487) (lf 8486322024707362447522))) (node (node (lf 13624270987) (lf 101717107957911) (lf 893029) (lf 9664200720)) (node (lf 14228299922) (lf 127007486173319) (lf 1974385) (lf 15436374118)) (node (lf 51129237069837) (lf 53331750412365) (lf 3195139) (lf 14362124374)) (node (lf 15637815465) (lf 8191327264458147414166) (lf 3162439) (lf 15637815465)))) (node (node (node (lf 89070240874630) (lf 97318524510351) (lf 136903762043033) (lf 3318163)) (node (lf 87420906365063) (lf 136901614297257) (lf 1071984270166769830) (lf 15369175064)) (node (lf 118209782161559) (lf 15638077641) (lf 134706483716307) (lf 133052584837166)) (node (lf 1368227) (lf 1080978823360118928) (lf 3490073) (lf 16643981413))) (node (node (lf 13355901063) (lf 35737416572945) (lf 122060556353690) (lf 3244397)) (node (lf 10035389090457605750796) (lf 680003) (lf 128108608430249) (lf 10940039198)) (node (lf 10330573028832560988180) (lf 6241755211) (lf 16712114389) (lf 14362001472)) (node (lf 88859811120682653817520134) (lf 1744981) (lf 3326247) (lf 88859811120682653817520134))) (node (node (lf 1812045835) (lf 1089971177395601554) (lf 1585320401323098192) (lf 3506553)) (node (lf 10134659219) (lf 47834057990151) (lf 62129722712141) (lf 11678277678)) (node (lf 1269787) (lf 1504246261309063182) (lf 1121530463204868280) (lf 16241279043)) (node (lf 1384489) (lf 16443416725) (lf 3408193) (lf 1384489))) (node (node (lf 7453250302387237781643) (lf 101167352135846) (lf 1941733) (lf 9664462864)) (node (lf 30238650343447) (lf 1035945575462789254) (lf 1657386792527724592) (lf 16107462768)) (node (lf 17044242358287) (lf 53331750412305) (lf 3326211) (lf 131955757547606)) (node (lf 8560118009301034123400) (lf 1777753) (lf 3342667) (lf 8560118009301034123400)))) (node (node (node (lf 1543626759) (lf 1071953480082866342) (lf 977398781112287384) (lf 3490145)) (node (lf 113810124972175) (lf 136351858475160) (lf 62129454243913) (lf 133051108442136)) (node (lf 100615985488007) (lf 15638012041) (lf 134156727894226) (lf 113261912113206)) (node (lf 434217) (lf 63227757764691) (lf 3359007) (lf 133056342933606))) (node (node (lf 9740205152083657170950) (lf 132503030849705) (lf 1810525) (lf 3441009)) (node (lf 7674638247921714299016) (lf 696397) (lf 136904835670185) (lf 10603749406)) (node (lf 119307817394327) (lf 14832738507) (lf 1693419988130267224) (lf 15435874368)) (node (lf 100616656707719) (lf 6241853525) (lf 3506479) (lf 100616656707719))) (node (node (lf 2885902347) (lf 7852171285) (lf 1585320401323098192) (lf 3342715)) (node (lf 12013723795) (lf 118211393167559) (lf 131957302001868) (lf 1335360)) (node (lf 10671579283) (lf 122609439662223) (lf 2007277) (lf 13825253454)) (node (lf 7046897705) (lf 1540279456911474710) (lf 3522881) (lf 7046897705))) (node (node (lf 1171471) (lf 1515577) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 47830836371475) (lf 5973286983) (lf 132507192107185) (lf 16644333688)) (node (lf 999887088878043286) (lf 62128917192777) (lf 3514795) (lf 15435874400)) (node (lf 11745452171) (lf 53332287348761) (lf 3490127) (lf 11745452171))))) (node (node (node (node (lf 9518817198302440800262) (lf 1433647) (lf 53332287234073) (lf 3359063)) (node (lf 43432789794827) (lf 66524816023607) (lf 128108608643271) (lf 95667712540696)) (node (lf 100615582834835) (lf 5973286921) (lf 1085498367650955440) (lf 117659421818926)) (node (lf 10805821592) (lf 132505178595529) (lf 3244301) (lf 15436914790))) (node (node (lf 10134560903) (lf 35737416622125) (lf 14832787659) (lf 3424615)) (node (lf 113810124955783) (lf 11946770586) (lf 108807456308923179341512744) (lf 13825064988)) (node (lf 7895918115861830975622) (lf 12175328511995280900106) (lf 2007157) (lf 126456051843126)) (node (lf 1368103) (lf 16309199059) (lf 3522847) (lf 133057014022256))) (node (node (lf 110511187370119) (lf 1466419) (lf 1810637) (lf 3277173)) (node (lf 1812111379) (lf 1745101) (lf 7315742819) (lf 15369224222)) (node (lf 119309428072601) (lf 14027432077) (lf 136905641238713) (lf 13825065027)) (node (lf 127005338427527) (lf 14832804051) (lf 3359031) (lf 127005338427527))) (node (node (lf 13624254603) (lf 1396146674501730326) (lf 1876069) (lf 10939924496)) (node (lf 29139004497941) (lf 127007083520135) (lf 16040911023) (lf 1335392)) (node (lf 1269907) (lf 8781650092566125265038) (lf 1949918) (lf 133054732320846)) (node (lf 15637749927) (lf 119311441649815) (lf 3260741) (lf 15637749927)))) (node (node (node (lf 1204363) (lf 1360113478899384334) (lf 119311441764505) (lf 3539287)) (node (lf 87420906365067) (lf 66524816023593) (lf 1071984270166999206) (lf 113259898847256)) (node (lf 118208171548823) (lf 15638012103) (lf 7852679219) (lf 126455514972206)) (node (lf 352291) (lf 132505178546321) (lf 3522833) (lf 16108003440))) (node (node (lf 11208351879) (lf 62125695688721) (lf 14966939803) (lf 3211625)) (node (lf 7600770206283894702214) (lf 175926222979120) (lf 132506789404841) (lf 16107044892)) (node (lf 7896026205551422750854) (lf 13893197963) (lf 16712114419) (lf 136351656640566)) (node (lf 56628003266567) (lf 133605092909203) (lf 3309861) (lf 56628003266567))) (node (node (lf 110512261243017) (lf 16308953267) (lf 14967038159) (lf 3375481)) (node (lf 3422773267) (lf 47834058006599) (lf 7181459499) (lf 133051511095326)) (node (lf 7969822186296669536392) (lf 1695823) (lf 136905574121656) (lf 15435874371)) (node (lf 8486285992611741450374) (lf 14564368533) (lf 3522871) (lf 8486285992611741450374))) (node (node (lf 11476885643) (lf 101717107859607) (lf 958565) (lf 9664225296)) (node (lf 1237015) (lf 127008023044231) (lf 62129454063665) (lf 868387)) (node (lf 1279038238836817932) (lf 62127843434573) (lf 3260675) (lf 15369683030)) (node (lf 12416524425) (lf 999917878962176150) (lf 3211591) (lf 12416524425)))) (node (node (node (lf 1105927) (lf 131403519221931) (lf 136903762026649) (lf 3375457)) (node (lf 96216999387271) (lf 136901614297241) (lf 1071983720075411622) (lf 126454038577176)) (node (lf 100615985488019) (lf 14027399305) (lf 134706483716275) (lf 136351119769646)) (node (lf 1400995) (lf 1080978823360086160) (lf 3522841) (lf 16644874360))) (node (node (lf 13356032135) (lf 62126769446953) (lf 122060556288154) (lf 3342701)) (node (lf 10035389090457605750792) (lf 811075) (lf 136905372803273) (lf 95668115193886)) (node (lf 10330573028832560988168) (lf 6241787981) (lf 1117027414004498644) (lf 786496)) (node (lf 100617059377319) (lf 5973385299) (lf 3359023) (lf 100617059377319))) (node (node (lf 2885787659) (lf 3825639475) (lf 193520556802136) (lf 3539321)) (node (lf 12013707411) (lf 98530627489893313900199942) (lf 62129722712109) (lf 12214255651)) (node (lf 17044376608787) (lf 1504246261309030414) (lf 942187) (lf 16643981379)) (node (lf 2751782921) (lf 1761367) (lf 3440961) (lf 2751782921))) (node (node (lf 24740957888523) (lf 101167352135830) (lf 2007269) (lf 15369109520)) (node (lf 47830836387863) (lf 1035945575865442438) (lf 1657386792259289136) (lf 16241279011)) (node (lf 157232243359766) (lf 62127843434513) (lf 3350935) (lf 133055269191766)) (node (lf 1400875) (lf 53332287348821) (lf 3359055) (lf 1400875)))) (node (node (node (lf 2617368583) (lf 1071953480082866318) (lf 1117012018962530456) (lf 3514795)) (node (lf 96217938911371) (lf 136351858360472) (lf 66527500755017) (lf 136349643374616)) (node (lf 118208171532423) (lf 8560262142083443769480) (lf 134156727894194) (lf 117659958689846)) (node (lf 10773348927599370633250) (lf 63227757748243) (lf 3408159) (lf 136354877866086))) (node (node (lf 84122371432583) (lf 132503030849681) (lf 53332555767837) (lf 3457393)) (node (lf 7674638256168252850316) (lf 11953940565911115726914) (lf 9150666052579048063176) (lf 113260301500446)) (node (lf 101715094462601) (lf 15906480331) (lf 1693419988130267192) (lf 868416)) (node (lf 127005875314855) (lf 7852466261) (lf 3522863) (lf 127005875314855))) (node (node (lf 5033385995) (lf 1499191) (lf 1859683) (lf 3416479)) (node (lf 14161207443) (lf 127007486189767) (lf 16175194343) (lf 13825064995)) (node (lf 10671579283) (lf 8781650092566125297862) (lf 2007261) (lf 15369617486)) (node (lf 7046766601) (lf 1540279456911376406) (lf 3547567) (lf 7046766601))) (node (node (lf 25840603766799) (lf 35737953558581) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 30238650327047) (lf 7047028807) (lf 132507057856721) (lf 100067235512366)) (node (lf 999887088878043278) (lf 53331750363153) (lf 3547567) (lf 868448)) (node (lf 95668988559498) (lf 66526426882073) (lf 3539279) (lf 95668988559498))))) (node (node (node (node (lf 1138823) (lf 26941189316623) (lf 66526963769369) (lf 3424599)) (node (lf 25840603750407) (lf 66524279136297) (lf 131407143526599) (lf 100065759117336)) (node (lf 118207768879251) (lf 7047028745) (lf 1085497268139327664) (lf 11677728814)) (node (lf 10805821584) (lf 114912858284177) (lf 3326221) (lf 868453))) (node (node (lf 11208302727) (lf 35737416622121) (lf 14832787611) (lf 3457383)) (node (lf 113811198697607) (lf 175926222979120) (lf 108807751456828358694338600) (lf 14362001436)) (node (lf 7896026205551489900690) (lf 13893214411) (lf 66528306159701) (lf 12214681654)) (node (lf 30239724216359) (lf 14295916691) (lf 3178789) (lf 136355548954736))) (node (node (lf 92919001391241) (lf 63225610002451) (lf 1827031) (lf 3309941)) (node (lf 3422724115) (lf 1876181) (lf 7315742795) (lf 126454441230366)) (node (lf 6789122479188201341064) (lf 15906611405) (lf 136905641107641) (lf 14362001475)) (node (lf 127005875298439) (lf 16443416787) (lf 3424567) (lf 127005875298439))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 827491) (lf 95667175669776)) (node (lf 46731190542357) (lf 127008023109831) (lf 16040714415) (lf 1876003)) (node (lf 1269899) (lf 8781650092016033906830) (lf 3162371) (lf 136353267253326)) (node (lf 12416589993) (lf 118211661586583) (lf 3293509) (lf 12416589993)))) (node (node (node (lf 1335435) (lf 1360112928808026126) (lf 136903762043081) (lf 3211609)) (node (lf 96216999387275) (lf 66524816023577) (lf 8781695141208057757862) (lf 117657945423896)) (node (lf 100615582834823) (lf 13490512009) (lf 7718330451) (lf 11677810734)) (node (lf 417827) (lf 1080978823360118984) (lf 3326229) (lf 16241279077))) (node (node (lf 13355835527) (lf 35737416605713) (lf 14161633435) (lf 3309929)) (node (lf 7600842271574581174410) (lf 581699) (lf 136904835915977) (lf 16241279004)) (node (lf 1253401) (lf 113263389532298) (lf 136905641320661) (lf 548928)) (node (lf 56628540137479) (lf 16309182611) (lf 3326245) (lf 56628540137479))) (node (node (lf 900803498022609030) (lf 133602945163411) (lf 14967038111) (lf 3424633)) (node (lf 5570256915) (lf 56630687899719) (lf 7181262891) (lf 136350046027806)) (node (lf 7969822190145161576584) (lf 44535523106831) (lf 136905573990584) (lf 868419)) (node (lf 8486322021408760414342) (lf 16443482325) (lf 3350935) (lf 8486322021408760414342))) (node (node (lf 13624369291) (lf 100617327796375) (lf 1876195) (lf 113259361976336)) (node (lf 17044108140563) (lf 963883583378350214) (lf 1657386792527921232) (lf 1335402)) (node (lf 1279072873654468620) (lf 53331750412361) (lf 3285391) (lf 126458199326806)) (node (lf 15637881001) (lf 999917878962077846) (lf 3342663) (lf 15637881001)))) (node (node (node (lf 2617319431) (lf 131403384971407) (lf 136903761928345) (lf 3440993)) (node (lf 113809185431687) (lf 136901614182553) (lf 1908841) (lf 10201415704)) (node (lf 118208171532435) (lf 15638143177) (lf 134706483585203) (lf 12214337590)) (node (lf 1466531) (lf 1080978823225868432) (lf 3326235) (lf 15435907174))) (node (node (lf 7305658333200028598407) (lf 62126769446929) (lf 120960373571738) (lf 3285391)) (node (lf 6493974569610265067656) (lf 598083) (lf 136905372803241) (lf 100066161770526)) (node (lf 88520954929289) (lf 7315628109) (lf 2039929) (lf 827456)) (node (lf 96218610196615) (lf 6241820755) (lf 3440943) (lf 96218610196615))) (node (node (lf 1812062219) (lf 7852171315) (lf 193520556802128) (lf 3187075)) (node (lf 14161191059) (lf 98531217785703672605851654) (lf 13429720636300764741676) (lf 12215148598)) (node (lf 17044376608779) (lf 1504245711217672206) (lf 25368084586) (lf 117661569302606)) (node (lf 3825606697) (lf 48934106488855) (lf 3473729) (lf 3825606697))) (node (node (lf 9887797121271134789642) (lf 101167352037526) (lf 1892455) (lf 126453501706256)) (node (lf 47832447000599) (lf 1646665) (lf 132507192107241) (lf 16241680498)) (node (lf 157232243359758) (lf 62128917192781) (lf 3449251) (lf 136353804124246)) (node (lf 58827026571307) (lf 53332287348809) (lf 3440975) (lf 58827026571307)))) (node (node (node (lf 4764852231) (lf 1071953480082833550) (lf 1117012018962432152) (lf 3539297)) (node (lf 113810124955787) (lf 1466539) (lf 66527500754985) (lf 11677319196)) (node (lf 118209782210711) (lf 1663051) (lf 134156727763122) (lf 12214599734)) (node (lf 1384611) (lf 12470512450370236071954) (lf 3440927) (lf 16107044970))) (node (node (lf 92918464454791) (lf 132503030800529) (lf 53332555702301) (lf 3482023)) (node (lf 7674638256168252850312) (lf 1679561) (lf 8855486620552901755048) (lf 117658348077086)) (node (lf 119307280507017) (lf 13758980237) (lf 1693419988130136120) (lf 16107044928)) (node (lf 127004935774343) (lf 7852499029) (lf 3277107) (lf 127004935774343))) (node (node (lf 5033517067) (lf 31339772698647) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 12013756563) (lf 113812943986823) (lf 16175194319) (lf 13825761358)) (node (lf 10671579275) (lf 8191291231262545068174) (lf 1941725) (lf 126457662455886)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3178821) (lf 11879653543))) (node (node (lf 43432789811215) (lf 66524279136309) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 47830836371463) (lf 4899528713) (lf 1085498367919587536) (lf 11677466670)) (node (lf 999887088878010510) (lf 62128917192721) (lf 3211529) (lf 16107044960)) (node (lf 7315234859) (lf 66526963769429) (lf 3162451) (lf 7315234859))))) (node (node (node (node (lf 1204359) (lf 1360113478899417126) (lf 103972048106303450790821912) (lf 3473751)) (node (lf 43432789794823) (lf 66524279136281) (lf 131407143526567) (lf 10201071640)) (node (lf 87421443301511) (lf 14027399367) (lf 1990771) (lf 11677769774)) (node (lf 10805772432) (lf 132505178595473) (lf 3457297) (lf 1876074))) (node (node (lf 13355786375) (lf 35737416622097) (lf 14832722075) (lf 3506535)) (node (lf 113811198828687) (lf 21475369016) (lf 136905372803303) (lf 1875996)) (node (lf 7896026202252887867526) (lf 113813212455051) (lf 66528306159669) (lf 131953610063926)) (node (lf 56628003282983) (lf 16309215443) (lf 3195173) (lf 136355683172466))) (node (node (lf 110511187435657) (lf 11289920812058490978322) (lf 1827023) (lf 3342709)) (node (lf 1812127763) (lf 125358554317000) (lf 7315742763) (lf 10604068894)) (node (lf 7969714099905612644488) (lf 15906480269) (lf 136904835801273) (lf 786499)) (node (lf 6715398561535624495238) (lf 14832836821) (lf 3473719) (lf 6715398561535624495238))) (node (node (lf 11476787339) (lf 101717107957927) (lf 860261) (lf 100065222246416)) (node (lf 10182981059645284720658) (lf 118211393151111) (lf 1080995317645164718) (lf 1876131)) (node (lf 51129237069845) (lf 1712209) (lf 3187075) (lf 14362083414)) (node (lf 11879653513) (lf 999917878962176198) (lf 3342661) (lf 11879653513)))) (node (node (node (lf 1335443) (lf 97318524510375) (lf 119311441666201) (lf 3244381)) (node (lf 113809185431691) (lf 101717107875993) (lf 1044962122311188646) (lf 10201333784)) (node (lf 118207768879239) (lf 14564335817) (lf 7718199347) (lf 131953073193006)) (node (lf 811043) (lf 941365585509941392) (lf 3424537) (lf 16242221170))) (node (node (lf 11208417415) (lf 62126769446957) (lf 122060556353738) (lf 3342697)) (node (lf 7600842271574581174406) (lf 614467) (lf 136904835915945) (lf 16643981340)) (node (lf 48929945346057) (lf 1679437) (lf 16443662549) (lf 13825065024)) (node (lf 88859811084653856798556166) (lf 1089988771796639890) (lf 3309863) (lf 88859811084653856798556166))) (node (node (lf 1138699) (lf 16308920467) (lf 14966972575) (lf 3449251)) (node (lf 5570453523) (lf 56630687948871) (lf 1941613) (lf 11677319203)) (node (lf 7969822190145161560200) (lf 1504246261309063238) (lf 136904768684216) (lf 16107044931)) (node (lf 8486322024707295297670) (lf 14832803989) (lf 3375425) (lf 8486322024707295297670))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 1908965) (lf 117657408552976)) (node (lf 17044108140551) (lf 1035941177416278150) (lf 1657386792527921200) (lf 16107044899)) (node (lf 1302559) (lf 62128917192783) (lf 3293443) (lf 14362165334)) (node (lf 15637749897) (lf 999917328870719638) (lf 3162443) (lf 15637749897)))) (node (node (node (lf 4764803079) (lf 792729753094504590) (lf 1117012018962530504) (lf 3473761)) (node (lf 96217938927759) (lf 101717040758936) (lf 66528037642343) (lf 131951596797976)) (node (lf 118209782145171) (lf 14564270217) (lf 133605898215603) (lf 12214362166)) (node (lf 1859747) (lf 1728595) (lf 3391773) (lf 131956831289446))) (node (node (lf 1122313) (lf 97318524493969) (lf 122059885199514) (lf 3375473)) (node (lf 7674566190327676371080) (lf 630851) (lf 132506789159081) (lf 10603724830)) (node (lf 101715631349911) (lf 14027432139) (lf 66527500640313) (lf 1876032)) (node (lf 127005338443943) (lf 7852433491) (lf 3457327) (lf 127005338443943))) (node (node (lf 5033287691) (lf 7852204085) (lf 193520556769360) (lf 3219847)) (node (lf 10403111059) (lf 98531217821732469624815622) (lf 16175177933) (lf 524323)) (node (lf 1270030489893355530) (lf 131405532717199) (lf 16443613405) (lf 13825212494)) (node (lf 7046832169) (lf 1540279456911474758) (lf 3506497) (lf 7046832169))) (node (node (lf 13691363466) (lf 100617260679318) (lf 57731273252903) (lf 9664544784)) (node (lf 30238650327059) (lf 5436416071) (lf 132507192107217) (lf 16643981347)) (node (lf 157232243326990) (lf 53331750395921) (lf 3482023) (lf 1876064)) (node (lf 58827026554891) (lf 66526963769431) (lf 3457359) (lf 58827026554891)))) (node (node (node (lf 2617434119) (lf 1071952929991475342) (lf 1117012018828214424) (lf 3309923)) (node (lf 113811198697611) (lf 1466523) (lf 66528037642313) (lf 12214255644)) (node (lf 118209782145159) (lf 58829174317131) (lf 1099011914909499570) (lf 12214640694)) (node (lf 1876137) (lf 14430150867) (lf 3473695) (lf 16241279082))) (node (node (lf 110510650499207) (lf 131953275027624) (lf 1567303803253391388) (lf 3506545)) (node (lf 7674638256168252833928) (lf 1745097) (lf 9150634525732254580904) (lf 10603986974)) (node (lf 119309428007063) (lf 14832771277) (lf 1693419987324829752) (lf 16241279040)) (node (lf 100617059360903) (lf 7852433429) (lf 3309875) (lf 100617059360903))) (node (node (lf 9597722763) (lf 1396146674501828646) (lf 126459139874978) (lf 83572547584016)) (node (lf 14161240211) (lf 127008023060679) (lf 16175194287) (lf 14362001443)) (node (lf 10671579275) (lf 8781587041621250719886) (lf 16376496348) (lf 13825294414)) (node (lf 12416524455) (lf 119311441748119) (lf 3195205) (lf 12416524455))) (node (node (lf 43433863553039) (lf 35737953558569) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 47832447049751) (lf 7047094345) (lf 1085498367919587504) (lf 11677491246)) (node (lf 999886538786652302) (lf 132505178595533) (lf 3227913) (lf 16241279072)) (node (lf 7315267629) (lf 53332287332377) (lf 3277139) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c123d4c3a707cd 0x13523d5c6710456 0x8d437e47ad88d2 0x8a433447af8456) (w 0xd3a3d8c7af0cca 0xc3c16347b386de 0xd9418383608f6b 0x1ee611a867c8f6f)) (q (w 0x18823ddc07b0411 0x19742cc46218cba 0x5cc3dec5cf0b33 0x1de424b87808f7f) (w 0x1f0e32e85ce8f83 0xaac2ecc57b0bb1 0xaac2bc85d68f8b 0x193c32647c78b42))) (q (q (w 0x14ec3e5c5d30f93 0x18e23e7c2ab0f9b 0x18e6279864d0c9e 0x16ca3e8c40f058d) (w 0x166432547d38cba 0x193432786148fab 0x14f43ecc4570faf 0x1f7624b85388fb7)) (q (w 0x5dc3efc5990c25 0x1f8e32e864a8fc3 0x19362ba864d0a79 0x19d23f2c6210c95) (w 0x19823f3c79706fa 0x16aa3f4c6c906fa 0xaec0cd85e50c22 0x1fb632785d28fd7)))) (q (q (q (w 0x16ca312c5770c49 0x1f8c2e145b38f86 0x1fbe0f184c08fc7 0x1ed23f8c3a7085d) (w 0x1fd61b187f3866e 0xb1a3fbc65d0c6d 0x14f21c0c381070a 0x15ec2d147f98fae)) (q (w 0x178432486308b47 0x162226ac2bb09aa 0x18c631f85898c36 0x1f723fdc1a9040d) (w 0x125c11a837d0c72 0x1ff611482aa8c73 0x1ffe2db863d0b3d 0xd92400c10f07d9))) (q (q (w 0x19421947f58fea 0x115c29b84f29007 0x173c30986370556 0x65412780108a6f) (w 0x201e08e817e900b 0xfb2404c28304bd 0x5d2405c307061e 0x3c40bb480d8ffe)) (q (w 0x20460e0848a901f 0x1472409c4110a9d 0x1ef40bb48158a56 0x5ea40cc2a9102f) (w 0x1b84008481b814e 0x207e30d8618903b 0x208e22a88218bae 0x17e22fbc63d0bed))))) (q (q (q (q (w 0x20962dc85f98c36 0x11522bac5750b89 0x208c15448278fbe 0x1b6636c80109047) (w 0xd6a371c6e30021 0xc94219482985ca 0x102c3e8482b8886 0x1f4641082a88817)) (q (w 0x82c2dbc5770b6d 0x139437e482d8baa 0x1b9c008482f8e5e 0x170e32e85c28dcf) (w 0x14f2418c7e304c5 0x170c2e748338f96 0x172241bc263106b 0x168413188398af2))) (q (q (w 0x11c4239855e9077 0x18163278604907b 0x21061ed883f8b3a 0x192c421c65d0c05) (w 0x211e2ba859c908b 0x21262d0883904c9 0x16ea36ac6d50021 0xa0c3ba457b8af6)) (q (w 0xb1a2ddc7310e36 0xfdc395484b8886 0x184a426c71d0e36 0x15e42d0484f9086) (w 0x1686208854c8af3 0x1e02301c7c30c05 0x1c743e1c7330506 0x214e0ae801090a3)))) (q (q (q (w 0x16a4123856d0b79 0x1dac37081a08adb 0x215e2ee82ba90ab 0x15ce0cd85730b59) (w 0x5ea2d6c32b0865 0x4040bc48598136 0x14ac2a6485b82b2 0x1b86370885290bb)) (q (w 0x11b4429c4730a35 0x82c3e9861290bf 0x218e0b0817e90c3 0x9da432c09d0db1) (w 0x5fa433c191032a 0x1cba434c15d0136 0x113c0bf486590ca 0x13942b1486b814e))) (q (q (w 0x21be295851a90db 0x17ca438c82d0551 0x21ce309865d8cba 0x14ac2a4487586a6) (w 0x21e62fb859e90ef 0x21ee0db84ab0921 0x3a243ec6250c0d 0x21040bb43cf879e)) (q (w 0x2206361876b10ff 0x10ba441c64f0be9 0x138c24848858656 0x1f1c0bb48878382) (w 0x1b4636880109113 0x42433c8670021 0x11cc28c46dd8dba 0x7e410d488b88da)))))) (q (q (q (q (q (w 0x82c3ff8176911b 0x72e0c881ca911f 0x224623784730a95 0x224e081824904e5) (w 0x1c4a44ac5770c75 0xd8a44bc70307ee 0x89c155489985d2 0x18403380b49137)) (q (w 0x10dc19c832c913b 0x2286053889f8862 0xd2451c1df0391 0xe7c16348a585ce) (w 0x11663eb8458914f 0xa9a454c36706c5 0x19542b248ab8b9e 0x66c00185a5115b))) (q (q (w 0x22c60fa81f7115f 0x14f2459c4950a75 0x88428048b5880a 0x22e62e782a8916f) (w 0x22ee3d082830e75 0x22f610485b30551 0x15962b385650005 0x14fa2b3c03106c5)) (q (w 0x1a6a3f1c2630fc6 0x72245fc2810506 0xa0c37e41c98322 0x58421848c18df6) (w 0x23161c182c69187 0x22d2463c2870a79 0x101422c88b5850e 0x23260d4847e88b3)))) (q (q (q (w 0xaac465c8351011 0x233e14182aa919b 0x23461be822b09e5 0x17ca469c4970a7d) (w 0x15dc2ea45f38fee 0x1fde291855e8aef 0x23560ee81e71149 0x1ada2bbc5770c75)) (q (w 0x1104425463b8506 0x98246bc42f1097 0x236e15388d9906a 0x2376205810507d1) (w 0x19c23fbc4cf0fed 0x10c246fc6bf00f6 0xb6442548e182c6 0x23960ee821a91c7))) (q (q (w 0xeba473c5330abd 0xe0c1b148e9878a 0x23b61c2818691d7 0x13f2477c2370439) (w 0x1fb415348f18952 0x58415145c58b8a 0x17f632a85fc8fdb 0x17ba479c49508f1)) (q (w 0x29c36845ef8caa 0x89c33c48f58146 0x80c11488f78e1e 0x23de3d888f691f3) (w 0x10da47dc2870e81 0x193c31148fd874e 0x20a6270882891ff 0xfba418c8310a75))))) (q (q (q (q (w 0xb1a480c02f0066 0xb641ad4903878e 0x1cbc0518864920b 0x241e0ad817e90cb) (w 0x13f428081e9097d 0xf2418b82c6897f 0x242e17383ee9213 0xa8a486c3fb0a79)) (q (w 0x12542a7490f8486 0x15340f684bc9223 0x77c0e549138a92 0x245e13b891584e6) (w 0x1772340c6810021 0x177615d8003115a 0x117a456c51d0ec5 0x674008491989c6))) (q (q (w 0x246e22d851a833b 0x152a48ec24b04ed 0xa8a48fc279092a 0x12e42a449218496) (w 0x117e236845e9247 0x1260cf8049058d 0x114a492c30905d9 0xdf422b49278fa2)) (q (w 0x24ae30d863e9253 0x1462400c40b1001 0xe8c218892d879a 0x24c61fc8452925f) (w 0x24ce2a481ed0a99 0x24d61f7830907d5 0x24de13088350555 0x1bec37e87131182)))) (q (q (q (w 0x1bec03d86669273 0x142c2b6819a9277 0x20fc1ec456d84aa 0xcec26c493d82e6) (w 0x1f7c229493f8abe 0x54421c81731283 0xe9c22288fd085e 0x10dc19c84309287)) (q (w 0x251e0798172928b 0x12424a4c24b0a41 0xcb24a5c311060e 0x2536218842f00da) (w 0x253e130884702ed 0xa9a4a8c5150a65 0x213c22b49539066 0x1254281484f87b6))) (q (q (w 0xa34155853f0442 0x1f7e3ef845692ab 0x255e03e837102ea 0x125c20287d90a7d) (w 0x3cc1fc88408fb3 0xb941f74959928e 0x239410f495b8896 0xd824aec4e511cb)) (q (w 0x5f24afc06d00ca 0x24ac30c49618302 0x24ae125851a8c33 0x126624c837909d9) (w 0x258e22b8873069d 0x20e613088390c11 0x9824b2c87902ed 0x25a60b98967908e))))))) (q (q (q (q (q (q (w 0x25ae1ec883f02ed 0x13b24b6c7df02e5 0x21040b9496f86de 0x122a4b8c0ff1083) (w 0x115a4b9c1bb0956 0xdbc387497586da 0x25e6147827492ef 0x179c15d497b8372)) (q (w 0x25f60a881728bcf 0x213a4bfc4fb0a91 0x186c304498181ea 0x172e2ed85ca8c13) (w 0x260e1f3803107d5 0x26161b0802d06b5 0x261e276861908a1 0x24e24c4c03d0171))) (q (q (w 0x9924c5c6fd11ee 0xbbc1f3498d8b96 0xdbc278498f9306 0x9cc01781ca9323) (w 0x3fc0b9499384e2 0x17943088644932b 0xb1a4cbc2bb0a52 0x125c23c49998746)) (q (w 0x185430283d89337 0x17862f082ba933b 0x1224245803305d9 0x12243f78492933f) (w 0x268625385488fdf 0x157a4d1c5d7054d 0x78c25e49a58a56 0x26a642589a4934f)))) (q (q (q (w 0x13522f2c5e50575 0x1f5c29c44d583fe 0x26b646082a69357 0x10141f581050d05) (w 0x21cc22a49af87e2 0x1f44d9c3511363 0x26de0b28436936b 0x1bf24dcc0ff04c1)) (q (w 0x11042af49ad935a 0x1c2c4cd870e9377 0x26fe3e582a6937b 0x220c31149c18a7e) (w 0x188e38789bd0f66 0x1eca441c2711181 0xd9c22b49bd859e 0x271617283e69387))) (q (q (w 0xf5a4e3c4a709f9 0xa344a949c9908a 0x273603e81749397 0xaaa4e7c2c906a5) (w 0xbc13849d18502 0x34c07449d384e6 0x117e0cb845e93ab 0x73a0e3c191038d)) (q (w 0x11cc29941cf8322 0x11860cb84608a67 0x7ea128c19504a1 0x6440e641fb8326) (w 0x136623884d8839b 0x12f225dc46f0975 0x11bc26044bd88de 0x20ae223882a8983))))) (q (q (q (q (w 0x20a247ec44511f9 0x27447a48298896 0x228e0c888a291eb 0x2462484c4731211) (w 0x11cc4a84919832e 0x128e23384a292a3 0xb5a294c46b0a51 0xabc19142d7855a)) (q (w 0x129623384a48647 0xe72123c18d048d 0x6240d8439d8562 0x6be0c481ae8363) (w 0xb4a16ac2ad05a9 0x63c22e42d3855a 0x11762238884831f 0x25ea442c44b1215))) (q (q (w 0x11340bf490b821a 0x15b6235856c92f7 0x2602458c18b1161 0x15bc001498187f2) (w 0x15c62b880028adf 0xa2b4c5690005 0x16940cd40038ad6 0x16962d3819a8ad7)) (q (w 0x66a2d3c5a90335 0x177c15d419b8b56 0xaee2f182ba8b53 0x165a2aac6590aa9) (w 0x193c2c745978cb6 0x161e31e85868b1f 0x162a2c8c61b0b21 0x176c2c9458b8bb6)))) (q (q (q (w 0x16ae32a85e88b27 0x16922b4c6570ad1 0x195c2d445a58cae 0x15fe324857e8b53) (w 0xa2edc6490bc1 0x18d42d340038c6a 0xaee31a82ba8b4f 0x17922b7c6110add)) (q (w 0x17342c045df8c22 0x16162e685848b03 0x16522c6c5cd0b19 0x17342d845958b9a) (w 0x17062e685c08b63 0x422b8c5cd0ae1 0x65c00841918322 0x64e0c98010832f))) (q (q (w 0x420cac1950021 0x1ba400845cd8d62 0x178e37a80108bc3 0x422f2c6f10021) (w 0x1bb400845e98df2 0x4633180108c23 0x682004c0090341 0x3c0d0400d801a)) (q (w 0x1194159818e801f 0x6862368460831f 0x2542230c46d1231 0x6342b64465878a) (w 0x186e4e487dc8adb 0x65231ac0250395 0x1faa31ec00d0012 0x245a24dc49b093a)))))) (q (q (q (q (q (w 0xa8a24ec00701b6 0x2c06f864983f6 0x19562ec82a88c9f 0x195e154857709e1) (w 0x10ca2dfc56f0b7d 0x135c25f46598652 0x198e1e1892c8cb7 0x1ac628d83c50a41)) (q (w 0xd54374c87902e9 0x1bc626d85628ddb 0x5dc07e80f90ae1 0x1be644a84f08deb) (w 0xaa23f5c06703f5 0x1f2c29f49198442 0x88424a87cb8556 0x1b42496c50109fa))) (q (q (w 0x2546006800f0012 0x272612183970a39 0x275e24a81a30921 0xdcc374c6e906a1) (w 0x90c48d49d980fa 0x9c40e286d09237 0x1b424edc24b02ca 0x13f24eec117023e)) (q (w 0x77413849df89b6 0x278e0fd892093c3 0xa9a4f2c0f31279 0x1ef415349e78bb2) (w 0x13b42f9834e93d3 0x27b63f7870a93d7 0x13b24f7c0f507b1 0x6424f8c55f099e)))) (q (q (q (w 0x177c31649f38056 0x27de4f3860a93eb 0x16962d2862b0945 0x10ca4fcc09102f9) (w 0xb3c4f649fb82c2 0x1b424f6c7090592 0x10bc21880d700da 0x25524fec3eb1306)) (q (w 0x16742cc87c90b9e 0x2806075817c93ff 0x14c4501c4d90abd 0xc740a88432940b) (w 0x2826298855e940f 0x282e1cb831d085d 0x15de155857709e5 0xfba24ec0e10939))) (q (q (w 0x14cc2af4a0d805a 0x25463848950941f 0x128a00ec01d05ad 0x17642fd41d983b2) (w 0x14ea509c2a71423 0x128625084f303aa 0x2856280831109fd 0x761a8801d069d)) (q (w 0xb441ed801906a9 0x14fc12b8528942f 0x14bc1d085189433 0x286650c85389437) (w 0xcc61998331069d 0xd3c02b80190ae1 0x3241ce401986a6 0x14f2064c3d707b6))))) (q (q (q (q (w 0x18ac0ecc53903b2 0x183c21f4a1d8b52 0x43c1f7443f8bb6 0x15c19145db85d6) (w 0x135202bc353069e 0x125c27684f3066a 0x11141d389fc89ab 0x27f641084528c1f)) (q (w 0x279c30e4a1f854e 0x288e16f884a9443 0x115a512c1c504ed 0x27540a54a27903e) (w 0x1c442a9870c9453 0x28b64ca86b29457 0xf62517c5af035d 0xc2c2454a318a12))) (q (q (w 0x9e44414a338926 0x254437e81bd12a6 0x1b442af8523053e 0x25340b281630676) (w 0x220e1a58431085e 0x5ca215c42b0c91 0x194c51ac0eb0b46 0x9e40e2853d123a)) (q (w 0x5440b189db0da2 0x1474291842b086a 0x276e22486b30496 0x90c28082211271) (w 0xcb419d842b066e 0xa7c28e49398ac2 0xda41da8a1d0a46 0x24f44b6845306da)))) (q (q (q (w 0x16742cc87c90c26 0x24e421a815112fa 0x1c1c4ed86fb01fe 0x1acc23a834b0dfe) (w 0x225c51588830892 0x24e627487130e06 0x1bf446080ff11b5 0xa8c121824b0df6)) (q (w 0x24e40b2843500de 0x28ac44184490d66 0x24e63898703112e 0xaf428989ed12c5) (w 0xc74196842b127e 0x225c381834b0e12 0x10ae387836f0ac2 0x10ac21a815112d9))) (q (q (w 0x1acc4ed86fb01fe 0x225c51588830892 0x1c3c1b787130e06 0x23044a9442b9272) (w 0xa8c291824b0dfa 0x59421a806f127e 0x1c4c38489390856 0x1922215ca2b112e)) (q (w 0x10b419d855f0a2a 0x92c5124883865a 0x24f407580ff0df6 0x10cc0a881610d66) (w 0xeb41cb86d11106 0x136c121898a9273 0xa8c07581270302 0x24fe0bf817b0ac6)))))))) (q (q (q (q (q (q (q (w 0x262e37e88c113ed 0x1acc4edc0ff07b2 0x1a449086fb127e 0x140b2843300de) (w 0x225c38187131272 0x10ac1a583ad072e 0xa3c09149399456 0x140dd891d04e2)) (q (w 0x92c15181fb12a2 0x27b44ed86fa93db 0x24e422484290d66 0x1c4c2158397075a) (w 0x10ae51588970e06 0xdbc13c87f908a1 0x121c387852304e2 0x92c4a486f10a3a))) (q (q (w 0x25044ca47f98ac6 0x24e60a881610d66 0x9f40d7824704c9 0xedc0ec853d0942) (w 0x18bc2de85af073a 0x15c4001856f0c02 0x285c1ed8153069a 0x1f240b9817707b2)) (q (w 0x172c32e8843112a 0x184c30b86150b46 0x1acc07f84530c3a 0x2c0278069127e) (w 0xc74196806f000a 0x1fe437d8939086e 0x1c4c1a586cf0dfe 0x11d428388970e06)))) (q (q (q (w 0xbd422184391456 0x10ac34e87091096 0x9f6037832c8007 0x28ba250c55b0a39) (w 0x54c14280870ade 0x9840bb826502aa 0x92c37d80ff132a 0x168c2e584a10486)) (q (w 0x112435984530c3a 0x1c4c36786ff0006 0x28ac23a88970e06 0xe215869d0872) (w 0x9c451382791345 0x1bf4387848706de 0x156c2b186f10a36 0x267422945bd8496))) (q (q (w 0x230447b82aa8c5f 0x1acc0bc81810dfa 0x3ac07a80ff0d06 0x184c2ec884307b2) (w 0x1c3c1b784510c3a 0x10942de86f10df6 0x10e400183970842 0x225c38187130856)) (q (w 0x117c4a440039456 0x10ac4b886fa8857 0x10c40a881610d66 0x28ac001870b059e) (w 0x10aa2dec703112e 0xf6a49cca2b0006 0x24e437d80ff1316 0x1c4c2de84490d66))))) (q (q (q (q (w 0xc38582cf112e 0x156c28c45bd8e06 0xc2de893988be 0x24844d645bd9456) (w 0xd2c219888300de 0x1772441c60b0bb2 0xcc421d836d0106 0x3e4229845702ea)) (q (w 0x1a74359801312fa 0x5440b281610da2 0x1b3c37f87071106 0x17dc30585a3075a) (w 0xf5c30286150c0e 0xcc638582cf072e 0x12fe25f84b709f9 0x115c2ac836712a2))) (q (q (w 0x25dc384824b0a36 0x158422f898b08ae 0x185451587130662 0x16f41cb83d70c0a) (w 0xc38582cf112e 0x10e422943318e06 0x181430a83310d3b 0xb3c2de839707ae)) (q (w 0x225c38180030e16 0xcc617583ec8007 0xfb22dec2510545 0xa7c290488385c2) (w 0x43c1f782eb08be 0x253415e82c3083e 0x10bc03681630da2 0x28ac1d3860f0862)))) (q (q (q (w 0x24fe00184450696 0x191c3d682b91431 0x75412b85730c66 0x13cc3ee853f03fe) (w 0x185c30a88950f92 0x7fe24b8451130e 0x98212bc82702e5 0x98215cc5cb0486)) (q (w 0x90c12586fb050e 0x155c4ef845e8c67 0x172c319851d0a42 0x3ac34184530c3a) (w 0xfbc207830f062a 0x24e23d6c43907ce 0x1eb249cc3a705be 0x212c49c83e707e2))) (q (q (w 0xe9c22287130e12 0x1c2c3fc86fa8f5b 0x147429187dd08b2 0x18542e587c90c66) (w 0x3ac22886830c3a 0xf9c1f783f1081e 0x188a228c36f0872 0x7fc4c384c50986)) (q (w 0x125c1b786cf0e0e 0x1c320ffc70f0e16 0xc7431189eb0986 0x26bc368816511fa) (w 0xb7c385849703fe 0x212c22882c905c2 0xe9c3d6870f06de 0x24fc21c8a2b0a0e)))))) (q (q (q (q (q (w 0xc3898709088a 0x7fe3e48a188007 0x114621980df075d 0xf5a22cc0dd04e5) (w 0xe5c1eb44c3859e 0x18ce070864e8c47 0xcb4219464f875e 0xebc00580df0d9f)) (q (w 0x92c1384707929a 0x53c06880e88f5b 0x9f415140d1829a 0xe0018704829f) (w 0x15e02b85ef10ad 0x71a13ec9f50949 0x135c2af44a58066 0x122c25284888bdf))) (q (q (w 0x103420482c6894b 0x103608f83308813 0x1fe62448309133d 0x24e620a8413058d) (w 0x1ed61e3833f0f69 0x5da228c451085d 0x27c249fc0b3025e 0x158a4a0c4950a82)) (q (w 0x205c1534977888a 0x262e079884e92fb 0x153a4cfc24904ed 0x26be25789a38522) (w 0xa5434180f50df5 0xeb429049db8522 0x27ae273856293bf 0x10ba4f6c82108ad)))) (q (q (q (w 0x26921a2c3450676 0x111420483450886 0x133c4c349f5874e 0x212c38789a506de) (w 0x1c2424a8315094e 0xcb421a498787e2 0x2876513863e942f 0x129c387836f1282)) (q (w 0xcfc163494187e2 0x289e4ed8950944b 0x90c12586fb04c2 0x289c1ec4a2f84f2) (w 0x210c517851d072e 0xfc430e86130b96 0x1c244fa87030a56 0x1c144c3854b08a6))) (q (q (w 0xc515852b07e2 0x9844e483d8930f 0xa9c2e785c31086 0x1bf44ed82910df6) (w 0x25042a5827912a2 0xfc438289870872 0x28ac4fa87030a56 0x1c3a4a0c7090006)) (q (w 0x13244d284d70f66 0xc5423c884b058e 0x1894517854b092a 0x182c30385cb0bee) (w 0x146c1cb83c107ae 0x1c2c22f82cf0a32 0x1c344fa87031282 0x28ac38483f10a56))))) (q (q (q (q (w 0x5ea386c7050006 0x24cc4a849418892 0x28ac38689518a56 0x135c4d240038006) (w 0x1c361d1884b058e 0x12f24c3c0050241 0xb9424444bd83d2 0xc9422849c989c2)) (q (w 0xafc298891293b7 0x25404786d0944f 0x27be1fc89ee945f 0x276a502ca05058d) (w 0x13842b149db8586 0x28e60018701146f 0x28264258a09058d 0x1bd60ba81550de9))) (q (q (w 0xbc401880270295 0xf5c01082d49477 0x1f5c229402187b2 0x28f626e85628faf) (w 0x28fe11782330ae5 0x5da520c15102e9 0xe9c28c4a4381fe 0x1c0451b845f148b)) (q (w 0x28ac389852b0006 0x1acc47a8862948f 0x3ac12586fb01fe 0x146c1cb80e107b2) (w 0x210c51c845f0a32 0x14ac00187010c26 0x292619c890291eb 0x291c38188f508a5)))) (q (q (q (w 0x23d651587050e26 0x47419589430d65 0x3ac001870113ba 0x146c12588c09287) (w 0x1f243ee853f0a46 0x114c460c4970c2a 0x23d451c870b08be 0x23d63878a2b0e0a)) (q (w 0x10da296c52d0a31 0x1c4a4eec3ad02c6 0x23d41f88a2b12a2 0x1ea4471860e9473) (w 0x28e429a88970e12 0xc38088f507e2 0x2312471ca2b0e0a 0xe0c48248c586fe))) (q (q (w 0x241612782a291eb 0xc3808a3d11c5 0x28e616483da91c7 0x147c51ec29f0861) (w 0x191228fc52f0746 0x111c4714a478bbe 0x13b2471c0030e02 0xfdc22b4a4b943a)) (q (w 0x22a616488a8949b 0x256a527c44b0ac5 0x1fba528c0df01ae 0x115a529c489062a) (w 0x135c50749ab9356 0xa542a74a558586 0x28da52cc4af14af 0x111c2b14a5b888e))))))) (q (q (q (q (q (q (w 0x297e001870114bb 0xd8c530c36712d9 0x1b4408d80290d66 0xb944ad8a5101d6) (w 0x22d2528c15109c2 0x1acc37d81730faa 0xfbc08d80eb1286 0x148c06e82d90da2)) (q (w 0x286c28c8521083e 0x102c3418a5108be 0x10c4389832502a2 0xfc44fa842f08ba) (w 0x1c14384860f074e 0x111c51588e30872 0x1c02307c0030e02 0x13ca341c00314b6))) (q (q (w 0x18661be89290c32 0x1b461f88951112d 0x146c26c829f1055 0x1c2600187010abe) (w 0x5440b08a2d0df5 0x26b244bc4311292 0xd74195842d13c6 0xeb430d8a2f0592)) (q (w 0x17642d18897072e 0x24a432983670cca 0x1c4c46087dd08ae 0x1c3c38485230a56) (w 0x1b4452f845f09ba 0x183c38186830e16 0xc3808a2b088e 0xe47184390e0a)))) (q (q (q (w 0x5e2307c52313e1 0x3d4131461b8226 0x1a0e078894e8ccb 0x642368c09902f9) (w 0x117a380c02f01b6 0x5fa382c21d0386 0xa3439547098236 0x1c3e30e84548e17)) (q (w 0x1c4e202828d143d 0x66a44bc5b30411 0x10da112c223044a 0x3436a48c182c2) (w 0x238e0048721001e 0x250e1e483c10a31 0x12424a8c0930439 0x73410f49ad836e))) (q (q (w 0x3cc43f49f192ba 0x28ae11d821c90ff 0x1072516c87306a1 0x286220dc41b057e) (w 0x1c84471441d948e 0x8a424b87ca91c7 0x14fc3f2847c8f97 0x28660f181cc8fcb)) (q (w 0x1b52517c7c90fb9 0x277a523c095011e 0x8624efc6d5100a 0xb6c1634a51836e) (w 0x19142944a5f9056 0x212c2184a6384aa 0x299e0d1820a94cb 0xfbc1f5830914c9))))) (q (q (q (q (w 0x29ae08a890694d3 0xa8a536c06f0865 0x20dc1554a6f84da 0x29c606c8194906f) (w 0x10dc21983c31449 0x2992539c307144b 0xc241774a7585b6 0x1482177c3ef07d6)) (q (w 0x7e42de4a77874e 0x29ee0e0827494f3 0x29f60c98191043d 0x71a41bc281106d) (w 0x71e244849303c6 0xb9c44283c107d9 0x2266270889894ff 0x124a540c3150921))) (q (q (w 0x29cc1b04a8385ca 0x57c0bd4a7386ca 0x2a1e16f82c6950b 0x6ae0d581a7115d) (w 0x22be13281f3121d 0x22443c9490f840e 0x11bc4e487829513 0x8a44e84a8b88da)) (q (w 0x16ce2d9820693a3 0x2a3618a830b07d9 0x2a3e2e785c304bd 0x2a46015802d0925) (w 0xcec50785410abd 0x2a34163884b0866 0xb401581a1091e 0x2a3425d43318662)))) (q (q (q (w 0x56c06d817e9527 0x464089881c952b 0x2a661ab8562952f 0x26dc1d783c30865) (w 0x49a54ec32b1537 0x1f7254fc0050016 0x117c28d4aa18a46 0xebc552c55b1547)) (q (w 0x29cc21983c309c2 0x7ec005832b136e 0x1de2553c1610546 0xb744754aa98352) (w 0xe8c53248eb89ba 0x68c1034aab858e 0x138416d8a80955b 0x2a0618582f085b7))) (q (q (w 0x24aa557c30905e1 0x12cc27e4ab18a56 0x2243304ab389ba 0x1ec3364ab580fe) (w 0xd4a55acab50d76 0xdcc2794ab7859e 0x292e1b78a4a9573 0x115a554caa90e39)) (q (w 0x2aee1b78a2d945a 0x222255ec0ff07b1 0x7942a54abf81e2 0x2b0e07f894e9583) (w 0x1aec35b8a131379 0x284e35e86c90d8a 0x1cba562c36f06a1 0x13b4277836f0452)))))) (q (q (q (q (q (w 0x1cbc04486b689db 0xf5c2868478958f 0x143616788430c42 0x1e3c00680090bc5) (w 0x64c0c882189593 0x2532565c00d0012 0x27ca566c56109ca 0x2b3e10d821900ca)) (q (w 0x1732565c00f1595 0x3c3618009001a 0x3c36c4ad18d86 0x1cdc0fc800915a7) (w 0x240068ad295ab 0x43413b4ad38e6e 0x28436c4ad7837e 0x2b6e26f821895b3))) (q (q (w 0x2b62483c101120d 0xfdc3994ad98136 0x1f5e3eb853c95bb 0x2b7e0ac815d0db1) (w 0xbb2570c2e90069 0xb3c3984ae39466 0x77c10c4ae58e72 0x6044fc4ae783ca)) (q (w 0x2ba6164849293f3 0x123a439c87308ad 0x77c10b4aeb8342 0xdf43b04aed83ca) (w 0x118428d4aef86e2 0x2bce271856295e3 0xd4257ac37d0fb1 0x2840bf4af78cba)))) (q (q (q (w 0x113457dc11b15f3 0xea44508a6a95fb 0x11340b08afd0326 0x6fc13b48a183f2) (w 0x22c048886694d7 0x136c22f4afd823a 0x2c06167871895ff 0x482581c06911f9)) (q (w 0x872582c3eb1306 0x2542583ca910386 0x24c10b4b09836a 0xe32585c237036a) (w 0xe361a0831109f6 0x13ee014802f0439 0x9c45388b0d8ac2 0xc544d34b0f84ea))) (q (q (w 0xe24d3c54b0a9a 0xe4a00ac303002a 0x11521c8c391057a 0x125c277439386de) (w 0x8f45684b118452 0x2c563e884569627 0xd4c18180170071 0x5e1b880b308ae)) (q (w 0x1b2a478c4db11e1 0x1b1c58bc52b0aa6 0x199258dc9331633 0x187435e81a90b96) (w 0x114c20486b30d8a 0x140c26b84df09b6 0x79433f86b50a0a 0x12d413c82950522))))) (q (q (q (q (w 0x1ed41f886bf0872 0x2c5c2a546658d86 0x12d458d86c70cca 0x1ace2a986c68ccb) (w 0x140c2b084dd1299 0x27bc22b839706ce 0x173c2eb8843103e 0x19fc35a86bd054e)) (q (w 0xa440f284090d6e 0x152c26b8279052a 0xfc425a86c30abe 0x1ace35986ca962f) (w 0x1afc3328b19162d 0xb1a332cad11636 0x8843e24b178716 0x7b418a84c08f8b))) (q (q (w 0x12bc24545478a8e 0xd742b0835e9633 0xfdc2a786cc86bb 0x1374281435f87e2) (w 0x1cac1fd86849637 0x2c7e18884c0963b 0x2c863bb83f71511 0x2c8e1fb83fb0d1d)) (q (w 0x2c8c34d83f90f01 0x1d9c202868c9647 0x2c9e202867e964b 0x2c965918b250ee9) (w 0x2ca634583f90ea9 0x2cae1f3830b131d 0x2cb63bd83f90d29 0x2cbe34c83f90efd)))) (q (q (q (w 0x2cc610e80670431 0x2cce0f481e30439 0x201c0ae815910cd 0x26c4464b35823a) (w 0x2ce6167884e966f 0x11b422f81b71595 0xab4165827c9677 0xdbc38c427d88ce)) (q (w 0x18c03b4b3d8e4e 0x2d060448718967f 0x2d0e15e82c30831 0x271a3d4c4450f51) (w 0x47454b49c789b6 0x201e2268806952f 0x271200ac1d30029 0x14bc4dd41d38896))) (q (q (w 0x21ee26d887a9377 0x18f247ac44b11e9 0x142c531463d801e 0x298e2248a94938b) (w 0x29fa54ac3831565 0x138c5284a7f8896 0x27e608389f894a3 0x29aa541c4e11505)) (q (w 0xb145134a6b823e 0x27c627289f0944f 0x9f24d3c891134d 0x1184382427d859e) (w 0x147e220851e8e0b 0x6aa539c44714e5 0x119c24d41ab8312 0xcc601483308937))))))))) (q (q (q (q (q (q (q (q (w 0x2ba553c447154d 0x4a2056c0ad000a 0x23d2057c125000e 0x2c53c412589ba) (w 0x23d62268b348253 0xd4a198c4450661 0x29e6167837100fe 0x10c2506c0291419)) (q (w 0xc842b24ab38872 0x13fc1a0838e966b 0x11242b1438f8a06 0x11bc23884fe968b) (w 0x2d260148274968f 0x269a5a5c52b0a95 0x7044d34b4d8a56 0x28cc26049a784ea))) (q (q (w 0x116430d44c18916 0x212c32c44598226 0x4240bc461b9556 0x19c41b987568cb3) (w 0x13940528566969f 0x1e6424b87a696a3 0x2d560078a7c96a7 0x24006800f0bd1)) (q (w 0x2b8c2494b578f26 0x68428b843695c7 0x2d6e1a3807696b3 0x9ca1f0c3e10831) (w 0xfdc35f4b5d8222 0x18c631880b296bf 0x24006800f032d 0x3c0c84b6188da)))) (q (q (q (w 0x1d8a5b2c00d16c7 0x1c6a5b3c67b06e6 0x111c21b4b1d963a 0x260e1d3898296d3) (w 0x2dae0aa81530ae1 0x9ba5b6c60907b9 0xbc1394b6f8372 0x9ca5b8c24b0f5a)) (q (w 0x2dce01781b90c7a 0xfac1f783091205 0x2dd6270894c9207 0x2d225bbc10d0295) (w 0x6fc10f4b498056 0x2dee115866096f3 0x18f25bec3971565 0x2dfe13982750376))) (q (q (w 0x2b3a5c0c1bb15c5 0xb3c35d4b8382c6 0xfec07a87e2970b 0x111c17647e3850e) (w 0x1bc47e4b87888a 0x20b4152406b80d6 0x2e2e319851c9713 0x22e2583c561160d)) (q (w 0x243084b8d8b32 0x2e3e3c3800f001a 0x3c5c8c0090325 0x3400486dc9727) (w 0x1c625cac75b001e 0x1dfa5cbc75d0352 0x2e3a5ccc55308a6 0x2e6e0078ac90aa6))))) (q (q (q (q (w 0x2e6a4acc2cf12b1 0x1d8a5cec63d10de 0x3c43464b9f80fe 0x243714ba181fe) (w 0x1c6a5d1c00d001e 0x2e865d0868501e6 0x2e8a5d2c00d0021 0x242f04ba38eee)) (q (w 0x2e9e3c1800d001e 0xd425d4c00f1591 0x1e6a412c209104a 0x122a5d5c72b0352) (w 0xe9c5344bad89b6 0xc543d44a69888a 0xc3c3d44baf8616 0xcac5954bb1860e))) (q (q (w 0x147424180d9032a 0xf3433189830f52 0x23f45d782c71492 0x1114218894514d2) (w 0x2243f04483874e 0x2241aa46638726 0x98a5dac2cf1767 0x148c48d4bb781fe)) (q (w 0x23fc29d880908f6 0x290a48dc7c90aea 0x2245da85fb0b46 0x2ee611482a8976b) (w 0xa041534bbb8b9e 0x2efe5b98274977b 0x2f06082810f0325 0x22225e1c089111d)))) (q (q (q (w 0x1d9a5e2c22700f6 0x112422286bf01fe 0x17062e08646978f 0x191e239846f0a91) (w 0x1ec647c87b10e79 0x2ec05b81e7047d 0x79e14a8b94816f 0x274247cc24b0a39)) (q (w 0x7ea46cc28111b2 0x6d410e4bc988c2 0x2f3614682a69797 0x25d25e7c23710a9) (w 0x43413a49758802 0x6c25e9c1c517a3 0x6c610382090036 0x5ca5eac0eb1239))) (q (q (w 0xeb44704bd781d6 0x2f6e04a889897b3 0x22325eec09702f5 0x2a44571488d811a) (w 0x2f86462898497bf 0xd825f1c32b0e01 0x152a5f2c08f0656 0x6dc58c4be7894e)) (q (w 0x2fa611c88549633 0x87255cc2351571 0x137c2b14beb80f2 0x2fbe0d1821697db) (w 0x1d9a5f8c0fb0ac9 0xff42f34bf386fa 0x2fde50a884a97eb 0x28625fcc4210a39)))))) (q (q (q (q (q (w 0x12d42a84a198056 0x24e42a74bfb852a 0x2ff614a84d7096a 0x1d525ffc4af08bd) (w 0xdbc3ec4c0190da 0x300e22387548fb3 0x22ca602c4af1695 0x9740bb4c078f92)) (q (w 0xa140d2825e84bb 0x2fc607b8bf09813 0x5fa605c5311189 0x252c4784c0d8892) (w 0x190c2944c0f89b6 0x304e110820a9823 0x305604280810add 0x82260bcba10d79))) (q (q (w 0x18342034c198ffe 0xe2458b44078b52 0x1f4c53382748c1b 0xaa440c85cf01d6) (w 0x2cc427d8a7094cf 0x29ee0e08a7b04e2 0x2072587cb31161d 0xc5425e4b178206)) (q (w 0x244225ec85d1696 0xe2c478491187e2 0x14fc1dd85289663 0xe2c28143bb8a76) (w 0x269260ec4a91837 0x249c2778439099e 0x21745a583f1092a 0x10641848490983f)))) (q (q (q (w 0x12b420a854e9843 0x30541124c238526 0x309e474855e984b 0x249a614c283054d) (w 0xa0c34f4c2b844e 0x16fe2df8246985b 0x233a617c4470ec9 0xdc435d48cf844e)) (q (w 0x166440f8a4308ae 0x115a618c5cf0bae 0x6fc58747e18fc2 0x340c882769867) (w 0x30d631e800f0012 0x11541fb83710ec9 0x23436a4c3788a6 0x30ee22387189873))) (q (q (w 0x30be5218089185d 0x1ffe0bb87ff0419 0xa8c0d180eb03e6 0x21d261ec27104e6) (w 0x21d6165897506da 0x1e8261fc3670171 0x1ec4474c418aa6 0x238c25a87269887)) (q (w 0x55c2ca8600988b 0x30ea0abc0cd073a 0xf722cac66706e2 0xa300c2ad0562) (w 0x1e40d18205043a 0x32c2df4c3b8442 0x188c21a45bf831a 0x258c309831d1086))))) (q (q (q (q (w 0x259c4ca462388ae 0x27c4ae496781fe 0x312603d8818988f 0x2652625c27b0449) (w 0x11c05c4c4d8b46 0x314616788c8989f 0x15aa629c0450295 0x24e42a64c5584f6)) (q (w 0x316611b8b0898af 0xb2c1fa836d109d 0x2dde01d8b768597 0x249262dc0a5043d) (w 0x89c6244c5d805a 0x19b41b7867898bf 0xf541a94aef95de 0xdf41fb87a498c3))) (q (q (w 0x2e8a631c45508a6 0x12bc2484c65895e 0x31a661d8a4298cf 0x236a61bc447186d) (w 0x1062635c28101ea 0x15342a583c7062a 0x12d411e850298db 0x2d0435a4c6f870e)) (q (w 0x1e5c5da87269683 0x1c2c3424bb58ec2 0x23ec343470b917e 0x3d433f48fb917e) (w 0x5da638c3d31742 0x31d60798c738112 0x31de11b81b30439 0x2daa5c9c00d1725)))) (q (q (q (w 0x3640a54c79810a 0x2174298825113aa 0x18f402282951266 0xa540a54c7b8c8e) (w 0x24cc5b04c7d808a 0x3206295886f18ff 0x18f2641c229124d 0x89c32a4c85847a)) (q (w 0x322612a85be990f 0x17642d18c690555 0xa3c61a4c698ac2 0x222c3c74c8b84e6) (w 0x13bc32a8640991b 0x14ac267854b092a 0x20fc5214c8f8452 0x1c9c649cabd1923))) (q (q (w 0xe5c05c8079191e 0x117c26c8519068e 0xe3425784b503d2 0xfc40a081430a96) (w 0x11c42958c7b0c7a 0x1aa42a986ac871b 0xcec0708434991f 0xa7c2ae84d904a2)) (q (w 0x135c49c8c7a992b 0x11c4001838d192a 0x31ec4458938871b 0x222e4d284210886) (w 0x32563af85530ec5 0x8845da8b1506de 0x6840e381cf03e2 0x13f400380030ac2))))))) (q (q (q (q (q (q (w 0x10d42a0831d0fe6 0x224431e884b0abe 0x104c0a08143124a 0x38463d83f1082a) (w 0x222c128800702c6 0x15841e98185071a 0x301422f4141888e 0x21bc6408b610286)) (q (w 0x12540f3854a839f 0x225427884ed06de 0xe3611482a90baa 0x1e74276c5530f45) (w 0x315c14a8b9a8a83 0x15641c6854109ae 0xe3626784710006 0x222e0a08447039e))) (q (q (w 0x2e6e2958bf91349 0x2b1427884c50e49 0x3254044836f1486 0x17542cc865d112a) (w 0x2ed611482a90b9e 0x158425a823d09fd 0x2ea63c78ba897f3 0x2fe4602cb8f0aa6)) (q (w 0x28e25dacbb50a82 0x2964257849107e2 0x81c0d181a90eba 0x26540a882a303e6) (w 0x158438c8b9501fe 0xd4c1ea84569473 0x28e4044836f02ee 0x1f4c32e8843103e)))) (q (q (q (w 0xaa42e785d70b32 0x2fe43b043d58452 0x2e6c5da4a39972a 0xc0c281411116) (w 0x12bc5694141888e 0x154c39d488b9696 0x222c62bc73f1737 0x99413c81a90e72)) (q (w 0x15d407f82431586 0x325e38a8a430b3a 0x2b1c64b81cf18ad 0x50622380030282) (w 0x1dea632cc651695 0x319464bc77f0aa6 0x99413c81a90ef2 0x15d45e382431586))) (q (q (w 0x22438e8a430b3a 0x73c64b4c658eae 0x111c001814118ca 0x8a41b78b148283) (w 0x8a41b78656839f 0x115c24a835e98cb 0x225440f835f89e6 0xdbc15485d50bae)) (q (w 0x2b4436482950452 0x1afc35b86bb0cca 0x50600184470282 0x3266113807f1179) (w 0x2fe20a0c4490281 0xa0c3334c9b97fa 0x20844674c9d8cfa 0xa9c1138c9c993f))))) (q (q (q (q (w 0x148c4564ca18552 0x2af429e83970a1e 0x31a4121860b0ca6 0xfdc2e2826304c2) (w 0x1c643b280ff0506 0x30bc36648ad8d76 0x1be42cf4c2f8e56 0x1e94617822906de)) (q (w 0x26540e786c88df3 0xa0c15385cf0b32 0x73c3934c6987ee 0x11240a88c691947) (w 0x2245214c6987ee 0x16640e786c9194b 0xfdc14182a70b9e 0x328e1fb8ca3194f))) (q (q (w 0x1be626784490df2 0x11411e84ab03e1 0x2d5c13c81a31756 0x1cac121826104ca) (w 0x117c60e82c69953 0x147428d82210746 0x1e9c65485591032 0x3fc2ce85750aa6)) (q (w 0x1b343d08c2f0112 0x112400185610e56 0x2c4a654c4d708e2 0x12541b38503194a) (w 0x1f2440f853f08ae 0x173c2e985d70b32 0xfdc2b08283054e 0x14742a987289627)))) (q (q (q (w 0x1462652c429053e 0x12dc255845f1332 0x5540a9856e9333 0xaa40ba8289044a) (w 0xb442ec85a3054e 0xd9c22b86230c3a 0x154c39489990a06 0x238c044823d194a)) (q (w 0x1c5c35a869f0e4a 0x1574589871f0da6 0x135c65483f70ab2 0x158423888ad0df2) (w 0x206237cc4490006 0x2244ccc0ff0452 0x1cac36687a5194b 0xa9c21c89fc9953))) (q (q (w 0x22b46518ca89957 0x2adc3cd4ca38892 0x140427f83670956 0x17dc40c8b570442) (w 0x30bc04480ff0b3e 0x11242b0872b0d9a 0x184c32e8ab6985f 0xd9c25584570e46)) (q (w 0x8f4654c50109fe 0x2c4c35a808911c6 0x328c4568c2f07ee 0x112400185610df2) (w 0x10740cc84a2995b 0x18ac0ec85090a52 0xda415d85a90c86 0x114c1da82cf06de)))))) (q (q (q (q (q (w 0x184c55e83db08ae 0x16742cc87c90c0a 0x3fc521887507ee 0x1cbc56387410e2a) (w 0x32b439a872d0d6e 0x290a0ecc4490006 0x214443ac08913d2 0x1afc39987570e3a)) (q (w 0x504224818503b2 0x26420a0c003088e 0x78c61a41d98452 0x15342a5813904ea) (w 0x264614988910ab2 0x175444a8c1f1929 0xa4c51c82290552 0x13cc48884569473))) (q (q (w 0x17542eb8895103e 0x2446114836f0552 0x59414f89d30bc9 0x32b61258540983f) (w 0x1b240448c1f187a 0x9c260fc2931126 0x240068caf8322 0x244460f8bf90c7a)) (q (w 0x224c44889911472 0x315a4c8c0030526 0x4345df4a398496 0x30f25dfc2931122) (w 0x2efc36c81651472 0x224c4c886b7158e 0x325a4c8c0030526 0x8a45334bbf8496)))) (q (q (q (w 0x2245d18c9b0efa 0x264435f87330eae 0x50414981851122 0x19a24c8c4470006) (w 0x13fa64bc72f00fe 0x11244c84bfd97fa 0x178c2a986109323 0x32ce0cb89491963)) (q (w 0x10a40b2829f13a6 0x115c1cb899c996b 0x2e422f83671292 0x7740dd806100ce) (w 0x1d945ca86dd07ee 0x32de0448c3c933b 0x2e436283671671 0x18403381dd0376))) (q (q (w 0x1b342e68ad107ee 0x3ac09a899d196e 0x1eb45b882730546 0x1e1a4cec8930496) (w 0x30d456487878aa6 0x2ce662087a69593 0x31063cc85530f29 0xd9c3118cb9859e)) (q (w 0x2ce41fb85410a06 0x1574267856118ca 0xfdc0e785409977 0x158465d84ff1672) (w 0x2b240ee81bb03c6 0x1e0a564c89304ea 0x2c844408ae3059e 0x2b4431e8b610112))))) (q (q (q (q (w 0x1e62440c3d30ac2 0xf6c1ec82cf0a12 0x125459c83f70a72 0x8843e4860503e2) (w 0x2240bb88190b3a 0x15840d08b810d66 0x9b44408ae387a6 0x2b240758135021a)) (q (w 0x224c65a8449192a 0x325465b86b2826b 0xc65a899d026a 0x315a09ac8930892) (w 0x111c09a8cb5133a 0x11244c881850006 0x32da09ac1411126 0x1d5c4ceccb5177e))) (q (q (w 0x111c44981350d7e 0x4d622481410006 0x2b4c41e83f71955 0xa3c5d18c3516ae) (w 0x264409a8279026e 0x20843fe41358282 0x2e4c15141418726 0x97410548218c7a)) (q (w 0x17642bd85a31136 0xbe4203425d844e 0x101e224818485f3 0x1c3e1b8825d0e1d) (w 0x21524c8c4450ecd 0x1db2590c76b1936 0x6a416484950922 0x82c1a984f30346)))) (q (q (q (w 0x17543e9865d112a 0xdbc11482a90b9e 0x1af40448b210ee2 0x158439887550e36) (w 0x26440c084451643 0x2fd61b48bf49323 0x32ae21e843b0bcd 0x2fd622a8bf508a5)) (q (w 0x25d407d8b6b1956 0x166440f817702ea 0x22415385cf0bae 0x1dd42dd86bd0d4a) (w 0x1d9c39887550e36 0xc3a287690dbe 0x6044c884451977 0x4d42238003080e))) (q (q (w 0x32f621c84549323 0x1dcc65fc5530edd 0x59461e824b1983 0xa3c4858893103a) (w 0x1af4661c08910aa 0x32aa662c0030302 0x55400f8cc78ae2 0x5d41058975018e)) (q (w 0x175c2cc87d3103e 0x22415488190b9e 0x1d5466284069993 0x4d609a8991088e) (w 0x4d2203c63d1915 0x3fc62f4135888a 0x322e62f86769323 0x1b22662c4490d7d)))))))) (q (q (q (q (q (q (q (w 0x233a665c2290cca 0x198435f83f71862 0x1ad2467cab50d9a 0xa0c50f4c318892) (w 0xdb46554ccd87ee 0x207c37a845708a6 0x175c1544ccf8af2 0x334e0448a6699a3)) (q (w 0x335623584670a71 0x160a66bc4490d75 0x9e413a457f8afe 0x160e10582ab0346) (w 0x299e03d822714cd 0x1c6266cc1bb0f59 0x111c3aa866d1322 0x2e3437a4cdb8006))) (q (q (w 0xfdc22b837b1956 0xa4c533437b986e 0xdec3b24b8d8006 0x89c643861d171a) (w 0x1d6455a866d0d46 0x111c3aa87430db6 0xdee001816f19b6 0xaac36dc835176d)) (q (w 0x135c1a080b6906b 0x105449c89a9068e 0x1e43ad8c9510ba 0x79c223813506f6) (w 0x326c5ca40b7888e 0x2ee43b043478eb6 0x290c2cc85cf068e 0x111c38c8755016e)))) (q (q (q (w 0x1d54456800306f6 0x2b8205bc16f088e 0xec0868095038a 0x5141e589d4868f) (w 0x242c20343cb829a 0x1b72203c75b021a 0x2272456c16502c6 0x92c3d682a303ba)) (q (w 0x2e540228c95113b 0x101c45688930dba 0x111c09a837b016e 0xdec1478b9486f7) (w 0x115a05bc0b7088e 0x19f217cc35305f2 0x1e5a1bdc72b1322 0x6a40f884af096a))) (q (q (w 0x22bc10644078346 0xaa41108229080e 0x16642ba85b70b9e 0x3fc521859d0b3e) (w 0x206407f88e2915b 0x240078ba4915f 0x224404488af044e 0xe3427f49918006)) (q (w 0x88447b84b51696 0x5d42cc85cf0552 0x2241a5856102a2 0xc5c1c749a98006) (w 0x199c25a88ad0a9e 0x1584110822711ee 0x16546308cce871f 0x197438f87170d3e))))) (q (q (q (q (w 0x173c2eb818b01fe 0xe3c15488bd1032 0x2241a589911352 0x27a40ba438f8006) (w 0x1664521459582a2 0xa9c11385cf0cce 0xe3c13c8295115e 0xbe21c7c0030112)) (q (w 0x17ec30e843d0876 0x1a941b8825d0e1e 0x1d143b4866f0e36 0xc044812d071e) (w 0x2ed212ec535016e 0xc5b0886f071a 0x5b217cc34b053e 0x9142b78cab00a6))) (q (q (w 0x1e243d1819b0ae6 0x62c0e880131936 0x326c3a782cb04ca 0x3fc13d8407041a) (w 0x323c0ce8c9b0e4e 0x8841148223102a 0x11414f82a9054e 0x15d42db85cf05f2)) (q (w 0x16742cf85990b2e 0x5940b181750b36 0xc04481510852 0x14e448825d016e) (w 0x3646228b4b04a1 0x275466881450452 0x31ec1f88413199e 0x1c5c369871f0112)))) (q (q (q (w 0x2d2c1c641458d3e 0xf543938c4517f2 0x208402288ad028a 0x22409a889100a6) (w 0x97405b834b0006 0x290c390882080a7 0x165415385cf0b32 0x2240298279052a)) (q (w 0x97459080b70006 0xc05b834b02de 0x173c614837a80a7 0x5440ba81458b32) (w 0x255a0b6c0030112 0x5440b68667109a 0x328c5898c2e82db 0xd2c001816f0df2))) (q (q (w 0xd9c37c88b6848b 0x114c22b8c691992 0x1c5c34f884d0e56 0x5b4122871f0da6) (w 0x5440ba85990c26 0xd2c00180890ac2 0x290a0b6c053016e 0x5160018089028a)) (q (w 0x1cac1138cc91855 0x1c5c34f8667109a 0xc0a2871f0da6 0x8846548820828b) (w 0x175c37c82a91946 0x1c5c34f884d199e 0x914390871f0da6 0x2242b0816d028a)))))) (q (q (q (q (q (w 0x14c05b834b0006 0xd2c0b780531976 0x89c6684053816e 0x941e541458022) (w 0x5b608689d304ea 0x5940ba85790289 0x12d45fe414582a2 0x18f4669822111ee)) (q (w 0x2242b08145196e 0x224444980b70006 0x4d4029829302da 0x10a40b28cb2828b) (w 0x326c60f42459126 0x51412288211222 0x4d4149889102da 0x14c0b780b70006))) (q (q (w 0x9160b18cb4828b 0x173c1228279054d 0x2240a881750b32 0x154c33b42458006) (w 0x92c533825d8cf6 0x2b8a17cc003196e 0x3ac1368881008a 0x32dc12582f91592)) (q (w 0xc1a5816f02da 0xfdc66785d682db 0x118c37287490d4e 0xa3c4108b57054e) (w 0x514122816d04f2 0x2dc0018089026a 0x2dc0298cc300a6 0x12d42a740538006)))) (q (q (q (w 0x5160ca8cae816f 0xb5a0b6c1e104e9 0x312c153424585ee 0xbde40f869c85af) (w 0x30f2029c44500a5 0x326c5d142f9851e 0x173c3be82a710a2 0x20642cc86710452)) (q (w 0x1c7407f8a4318be 0x26721bdc0890eee 0xdec5d1828f1126 0x1d9c00184470eae) (w 0x77c245405380a6 0x14a1bdc56103da 0x111c66b4053888a 0xe3e2b08bde871b))) (q (q (w 0x65a1e5c4cd06a1 0x2da1eac45f038a 0xfdc29f40b7852a 0x30b435744078506) (w 0x1c64141876488c7 0x238c1418b568b2b 0x207c14a835e8b37 0x17542eb86cd112a)) (q (w 0x1aec1b782a9194e 0x1af435a8ad10d92 0x2e721afc4470892 0x1124332469d96c2) (w 0x1b3458988ce8d4f 0x1b9635e86b50d76 0xd7c22386a70892 0x287a1afc0530006))))) (q (q (q (q (w 0x112436446a787ee 0x112466546f98452 0x1b9622386e48e1f 0x2fc05e805f16b5) (w 0x112437247498a02 0xc1af86f90e1e 0x12bc2a5435f80a6 0x11141af46e5852a)) (q (w 0x1b2448886ba86bf 0x2b441478665088e 0x8f402287488df3 0xdc41b786610d92) (w 0x207c1c6845706ce 0x1c3e2b082a90bae 0x11465a889d0d65 0xfdc38782270cc2))) (q (q (w 0x224c2e686f90d9a 0x1af4568828f1216 0x4d402980030892 0x17921afc44506be) (w 0x3e0068009001e 0x331231ac1e10c69 0x2d2a029c35f00a6 0x5b40a6435f896a)) (q (w 0x5b65b685c8829b 0x90c28c8265072e 0xf6a37cc86f0a56 0x1be43a083f71922) (w 0x1cbc56380ff15ca 0x1cfc22284470e62 0x1adc39d845f0aa6 0x1ccc37e87390352)))) (q (q (q (w 0x1be602987150892 0x10a4410837b1115 0x154c39f852b0a32 0x1c3e02986f90e6e) (w 0x1d265f3829515a5 0x22062228a430e61 0xb2410689d712dd 0x2b141a984cd098a)) (q (w 0x167c44a85b70bee 0x1d2439e836f1102 0x158438781a10a56 0x1be435b87150e66) (w 0x1124563872f0e76 0x2f2387c0530dfa 0x2a4401281a31826 0x19a42b081c70926))) (q (q (w 0x115c164836706e2 0x18142db861307b6 0x290c2ce859f0b32 0x3fc37e8ac70e5e) (w 0x1cc41fb87150d6e 0x963998741088a 0xe7425180cf1811 0x16a420e85ff0c56)) (q (w 0xdbc1b4843b0576 0x184c1ec845708a6 0x16643e485750c0a 0x1a841658a430b3a) (w 0xfdc01281a10a0e 0x1d04222873101fe 0x1cb439a81350e1e 0x11d435b87150e66))))))) (q (q (q (q (q (q (w 0x1124563872f0df2 0x10d2012c0530dfa 0x9209ac31d0872 0x68c5744025888e) (w 0x1bf42248ac68c57 0xe661cc85dc8df3 0x252421482f915a5 0x1be422486b70496)) (q (w 0x9422f85530e7e 0x111c02986fd0e76 0x17760298c5685f3 0x1eb40b281bb1041) (w 0x2f4c39b81030db2 0x1be412582728df3 0x14c17c80250bba 0xbe41478ad285f3))) (q (q (w 0x822012c053004a 0x184c2bd865d0796 0x2dec36440538c3a 0x4445148b5c85f3) (w 0x177602984568797 0x1be66558581002d 0x1d92007c78b001d 0x1862387c68b080a)) (q (w 0x162c49f4749892e 0x125c39c48818b46 0x227631e886e9117 0x21744a184b90831) (w 0xb3c43f48ad9696 0x22de014891c915f 0x22ba467c4e108bd 0xcc17748f78112)))) (q (q (q (w 0xfb2488c27507de 0xb0c20f493f94a6 0x2676243845e9323 0x26a63b183710cf5) (w 0x24fe1728a8b127d 0x2c7c0e98be31051 0xb9454589c914a6 0x24fa0e9c4c108ea)) (q (w 0xcec21942e588ea 0x2241b787e09053 0x151e2a3848e8fc3 0x24fe309837115ed) (w 0x274e006800916c5 0x107a4ebc20309cd 0x28a61f583ef0612 0xdbc22b850d0c25))) (q (q (w 0x234624b88d08a1b 0x1862439c3f710e5 0x234436646198456 0x6ec0f4848a91a3) (w 0x2036406820894a7 0x299e34c85530d29 0x1dc2545c32b0289 0x1dba564c69707f2)) (q (w 0x22c5424ae1965a 0x2b8e5cf867a950b 0x260a574c09d02fd 0x80c3d84983888a) (w 0x120e23784828f63 0x31c24b9c4db12e5 0x138c4084af784b6 0x2c4e26d8c1c9023))))) (q (q (q (q (w 0x31ba590c4e518b5 0x15846194b5d89ba 0x2a162248a8496c7 0x2c3a53dc4e314f5) (w 0x118459d4b0f8ac2 0x2db61278b8a9677 0xb925bdc19f1935 0x335420e42e58896)) (q (w 0x2e2e1b88350883b 0x1b3a5c6c0691535 0x227c1d783c30586 0x1d261158748973f) (w 0x28325d2ca8b0865 0x17cc55b4bb5874e 0x2e143624bd389e6 0x2f7e2fb8ab6970b))) (q (q (w 0x1a525f1c6010e89 0x6525f3c76f07f6 0xfec3494bf98492 0xdf432f4bfd8eda) (w 0x78c0e94c09880a 0x13844e48a8305ca 0xb964f0899283a7 0x21545ab83f71745)) (q (w 0x1dc41fb877c9393 0x2b3c58149e18f4a 0x1f2a567c06b0436 0x17943408b03851a) (w 0x72a609c5e10db2 0x222c29f41e183c2 0x18542ec87c90ffa 0x2472445c4570c3a)))) (q (q (q (w 0x139a48ac24b122a 0x45c48b4c1d8656 0x60442d49178492 0x307e088886690b7) (w 0x10ca615c09712c1 0x117c037892b0ab6 0x2b541514c2d8546 0x7e40b282a2985f)) (q (w 0x30b261bc24b1867 0x30f662b8c2d8496 0x2b7e56f81130db2 0xf94425838506b9) (w 0x23c1958b690866 0x92c03582a296d3 0x48c0b28b9b0e7e 0x35c3244b9b8db2))) (q (q (w 0x2e6c0058c458492 0x245462b4adf95be 0x192256fcadf1737 0x2c625c24902c6) (w 0x1b640b28c3c98b7 0xf3c0a54c3d8206 0xcac41584330816 0x2e6e61e8b9a879f)) (q (w 0x2b7a61ec28f18a5 0xa3432f4adf9736 0x2e6e24b87cb0c32 0x1a4c3f3828d1115) (w 0x2a7434547e79736 0x1a3400586990a1a 0x143624b87cb051a 0x2a7654d832b0eb9)))))) (q (q (q (q (q (w 0x1a4c146888b06de 0x2c08e8c2d0a1a 0x5fc04587e68a1b 0x143656f80030a1a) (w 0x19d4362828d1789 0x5da3f3cb9b0d26 0x22429b888b8b32 0x1a2a5cdc22906de)) (q (w 0x1a4433f8b9b16d2 0x314e07587cb051a 0x1b145cd8b690eb9 0x48c3f38c530f06) (w 0x299a3aec00b01d6 0x245462087cb051a 0x2b7c001850d0eba 0x1d7612486488a1b))) (q (q (w 0x1436001850d1826 0x14340b281631825 0x1ec445450d8006 0x8a4604865f0a6e) (w 0x1a445b44783880a 0x19fc3c18b9b0e1e 0x3ac2028b25023a 0x22c0c3478382ca)) (q (w 0xb1a3f3c17f02f2 0x14da445c2d91056 0xdbc04483530cba 0x19fc1cf888b0e1e) (w 0x101434882290fce 0x2c941f682c907d6 0x1a043c1816507e2 0x14342028b25122e)))) (q (q (q (w 0x2c521f6cadf0006 0x22f2286c09d15de 0x42387c2a303e6 0x1c3c12485e10e92) (w 0x5fc0c080790a1a 0xc11481090cb2 0xdbc16789628a1b 0xc741958cc1192a)) (q (w 0x30b432cc00b1536 0x2a723a4c3ed0222 0x30b43a486c51736 0x143400180eb0222) (w 0x14360058adf07da 0x1d263ee87f71621 0x10cc1e583290815 0x249c4888439073e))) (q (q (w 0x72c0f0819f079e 0x1f2c13c865904ea 0x245400580030452 0x310456f83ed0a1a) (w 0x17820e5c50d122a 0x225421887490c66 0x174c2ea84390f92 0x8a40e582a9124e)) (q (w 0x5940e5c00315be 0xf3e2cc8bba83c3 0x3ac433450d82e6 0x58c0b085cd0a1a) (w 0x2b7c0e5815103c2 0xcac3aa41cb8006 0x30b435e8a9b1736 0x2c07581110212))))) (q (q (q (q (w 0x5fc04e89ea83c3 0x19663c3878e8bc3 0x1d26147804b0795 0xe7c32c800d1096) (w 0x1bc54d89b70866 0x30f40c247838016 0x320a6c28f029a 0xe7c4ea814d0cb2)) (q (w 0x1e0c1518cc107d6 0xc0f089150bc2 0xfdc1f883ed15be 0x44458b41e18396) (w 0x9bc3e98aac8bc3 0x2e4c154828f0b9e 0x245c151876b03e6 0x7842f088670492))) (q (q (w 0xfb40018adf0452 0x219a0f0c1cb07ee 0x7840b285e102c6 0x72e1f681cb07ee) (w 0x7860e58c2d0a81 0x17921f6c5b30551 0x7860e581e10eba 0x16ce0b281630bc9)) (q (w 0x18ba0e5c1cb03c2 0x10dc21983970872 0x178650e84f283c3 0x18be0ad8a9710cd) (w 0x1d760fc8a390545 0x2e3413a81110cbd 0x88411a8217011a 0x2f3415382a904f2)))) (q (q (q (w 0x7e4151824b0016 0xe7c26c88e68f07 0x1e1e21984310652 0xe4c1fb84391982) (w 0x1e0c2eb881f08ae 0x6cc6238c9506de 0x92c3ae8659001a 0x1d760e581f90546)) (q (w 0x14723c1c4e506c9 0x5943ae43a18742 0x1fde08b899e8ebb 0xa8a340cc1f0d01) (w 0x245e0ca89118326 0x5140ce812d0535 0x6cc5c9429b8d02 0x24ac06d8473133e))) (q (q (w 0x1c4c53346819292 0x40c06d88e10872 0x9bc13c89c0943b 0x315c1fb8249143a) (w 0x330432c8b930366 0x924151845f0d02 0x1a0432c49c1892e 0xa8c22f81b31726)) (q (w 0x287608b8249133e 0x1e542a986810f31 0x270412482a308be 0x1d740e58917143a) (w 0x6445ea893c9383 0x28760cb8949072e 0xfdc0b085cd1962 0x58c14d8151103a)))))))))) (q (q (q (w 0xa8a3aec75d1382 0x13b24e0c1f9195a 0xa8c22f879d0d02 0x72c4e085e50492) (w 0x72e3ae85b30eba 0x2ce23aec09b100d 0x1a043d349c1985a 0x192422f87a10aa6)) (q (w 0x27042f482490546 0x5742f449c18396 0x5942f44a3982b2 0x72e4e081cb02c6) (w 0xb1a4e0c0450171 0x1274290465b8cb6 0x6cc10c424d849a 0x192224ec4df0472))) (q (q (w 0x270434c4a97832a 0x15745fb49c18cf6 0xc24186814a953b 0x2b7e572872e955b) (w 0x2c561258c2d0c91 0x89c282838b04b9 0x12dc2ae89270442 0x2c5e32c8439001a)) (q (w 0x245e3248249122d 0x33041f5811114cd 0x2c5c1f883f7080a 0x196462b82c7122e) (w 0x10c44a284410006 0xb178396 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,15302197383),(6,15302197387),(7,16107503728),(8,657604719695413264),(10,1188999232510689289),(11,479173073410974450647488144720672986374158),(12,8296332496021207130562548075782162),(14,827042477460455760500823244872),(16,846849518089030855946956030024),(18,14966702233),(36,954875282531164297),(41,106691651544554202632413198),(43,55497419007051623021921723318199173186),(53,133605092581515),(86,927837191354318991),(87,963870386419859607),(91,1121528812863299737),(100,103375628089503363965288518),(104,7969948304129337270408),(146,1085485721589465289),(148,1089971177127100555),(154,115459056443467),(160,34155733486838174628380719),(162,828762946549137542),(166,65288746528716161843118228),(167,927853687048913050),(171,4206235996806088712202),(182,1400667318371532822),(199,194621209395299),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(205,14905419600110310195234),(206,92918531571846),(208,1982691),(213,2089335797133173826439968242941962),(215,10847144907794660253702),(216,747804643539490373091471999016),(227,71939609680754869359984774),(228,1035927981531660455),(229,74962256289212361784475745),(230,1035927981128999046),(231,4169401058206027358255),(233,9150666051479267893455),(236,111225344855148633803726895),(240,67102836166825372690341910),(243,1121509569329307726),(253,11678343306),(255,127253167437028794598883412),(274,122105197422654854925770786),(290,12027736550505055838214),(291,1378164161628233746),(294,8966153571994233585811),(296,133053122240658),(299,3579082725447916797974),(302,16241524752),(318,297137346941367964621597106216),(333,9150553435094935224454),(348,1950157048700657686),(349,14794739153262386675778),(357,436896997912944662),(361,12027664488512367419398),(362,12027736546106405347334),(363,1000352269497798011410016755746),(365,1040450824827379878),(370,8486331036855090684078),(375,69521425950599287017750662),(379,235860076011608),(380,8855148803289835233310),(401,1486246156249423882),(408,599232802892890485976024080519),(418,130307027779789),(419,8523328107792261324935),(430,936862535504150670),(431,1121529914052772009),(445,1040455773703315625),(448,1026937277300465809),(454,14965915678),(455,69823805015486530030190735),(456,131955422773392),(457,1585329197751697487),(460,156546505898354161178027518096747805097990),(462,1522279351851835410),(464,1099011914171326642),(477,113652751966364216383176756),(485,65289927314005958895804552),(487,157787502420015),(490,1022417731935420554),(496,8228225254555254980759),(502,292760367212609574),(515,113643491624268673533354039),(516,1121521666105204940),(517,1026940026482163865),(518,8523395679932774801543),(525,136354006220952),(526,7626485626920758319577906935300162),(533,133606099534007),(543,30226576963107594317611036),(552,8929224051753341321418),(556,8191183131674529751187),(558,120960373612683),(559,1884387),(560,16040878255),(561,1116992767508553756),(562,136355885244595),(577,133606300901530),(588,13577312604388663763017),(589,2454431560583041301546289728946210),(590,1085468127255675049),(592,133605495554226),(593,13282160193960348811304),(594,71939646596776408078729384),(605,1117024664621465800),(606,9187573055373639614641),(607,614091106047893552814687387817),(608,74962256325246109491724454),(609,12618036865563303231567),(618,500915750973232424705161973518060919259202),(620,16108069068),(630,133057014005867),(637,1071953480082710663),(646,4169256920474741587990),(655,133605831196885),(660,1675403390463148084),(662,1121529913046376658),(665,136355885498580),(667,124523824041332732282282032),(672,16242311280),(675,72544072590572630381633702),(682,27381350506),(690,14351864145614343323654),(691,71939277558301695017074823),(692,14499438098204019736582),(693,14315123789751604543522),(694,526949196901974034),(695,14942159955973048975366),(696,15089733908562725388294),(697,15089887040847405711394),(698,3449143),(699,4169432579004432842800),(700,3514655),(701,3547439),(703,2203913),(704,3350793),(705,792372905794208187097280798734),(706,3350797),(707,3481873),(708,3514641),(709,3547409),(710,3350805),(711,3449113),(712,3514649),(713,3547417),(714,9150512902143969075257),(715,3416349),(716,3383583),(717,1116992774420832313),(720,1121530462063755417),(721,3547423),(722,2271889873848535090615370251567138),(723,14794739135668052885538),(724,14499591248083033849922),(725,3187015),(726,999920077448102027),(728,3350823),(729,131951798304880),(731,3481903),(733,1117010367546572857),(734,1089971176791556242),(735,34456821063449881121734662),(736,3055923),(737,3383607),(738,20871389240),(741,3547447),(742,711649014735487006),(748,3547457),(749,8523395679382683197575),(750,264948488105184321962900840462),(751,14942313105852063088706),(752,4169432588351825379376),(753,1089951383434608754),(754,1080944184179867760),(755,15052993570294320398402),(756,1116972981198831736),(759,134156593627341),(761,3023183),(763,3481935),(764,3514703),(766,3187027),(768,188022327369750),(769,2810177),(770,3449175),(772,3514711),(774,1085492868750647441),(775,13577794494497265877072),(776,80273610948714),(780,4169432588351825109009),(781,8966144562597096276107),(784,3383655),(785,544740164508687199079827628102),(786,3481959),(789,1071983720074371111),(791,6752224488539861074006),(792,13614057440757258764296),(793,14161395859),(794,126455515504777),(796,299616552525258935523852427281),(797,711635265403674654),(798,15302287528),(803,16711983320),(804,97868213076106),(806,1896081971361808440),(807,1089988771796639918),(810,29058670640),(811,508966136890007600),(812,1982693),(813,614091106047866530116337795272),(814,3383631),(817,34155733486838173420216342),(818,136905372188702),(832,8966135533955687211155),(833,2066283061724846432270),(846,16711975080),(851,4464548965584940310584),(856,133605831123122),(857,16241639454),(871,8191345273908451557514),(872,8191286701821508370577),(874,819735405792378934),(876,80273610948672),(877,11843201539279130247199),(878,927821796849270862),(880,7895922621110390145110),(881,80273610948704),(882,1121530463137374361),(883,125903880405126),(884,2951834876848101343246),(886,2914918868503522131982),(888,16175128798),(890,1012721393541574235948121825294),(892,2158003674857811199545077173846992892750257682380247670798),(896,116009685147786),(898,1022413884181561479),(899,73148203431963372105089228),(900,8191322730068435910791),(901,1116992773347090489),(902,9187573055923261432008),(903,6567734480320564944910),(905,544988887400325145),(932,65289927314015304744771737),(942,7932924206644854997131),(961,8191286724913870004366),(963,5030636817228590281287409517936779),(980,133605160050886),(981,783705507583754289),(982,133603012305062),(983,95665095319569),(984,131951059410991),(985,12322934001327489499206),(986,125359158403281),(987,8781650092016033931406),(988,9150233644884560453681),(989,11142049619144025038865),(990,2629919),(991,176473696845846),(992,1117019159009239136),(993,136345884762167),(994,238056146214968),(995,157784281120816),(996,3449209),(997,36574175471422335386845231),(998,1445722008624889912),(999,4464634540573453647920),(1000,23689961520),(1001,3383599),(1002,3088671),(1003,4464634536726975152184),(1004,36574175471427284128694297),(1005,4464634536726706651192),(1006,13872496542763753201752),(1007,157786428866640),(1008,34155733468823774910734358),(1009,4464580488031405129753),(1010,36573843430029008950460454),(1011,8191070525740389941387),(1012,8855148803293056737310),(1013,11678343311),(1014,11946770591),(1015,614090803816416130059610947782),(1016,1094496770007425226),(1017,1026940026280878283),(1018,589328375662890811123247399054),(1019,118209782268051),(1020,71939646596776410427867342),(1021,11142297321521979711530),(1022,1441214007528063023),(1023,1734183115005848895502),(1024,68916963040788673358667911),(1025,999920077112467595),(1026,133602676392070),(1027,968374535870169230),(1028,11437526296992653131814),(1029,999917328803635350),(1030,1771099123350428139534),(1031,1288059732078305294),(1032,1044962122311065775),(1033,1121523864993988761),(1034,136905506832562),(1035,176473696813070),(1036,292760366138703886),(1037,8191286710067912761498),(1038,963850593868234838),(1039,3514721),(1040,15302197402),(1041,436899746759057456),(1042,24181431311148993462222862),(1043,157786428899408),(1044,1067475172243120282),(1045,13893214362),(1046,1445681871819423758),(1047,131396874534958),(1048,36574286156372784414244886),(1049,1445722008624758840),(1050,26296534905579585715617823),(1051,2398324453952576495638),(1052,1544765462205054998),(1053,1292563883072208918),(1054,1876188),(1055,2810143),(1056,3247018808625449877526),(1057,3383639),(1058,3088727),(1059,2547999),(1060,1292563332980850710),(1061,15302631624),(1062,1117010367546597430),(1063,3579064714900986707990),(1064,136351656443961),(1065,133606032556210),(1066,14362673238),(1067,14315123807345938333762),(1068,8191142586633432547467),(1069,999886538719518865),(1070,136905506881720),(1071,16309330098),(1072,1589797059895279630),(1073,122056462221454),(1074,716152614697943104),(1075,824241204979908742),(1076,999895335215218827),(1077,932341340804694166),(1078,14899863727),(1079,136905506963634),(1080,292760367212576782),(1081,1508772402132869200),(1082,26297051454946596455047199),(1083,136905507012824),(1084,2744607),(1085,1085494517078286505),(1086,2941271),(1087,3247018808625449869326),(1088,1072082975572320985181528924174),(1089,8191327264457543041159),(1090,968389382498336903),(1091,1044962120432017583),(1092,2398328957551734079502),(1093,8412683688093565903002),(1094,1071953480082661515),(1095,1771099121151404851214),(1096,16711983288),(1097,101167351931027),(1098,3481969),(1099,1445681871819456526),(1100,8523395675534191083655),(1101,1441187618644942865),(1102,1121529913180700840),(1103,999914579822854282),(1104,118209245438111),(1105,1035929631336022183),(1106,64987400504012844940984455),(1107,1026938926702100680),(1108,8781650092012006416455),(1109,27649384504),(1110,75264598406561664846864536),(1111,31133086873890274500878350),(1112,2170465435547780508135207559380998),(1113,1693481561117065272),(1114,13872496542762679066649),(1115,1094475325906215047),(1116,27649384496),(1117,136346555850807),(1118,292760367212609550),(1119,1116976274834137143),(1120,122059885199519),(1121,122060556353695),(1122,1085492868750647503),(1123,13872496542762075086873),(1124,13208332681418425950255),(1125,11843354666614263267366),(1126,36572404372303933834919974),(1127,16040878287),(1128,7464540800160039567491540285898769),(1129,13872496541113814548536),(1130,64987400553562886739443847),(1131,1026942774925672648),(1132,34154552728568326877552662),(1133,292764765796057110),(1134,564567761230167837053526679699),(1135,711647912404574223),(1136,122060556353683),(1137,12215189558),(1138,1071952929991499918),(1139,9150675061427435962580),(1140,1103514963975757970),(1141,8892330556458223648903),(1142,941366135064109208),(1143,8781438401940410212494),(1144,1085497268072218825),(1145,1612416766616289350),(1146,968374535870070918),(1147,31133086873890275574669337),(1148,134156727763127),(1149,136349642858551),(1150,133605092835482),(1151,3449191),(1152,999917328870465671),(1153,68916963067816319242567830),(1154,133602072543379),(1155,999886538719518862),(1156,134704738697353),(1157,100616656593031),(1158,13872496542762007986201),(1159,767614103938161574013628104726),(1160,801725405866311814),(1161,75264635363109006095352008),(1162,8966153548354129412230),(1163,824254399656312966),(1164,21476286529),(1165,8539496118570289373311757392994342),(1166,133602945056918),(1167,136905573081145),(1168,133602945089690),(1169,1121530462131003561),(1170,977398780709625990),(1171,436899747295928368),(1172,1585329197751664657),(1173,134156727894199),(1174,596759038729620380977033912376),(1175,1094498969164882074),(1176,1585320401323089945),(1177,136905573990569),(1178,999917328870744214),(1179,2398328961401300058134),(1180,1121521666105114777),(1181,6715398548333900587023),(1182,3247018815222519644182),(1183,13023838208638473871374),(1184,87971601793166),(1185,133605831155925),(1186,122059885224090),(1187,1288077324264357913),(1188,133605831098551),(1189,1071983718934585510),(1190,999920077649854668),(1191,2066283061724846407694),(1192,8781442908838572466311),(1193,544999332492353592),(1194,7626978365444732941555844298317849),(1195,3579064710499651502097),(1196,31133418915283601272815641),(1197,1040449725517127830),(1198,932341341543014542),(1199,8781650092566124912779),(1200,8191070525190499868814),(1201,3579064711052628934726),(1202,184170278207502),(1203,3209985700644520189978),(1204,2066283061724846440470),(1205,3247018815222519611406),(1206,3579064711049407315990),(1207,13577312604388730871887),(1208,3247018808627060531226),(1209,1085494518957400233),(1210,1585333595798102089),(1211,1949911),(1212,824251651682672790),(1213,968361341395058830),(1214,292764764185214990),(1215,9187577559523492823249),(1216,3579060207452397428761),(1217,133605160050823),(1218,8781650092566125297799),(1219,6715326495144419672203),(1220,62870636635062723996123271),(1221,29319698144468883111927833),(1222,1950088878576943126),(1223,69521425955105635693084872),(1224,1117012018358452376),(1225,8486331036855090659496),(1226,1288077325875011610),(1227,289712427268365160154757873716),(1228,34155364430346315150647310),(1229,13208413754460270772294),(1230,16040878247),(1231,100616455241875),(1232,1121530463808970968),(1233,1121523865061089449),(1234,136905507045596),(1235,75264635363083714307678358),(1236,8929151952371149709393),(1237,4464634540575601393744),(1238,8781695141206178521257),(1239,1121523315305275561),(1240,184174707966032),(1241,3579082725451138416654),(1242,29319845686895725909368849),(1243,122059885199499),(1244,11437373169657520209951),(1245,16309387477),(1246,100949475365906288218857546),(1247,25300574264),(1248,4908858160339018662918310913572880),(1249,193528073035864),(1250,222109201236019),(1251,1121528814205984976),(1252,136353804517465),(1253,544999332492353561),(1254,1288072926217846801),(1255,1504311682318065678),(1256,11806425149669825175577),(1257,15302197415),(1258,14228545685),(1259,1080995317645164591),(1260,4169319985712931749905),(1261,8929224051753341280461),(1262,133605562597523),(1263,8966135533403448066102),(1264,1117024663345430617),(1265,1094475326443176074),(1266,3247018815222519644185),(1267,29058670648),(1268,19260776504),(1269,1080990369305968814),(1270,176478126538832),(1271,12618009843415447429145),(1272,69520872399639044158505094),(1273,91819019985034),(1274,1121529913180627159),(1275,23018872888),(1276,999886538719502471),(1277,122060556288159),(1278,176478126571608),(1279,710650429112027053534472577049),(1280,999887088877944855),(1281,134156526518476),(1282,9187559537977016811720),(1283,122060555247643),(1284,1121526064889823432),(1285,122060555313227),(1286,999917328870269063),(1287,1117025764334338260),(1288,2744641),(1289,4868347821979604296236895492833310),(1290,1085498367919333552),(1291,8117513261617339646090),(1292,1049465169229701263),(1293,133605831139541),(1294,4929078663872618683028838272983066),(1295,436899747295928376),(1296,23689961528),(1297,1040456873080971463),(1298,8412715211641354518682),(1299,1121528264047395029),(1300,74961592138866218084008086),(1301,8892402596457726746766),(1302,3579064711052628934670),(1303,15532703509397612847192),(1304,12618099930801560543254),(1305,1071983720075436198),(1306,238054401105946),(1307,15503966415),(1308,1116980129165262968),(1309,569517707961641409315949715604),(1310,122060556353715),(1311,123616834470152191827386402),(1312,157240564899854),(1313,1288077325875011598),(1314,134156727894231),(1315,7637771781922016583734),(1316,1026942225639629000),(1317,4169450606599229603919),(1318,1585333595798167632),(1319,15973671119),(1320,1040428282691272873),(1321,8781690634856765464745),(1322,1117025764669882573),(1323,1121523865060974745),(1324,1121523315305160857),(1325,1892559),(1326,1949903),(1327,8523422699330979029146),(1328,7711175920355039723542),(1329,116009148244110),(1330,1026942774925656218),(1331,16241590296),(1332,1094500068206264470),(1333,968374537145409671),(1334,999920075032182923),(1335,824252201505603735),(1336,98416425255046),(1337,8781677113613797769358),(1338,69823878797957026285150362),(1339,133605831139506),(1340,100949106403997718168330257),(1341,1040432681274704047),(1342,8781438389294415822982),(1343,968391031765778567),(1344,1049465171377447046),(1345,1040455773166624934),(1346,87971601719435),(1347,8523422700980582056135),(1348,15369437304),(1349,7637866378407462453382),(1350,1049460773398061206),(1351,1445686270402904102),(1352,1071983720074961031),(1353,74962256302727561331007638),(1354,1121528814205788361),(1355,783711007356829830),(1356,122059683881103),(1357,73148203404935173378293899),(1358,1085498367382626480),(1359,963870386017198219),(1360,13873054991866326212696),(1361,134156727926962),(1362,133606099624114),(1363,68916667856840401725153422),(1364,1035927976296177703),(1365,8966144562597365088410),(1366,7416487435122425118868),(1367,1035947225669755014),(1368,136905506963639),(1369,122059884806237),(1370,927828394320977935),(1371,12322888959833724805134),(1372,13577312602188029632529),(1373,4169401058206027431950),(1374,12617969311018801094687),(1375,19647110851798349423779854),(1376,1121530463204548777),(1377,3209985700644520189966),(1378,12322934001327489499150),(1379,927828388952268815),(1380,8855401009271242760281),(1381,1071982067452338344),(1382,1076481271315136687),(1383,73451025160138496763117707),(1384,11275583518),(1385,1376320),(1386,96218744422464),(1387,824256600088977543),(1388,788217355763310656),(1389,1085464278964977830),(1390,66526426882112),(1391,1035945575864393792),(1392,117657945587801),(1393,8929151952371149299727),(1394,1035945567341568064),(1395,1071958427885191337),(1396,8191286701271417012363),(1397,1089998668676251814),(1398,833262149740863630),(1399,1080977169931051089),(1400,1099011915781652655),(1401,15503966383),(1402,36574175471427282584936465),(1403,711652309847171095),(1404,8191142586083341156487),(1405,8191322738864864575623),(1406,7932924197847889485967),(1407,16175194339),(1408,7600878270131204579382),(1409,36574175471422335386771481),(1410,549710667370013839713662861458),(1411,8523413698176957669511),(1412,8781442908838773792903),(1413,788223404620783751),(1414,1004399485672153223),(1415,8228076619823022727334),(1416,111225640025577860217970735),(1417,1085494517279621265),(1418,8966153569795210330266),(1419,337600321797947367153507678895826472476769),(1420,9187550532427431927977),(1421,1085495067505451184),(1422,9150548930945954291766),(1423,1117024664621293736),(1424,932341341542989959),(1425,136349643120727),(1426,136353804386393),(1427,5829855740962542395422),(1428,7896134288640320413774),(1429,70428415494743934782554318),(1430,83569997979735),(1431,1089954680358510679),(1432,1085497268072161425),(1433,1071984816164249742),(1434,963149692244623915106269544454),(1435,1071953480082776203),(1437,124806382346407),(1438,8855364996965891448886),(1439,13691871373),(1440,7600878300365559554063),(1441,119311374590104),(1442,1949855),(1443,132507124932784),(1444,101167351849095),(1445,136905507012792),(1446,9187573055373639614631),(1447,927820695659610193),(1448,8191291231260732743815),(1449,9150675058121249792105),(1450,71939498770590350747713670),(1451,16644374648),(1452,1022439174761242778),(1453,15905955978),(1454,1121528812259319953),(1455,711635267551420446),(1456,1859752),(1457,8228076619823022727303),(1458,125355601223814),(1459,8929151952371149840465),(1461,123615100178952994481725446),(1462,134156727468179),(1463,6789226075724801294471),(1464,133603012305031),(1465,1026921882392518791),(1466,8818584120807644610764),(1467,65288783485251954930753671),(1468,8781474434036232470663),(1469,9187564038824442142865),(1470,122056126210131),(1471,1040456870597681302),(1472,589329282504815960585776996486),(1473,1071953480082866331),(1474,8486430102296889712670),(1475,122608969900166),(1476,2398328957552807952398),(1477,12322861933837510909966),(1478,73148203404908784562331787),(1479,1376362),(1480,1026914734560133258),(1481,15302221992),(1482,13825802318),(1483,8486430115490425069607),(1484,1585400116922777688),(1486,136904500330664),(1487,73148203404937372401549450),(1488,963870386016215063),(1489,1376352),(1490,549711876000568456122660438150),(1491,15436415078),(1492,16241721458),(1493,9150620988537844391975),(1494,1085495069049110694),(1495,133606300901577),(1496,133605092892873),(1497,12322780866295170981919),(1498,1094496769671291015),(1499,11437373169657520111647),(1500,175929444278319),(1501,226506979156015),(1502,175926222970905),(1503,12282388576),(1504,968367938397724810),(1505,2914801762269296582678),(1506,2398328957001978265617),(1507,122601989398551),(1508,131406874632330),(1509,8781442908838773768327),(1511,963867638781583446),(1512,828762947891437703),(1513,279805884750227058823260405774),(1515,157240296464410),(1516,133605562744979),(1517,8523395675534191108231),(1518,8191142586633432547473),(1519,15680196381248863199246),(1520,596759038434535576228230414471),(1521,188030850195478),(1522,8781650092566124830859),(1523,963853891262038105),(1524,1085485169820164182),(1525,1071953480082833423),(1526,16175055023),(1527,792729753094307879),(1528,117570471175457090184601610),(1529,963832448436281361),(1530,8276094664651234269741028645339202),(1532,100617327558790),(1533,9187577559522083152025),(1534,8486466127797655748697),(1535,136904835883177),(1536,999916776765177934),(1537,122609908498510),(1538,1982632),(1539,1896143544348737592),(1541,9187582063122516156623),(1542,87421510402190),(1543,1085497268072161446),(1544,1801504180029521972),(1546,122406174417886809864421391),(1547,7896026205551489368087),(1548,1292559484488859662),(1549,8892402627796157202577),(1550,8855513642148988043403),(1552,589329584920751820179040944280),(1553,1121523314298642585),(1554,16616688747293212372292601788047179791),(1555,8929287102148124500114),(1556,175929981149239),(1557,8191142586083274047633),(1558,8966153569795210166411),(1559,801736952214929472),(1560,122607760752670),(1561,11946811531),(1562,125356607864982),(1563,133602945130635),(1564,55012581810496695578968118),(1565,130845172359183),(1567,6493907013966452818001),(1568,16242229350),(1569,1771099121151404851217),(1570,824254399455060106),(1571,932341341543014539),(1572,2398292928204959301649),(1573,100616992088202),(1574,1950106471098474522),(1575,62871559003796005113151628),(1576,108202661326189092844003375),(1578,960671696029278924051612762146),(1579,1982528),(1580,1071952929924194439),(1581,12282347667),(1582,977398780709625999),(1583,292759816382890001),(1585,106394622792065170369339409),(1586,4169450602749730758703),(1587,9187550532425552830630),(1589,391848905400533017),(1590,9187577548526832779416),(1593,1288072927291629590),(1594,10551929466763308425241),(1595,8781474434036165386382),(1596,1012654901145611788609271324687),(1598,75263602025642968384438417),(1599,136905574080728),(1600,136905506881714),(1601,4169401060405654593583),(1602,1085492866535792785),(1603,238048629874705),(1604,35365286378642323902906374),(1605,5313139710526134411286),(1606,15369650290),(1608,1544782504635129870),(1609,3247018815224130297870),(1610,16242032718),(1611,927820692370874383),(1612,355820107844632593),(1614,9150404794861318774800),(1615,13023946287331674546193),(1616,11807033199946923253807),(1618,34155364493402208028975135),(1621,123314123386407213708361757),(1622,131953677721712),(1624,133050705985670),(1628,1089997559499972679),(1630,193528878342224),(1631,14362239062),(1632,16242098262),(1635,16617317571321613030285861654378921990),(1638,4464548965584940310583),(1642,206716307021912),(1644,1094501715393568937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f4375874d0935 0x88c10289c10aa6 0xa3415483550442 0x17642fb86250512) (w 0xda4305860713ee 0x188c1eb836706e2 0x33041d782cf0762 0x322c3634205872e)) (q (w 0x1b2c62f867a88fb 0xc6c024847d0aa6 0x126e07583e507be 0x331a0a6c40b0299) (w 0x11f438980ed01de 0x1d3435486c70d2a 0x1772077c6eb0f0a 0x154c33d89a9044e))) (q (q (w 0x60c05d8ab501de 0x13e417a849b029a 0xb1c4ea84f709ea 0x8141cf88070ac6) (w 0x315c219831d107a 0x53453340ef992a 0x275427b84f50936 0xe7c4038563058e)) (q (w 0x3bc1fb84051982 0xa8c232855f1882 0x1bc031832b001a 0x245c319804f00d2) (w 0x10cc58b800318ae 0x3be0e5883d14aa 0x197a0a6c5530cf5 0xc3c1c583130796)))) (q (q (q (w 0x88411382790a0a 0x15743898927054e 0x10e4229861d0bb2 0x196400684b718ae) (w 0x10143a48a66840b 0x2a6c006820507e2 0x196448b86331096 0x108c22080030396)) (q (w 0x72c5f68b1701de 0x12dc024831a81df 0x2fb458a80ee8093 0x23141ad40ef8396) (w 0xa6e14d881c840b 0x3bc0b181651961 0xe2e55682f08627 0xf2e1e9815f0c5d))) (q (q (w 0xa6c2e683f71439 0x3bc0a8816102ca 0x37c290429b8626 0x117c14d847d81ba) (w 0xe62077c0ef0626 0xe1c5f2429b8736 0x7945c9431389ba 0x2ba21c3c21d043e)) (q (w 0x29c53e439982be 0x7e4151439b89ca 0xe8629783a08937 0x177600581651535) (w 0x263a311c329085d 0x57c2d6462f873e 0xb0c19d84508b5b 0xea403488668cbf))))) (q (q (q (q (w 0xf2c177817f0866 0x11c427e42ef823a 0x59421943cb88de 0x257c21947498652) (w 0xea447048678656 0x188e311894c922f 0x305a4c7c32b0bb9 0x22841514a1d95ee)) (q (w 0x2ab654f817e9537 0x2ba60c8819d0981 0xa5a543ca870f51 0x19da57bc54d1266) (w 0x129c3fc4ab99572 0x5640ae85e4894f 0x27c60fc89f082b3 0x25ee08d80a312f5))) (q (q (w 0x1c5258ac0e9028d 0x3c43df4b1791f6 0x24fc22a4b39977a 0x273249fc37100fe) (w 0x268a413c371104e 0x191c48949a3896a 0x273627184889227 0x12925b4c2e11001)) (q (w 0x1296236819f08de 0x1b225cdc83b02e5 0x15aa5e6c6bb06de 0x47c441456b8512) (w 0x2f5610c80249107 0x199a5f2c29d0a35 0x26d233ac6750352 0x70c4a849b586e2)))) (q (q (q (w 0x2fde402864892a3 0x302627181b718cd 0x138c17581c30925 0x2c662718b189827) (w 0x1c6434589fd13a1 0x27463ab872f0ec2 0x246a4fec0f118e5 0x6a4393491b8506)) (q (w 0x20ec6394c178f2e 0x1f411a88889077 0x30f62c785d2983f 0x2582629c0f11075) (w 0x6a462949618216 0x31860f284bc98a7 0x2272633c091030d 0x2b9c13a4c6996c2))) (q (q (w 0x30d62b08c350366 0x2ea25bcc02916f1 0x24cc5d44c6f83ca 0x1e3c26b82c70a62) (w 0x31ee1c3800298e3 0x28765d08a1d0d69 0xf72645c08910fd 0xb3c1ee4c8f907e)) (q (w 0x1b1456187229937 0x6a441d4ca38eda 0x32a603c8ab6994f 0x286656d8a190435) (w 0x2d9c03e8965156d 0x1dcc3d187630f32 0x5da4b2c6cb0cf6 0x1ec0bb4b6780fa)))))) (q (q (q (q (q (w 0x32ce0d1888e995f 0x1dfa65ac56112c1 0x8d440c4cb786de 0x1942f14cbb80fa) (w 0x37e0be817901be 0xffe1ff84030bcd 0xa201c5d91779 0xa9c13c822114f6)) (q (w 0x123a53dc2a91772 0x249625789af124a 0x153a3dec7bd02e9 0xcac2f143198632) (w 0x111c27083611132 0x2d60c180b49987 0x178a662c08906a5 0x29bc10b4cc7822e))) (q (q (w 0x2b12537c1f902ca 0x47c6634cc990f2 0x332e11a867a998f 0x1ec60ccc1902ed) (w 0x140058122999f 0x334e223836299a3 0x30f63fe8c3d0261 0x31c00f80590ae1)) (q (w 0x31cc0ba820b0412 0x16604485990fa6 0x5ca3f3c15d0fcd 0x30e07681310186) (w 0x3b62ec857b0b05 0x160e048808b0bc5 0x178a203c495080d 0x2a1466bc1070202)))) (q (q (q (w 0x336e2c1817c950b 0x1d8c20e8bdb16a5 0xd9c1b7837906ea 0x184c49484570cf6) (w 0x1d442ce85990f92 0xdbc4f64cdd8f4e 0x257c0ad85e293db 0x207c22b83671132)) (q (w 0x1ff43cc85d709c2 0x60434c828d1606 0x26604c817f02fa 0xef412c8375132d) (w 0x14f422b8453093e 0x175c3e4881f0a7e 0xa343fe8c3d0ba6 0x1a640c08a8484b3))) (q (q (w 0x1e3404c80eb04b2 0x336a04cc7110ea2 0x1a640c0810908b2 0x9e4141828d0e52) (w 0x115c30e85d90ffa 0x1e9c04c876306de 0x273c1f440998e22 0x27e40be80df00f2)) (q (w 0x14dc32e810b0302 0x1d8a06fc22906de 0x42c0c080df0da2 0xfdc20287730d32) (w 0x1c443d3809907e2 0x37e262879e8133 0x16410484cd0aa9 0x13c432086370af6))))) (q (q (q (q (w 0xd44379875101be 0x14a42e0824681bf 0x256c075825882fb 0x1e9c20d8b030f32) (w 0x1dfc1f887510f1a 0x7fc2e94247825a 0xd1c3228bb916a6 0x1ec3948c150cf6)) (q (w 0x5d43b980ff01f2 0x1b2c2058cdd02e6 0x230c0a886990bc6 0x29943d3824711c2) (w 0x1e3c223845d140a 0xb0c15f86f30ea2 0x1d8c27483c10762 0x1dfc1f883c7039e))) (q (q (w 0x91e26e897683ff 0x4b420d8445129a 0x7fc3d183c10586 0x32aa1a3c535078e) (w 0x115c229857105fe 0x207c07c80810a7e 0x175c0b981750f92 0xec615389e90ba6)) (q (w 0xa0c394810d16dd 0x178c00983b104f2 0x2ea422e8151053e 0x23844a68a650d5a) (w 0xfc437987510f1a 0x1dfc1e383c1057e 0x102c3b98203004a 0x1e3c16183470d32)))) (q (q (q (w 0xec446186ca8763 0xf041a38699004a 0x317a1a3c3c70406 0x2d74365867b01e6) (w 0x1ca21d8c94d1186 0xa443cc80f3194e 0x129c365876304f2 0x158422484470a96)) (q (w 0xf045d484b50762 0xf1c0ff87a30342 0x1e3c20487730792 0x1e9c20986990586) (w 0x942b141ff868e 0xec611587ba868f 0x2e04587823712c9 0x2de40d98ae7093a))) (q (q (w 0x1e3c61a8ba901d6 0x111422381a10ac2 0x31bc138441b8892 0x83e20d820f053a) (w 0x2cbc4d482cf1315 0x242c04987990d32 0x6cc0c9821d160e 0x15843c7863d0492)) (q (w 0x1dfc365876303f2 0x1a64597887e88b3 0x178c3cc8103059e 0x9dc03c8029071e) (w 0x111c3b18561043a 0x112436584450ee6 0x12740d98ba8893b 0x11243b9820f08b2))))))) (q (q (q (q (q (q (w 0x6840fc8447088a 0x25cc5d4420f8836 0x1e8c16787990342 0x2cbc07987e110fe) (w 0x1dfc01280890d32 0x11243b187730d96 0x83c3888447088a 0x17ec2c580b28837)) (q (w 0x12761cb88f888b3 0x127e12480d70545 0x129e0b180db113d 0x9cc0df82490321) (w 0x2114486453784ea 0x170642183da8aab 0x32368c4e30925 0xd423b1c1f911ca))) (q (q (w 0x148c24e45f38be6 0x9ca3c7c3d9093b 0xcec27f47bb8522 0x2a7425a89fb0e0e) (w 0x29e4399495b8892 0x25ce213835c92cb 0xf724c5c86b113d 0x15d430282650c56)) (q (w 0x941f049978ac2 0x1e40448c7a87c3 0x2b0428149cf8ac2 0x2da542c561096a) (w 0x7a45ab40b79272 0x265254ec4fd0a02 0xc740a8834f10f2 0x2d52560c42f0862)))) (q (q (q (w 0x2c6a583c00d0012 0x17725aac4b503ca 0x1c525aec1fb00de 0x2c5a5b7c68701ea) (w 0x2734001470b8e16 0x2c5e5958548939b 0x135c4a649a19342 0x30d603785bc9657)) (q (w 0x156c2a44c3d8016 0xf74505835498df 0x16742cf86050bee 0x1bb2505ca4301fe) (w 0x10bc532831d02a2 0x153c5aa8c0498f7 0xf2c34e4b5590ee 0xf2e26e8b55096a))) (q (q (w 0x1cca34eca951411 0x11cc6054a09854e 0x299c14a8c04952b 0x175c40f845707f2) (w 0x9e462b8cc1054e 0xdfc4bf869c96ab 0x208a1bfc83d152a 0x1ddc5a384390442)) (q (w 0x212a34ec737107a 0x13741b3869d0706 0x2e521bfc3cb06fe 0x150c4c943839346) (w 0xe0e1bf83828797 0x2bda2a1cb2b0abd 0xe0c42e852b03ce 0x79e1bf8c9506fe))))) (q (q (q (q (w 0x5ca1bfc0f1106d 0x2c3a1c1c08117e2 0x14ea34ec2910366 0x1654397460f8c1e) (w 0xfec07983d89047 0x264e11a84f092ff 0x13041c78b330915 0x99c2a7448b8ac2)) (q (w 0x99e2b084ad1466 0x1d9a260cac50ecd 0x5d254ac36708aa 0x136c28147c78f8e) (w 0x13ac22b4af78956 0x173c309853f0556 0x13ae2ce85990f92 0x20625a3c0310635))) (q (q (w 0x5dc2cc85cf05ae 0x7ec3f58aac85af 0x2a141f889c2955b 0x270e295885510ee) (w 0xd64542c02d05d9 0x302e2578876980b 0x205e1538079102d 0x2d2c1848c05070d)) (q (w 0x12bc0db8c0910ee 0x2bcc271876b10aa 0x329e0ec8766980b 0x269421c89270ecd) (w 0x296c3aa8ca7099e 0x8a45dc85d5112a 0x215460583f10e62 0x31b2602cc050e06)))) (q (q (q (w 0xec2605c85d1272 0x336e2788ca7898e 0x8ac2cf88950b6e 0x337e0db821c99bb) (w 0x8a43fe8089112d 0xd541228350912f 0x31cc26685ed01f6 0x8a4044889700b2)) (q (w 0x98a122c65d0b32 0xd4c5f884f11876 0x741648321098a 0x215c24a85ab0922) (w 0x10e421e843b0c1e 0x1d9c1b7839312ea 0x91400184e3036e 0x19743e48895103e))) (q (q (w 0x174c2ea85d70b86 0xa9c42a86a50b9e 0x1b7c3b48a5b0eaa 0x1dd423a871b0e8a) (w 0x30142dd87310ede 0x2f3c10e42458d7a 0x5dc13180790346 0x2d12307c5990b86)) (q (w 0x90c3874ce189c6 0x5ec075807911b6 0x13145c54ce382f2 0x1d9c33781d900fe) (w 0x13342604ce58302 0x90c32444c18412 0x5fc0758a9f11b2 0x339434684c100f2)))))) (q (q (q (q (q (w 0x584224875519c6 0x1f4c32e889514b6 0x8a43fe85cf0baa 0x16ec1228ce10e06) (w 0x301438d876f0e62 0x125c5f98576848b 0x12f439887750b76 0x8845e781e50cde)) (q (w 0x29f225ec76d09d2 0x2f9410c44c19796 0x246c29d81a30a46 0x125c15385d30f92) (w 0x158438d87750b76 0x9143b684bd0e62 0x2b9c5a682189237 0x12f448d886f053a))) (q (q (w 0x215427482450ac2 0xdfa25ec24508be 0x224601437f8452 0x246e38184490d7a) (w 0x1a3441b80eb10c5 0x5ea41bc22900f2 0x241c0c089f90dc2 0x17642dd87fc8dc3)) (q (w 0x10e422a861d10ba 0x4e440e898f0b5a 0x5840bf817b020e 0x19bc1be807f0eaa) (w 0x6a441b89070dc2 0x246c03c87030e36 0x15ec2e5890e8b5b 0x16b62d687308dc3)))) (q (q (q (w 0xb4a40ec93910b9 0x131c169c47f0932 0x15a42f5876f0996 0x2254103826301ee) (w 0x17543e985c30c42 0x1d1436f87fd0b9e 0x22404280810352 0x63c16944998452)) (q (w 0x7d40fe8621112a 0x2ee41f685cf0baa 0x15a430f819b0bd6 0x2140408089182a) (w 0x117c437418f8452 0x16742ba82650486 0x63c0a980f702e6 0x9fc13d8cbf0ee6))) (q (q (w 0x1cc435284990b76 0x11d43a286df0ed2 0x16b435e871b0352 0x21c20c7c7670e06) (w 0x1c6c0d487310452 0x63e0c7819b8e06 0x7f63b682451981 0x2074346418f831e)) (q (w 0x1dac38d85bb0502 0xafc50242d38e62 0x1d9a2d6c4410586 0x115230fc4390726) (w 0x90c3f6476f86fa 0x6a4103825f03e6 0x1f4c114871b03fa 0x9e43fe85cf0b86))))) (q (q (q (q (w 0x66a40ec703031e 0x63c13c871b0932 0x1af43b381fd0e06 0x14ea0c7c731103a) (w 0x8cc117856d137e 0x7f61b784568337 0x1d9a24cc44713b5 0x1cc22b6c4cf12de)) (q (w 0x15b42af481d854e 0x14ec2918c010c3e 0x174c2ea87c9112a 0x1db424b84bd103a) (w 0x28840c78cc1048a 0xa7c414456d8e62 0x14ac4d28a03103b 0x20a4510861e9053))) (q (q (w 0x21bc2b184e50eaa 0x1cc4274856d0eea 0x3304122845f097a 0x110c414456d831e) (w 0x9e42dd82d310de 0x12f4122845f0ada 0x63e0c784e91982 0x2a120ebc1d70b49)) (q (w 0x2bdc10e848d060e 0x91626f84ab036e 0x1f3a169c3c70831 0x140427e8221092a) (w 0x123660385d28833 0x27ec2198a410d79 0x1d9c51089c2897b 0x12d45f68b4b04f2)))) (q (q (q (w 0x3ec5b5456d8e62 0x183a2d2c17502ee 0x1f4041866f17e2 0x111c35e87550b4a) (w 0x10042f38857168a 0x115422b843d0876 0x16643a286df0ed2 0xb1c14e86b08c1f)) (q (w 0x2bdc25b8a1908be 0x1d9a3e7c4df0a06 0x1c6c3e783670c1e 0x1a9426f8cc10ed6) (w 0x1dd40c7877117d2 0xa9c2eb881f0b9e 0x1692307c7310b76 0xcb44fd483780fa))) (q (q (w 0x32ac41b86bd166e 0x183422a87550cde 0x140c3b38367118a 0x147c16382f5096e) (w 0x17bc30786f108be 0x1c6c3a286df0ed2 0x2fa435284df0ed6 0x175c40f85cf0b32)) (q (w 0x33042b685bb054e 0x183e398818f0ee2 0x10e42ae8a950a01 0xa9c2eb881f0c1e) (w 0x1cc4660856d0b76 0x63c3b88be909be 0x13fc24682a68adb 0x14ac2ac87750b76)))))))) (q (q (q (q (q (q (q (w 0x21545f4856d0a46 0x33040c7877109be 0x1604655448d8e62 0x115445a86f88adb) (w 0x1d9c03f8975044e 0x161c40f87550cde 0x2314306865d0f92 0x174c2ea85d706ce)) (q (w 0xa9c35284190b9e 0x1dac3a287690ab2 0x14bc3ba85bb0a46 0x63c3b8871b0a56) (w 0x123438187311982 0x1c4c346441983a2 0x12fa307c767004a 0x183c22a86f106ce))) (q (q (w 0x1dac21c855d0ece 0x7940a544bf8a6a 0xfc41b3804b0a06 0x1c4c22984550d1a) (w 0x89c00b460f896e 0x18343aa866f00fe 0x52c0f28503118a 0x22d41f88b250096)) (q (w 0x177c2c089c50a7a 0x183c21e843b1956 0x1dac3a287690ece 0x174c3e4865d03a2) (w 0x175c40f85d50b0e 0xbd415385cf0a6a 0xb1c07480eb096e 0x6a428f880904c6)))) (q (q (q (w 0x1bc45ec876d08be 0x63c3b8876b0e36 0x173c2e186a51982 0x1a3200bc731054e) (w 0x1af40128089101e 0x5c22384490eaa 0x166438184bf0bde 0xa9c2eb881f0b9e)) (q (w 0x1cc438d818f0ee2 0x158c4e18766802f 0x207c00b8775096a 0x330439882a70bae) (w 0x16ea00bc18f0ee2 0x5c1afc27906be 0x63c3b888550832 0x1dc200bc48d1982))) (q (q (w 0xd7e660818f06be 0x10b435e80890979 0x29b4324441982c2 0x14842ad84190546) (w 0x170c12f82430a36 0xd7c15385cf0b32 0x1db43aa81a910aa 0x158426d84dd15fe)) (q (w 0x1c6c2468703002e 0x1cc4660818f0ee2 0x8744a58a84802f 0x63e5658b3b10f6) (w 0x27ca1afc1770d69 0x289421b894b075a 0x14741e683808833 0x65c0ad80dd0152))))) (q (q (q (q (w 0x129420c8425038e 0x111c270835b06ca 0x252c37883948153 0xd9405480950056) (w 0x1384223835b067e 0x71c5ac82a28153 0x2a4002806700ca 0x2a622384e106ca)) (q (w 0xd6e1f983f50bcd 0xd9639588d30e45 0xf362e7864b12a9 0x10661d483a704a1) (w 0x15aa246c3f908ad 0xaa4153822d0462 0xd8c1848a48845b 0x5942f2423186c2))) (q (q (w 0xd860d9800e8613 0xd861b0891d0a81 0x126a252c28f001d 0x44c08c85e502b2) (w 0x194151415986c2 0x25fa24dc1f915da 0xe5c29187710aaa 0x1e8c290851b14ee)) (q (w 0x1e9413c84610aa6 0x9a40ac86c90f3a 0x205c1c344bd86c2 0x9e4075878b097a) (w 0x1cf434b81590d92 0x12941b0826b04d2 0x564148800e82b3 0x12963df82a682b3)))) (q (q (q (w 0xc2225ec15904e1 0x127c15184bd037e 0x10aa184ccad06c2 0x7e43d681c10e02) (w 0x1e741b0815909da 0x67411f41598612 0x1ca452186ca847f 0x1e9c14187fc8613)) (q (w 0x10c21b0c7290e7e 0x8a4103442b8ab6 0x6cc3d6825c897b 0x13ec48e814c897f) (w 0x25f4330414d8cee 0x444cf80eb0226 0xe1c0fc8079029a 0x19a413c8ae703ca))) (q (q (w 0x6cc3398561097e 0xc3e1878394829b 0xf6c1ee83b30739 0xece1fb877e872b) (w 0x37a25fc7bd0551 0x2241b7817510f2 0xcd418085e689db 0x13c427984570772)) (q (w 0x15c43bf836f08aa 0x5cc041808701ee 0x166444a881f02ea 0xaa42e785d50bae) (w 0x15063c687510de6 0x227a2aac5f309e1 0x15ae00581630c66 0x52a2c0c0430295)))))) (q (q (q (q (q (w 0x204c1d780db01aa 0xaf40258939052a 0x52a2ddc4b9057e 0xaf45b445f3821e) (w 0x8a43e883928c1f 0x19ce1408abe8cdf 0x22432a85fb01bd 0x1a3614188cc81bf)) (q (w 0x13ca352c0c10ae1 0x26436546df96a6 0x1be60b08bdc8133 0xf3e0a883cf02e9) (w 0x52381c2290e1e 0x115422b82fd0ada 0x207c10583530166 0x175c3e9865d0b0e))) (q (q (w 0xbf61b885cf0baa 0x23621a9c84313dd 0x174191456d81e2 0x2ecc1b588970be2) (w 0xa04131405d80b2 0x226a1b5c0f10647 0x161e113807b105a 0x173c32e805d1989)) (q (w 0x13ca02ec2290556 0x8a41b786550c82 0x3fc6478a428be3 0x299c03e88ae8e37) (w 0x1acc6208cc1192a 0x5342a783f1088e 0x2e4c5298c7703d2 0x92c5b18b790342)))) (q (q (q (w 0x47c0868b490232 0x9a4448856117f2 0x1c4459788f6829b 0x1e6436586990ee6) (w 0x299c59688f68e23 0x154c3598c411982 0x4340a687110006 0x92c5fc811f0232)) (q (w 0x1da62238c94829b 0x124a0a6c24b029a 0x92c2b0814d0342 0x5365fc803104da) (w 0x330453389591929 0x2e7c0a886b31882 0x1dae2b184dd0de2 0x184c49884391479))) (q (q (w 0x31b23b6c1730b32 0x1db40a884310ab6 0x16b41d78cc114ce 0x92c3b586b31122) (w 0x43413480eb0492 0x2fe408c814d023e 0xcf459f414d977e 0x1dae0a88b9e8b5b)) (q (w 0x5dc2cc88b918ad 0x1db403d825c8edb 0x141212ec221047a 0x242402684d70712) (w 0x1360f88317027a 0x13411c825d0005 0x18f425a89a30a96 0x1413680eb0496))))) (q (q (q (q (w 0x19941348891029a 0x102449c8122809b 0x97622488c2827b 0x152c47483898ab6) (w 0x13408e800d096a 0x9a4124824b1122 0x2b243be404d829a 0x1e66492800c8ee7)) (q (w 0x18f43dec237030d 0x158c3cc8c1c8f7f 0x1413682691122 0x263c2ee81a1009a) (w 0x534125811d0892 0x1e643df8a6e8f33 0x11245c6817b1122 0x92c08e810902ba))) (q (q (w 0x5760a682690492 0x212c2ad83df1245 0x1a421989b7001a 0x1e660a68165088a) (w 0x152c09e855b0e91 0x29bc31e81e90a9e 0x1412484450f32 0x9a4448815d029a)) (q (w 0x5740a680050246 0x25123ccc0030492 0xa7c0fc821f0ac2 0xd223dfc26d029a) (w 0x15643df806900be 0xe4409e88e90ab6 0x7a411b854f0a96 0x13400282490496)))) (q (q (q (w 0x224400687990222 0x574001814d04d2 0x1a745c6821680bf 0x92c14f800d00be) (w 0x9a4448826d0492 0x5340fc87990222 0x1114091405f8006 0x12bc006426d804a)) (q (w 0xc541f0856309ce 0x156c2a6854b078e 0x26bc00643159122 0x158c3a484e7027a) (w 0xc54448800504da 0x1340ae805f0406 0x17e1248269029a 0x1f842cc8bbb0e65))) (q (q (w 0x31cc35b431598e6 0xd262ec85a30552 0xe4663988791765 0xf1e5778b4f0ef9) (w 0xf86012844b0245 0x112e00281651749 0xd7234ec3e305e1 0xc9c34e80710686)) (q (w 0x1c6002813d057a 0x153409ec55b0895 0xf844488a3700e2 0xa7414f800d188e) (w 0x57402f8891000a 0x1c61248269029a 0xc3d8876d0d65 0x1c403c808f013e))))))) (q (q (q (q (q (q (w 0x1340a680eb0496 0x1462026c15d00be 0xa4466c40718842 0x1ff40b986c8829b) (w 0x2f5a0aec5d90b46 0x77c5c942698b32 0xd0e07a83da864f 0x223c35f43e187f2)) (q (w 0x9d234ec77d0f56 0x272c3b2476d809a 0x4b453b8b291562 0x146c291872f0eae) (w 0x92c2b184dd15fe 0x5140b28c2c8f33 0x1e64345828f1216 0x137457f824d172a))) (q (q (w 0x9362b18bed0de2 0x1e6601980311239 0x254a3d5c02b116d 0x1ac66847bf87f6) (w 0x205e5b08852901f 0x77c1258921064e 0x1d044868686864f 0x16643e485cf054e)) (q (w 0x2f244a4482d8b3a 0x20de005849f01b6 0x92c139832704ed 0x11842438914864f) (w 0x20dc13b832708fa 0x158a23ec24b000e 0x20de1258277133a 0x77c28d84730011)))) (q (q (q (w 0x2d94125827704e6 0x146c239827703be 0x20de1258273106e 0x1d941fd82590ead) (w 0x2e543aa868b029a 0x1d643a187610e5e 0x141c27184e10006 0x42408e824d01d6)) (q (w 0x64a0a6c563106e 0x5340b08921185a 0x158c41b847d0232 0x1e41c080bc829b) (w 0x4dc09d88190022 0x8fc0a2822918be 0x1b7435884e50006 0x179437385cd032e))) (q (q (w 0x48c075824b0db2 0x93441b816508fa 0x1cca008c563029a 0x1ec433886bf1892) (w 0xc273835d0702 0xf9423981cb186e 0x117c4a4851b1562 0x3ac03680650742)) (q (w 0x92c2b1814d049a 0xa008c8370022 0x173436e84e50a1a 0x54400886d90bca) (w 0x3ac2b1847d049a 0x237a008c14d106e 0x68c3d682910396 0x19a209dc8bd07da))))) (q (q (q (q (w 0x1ec409d86b7199e 0x48c1f2835d0702 0xa3c09e412381d6 0x1ac42398b930246) (w 0xc27389490a36 0x19c03781f908be 0x4449081f30326 0x534126883708fa)) (q (w 0x2482008c24b0ac6 0x16640b98151101e 0x9e414782a50b9e 0x1b7411481bb0f5a) (w 0x1d843978b950d76 0x4427184e10006 0x158c41b80eb08fa 0x25fa008c14d049a))) (q (q (w 0x210c4a98067893a 0xa943b285cf07f6 0x1a2c3aa82290522 0x1d843978b950d76) (w 0xf643ba412384f2 0x4ee0ae89530c16 0x1adc34389e50e61 0x241488b250276)) (q (w 0x5441cb852308e6 0x117c4f189490a36 0x92c001812309c2 0x48e5b88279000a) (w 0x148c14887bf0ec9 0x20bc5ca868b0eaa 0x48c10184e515e2 0x2dc4086811f04f2)))) (q (q (q (w 0x934125814d0022 0x4641b80eb0ac6 0x574091c1730d6d 0x2acc493413b8b46) (w 0x13743d18229053e 0x32543b48c570ac6 0x33043bf8b2f0e22 0x4f60018249075e)) (q (w 0x9d44ea86350295 0x53602682931272 0x158c196835702fd 0x112446081610fce) (w 0x13432c814d027a 0x2bb209ec249075e 0x2e7c31e89a7171a 0x2b3414f829d0ab6))) (q (q (w 0x83c5f6856309ca 0x9241d7804d0cb2 0x1e8c21c8c82829b 0x2cbc52d86f10e0e) (w 0xb1c09e8c231982 0x1dfc0a6800318ae 0x1fe4133415d8cb2 0x296c256815d0ac2)) (q (w 0xb1c0d0814d027a 0x10e4337413d8cb2 0x106c37887070f46 0x204464a800318ae) (w 0xb1c0d08a5b095a 0x2e420a6c6590efe 0x9dc10b8291094e 0x11fc11081a304e2)))))) (q (q (q (q (q (w 0x131426485dd09e2 0x2adc4de8079063a 0x185c32e8621112a 0x139c1b783930c26) (w 0x158c3cf86590f46 0x33046208c95059e 0x156c148854a82bb 0x12cc0ae423f9752)) (q (w 0xb1c3838439047e 0x53409e86590efe 0x8fe25c83ca82bb 0x15140c182e50179) (w 0x280c11f831b1272 0x19ec1c0803f12e6 0xb74381807b00f2 0x58c0b085e30d66))) (q (q (w 0xc32487a318ae 0x574272898f09ba 0x4f432c82c70ac6 0x2cbc64540bd829a) (w 0x1acc001813d94ce 0x11241078025059e 0x53462080bd0ed2 0x4f435940bd9982)) (q (w 0x1da42248025059e 0xdac39f413d8006 0x5360bb859d0aea 0x315c14085c506d5) (w 0x1acc53387290352 0x110c24c415d8006 0x110426e8a04847f 0x196405e8563057e)))) (q (q (q (w 0x2dda124c23f088e 0x1f2c34c867b04f2 0x1dfc1fb8b030c72 0x1ff2126c4e50006) (w 0x9342b142678f9a 0xf141e488e10bc6 0x1e8c501852307a2 0x1e9c62b823f131e)) (q (w 0x28dc62083d30492 0xf143834249888e 0x2e0a126ca55129a 0x260453342938542) (w 0xd9c1a082cf016e 0x12d428184ff1882 0x1ca45d482391632 0x11141078cc10efe))) (q (q (w 0x19640d08bed0ed2 0x27dc1ed40b789be 0x3fc14182cf054b 0x1acc39483f71882) (w 0x11241078cc1048a 0x6843b48445088e 0x2ea411c80b70f4e 0x58454d40b798ae)) (q (w 0x2fb405b877e85cb 0xf164f48994816f 0x23cc0f843c98506 0x1674147804111fe) (w 0x1bb40ba86990992 0x584359808911ee 0x32545cf82cf02a2 0xf2e00380050f3e))))) (q (q (q (q (w 0x1dfa1e8c41b0ac5 0x944324441b81de 0x16f4286c06f093b 0x9740b089fb0c66) (w 0x10cc319850c8bbb 0x18d6150850d8862 0x534620862b10fd 0x299c50e813d0112)) (q (w 0x9466086b3165e 0x158c3b484450892 0xc0d083d10e52 0x18ac5e143d1816e) (w 0x2240798c4110fe 0x1acc5978a67027a 0x111422480251982 0x4f600181a10ed2))) (q (q (w 0x79c49c8411047d 0x2e62315c659192a 0xc241fb85990c26 0xecc5cc43098efe) (w 0x30d419643b38872 0x102463746398ad6 0x160c65a46b18966 0x115420289a90d32)) (q (w 0x98a2c1c77f1732 0x5fc4b080eb11f6 0x172c106807915c6 0x1e9c2c1861d0af6) (w 0x18e4460864f0d62 0x110c425844103e6 0x17742de81a90872 0xc3cf86590e52)))) (q (q (q (w 0x13742b584db1882 0x5841e88561016e 0x17ec5c5877e8b07 0x89c64c80ed099a) (w 0x201c03c8afd0cf6 0x1420d40ed823a 0x1e7c3d380ed173e 0x15ac64a84db0006)) (q (w 0x315c2b080b709ba 0x3b60b083d10b06 0x193c4038b4905dd 0x7fc2a5855b04ba) (w 0x3b425a89a30522 0x5842c18c571752 0x136c2b080b70006 0x178a076c3d109ba))) (q (q (w 0xf7c3a4827516e6 0x2ea44d182910812 0x2dc26e856b0cb2 0xbbe1e885610862) (w 0x15ac177850d0b79 0xf442b080b709ba 0x19ec63e8ba885df 0x1a641138411021e)) (q (w 0x1ca40d4836b0416 0x106e4d18ba887bf 0x151414f8b7304dd 0x331c20d84090bde) (w 0x167c2ba85b707be 0x5d407485e30b3a 0x1964177815102ca 0x15842b584db1882))))))))) (q (q (q (q (q (q (q (q (w 0x325407686b30112 0x2dc00183d109ba 0x5942f1426f98ae 0x110c358884a85df) (w 0x18ba137c65904de 0xc13782bf03fe 0x137426d8561016e 0x31ea137cc5707a2)) (q (w 0xf7e4258c71184e 0x9e40d480ff1075 0x12cc05e854f0e52 0x19641ef82bd057e) (w 0x1acc04485610ad6 0xb3c05b800301da 0x137464a826f1982 0xf7e1e884db1882))) (q (q (w 0x24e420a844318f5 0x7fc47b864f0d32 0x330416783df07e2 0x158432c8c5704de) (w 0x1acc04484db1882 0xf4426e8c9501da 0x5d2137c0b70006 0x3bc2d180050ed6)) (q (w 0x10e41d983090c3a 0xaf415f87070efe 0x15842b584db0f3e 0x325407686b30112) (w 0x2dc00183d109ba 0xc26660826f0f4e 0xfdc07781b90795 0x1ca427c8ba90efe)))) (q (q (q (w 0x212c1268a0b0abe 0x196466082cf0612 0x22426d8c410ac2 0x137464a80ed0d66) (w 0x1e9c05b800307a2 0x229c4a6424d84de 0x2fa184c84b14aa 0x1dc01a80ad0306)) (q (w 0x242c0dc827503d6 0x2b626e8ba9000a 0x187421c83f11731 0x88427c865511ce) (w 0xb84441880b015a 0x2dc076879f023e 0x93418482bf057a 0x9bc62b865909ba))) (q (q (w 0x136c07783d10ac2 0x1584137877f0f4e 0x2da434c40ad87a2 0x5440b28b390bc6) (w 0x15ac31a85bd18ae 0xaf407686b3016e 0x1374137824d0612 0x1ca432c83d10ac2)) (q (w 0x15c45fa40bf815a 0x16e407d80f7103e 0x16f40f9820d0ffe 0x1d44379804f02ca) (w 0xf2e39480890f1a 0x200453380f10299 0x10e41e585e305c2 0x2b439481a9017e))))) (q (q (q (q (w 0xc2415e82f50efe 0x22413787a7049a 0x32542b580ed0d66 0x158426d84dd1882) (w 0x196405b800307a2 0x223c114873e815b 0x1a645b48016816f 0x96c15e80f101fe)) (q (w 0x123c2568360817f 0x96c05687a30342 0x6a42e78c4105c6 0x5dc05b85990346) (w 0x196405680bf0f46 0x3b61fb87dc816f 0x11ec62b84cb0979 0x1e9c20a854f092a))) (q (q (w 0x167c29185b701da 0x16fc21389951406 0x9e412182530c92 0x15d447f826304ca) (w 0x2b43d1879f0ea2 0x80c15e8013000a 0x1424e414d8352 0x532137c007049b)) (q (w 0x544137414d8f92 0x1dfc0a6859d132a 0x2fc12d816f02ba 0x31041ae80810406) (w 0x19ec1c080071986 0xb7415f865900f6 0x2dc03c8089192a 0x299c1bf873e8103)))) (q (q (q (w 0x6a4040801716d2 0x19ec1c08cc31882 0x1e4044807b192a 0x2b43d18659016e) (w 0x96c15f82bd000e 0x2de5858ba88103 0x84c15e80770169 0x1f433d803f016e)) (q (w 0x142b184e5192a 0x1e4040800302de 0x173c5de8c56807f 0x299c07881770b32) (w 0xaf432c8b69007e 0x95a01fc25b002e 0x10e40a8877f06de 0x13945668c95173e))) (q (q (w 0xaf400280ad0f46 0xebc07f80810006 0xafc003803f07a6 0x54412b403f8ac6) (w 0x141a5836f173e 0x13244cd4081800e 0xb2417189631882 0x6fc03c8043006a)) (q (w 0x3cc00181750d32 0x204337815101d6 0x1e8c64a8b9f06de 0x315c0038005015a) (w 0x168c3bf83f70872 0xecc30986210c3a 0xaf405e87a71982 0x1e7c01f8729057e)))))) (q (q (q (q (q (w 0x8841b386de8103 0x139410e83630926 0xa05ac1bf014a 0x20416e80b51772) (w 0x187430b85d9112a 0x1e8c3cf81a10766 0x315c3d38cc1015a 0x1ca415f82bd017a)) (q (w 0x131c5884081807e 0x68c0e284bd1882 0x225405687a30f3e 0x2f4434c40bf8b6e) (w 0x3ce3d38279051a 0x3ac03c80430069 0x251c0b981750d32 0x3cc3fe85cf0b32))) (q (q (w 0x2ee20a6c0ad0f46 0x1e8c0a680bf0baa 0x190205fc7a7015a 0x2d4079821d0f8a) (w 0xc0df80a509ca 0x10c416e8151017e 0x2f462b80810e0e 0x1e8c0d08cc1075e)) (q (w 0xafc15e8007015a 0x19ea040c03f0e52 0xd4620809315ea 0x1e8c0d081bf1826) (w 0x123a05ac11f015a 0xc5818c41038a 0x1dfc62b828d016a 0xfc420483170f4e)))) (q (q (q (w 0x2da44418a8d14ce 0x1ca404082e1023e 0x1e8c32c81a1007e 0x27aa01fc2bd015a) (w 0x28c0508b9f0662 0x1c002811902fe 0x140fd408182c2 0x335c4768b50816b)) (q (w 0x22840bf817b173e 0x2042de80b50142 0xafc01f86cb02c2 0x1c00280ad0cb2) (w 0x1c6138a64807f 0x20632c803f1096 0x5440b083c50d65 0x1e9c62b82830102))) (q (q (w 0x212c0568a0509b2 0x33043948659007e 0x2d615080b68103 0x2de35989d90cf6) (w 0x2e7c12e831d02a2 0x12641d78451192a 0x2b43d180810586 0xfc4258007000a)) (q (w 0x13b43bf40818cb2 0x54462b86b30452 0xebc64a8b9f04ba 0x2b43d182c30932) (w 0xfc4258007000a 0x58412640bd8cb2 0x173c1b040bf800e 0x9bc0a889950b32))))) (q (q (q (q (w 0x2f450280bf0d66 0x1e8c66080810006 0x196401f884b015a 0x9a41f440818e52) (w 0xd8417381ff0b9e 0x28141cf894d18ae 0x212c05687a3058e 0xc0408659007e)) (q (w 0xd7205ec0bf0d66 0x19ec1c082e7064a 0x1e4044807b192a 0x1c0a079c2c30cb2) (w 0x2f40798c5704a2 0x20400380ad0f46 0x54405f86b30006 0x8a465b80de817b))) (q (q (w 0xb1c4158c9518ae 0x1acc05e8a65073e 0x2b43d18003017e 0x2f60408659007e) (w 0xffc15482351381 0x1ba42fd8b6b0bb2 0x1d443798abb158a 0x19ea05fc36f0f1a)) (q (w 0x84c05f807d1312 0x1ab42b1877f042a 0xc7419780131752 0x1c2de833d066e) (w 0x228464a86b318ae 0x1e8c21985bd1056 0xfc4258007015a 0x2fe05e80810cb2)))) (q (q (q (w 0x54405a8ccb0a81 0x2f439480ad0f46 0x325462b81610d66 0xc943c140b5817e) (w 0x2d405fc0a505ce 0x2b2a05ac0bd0102 0xd9c2bb82211796 0x74c141836316a6)) (q (w 0x2b3462b80a505ce 0x28141cf87a7129a 0x20405e80b5058e 0x2b43d181a10e52) (w 0x20632c803f1096 0x330205ac11f14fd 0xb1c05ac0b50492 0x2f632c884b015a))) (q (q (w 0x212c05e80bf0931 0x2f60408659007e 0xb0c425881d141d 0xa445d440bf94d6) (w 0x1408f8537017e 0x2fe0408659007e 0x5440b0831d016d 0xb0c05f8b9f08a2)) (q (w 0x1c00280ad0f46 0x325432c803f1096 0x23a450140b7817a 0x2b4163894d073e) (w 0x196401f884b000e 0x9d205bc0b7017a 0x10340e282eb0a8e 0x2f608f856309ce))))))) (q (q (q (q (q (q (w 0xa7c05fc0890e05 0x2f45cf81610d66 0x2b43d181a1192a 0xc0408007000a) (w 0xf3a05ecc57016e 0x20ac0b086b301e6 0x2b43d180bd0932 0xc32c803f1096)) (q (w 0x2f205bcc57016e 0x20405b82c7016a 0x2b432c803f1096 0x2062638206807f) (w 0x6c205acc4b0bc5 0x25d42638cab0b62 0x138464a8c650726 0x207c3bf81cb08ea))) (q (q (w 0x2ee42e785d70fa6 0x1e343a887a70ac6 0x2b43d182290f3e 0x340e886ad04b6) (w 0xfc10180b50cb2 0x2dfc1f18aea816f 0x138425781bb124a 0x24ca05ec291135e)) (q (w 0x20ac22584090ab6 0x158c05e84e7131e 0x59400680b70522 0x19640d080b50016) (w 0x2d6101803f015a 0x10245d4855b1245 0x2d7428684431096 0x52a05bc00b0b7a)))) (q (q (q (w 0x1a6413c84150632 0x5fc359856d106a 0x240c1ab81a91982 0x238453284371882) (w 0x18cc121882b09c2 0x19242b580d301b2 0xfc32c80b70bc6 0x2b43d182290406)) (q (w 0xbba05bc0b50e52 0x2a3c3fe40bd82c6 0x2f405b856281a7 0x1d2450240b7807e) (w 0x131c3fd40d99096 0x263a06fc2291622 0x1d2445340f383a6 0x53616f884b14ca))) (q (q (w 0x22457180990efd 0x80c01f80bd0e1e 0x3254114800b04a2 0x225406f8c4101e6) (w 0xd842e787d30baa 0x1e8c05a87290f4e 0x68405680b70f3e 0x3ce270856a8133)) (q (w 0x71c2b5863314e9 0x310404c85e301e6 0x17543e9889501be 0x2dc3d383610b9e) (w 0x19640d080b50e52 0x2f405687a30f3e 0x26639f8203007e 0x9e40e5804d134d))))) (q (q (q (q (w 0x18742ec82a714f6 0x10e42ad877f0726 0x119450140b58f46 0x1a4576827500be) (w 0x2d431187490866 0x6cc6238c57192a 0x4a40fc800d0546 0xfc05e80ad0cb2)) (q (w 0x270202fc0990006 0xf7465d860b0806 0xb3c53186b301fe 0x158c62082150426) (w 0x2b43d181a11632 0xa8c48b8cc1072e 0x2ea406d87bb0e52 0x10c407080990006))) (q (q (w 0xcf419b8c950bc6 0x2f4219805f065a 0x10c41d28533007e 0xfc05e805f0bc6) (w 0x27bc3018bbc816b 0xb1c2dd877f14ce 0x1eec39480b51056 0xe941cb86590a66)) (q (w 0x2ea448b8cc101b6 0x17c2f1843101c2 0x157a05ac03f017a 0x2b405a8a030cbe) (w 0xfc02f85e3122e 0xc7c00c835a816b 0x210c1a783d707ba 0xe4c1cb86130cba)))) (q (q (q (w 0x325444f82cf06de 0x1bcc27184e51882 0x1e8c3cf878d0ea2 0x26400180bd015a) (w 0xfc02f85e30182 0x33042b1877f0872 0x227a00ccc57016a 0x2f400c83a910da)) (q (w 0x17c2f180990006 0x8a409e4019807e 0x158405687a30006 0x2eda01fcc570032) (w 0x30ec066856518aa 0x210c5218abd0106 0x184c16885a30b96 0x115c427896d0c3a))) (q (q (w 0x3fc3c687510de6 0x99413d85be80bf 0x20c0438c3b176e 0x3fc2d185cb1486) (w 0x31046548b328133 0x2ea414a8b190a9e 0x2cbc1f881a10bf6 0x8bc02f83f70f4e)) (q (w 0xfc10787290466 0x2b43d1836f18ae 0x15843b484490d66 0x643bf84451982) (w 0x168c04c899480bf 0x1da42b0875100be 0x1acc62b84451982 0xfc10787290892)))))) (q (q (q (q (q (w 0x195462b403f8032 0x2d542a7405f807e 0xfc41fb84950f4e 0x1874320845709e6) (w 0x1dfc1b7803f00be 0x643b484451982 0x15a00cc0ad0f46 0xee421e83f504fa)) (q (w 0xdbc1c9845709e6 0x1dec320861d0bf6 0x154c3a687850d52 0x154c3ce85350032) (w 0x295c570403f8032 0x140a02bc4b507e2 0x8f4001805f89be 0xdc4655867700b2))) (q (q (w 0x115c493836706da 0xaa435485cf00ae 0x154c3a686eb0f0a 0x12d430e83d30032) (w 0x2e3c0e8803f0ef6 0x114a01fc0190aa6 0x8ec281405787ee 0xd3414d83d680b3)) (q (w 0x32ac37a8083010e 0xfdc22b845306d2 0x173c2cc877b12ea 0x1bac3c282a90d52) (w 0x1e8430e860b0e9a 0x195400c8553007e 0xfc452c8ae0807f 0x184c55b84571882)))) (q (q (q (w 0x290c2cf85990bee 0x642a9877b07a6 0x2b63b682708133 0x23a205ac4470895) (w 0x2de31187490812 0x330435988f714cd 0x2dc2228449004a 0x316c0a280b5192a)) (q (w 0x153c2a583f10ab6 0x2dcc0f180031882 0xa4405681b30376 0x642a98b8f0cb2) (w 0x2f9c47b8c40816f 0x33045c086b314ce 0x15842228449004a 0x2dc3d08b8f0342))) (q (q (w 0x325400180190aa6 0x1e744f68a7a817b 0x1dec1fb80ef0de2 0x1405b87a11982) (w 0x315c00c8553192a 0x2bac24a85f0819b 0x1bc40a681bb0f3a 0x1e845c7865901de)) (q (w 0x642a98005016e 0x3343bd8c5702ca 0x642a98c95017a 0x72a06fc0050006) (w 0x212c092877b146e 0x111c545898f016a 0x154c32c800501be 0x2d662d80b70032))))) (q (q (q (q (w 0x173c4a988431461 0x47c1538cc117ce 0x299c13a828d01d6 0x2d40ce890b0372) (w 0x2dc3d08b8f18ae 0x2d662d80190aa6 0x1dea06fc0a302fd 0x263c06640ef81de)) (q (w 0xafc1cf8a64819b 0x10e4389877a824b 0xb2424780ee827b 0x23d464a86b31766) (w 0x10cc18e80690656 0x7b400181a1019a 0xa9c2e7865d03be 0xa3c533813d04f2))) (q (q (w 0x2dc3d08b8f016a 0x1400c855318ae 0x111c05e40ef82ca 0x1aca05ec00501de) (w 0x11142248cc118ea 0x37c5cf40ef8ed2 0xf6435980eb02c2 0x2f9c486850912fe)) (q (w 0x299c00c85531982 0x5fc6338178828b 0x2954562879c829b 0x325419680890ef6) (w 0x57618e80190aa6 0x1acc0ae8a991149 0x9dc14f8433029a 0x6740778145023e)))) (q (q (q (w 0x210c3e4813d017a 0x173c2e985990cba 0x7ac0ef8a67054e 0x316c05a8279051e) (w 0x1e845c78c570006 0x2d600c8553016e 0x2c2c24b8ab91929 0x304c14e8c411642)) (q (w 0x1e8462b81a114d6 0x2e3c05a81b3016e 0x1e1a05ec0190aa6 0x225405e861102ca) (w 0xa3409e82a70baa 0x2dc3d08c570cb2 0x1e745c781b30fee 0x642a980b517da))) (q (q (w 0x1a540888978817b 0x2e3c05a81b3017a 0x67205ec0190aa6 0x2f4066890b1126) (w 0x642a98b8f051e 0x204465c8c94819b 0x1acc24a816110d6 0xf644bf853f01d6)) (q (w 0x174c42187c907ae 0x254c15385090b9e 0x3345338be7051a 0x315c0d080bd1982) (w 0x642a980b70f42 0x22bc62040bd816a 0xa3c1bd89cf14ce 0xfc1fb8221161e)))))))) (q (q (q (q (q (w 0x112466086b30ef6 0x6cc05e8769088a 0x68405b87a1016a 0x154c5c78c570cb2) (w 0x2b841ec403f8032 0x330463580f50a1e 0xa9c2e78843025a 0x154c01f87250502)) (q (w 0x1dea05acc570032 0x10cc196832f07fe 0x6b40a88b6b0252 0xb94359836b1672) (w 0x24cc2ad891704a2 0x1d34375878507e2 0xa9c2e785c3171e 0x1aa401f87250502))) (q (q (w 0x310462b80190aa6 0x11142b184e515e6 0x7f43bd40b7816a 0x13943ce8c95016e) (w 0x175c40f856317da 0xfc3928281054e 0x111462b80190aa6 0x22d43bd40b7816a)) (q (w 0x1acc07888db0a16 0x4f448b825105ca 0x2d422280b70f42 0xa0415385d30f92) (w 0x642a9803f0e4a 0x10143bd40b598ae 0x1d7a05bc0190aa6 0x6a46398c4114b6)))) (q (q (q (w 0x1774359836b01e2 0x2dc3d089330ab6 0x3bc2e18b8f07e2 0x173c2cc80b50006) (w 0xfc3928281054e 0x2de00c855318ae 0x2ce407881670261 0x163c21c85dd0d66)) (q (w 0x2d400180ef0ba6 0xa0415385cf0b32 0x1aa462b803f0e4a 0x2d605b80190aa6) (w 0x207c05a84530ef5 0x1c9414082a70bae 0x642a98c57007e 0xb2402e40b5816e))) (q (q (w 0x2eb45758c950f3a 0x6a424a8c411506 0x202429f80170346 0x236c2e187c901fe) (w 0xa9c28585cf0ba6 0x1d3437581a112a6 0x154c01f87250506 0x1dea02ecc570032)) (q (w 0x154c62b8439143e 0x11242ee40b78032 0x2dc001805d0d66 0x154c01f87250506) (w 0x1dea02ecc570032 0x1e433b8c951716 0x3ac0bf8c2b10d6 0x142c2e788db0cba))))) (q (w 0x2d434a8953054e 0x27ec18e816100ba 0x1c9414180b70892 0x315c00c8553007e) (w 0xbb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(4,15302197383),(6,15302197387),(7,16107503728),(8,133605562441806),(10,1188999232510689289),(11,14362787926),(12,1982578),(14,827042477460455760500823244872),(16,846849518089030855946956030024),(18,14966702233),(31,1982647),(36,4888595568657767060404891605606545),(38,136901480046743),(41,106691651544554202632413198),(43,1585333595798208599),(44,8892402627796626956433),(46,133051578261592),(47,1085495067505197231),(51,846824435866795027613241040921),(53,133605092581515),(56,1099011914909606109),(64,11142324371707046256678),(76,5050919205368606032134229429837838),(84,601708682713170795202264613038),(86,136901547188390),(87,963870386419859607),(90,1982489),(95,6567549840433564999711),(97,86448526675474818955157523),(100,103375628089503363965288518),(104,7969948304129337270408),(105,34154552733074675485499430),(108,9187559537977150996619),(111,8191286701271417012359),(118,113643491678320666228826199),(121,1076487319434150035),(145,1288116359141736470),(146,1026942775261307034),(148,1089971177127100555),(154,115459056443467),(157,130875075122038519351164950),(160,34155733486838174628380719),(167,927853687048913050),(171,4206235996806088712202),(172,131953677688944),(182,1400667318371532822),(190,4317051569788533760018),(199,40047821158503475066137502700289786031),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(205,299615645498681671896887861266),(206,92918531571846),(208,1982691),(213,2089335797133173826439968242941962),(215,10847144907794660253702),(227,71939609680754869359984774),(228,1035927981531660455),(230,1035927981128999046),(231,4169401058206027358255),(235,2271889873848535090615370587144226),(236,111225344855148633803726895),(240,67102836166825372690341910),(243,136905372663886),(253,11678343306),(254,1585329197751664719),(258,596759038434535576228230414534),(274,122105197422654854925770786),(278,117277610963816738915106833),(280,589328375662908828270603133070),(287,133055269953741),(290,596756922740528242234702028969),(291,16174997711),(296,133053122240658),(300,164715609380834053907656073093647085805590),(302,14765670559),(307,36574286196931570010882095),(310,8228031570081175715974),(329,130853696299163),(338,3247018808627731824662),(348,1950157048700657686),(349,14794739153262386675778),(357,436896997912944662),(361,995414829023428760),(362,12027736546106405347334),(363,8194341087530205849603377748688910),(365,1040450824827379878),(379,235860076011608),(380,8855148803289835233310),(382,436939176444021644564850537494545839562766),(388,614091408389992887718300467400),(391,1080983221607956624),(393,1085489569879695499),(394,4169360520859430936598),(401,11437274089914821189654),(403,133602944958614),(417,12617969311017995788313),(418,130307027779789),(419,15973335193),(420,15975591980007527145494),(425,15237447501882203758617),(429,123314123386405015691821122),(430,936862535504150670),(431,10552357352159087607822),(434,931005871429744064899861381174),(447,34154552728566677006180377),(448,1026937277300465809),(449,7890565457472276409610088747319311),(451,8781677101517358022798),(452,16443392159),(453,569517102945257196904988704902),(454,14965915678),(455,69823805015486530030190735),(456,2914918868504595914774),(457,1585329197751697487),(458,103375628089502813068115986),(460,999912927401263243),(461,7637740263871517638790),(462,1522279351851835410),(464,133605092925618),(472,11142342353119804121105),(477,113652751966364216383176756),(482,3210026233591257882650),(483,131955220938833),(484,4464503914743111868442),(486,1020135438933372122259253633049),(490,1022417731935420554),(496,12618009843414642122777),(502,292760367212609574),(515,113647623771502378138214455),(516,1121521666105204940),(517,1026940026482163865),(524,118211661447347),(526,7626485626920758319577906935300162),(533,134705074290842),(543,30226576963107594317611036),(552,8929224051753341321418),(556,12359678843745009254408),(558,120960373612683),(559,1884387),(560,16040878255),(561,1116992767508553756),(574,133606703292563),(577,133606300901530),(581,5030631862748276263157399928823974),(582,1585320400987488281),(589,833263799343849611),(591,100616723685523),(592,133605495554226),(593,13282160193960348811304),(594,292764764185247766),(595,999912377108553866),(605,1117024664621465800),(606,11142342363015744405542),(607,292760366138736654),(608,71937580309207234978627722),(609,12618036865563303231567),(618,500915750973232424705161973518060919259202),(629,86744892178375571109584952),(637,1071953480082710663),(646,73148203431945777368621210),(655,133605831196885),(660,1675403390463148084),(662,1121529913046376658),(673,9003096597541013831886),(682,34156139261164601313984526),(690,14351864145614343323654),(691,71939277558301695017074823),(692,14499438098204019736582),(693,122059616534675),(695,14942159955973048975366),(696,15089733908562725388294),(697,15089887040847405711394),(698,3449143),(699,4169432579004432842800),(700,3514655),(701,3547439),(703,2203913),(704,65289410679054060817121415),(706,3350797),(707,2398328957002448101393),(708,3514641),(709,3547409),(710,3350805),(711,3449113),(712,3514649),(713,3547417),(714,9150512902143969075257),(715,3416349),(716,3383583),(717,1116992774420832313),(720,1121530462063755417),(721,3547423),(722,1012721392766761445256419581966),(723,14794739135668052885538),(724,14499591248083033849922),(725,3187015),(726,1663117),(728,3350823),(729,131951798304880),(731,3481903),(733,75264561522079068555911321),(734,1089971176791556242),(735,34456821063449881121734662),(736,1860035030454681622),(737,3383607),(738,20871389240),(741,3547447),(742,711649014735487006),(748,3547457),(749,8523395679382683197575),(750,8929224051751193526431),(751,14942313105852063088706),(752,4169432588351825379376),(754,1080944184179867760),(755,15052993570294320398402),(756,1116972981198831736),(759,134156593627341),(761,65289927187888124550250631),(763,3481935),(764,3514703),(766,3187027),(768,188022327369750),(770,3449175),(772,3514711),(774,1085492868750647441),(775,8412715214939821908103),(776,80273610948714),(780,4169432588351825109009),(781,8966144562597096276107),(783,12987503241064501395535),(784,3383655),(785,999920077649854603),(786,3481959),(789,1121529364296704078),(792,13614057440757258764296),(793,14161395859),(797,711635265403674654),(798,15302287528),(803,16711983320),(804,97868213076106),(806,1896081971361808440),(810,29058670640),(811,508966136890007600),(812,1982693),(813,614091106047866530116337795272),(814,3383631),(817,34155733486838173420216342),(818,136905372188702),(823,4169401060405050613807),(825,2398324453952106733582),(826,8486322008206566809616),(832,8966135533955687211155),(833,2066283061724846432270),(838,4464404830053416173606),(846,4868209155767955183525491256770574),(850,15090098717725802184710),(851,4464548965584940310584),(857,16241639454),(871,8191345273908451557514),(872,1040455772025512102),(874,819735405792378934),(876,80273610948672),(877,11843201539279130247199),(880,130871901818182681642713110),(881,80273610948704),(882,1121530463137374361),(884,2951834876848101343246),(886,2914918868503522131982),(888,16175128798),(892,999895335282401425),(896,116009685147786),(897,6567549832735775514638),(898,1022413884181561479),(899,73148203431963372105089228),(900,8191322730068435910791),(901,136351656902713),(902,9187573055923261432008),(905,544988887400325145),(909,3210102802481504575502),(932,122060556312715),(942,7932924206644854997131),(945,1071982067384959115),(948,16242171982),(951,1585329197751697425),(953,1080981568514555993),(967,103372123518893676424781846),(972,133604018937991),(980,133605160050886),(981,133602944868487),(982,133603012305062),(983,95665095319569),(984,131951059410991),(985,12322934001327489499206),(986,125359158403281),(987,8781650092016033931406),(988,9150233644884560453681),(990,797233352654725272),(992,1117019159009239136),(993,136345884762167),(995,2398328957551734112270),(996,3449209),(997,36574175471422335386845231),(999,4929222289702737948714600926404777),(1000,23689961520),(1001,3383599),(1002,3088671),(1003,4464634536726975152184),(1004,36574175471427284128694297),(1005,4464634536726706651192),(1007,157786428866640),(1008,34155733468823774910734358),(1009,4464580488031405129753),(1010,36573843430029008950460454),(1012,8855148803293056737310),(1013,11678343311),(1014,11946770591),(1015,614090803816416130059610947782),(1016,1094496770007425226),(1017,1026940026280878283),(1018,589328375662890811123247399054),(1020,71939646596776410427867342),(1021,11142297321521979711530),(1022,1441214007528063023),(1025,999920077112467595),(1026,133602676392070),(1028,11437526296992653131814),(1030,1771099123350428139534),(1031,8965887822230742818955),(1033,1121523864993988761),(1034,136905506832562),(1035,133606032162984),(1036,292760366138703886),(1037,8191286710067912761498),(1039,3514721),(1040,15302197402),(1041,1117005969499996217),(1042,24181431311148993462222862),(1043,3579082724898160984081),(1044,9187573055373103038643),(1045,13893214362),(1046,10589548074587539562552),(1048,36574286156372784414244886),(1049,1445722008624758840),(1050,26296534905579585715617823),(1052,1544765462205054998),(1053,23878351220449002249248790),(1054,1876188),(1055,2810143),(1056,3247018808625449877526),(1057,3383639),(1058,3088727),(1059,2547999),(1060,1292563332980850710),(1061,15302631624),(1062,1117010367546597430),(1063,3579064714900986707990),(1064,136351656443961),(1066,14362673238),(1067,14315123807345938333762),(1068,8191142586633432547467),(1069,999886538719518865),(1070,136905506881720),(1071,16309330098),(1072,1589797059895279630),(1073,122056462221454),(1074,716152614697943104),(1075,8781650099163262214283),(1076,999895335215218827),(1077,932341340804694166),(1078,14899863727),(1079,136905506963634),(1080,292760367212576782),(1081,1508772402132869200),(1082,26297051454946596455047199),(1083,136905507012824),(1085,1085494517078286505),(1086,2941271),(1087,3247018808625449869326),(1088,1072082975572320985181528924174),(1090,968389382498336903),(1091,1044962120432017583),(1092,2398328957551734079502),(1093,8412683688093565903002),(1094,1071953480082661515),(1095,1771099121151404851214),(1098,3481969),(1100,8523395675534191083655),(1101,1441187618644942865),(1102,1121529913180700840),(1103,999914579822854282),(1105,1035929631336022183),(1108,8781650092012006416455),(1109,27649384504),(1110,75264598406561664846864536),(1112,2170465435547780508135207559380998),(1113,1693481561117065272),(1117,136346555850807),(1119,1116976274834137143),(1120,122059885199519),(1122,1085492868750647503),(1123,13872496542762075086873),(1124,13208332681418425950255),(1125,11843354666614263267366),(1127,16040878287),(1128,7464540800160039567491540285898769),(1130,64987400553562886739443847),(1131,1026942774925672648),(1132,34154552728568326877552662),(1133,292764765796057110),(1134,564567761230167837053526679699),(1136,122060556353683),(1137,12215189558),(1138,1071952929991499918),(1141,8892330556458223648903),(1143,8781438401940410212494),(1144,1085497268072218825),(1147,31133086873890275574669337),(1148,134156727763127),(1150,133605092835482),(1151,3449191),(1152,999917328870465671),(1153,68916963067816319242567830),(1154,133602072543379),(1155,999886538719518862),(1160,801725405866311814),(1161,9187577558973267247304),(1163,122060556394643),(1164,21476286529),(1166,133602945056918),(1167,136905573081145),(1168,133602945089690),(1171,436899747295928368),(1172,1585329197751664657),(1173,134156727894199),(1174,596759038729620380977033912376),(1175,1094498969164882074),(1177,136905573990569),(1178,999917328870744214),(1179,2398328961401300058134),(1180,1121521666105114777),(1181,6715398548333900587023),(1182,3247018815222519644182),(1183,3579082724901046837265),(1184,87971601793166),(1185,133605831155925),(1186,122059885224090),(1188,133605831098551),(1190,999920077649854668),(1191,2066283061724846407694),(1192,8781690607368437637255),(1193,544999332492353592),(1195,3579064710499651502097),(1197,338961451488777246170096741721547321188511),(1198,932341341543014542),(1199,8781650092566124912779),(1200,8191322730068368826510),(1201,3579064711052628934726),(1202,100949106358957322841481233),(1203,3209985700644520189978),(1204,2066283061724846440470),(1205,3247018815222519611406),(1206,3579064711049407315990),(1208,3247018808627060531226),(1211,1949911),(1213,968387730009702535),(1216,3579060207452397428761),(1217,133605160050823),(1218,8781650092566125297799),(1219,6715326495144419672203),(1221,67103131409340233508110474),(1222,1950088878576943126),(1224,1117012018358452376),(1225,13577312604387119996945),(1226,1288077325875011610),(1227,8539466439748039542110470267093014),(1228,34155364430346315150647310),(1229,13208413754460270772294),(1232,616567892931446430686386995406),(1234,136905507045596),(1237,4464634540575601393744),(1238,8781695141206178521257),(1240,184174707966032),(1241,3579082725451138416654),(1242,3579082724901046706193),(1243,122059885199499),(1244,11437373169657520209951),(1245,16309387477),(1246,100949475365906288218857546),(1247,25300574264),(1250,222109201236019),(1251,1121528814205984976),(1252,136353804517465),(1254,1044962122311188526),(1256,594273485251992125911155195951),(1257,15302197415),(1258,14228545685),(1259,1080995317645164591),(1262,133605562597523),(1263,8966135533403448066102),(1264,1117024663345430617),(1267,29058670648),(1268,19260776504),(1271,12618009843415447429145),(1272,69520872399639042279432326),(1274,1121529913180627159),(1275,23018872888),(1276,999886538719502471),(1277,122060556288159),(1278,10551893424772149927961),(1279,710650429112027053534472577049),(1280,999887088877944855),(1281,134156526518476),(1282,9187559537977016811720),(1283,122060555247643),(1284,21475622968),(1286,999917328870269063),(1288,2744641),(1289,4868347821979604296236895492833310),(1290,1085498367919333552),(1291,8117513261617339646090),(1293,133605831139541),(1294,963870386419859479),(1296,23689961528),(1297,1040456873080971463),(1298,8412715211641354518682),(1299,1121528264047395029),(1300,74961592138866218084008086),(1301,8892402596457726746766),(1302,3579064711052628934670),(1303,15532703509397612847192),(1305,1071983720075436198),(1306,238054401105946),(1307,15503966415),(1308,1116980129165262968),(1309,569517707961641409315949715604),(1310,122060556353715),(1311,123616834470152191827386402),(1313,1288077325875011598),(1314,134156727894231),(1315,7637771781922016583734),(1317,4169450606599229603919),(1318,1585333595798167632),(1319,15973671119),(1320,1040428282691272873),(1323,1121523865060974745),(1324,1121523315305160857),(1325,1892559),(1326,1949903),(1327,8523422699330979029146),(1328,7711175920355039723542),(1330,1026942774925656218),(1332,1094500068206264470),(1336,98416425255046),(1337,8781677113613797769358),(1339,133605831139506),(1340,100949106403997718168330257),(1344,1049465171377447046),(1347,73450766964290252902662348),(1348,15369437304),(1352,1071983720074961031),(1353,74962256302727561331007638),(1355,783711007356829830),(1358,9150670558927856992376),(1359,963870386017198219),(1360,13873054991866326212696),(1361,134156727926962),(1362,133606099624114),(1363,68916667856840401725153422),(1364,1035927976296177703),(1365,8966144562597365088410),(1366,549710061689456787900412936344),(1367,1035947225669755014),(1370,927828394320977935),(1371,12322888959833724805134),(1373,4169401058206027431950),(1374,12617969311018801094687),(1376,4503239689099772025005508131217439),(1377,3209985700644520189966),(1378,12322934001327489499150),(1379,927828388952268815),(1381,1071982067452338344),(1383,73451025160138496763117707),(1384,11275583518),(1385,1376320),(1386,96218744422464),(1387,824256600088977543),(1388,788217355763310656),(1389,1085464278964977830),(1390,66526426882112),(1391,1035945575864393792),(1394,1035945567341568064),(1396,614090803816416128954730102918),(1398,833262149740863630),(1399,1080977169931051089),(1400,1099011915781652655),(1401,15503966383),(1403,1085494517749383337),(1404,8191142586083341156487),(1405,8191322738864864575623),(1407,16175194339),(1408,7600878270131204579382),(1410,549710667370013839713662861458),(1411,1071982067385172110),(1412,8781442908838773792903),(1413,788223404620783751),(1414,1004399485672153223),(1417,1085494517279621265),(1418,65289816399337291370348680),(1419,616567892525618061064776859854),(1420,1121523315976298665),(1421,1085495067505451184),(1422,9150548930945954291766),(1423,1117024664621293736),(1424,932341341542989959),(1425,136349643120727),(1426,136353804386393),(1427,5829855740962542395422),(1429,8892398118700247040206),(1432,1085497268072161425),(1433,1071984816164249742),(1434,963149692244623915106269544454),(1436,292764214429433881),(1437,124806382346407),(1438,8855364996965891448886),(1440,7600878300365559554063),(1441,119311374590104),(1442,1949855),(1443,70125667467947568205463687),(1445,136905507012792),(1447,927820695659610193),(1451,16644374648),(1452,1022439174761242778),(1453,15905955978),(1454,1089993169977065643),(1455,711635267551420446),(1456,1859752),(1459,1288072926217814033),(1461,123615100178952994481725446),(1462,134156727468179),(1463,819738700904136727),(1464,133603012305031),(1466,8818584120807644610764),(1469,9187564038824442142865),(1470,122056126210131),(1474,8486430102296889712670),(1475,122608969900166),(1476,2398328957552807952398),(1477,12322861933837510909966),(1479,1376362),(1481,15302221992),(1483,8486430115490425069607),(1485,2066283055127776673814),(1486,136904500330664),(1488,963870386016215063),(1489,1376352),(1491,15436415078),(1493,9150620988537844391975),(1494,1085495069049110694),(1495,133606300901577),(1496,133605092892873),(1497,12322780866295170981919),(1498,1094496769671291015),(1499,11437373169657520111647),(1500,175929444278319),(1501,226506979156015),(1504,968367938397724810),(1506,2398328957001978265617),(1507,122601989398551),(1508,131406874632330),(1509,8781442908838773768327),(1510,8855364983771751915550),(1513,279805884750227058823260405774),(1514,8781654578571083301017),(1516,133605562744979),(1517,8523395675534191108231),(1519,15680196381248863199246),(1520,596759038434535576228230414471),(1521,188030850195478),(1525,1071953480082833423),(1526,16175055023),(1527,792729753094307879),(1531,1094470377298542726),(1532,100617327558790),(1533,9187577559522083152025),(1534,8486466127797655748697),(1535,136904835883177),(1540,1121523314097250473),(1541,616567893005260431327701336248),(1542,87421510402190),(1543,1085497268072161446),(1544,1801504180029521972),(1546,122406174417886809864421391),(1547,8855473083357954695207),(1548,1771099123350428106766),(1549,8892402627796157202577),(1551,34155069282441684479819793),(1552,589329584920751820179040944280),(1554,16616688747293212372292601788047179791),(1556,175929981149239),(1559,801736952214929472),(1560,122607760752670),(1561,11946811531),(1564,55012581810496695578968118),(1566,1089982722468954251),(1567,6493907013966452818001),(1568,16242229350),(1569,1771099121151404851217),(1570,824254399455060106),(1571,932341341543014539),(1574,1950106471098474522),(1575,62871559003796005113151628),(1576,108202661326189092844003375),(1577,31132754692872166214721561),(1578,960671696029278924051612762146),(1579,1982528),(1580,1071952929924194439),(1582,977398780709625999),(1583,292759816382890001),(1584,9187573055373639557289),(1585,106394622792065170369339409),(1586,4169450602749730758703),(1588,136905506980008),(1589,391848905400533017),(1593,1288072927291629590),(1594,10551929466763308425241),(1596,1012654901145611788609271324687),(1597,4624939101508692177580952006156302),(1598,75263602025642968384438417),(1599,136905574080728),(1600,136905506881714),(1601,4169401060405654593583),(1602,1085492866535792785),(1603,238048629874705),(1604,35365286378642323902906374),(1606,15369650290),(1607,1292580927314640918),(1608,1544782504635129870),(1609,3247018815224130297870),(1610,16242032718),(1611,927820692370874383),(1612,355820107844632593),(1613,12618036865013211848726),(1614,9150404794861318774800),(1615,13023946287331674546193),(1616,11807033199946923253807),(1617,569517102317950776764696772622),(1618,34155364493402208028975135),(1619,91278068836016347458822161),(1621,123314123386407213708361757),(1623,1288055334031769617),(1624,133050705985670),(1625,6161428719241707831310),(1629,4169319980765129392145),(1630,193528878342224),(1632,16242098262),(1636,10588940058398791647246),(1638,4464548965584940310583),(1641,1071971074416623758),(1642,206716307021912),(1645,7464674484083645453358037196857361),(1646,86744597003439445391958033),(1647,8781690607368437833870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c4073807302d5 0x32ac2c6857316d6 0x1dec22b845305fe 0x207c07d80f70a7e) (w 0x1acc46d85970f92 0x14942e885d30bae 0xa9c02e850b0a4e 0x1e143d0828312a6)) (q (w 0x1aa462b874d0dd6 0xfc3928b8f03a2 0x17600c8553016a 0x245c30880e90be5) (w 0x12e40f7855b01b2 0x2bcc2d08bed144e 0xa5422284111026 0xe5c4604073971e))) (q (q (w 0x3fc18e83d70d66 0x184c42789631086 0x325416781fd06de 0x158c620879d09ca) (w 0x2e3c0d08b1917da 0x1cc660803f0e4a 0x154c05a869500ba 0x19da05bc6590032)) (q (w 0xdbc1b8879d16f6 0x310407f82cf109e 0x1da42248b190d66 0x6840398cc1016e) (w 0xfc3928b8f0cb2 0x154c02e80b50d2a 0x88440c40b78032 0x1acc28280ff0112)))) (q (q (q (w 0x156422885dd066e 0x152c49c84130ab6 0x1c9462b86590a9e 0x33043158003007e) (w 0x2e3c14a84b51026 0x642a980b50d2a 0x2dc012805d017b 0x642a980b50d2a)) (q (w 0x169463c838280bb 0x1acc1bc8cab10ae 0x166440f85dd08ae 0x175c21c843b087a) (w 0x8a45dc89270b9e 0xc012805d0f3a 0x1d343758785016e 0xfc39286a918ae))) (q (q (w 0x642a980b50d2a 0x17600c85530ef6 0x32ac2f3837708a9 0x175c2cc881f0b4a) (w 0x10041fe82a70b9e 0xdc404c40b78506 0x206411a879d0c56 0x1e840398cc101fe)) (q (w 0x196433b877b016e 0x315c3a686eb0f0a 0xfc39286a9171e 0x642a980b50d2a) (w 0x12d402f40cd80ba 0x28fc1ba835a80bf 0x1e141b3805f0f3a 0x1e7202fc74d0dd6))))) (q (q (q (q (w 0x26465581e7147e 0xa9c13d805f08aa 0x20642cc85cf0c26 0x33041fa80ff1486) (w 0x1bac3c2865900e6 0x1aa45c78c570e9a 0x2d434a803f0e4a 0x154c3bd805d07e2)) (q (w 0xb64024405f8032 0xb1c1b3875f0f3a 0x1154197836906ea 0x54465585e7024a) (w 0x166440f81750b4a 0x5c2e785d7088a 0xfdc20083fd054e 0x1dec02f87a10506))) (q (q (w 0x1d3437587850cb2 0xfc39286a918ae 0x2e3c11b805d07e2 0x12606680190aa6) (w 0x154c3af876910d9 0x1a941ad405f8032 0x2b04161832f075e 0x212c502856106de)) (q (w 0x12d425c8b330f3a 0x1cc66082cf14ae 0x1d3437587850cb2 0x1a5401f8725171e) (w 0x21c02e83f1016a 0x12403c805f0106 0x2a4a039c0190aa6 0x85c26f81f91782)))) (q (q (q (w 0xe4a04cc1e31666 0xc22066c36f09aa 0x3343ce84df1836 0x111444a881f0132) (w 0xa9c00b85d50bae 0xa0c1fb840107fa 0x196462080730f42 0x1c9462b874d0f0a)) (q (w 0x17405a8695007e 0x1f433b82370696 0x2e3c024807900be 0x337a039c0190aa6) (w 0x19dc11b807309c6 0x154c5c7805f00fa 0x1dec02480790032 0x672024c0190aa6))) (q (q (w 0x17e0bf8907020e 0x1e7455b823508b1 0x196452c895b1882 0x2d434a8b8f18ae) (w 0x1741f880190aa6 0x52c01b8cc1192a 0x8441fb87a1052a 0xa8c6608371042a)) (q (w 0x3841d483a50ef6 0x227c33b84a701aa 0x29c04b8611192a 0x4a402f80790142) (w 0x124359844902c2 0x2d434a803f171e 0x1741f880190aa6 0x12603d80b6806f)))))) (q (q (q (q (q (w 0x2e2447881a91881 0x1dbc03c83670f3a 0x212c2ae817f08aa 0x5842ee810b0872) (w 0x1e1411380490d66 0xc354874d0dd6 0xfdc00b8037004a 0xa9c2eb881f0ef6)) (q (w 0x17401f87250506 0x642a980b50d2a 0x5e2024cc570cb2 0x17e0b0810b0302) (w 0x3a44ea800b0c91 0x20ac44588dc80e7 0x25e092856b0c66 0x7a40a583e50635))) (q (q (w 0x11541b380b903ca 0x30f421c884b136e 0x19243f5850d00c2 0x1cc04b82510b7a) (w 0x5c01b8025024a 0x175c40f877b07ee 0xfc3928283054e 0x315c32c805d07e2)) (q (w 0x2e3c0248677008a 0x642a980b50d2a 0x1dc61f845480c3 0x1d7c197843d11aa) (w 0x1e404480eb10ae 0x5d40b983830c22 0x1e140a8816302ca 0x1c94354874d0dd6)))) (q (q (q (w 0x11401b8003007e 0x154c05a8695171e 0x17c35980610032 0x166440f80490cee) (w 0xa9c00b85cf0bae 0xa0c1fb840107fa 0x943bd803f0e4a 0x2d434a805d006e)) (q (w 0x11600c855318ae 0x614074810f18f9 0x3642ee89170c22 0x12e40f7855b01a2) (w 0x204c2d080bd144e 0x196401b8025007e 0x1143d08a59052a 0x154c05a8695171e))) (q (q (w 0x12602e83f10032 0x3a44ea81630545 0x14c45fd8a0480bf 0x18615f82c30882) (w 0x614025884b0bb9 0x9463e81490296 0x22416b4073852a 0x8fc35985df192a)) (q (w 0x212c16385dd065e 0x1c943a686eb0f0a 0x33041f983f50006 0x17c03980eb0ef6) (w 0x940248b5d00c2 0x315c01b80450f42 0x2d434a805d07e2 0x642a98b8f007e))))) (q (q (q (q (w 0x2d1c65840778cb2 0x23840c2832b0702 0x156c2ee84510e0e 0x16ec025855101a2) (w 0x1cc03b82bd0972 0x1245ae806100be 0x9402287a1052a 0x1741f88037007e)) (q (w 0x154c5c780b50d2a 0x5fa00cc6590032 0xde0b080a10232 0x2ec05c803b0305) (w 0x11604a88ea807f 0x9b2024c4dd0409 0x156c02ec4330892 0x18622f805f8a36))) (q (q (w 0x117c0cb81c11889 0x1ce00c87011292 0x6ec039846d0019 0x146c2398b9280ef) (w 0x9cc3d681bb00ee 0x1bc030801916e2 0x1cc00582a103f2 0x645b887ad04e6)) (q (w 0x1840b2892080c3 0x2dc43d6827300e6 0x129436c40618032 0x5440b081650b9a) (w 0x20b4033874080e7 0x2b4c34387310522 0x166430285cf054e 0x19e13c81730b3a)))) (q (q (q (w 0x210c3e4878f0a79 0x1b342e785d307f6 0x1af435b8291054e 0x9e4033867f15a2) (w 0x43408c80610032 0x127c0a88073023e 0x18413c80191242 0x205c1c3406781d6)) (q (w 0x19a039c21303ca 0x284c35f40778542 0x1f6c03e867c812f 0x1e0204cc36f1576) (w 0x25c04c873312a6 0xcf419b803f164a 0x10cc0ac831d065a 0x137c00885230ab6))) (q (q (w 0x146c43786d109ca 0x1cc382821d161a 0x43408c80770c92 0x143cc87ab023e) (w 0x18413582790032 0x11f42b1407380ce 0x285a03bc1f90326 0x221c1ac82ed057a)) (q (w 0x2d84250838703da 0x36c08b846d08be 0x1dc0c985610d02 0xa84030826b03f2) (w 0x1de033801900e6 0xa8403b880f0c91 0x2e4a03bc01900ce 0x14441c44097902e))))))) (q (q (q (q (q (q (w 0x187c3b840998032 0x175c421881f07b2 0x78439940b58b9e 0x2c9405a82a70e62) (w 0x112402e80110de2 0x117c04c88f9072e 0x64c24d806f00be 0x9e403b811d0226)) (q (w 0xa3c14882a101d6 0x640338073012e 0x240c8405f80c2 0x58c1ea851b08e6) (w 0x24740ef832702ca 0x17e030801900be 0x28a2030c9f707b1 0xe8c28e4067888a))) (q (q (w 0x281c1aa40738a5e 0x181c2d185f702ea 0x6203bc3d70c16 0x111c189407380e6) (w 0x26622287f0812f 0x27ea05ac52b0a31 0x113c40d40b78892 0x2f622289168177)) (q (w 0x2582066c4470731 0x138c4a840d5889a 0x39e22488c081b3 0x219a06fc44f01bd) (w 0x117431140ef888e 0x3ee00584a681ef 0x492086c1810df1 0x119c0eb4111858a)))) (q (q (q (w 0x45e11c82448227 0x96208cc07f05f9 0xb04307411d880a 0x4462228110824b) (w 0x1d8a09ec00b159d 0x89c25f41458136 0xbac22f414980f6 0xe9c53b814d87de)) (q (w 0x5cc00b80eb088a 0x56602f8019132a 0x6bc25187e105a9 0xe74067826508ee) (w 0x16c431685ff0b56 0x32ac2ef82bb10ae 0xbec229843d076a 0x14f400d8c88819f))) (q (q (w 0x6e02a8bb71372 0x8dc40c80890005 0x1384539415d8442 0xb3c03e871a82d7) (w 0x6760838af88323 0x176415387bd15a9 0x87459283d90c16 0xa8c1e9801915e2)) (q (w 0x12ea0d0c05f0e16 0x84c19681f1057a 0x2fb405b8b4509ca 0x11cc2ad8b9315e6) (w 0xe5c0d041ad83f2 0x6414c81ad0a3a 0x3ac0bd82a300be 0x6860bf8023005e))))) (q (q (q (q (w 0x6844378bc91689 0x49c15181f90032 0x6860bf805f07a6 0x68406d842b0a39) (w 0x64a0d0c01902fe 0x29c050889f075a 0xa8c0fc80190342 0x3140be41a18892)) (q (w 0x4c41308255077e 0xfec07a8287118e 0x192c30585cb0b26 0x5840d040c59086) (w 0x58455682a282fb 0xf4c02f817d0892 0x2eac3788c6282fb 0x1d5a0d0c3f70cfa))) (q (q (w 0x19c43bc8c9914b6 0x98c1ec81a90342 0x175c2e18843103e 0x7820d6c2a70b9e) (w 0x6c63a0873307ee 0x78411381a107d9 0x11240d687c3193a 0x68665085d7103e)) (q (w 0x210c0d0884d07b1 0x21740d88ca10b9e 0x4e409b83970872 0x39c02e80eb0302) (w 0x2c037817f02f6 0xc32487eb000a 0x5f41e9805f0032 0x58415181f30892)))) (q (q (q (w 0x4041d6898a80bb 0x1740fc819d0326 0x6422481610546 0x28840fe405d82fa) (w 0x406291895280df 0x125c3f1417d8a3a 0xfdc3eb41a18352 0x6e66408018835b)) (q (w 0x9411c818f0f9d 0x117c52d8563164a 0x2d843c98a0315fe 0xd344158764831f) (w 0x26541ee84f102a2 0x17542cc8843112a 0x3fc15488190b9e 0x87404981928377))) (q (q (w 0x11840db8a5103f2 0x8a411a80030cfa 0x17bc3d281bb0442 0xf4c267855d031e) (w 0x117c1d6872b072e 0x1e40b5418f96c2 0x198c11488190eca 0x2cc44f0416b8f26)) (q (w 0xc62f867d02d6 0x1084425878115e6 0x157c21c84250846 0x6428d845f031e) (w 0x3fc3a0879307a6 0x6e4395805d0d9a 0x23ba0b5c05f07e2 0x64438d867d00f2)))))) (q (q (q (q (q (w 0x45c245418f859e 0x20840da818f0f36 0xe5c1e985630852 0x315208bc34b0f26) (w 0xaa415381d5045e 0x168c4ca81530aca 0x1c6c30580830bb2 0x1e943cd82cf07ba)) (q (w 0xe5c08b84df09c6 0x3fc3c886f70ea6 0x30cc2f480130d5e 0x111c4364083875a) (w 0x14440418765022f 0x10b4018835c8107 0x1401d86490296 0xe2c195835c831f))) (q (q (w 0x9e40c7812b0bd2 0x1a6c33e8381106a 0x1c0c1bf807900f6 0x2eac26e87a50452) (w 0x1e4c1e98a5b0ac6 0x1cac3a080830006 0x3a402e86cd00be 0x6e41d183ad088e)) (q (w 0x63e00c816b07e2 0x1e9433e8cdd195d 0x1e4c1b388c50702 0x6ee0de89d28323) (w 0x6fe26d87030f49 0x6fc24981bb038d 0x1c6c16482cf0f36 0x1d043c983970112)))) (q (q (q (w 0x1d920ddc0030e56 0x144404181bb031e 0x1b34395874102d6 0x17c00c83f10372) (w 0xb742f4416b80ba 0x29cc1b182c70656 0x1d9422381911056 0x2f2a0c7c79318e6)) (q (w 0x30cc2f48b571232 0x2bc20c7c18f0006 0x309400140838106 0xaa4153827b0106) (w 0x1e40c786af02a6 0x5442ec85a31486 0xeb41d1893d0c16 0x1bdc3c880ff157a))) (q (q (w 0x1cac3a087a10ea6 0x17402f80190d9a 0x2af2041c16b072e 0x2fc38c418f93ee) (w 0x324a0c8c18f0e4e 0x6460c88715158e 0x175c40f81fd0d7d 0x1adc35d86c90ffa)) (q (w 0xc5a582790322 0x118457f848109c2 0x12bc5b041bb90de 0x77c14a8c20837f) (w 0x6ec0df8b4b16c2 0x21bc0dc845f0782 0x641cb816b0106 0x20e02e83d300be))))) (q (q (q (q (w 0x7c20b5c56116e9 0x88413c84810082 0xa9c2b181bd0d36 0x173c5b08b390552) (w 0x5440cb89950b32 0x1b3421880f717b2 0x1d0402f872b00ba 0x1e4c425852108be)) (q (w 0x6e600c8083102a 0x9415482210525 0x2ce42cc869b0b9e 0x6ee2b08151132a) (w 0x2faa0e0ccc902ed 0x70419481fb1676 0x1e9465d867d02ba 0xa8c18e8337153a))) (q (q (w 0x2d842ac81bb086a 0x17c39580ff0e82 0x158428e805d0d9a 0x205422387650f02) (w 0x212c0dc80190106 0x14742978793058e 0x640418521102a 0x53e0a7843482bb)) (q (w 0x1b342ad81b98376 0x1d0402f872b00ba 0x6404188150a3a 0x1e0433780028377) (w 0x6ec4a6843915e6 0x117c40a87410f4a 0xaf400c80830a42 0x32ca0ddc34b02ba)))) (q (q (q (w 0x285460780890442 0x25345f685570006 0x6e20e0c34b057a 0x6ec57f81c10942) (w 0x1cac07f87410696 0x147402e86cd00be 0x20c290845f102a 0x5760ae82bd0032)) (q (w 0x6e62908a5b08bd 0x20540ae87650032 0x2782041c0190106 0xd4429e8aef169e) (w 0x3ac09d85fb0ca6 0x1040f8814704f2 0x1061a58ab50a6a 0x1c2c1a486530a79))) (q (q (w 0x1ec40208a1d1646 0x14d41e981850482 0x254c09140418006 0x2874591870b105a) (w 0xc52091c53507a6 0x1adc38a873d01fe 0x2fc35f413b92a6 0xf4c1fb89e10e66)) (q (w 0x177c16b415d8a6a 0x2f34393873d0dde 0x7f466a83b5069a 0xf6c1ec845308ae) (w 0x182c30e865317c6 0x88407583490596 0x9e442881f10296 0xf4091815d0276)))))))) (q (q (q (q (q (q (q (w 0x54418e8b610082 0x3dc00180e9032e 0x12040798945085e 0x15842308aff090e) (w 0x105c22f852300be 0xb1c197805d0696 0xf4c28e84730a5e 0x6429080830a6a)) (q (w 0xbb459d8490807b 0x88411a866701b2 0x26ac2ec84950552 0x17c0fe836f0c3a) (w 0xf4c28e85230696 0xf400c852108be 0x13fa020c08307ee 0x135c5b084ab0472))) (q (q (w 0xd1c020872701e7 0xf4163845f0506 0x14bc29088510e16 0x17c00c851d08e6) (w 0x30ba020c0830a6a 0x12540a882c9135a 0xdbc4d5896d109e 0x48e1fb80f30e7a)) (q (w 0x10438a80ff068e 0xf4163845f0a46 0x14bc29088510e16 0x17c00c851d08e6) (w 0x1ad2020c0830a6a 0x17c020813b8c76 0x31ca020c08300ba 0x14f400186530b46)))) (q (q (q (w 0x1ccc07f83f70246 0x12540cd41238e2a 0x222456184910182 0x36403c82ed032e) (w 0x2d840db8237043a 0xfdc4f08c1f0ce2 0x3fc1a5853507a6 0xc61980f312a6)) (q (w 0x135c49640c190ea 0xd9c1b7872701b3 0x304426871d0fb6 0x30629a83d30246) (w 0x1f6c1b380d91799 0x30435b86bf07ee 0x17c163803d0082 0x14bc290845f0a46))) (q (q (w 0x20c1a5851d08e6 0x254a01ec01900ba 0x17435b86bf07ee 0x5f400c40418106) (w 0x22cc24840c18106 0x942ce81c30f92 0xf4c4268b25132a 0x313438a40d98a6a)) (q (w 0x36429e80c10ca6 0x1474291805f0082 0xb8c0a8816b0106 0x53c0b28163032e) (w 0x117c15e834b129a 0x10601e80190a42 0x70c24884b116c1 0xb8c020870b004a))))) (q (q (q (q (w 0x53c0b28163032e 0xf415e894d02d6 0x20c29a834b00be 0x128400c852108be) (w 0x21d438e403d8032 0x2c4c3334041835a 0x176432a889b0442 0x19bc02b87270c3a)) (q (w 0x190c1dd40c18e3a 0x8a43e485a70226 0x63412a81a50446 0x2b0c41d88890b3a) (w 0x11ac06080ff1486 0x22423a82f50082 0x1c5407f81b08083 0x10e429a80410183))) (q (q (w 0x1adc35386be8083 0x10621c804101b3 0x141c0208af30005 0x3ce07f8c9a8083) (w 0x207c02b871d0ef2 0x44e2e785d71086 0x36408982a70181 0x6402084390a6a)) (q (w 0xe5c041805d00be 0xf42108423084a 0x12c24381f08083 0x238c28d85630962) (w 0x1c8c15482210ab6 0x210c38a83d7059e 0x187430980ff0bb2 0x4ec1fb805703c2)))) (q (q (q (w 0x10413c870b10a2 0x14d402e805f0032 0x109421c83970106 0x10601e84210846) (w 0x1cdc2cd89c9031d 0xb1c0cf86c30e42 0xf4c02f84430082 0xe5c041853500ba)) (q (w 0x10600c803d0746 0x192c060c01b1485 0x182c42185a30b96 0x1cb456e83d9127a) (w 0x44e07f80190a0e 0xf742d782cf035d 0x210c2b78199176e 0x63406585bf0b86))) (q (q (w 0x21c15388db0b9e 0x31cc521899500aa 0x1d1c4f480cb81fe 0x141c089818f07ee) (w 0x6401e83970106 0x48e1e9884c8227 0x14d409189f707ad 0x148c1b387da829f)) (q (w 0x17bc26d84d7125a 0x57638a806f0e4e 0x1bc457981910005 0x21340ae871c82d7) (w 0xb3c391853507a6 0x1c8438a82c7029e 0xe5c041805f0226 0x10400c803d0746)))))) (q (q (q (q (q (w 0x1bc43d87268227 0x10a4012871d1042 0xb24167872302d6 0x1844fb8ba107ae) (w 0xe5c1a5805d07a6 0x1c5408982c1007a 0xf4c02f884d00be 0x27820a7c0830a6a)) (q (w 0x68c219848b0f82 0x2edc29d832d02a2 0x172c3258c33132a 0x182c42180030b46) (w 0xf4c38d83dd0112 0xf41cb834b0a6a 0x3fc08982bd0082 0x57604183f7029e))) (q (q (w 0x27843e088751399 0xfdc29a83d30e66 0x2b920b5c2c9092a 0x31cc00186d10196) (w 0x20c432981a30b46 0xab4164816b0a76 0x280c291851102ba 0x20c1e980190a0e)) (q (w 0xaf4020803d072e 0x5760a780ff0226 0x20ec5d1887b0005 0x136c25484910346) (w 0x3fc16482cf0ef2 0x182c2d180ca82d7 0x1ccc0b5874707ba 0xf41cb850702ba)))) (q (q (q (w 0x53c07f81130032 0x1cb2065c08307ee 0x192c521801b031e 0x182c42185a30b96) (w 0x3fc0658abd127a 0x20c00c8507029e 0x1afa00dc03d072e 0x1be35b86c900de)) (q (w 0x2c4c244823d16c1 0x24b426b82c70952 0x115a065c4db0c1a 0x32c33083711442) (w 0xb245c2806f0d7e 0xd2c455884307ae 0x1adc36183a3072e 0x20c02e801b16be))) (q (q (w 0x48a00dc019007a 0x2cd2037c5350506 0x8b41a880fd01f2 0x17642d1865d16ce) (w 0xdc422b861d0c26 0x3274037871d00fa 0x1c7c36987170a6a 0x2d6c01f406f8506)) (q (w 0x137c11d86d50a02 0x1e404480031866 0x1bc439182cf00ee 0xe8c1d683970c1a) (w 0x8a402940778e42 0x1c8c57980030112 0x184c42183d7059e 0x1dc393836f03fa))))) (q (q (q (q (w 0x4ec392806f0e3a 0x641cb804100ba 0x20c00d8283007a 0x31640c9404180be) (w 0x941518c331042 0xeb402085610852 0x17409d872500de 0x14d438587210032)) (q (w 0x20c00d8283007a 0xf4c141884d00be 0x17c041801b0a6a 0x30bc11d84c08083) (w 0xc39e8c3309be 0x290c63981fd00f2 0x210c0a885a30c26 0xfdc55e893d0c16))) (q (q (w 0x2142037c0ff0e66 0x16743028abd07ee 0x3fc037866916ce 0x6c09d80410e2a) (w 0x6401e8397075a 0x20c29a805d00be 0x14e414280ce8037 0x1f242ba86130a7a)) (q (w 0x25c4009859d0b32 0x1a840a886d9132a 0x147421880f70a46 0x1cd43968507072e) (w 0xfdc02f871501fe 0x1cbc2238bd90106 0x2aaa01ec0190036 0x1cf436c88eb1056)))) (q (q (q (w 0x290c494832b00f2 0x5442d186130866 0x2af449e860b1086 0x1cdc00c8bd9007a) (w 0x111c02f871501fe 0xfdc334801b0e5e 0x6e2020c0830e66 0x184c4218abd072e)) (q (w 0xfdc020843900ae 0x1c5404180190e66 0x10600d872f00be 0xb241b188cf0a41) (w 0x2af41ed8079072e 0x184c2d188431486 0x15c1c083f70c3a 0x6421c84410e66))) (q (q (w 0x1c5407f87370106 0x6c397844700be 0xf4399406f8082 0x1394324403d80de) (w 0x1b6403bc2dd06c6 0x290c195838500f2 0x168c41584331556 0x2af449e860b02a2)) (q (w 0x17c38a80ff0e6e 0x111c0378bd90082 0xf400c801b0e5e 0x1f0201ec08315ba) (w 0x8d4001857715e6 0xd9c1c08671195e 0x1e447589e100ee 0x3fc1fb88511486))))))) (q (q (q (q (q (q (w 0x20c29a805f109a 0xcac37189e907a6 0x10c42198aab0746 0x21445ec803d1056) (w 0x17c1fb8019088e 0xf12020c0830a6a 0x2134428804102a2 0xf429a83d300be)) (q (w 0x1ddc3ab808307ee 0x10600d808307ee 0x64030839702f9 0x1654030c0ff0106) (w 0x20c29a805f0e32 0x1be020803d0036 0x54429e87d51329 0xe5c28e84310a46))) (q (q (w 0xf40418019031e 0x1de03784470082 0x194a065caa10a35 0x179c20e8a3f0caa) (w 0x115c199843b06f2 0x1f2406540cf80ae 0x1c8c24b80cf0c2a 0xa2400c850708be)) (q (w 0x1b4c38b853508c6 0xa0c02f87270e3e 0x111c0208a370106 0x2a8a067c03d00de) (w 0x157c1a0898509c2 0x33c4a941138032 0x1b5408985230082 0xf441581510792)))) (q (q (q (w 0x645ec87490106 0x1bc223832500be 0x44c26e8be08227 0x20ac0a883c90daa) (w 0x20c02f83250e92 0x111c5ec803d00e6 0x44e41e801900de 0x15c6558b6b0291)) (q (w 0xc11386550c3a 0x1144758667014a 0x231407786d50026 0xbd441e844709ba) (w 0x3be38f86d30e2e 0x3bc06781011405 0xf4041805f0d3e 0xb1c00c8bd90082))) (q (q (w 0x111c41e80730226 0xa0c030406f80de 0x10401e808300de 0x20c14180768083) (w 0x17c020871d007a 0x1c8c06587268083 0x6427084dd08be 0x108c250406180be)) (q (w 0x1ce020801900df 0x3e40aa85650459 0x5dc0ba866701fa 0x1edc4ee8079148e) (w 0x111c38f86d30e2e 0x168c3e4806100e6 0x15c30e86150bb2 0x213438e869f1096))))) (q (q (q (q (w 0x17c00c87210e32 0x6c041853507a6 0x1860208439007a 0x1d1c2d185cb0181) (w 0x2af449e81e10c16 0x14741cb84250846 0x64283853d0a46 0x18414180ff0082)) (q (w 0xa0c4df8083007a 0x1ce041803d00c2 0x290c03c806f0f6d 0x1ddc42580610032) (w 0x20c223807307ee 0xa0c4f4406f8082 0x1bc2708aa480e7 0x184020801900e6))) (q (q (w 0x1d5a037c083007a 0x184141806f0d4e 0x20c01e80410872 0x232c153403d8036) (w 0x14a4010825508ee 0x17f432283970192 0x215c2ef851d0b56 0xccc1de82ff0a46)) (q (w 0x15c22b853f0a7a 0x141c305861d0ca6 0x1adc35a801b0032 0xf409d86c10d72) (w 0x20c1fb805f00ba 0xf409d86b713ce 0x1afc02f805d0106 0x147200dc05d007a)))) (q (q (q (w 0x1f2429e8523074e 0x6c00b82a70ba6 0x65a010c01900be 0x299446b832901ae) (w 0xfac22f82df150e 0xe9c53b89830f52 0x5c42f83a1088a 0xf600c805f0036)) (q (w 0x65a010c02107e2 0x212c3a480bd0bb6 0xf422f840f0816 0x1c2c22283a714ee) (w 0x17c00d801710be 0x8601085350032 0x1932020c4e5149d 0x564087859d0e16))) (q (q (w 0x121435b86d907de 0x25dc12e80f7017a 0x29dc22f84450ab6 0x1474291803d07e2) (w 0x6400d8017074e 0x8402f85350e2a 0x1d9405f87a48043 0x296c37880030d9a)) (q (w 0x1d042ad8af304ba 0x29dc40a851d08be 0x6c00b8445074e 0x8402ec01900be) (w 0x194c2ec8a088043 0xfc402e853d0fae 0x54422284310872 0x1474291803d0042)))))) (q (q (q (q (q (w 0x17c00d8017074e 0x2054205870b0032 0x11141d3803d128a 0x5c42f802102a2) (w 0x8600c805f0036 0x148201ec84918e5 0x16fa02ec3ab049e 0x17e132826304a6)) (q (w 0x1e92030c13b0d99 0x1be393873d0506 0x1c543438ac70d05 0x1a1c3ec873c80e7) (w 0x1ccc39787390e82 0x1ce03986b680ef 0x20e1a88ac5169d 0x13f205ec6730d1d))) (q (q (w 0x1c7205fc50103d2 0x2243b040bd817a 0x2d9c33840c18d92 0x32e11c863c8193) (w 0x52a067c28311b5 0x139400140d795da 0x202414185c481df 0x44e0b682648203)) (q (w 0x48e39180ff0d89 0xf6439180f50d25 0xdbc397413b8986 0x2c0409141498e7a) (w 0x2e141ec83d7157a 0x125c5e9412387ae 0x53e58e83648297 0x820aac52b1265)))) (q (q (q (w 0xb441ca41598486 0x115c1fa8caa82bb 0x18c4279416b88aa 0x31a20b6c3010606) (w 0x1bc20bec1550c8e 0x2f7c2cf418d888a 0x63e5b3837100fa 0x416082810f0db1)) (q (w 0x23fc10684cb18a1 0x6a42fd85f50af6 0x14c22a419192ca 0x1b620ccc2030f5e) (w 0x66433480910116 0x1bc40a484390e7a 0x1e42248733016e 0x84127831d0696))) (q (q (w 0x21743a041998032 0x114c02b83f10337 0x2b0c2cc82790c26 0x283436c41a59486) (w 0x26422283a700d2 0x6c651e8020835f 0x2af41f883f70335 0x2b0c2ce82790c0a)) (q (w 0x1e405186b71486 0xfdc64883d88147 0x1cc435b80ff0e82 0xa7c2f786ce8337) (w 0x17bc39e41b99052 0x2dc18e832d1576 0x6e43a0819b07ee 0x90c03c80a30e5e))))) (q (q (q (q (w 0x6bc398824b0e2a 0x14541cb824f0db2 0x200a051c7330042 0x28e0d880a300d2) (w 0x1c6c2ce899715bd 0x111c35b80ff1486 0x90c03c80a3016e 0x1cc4010824b0e2a)) (q (w 0x28e034806511fa 0x1ce20cdc1a50d6d 0x1e449f81910332 0x22c001866910ca) (w 0x10e4399819b15b2 0x23f438a87310146 0x84121824b0a2e 0x1a400580790e76))) (q (q (w 0x2ed2032c39700ca 0x14ac60540a3888a 0x274c58488048337 0x223410e80210032) (w 0x6c60be8740835f 0x111c008c0110031 0x10e441e41b98696 0x70601485668377)) (q (w 0x29720e1c3a70031 0x231405f41c589ba 0x2fe0cf84dd1376 0x71e00c824b0041) (w 0x27c20e5c2290bc1 0x29a20e8c005013e 0x156c52241d382c2 0x7561d384450862)))) (q (q (q (w 0x1c7434787e30f01 0x8ac430876e83af 0x79e2b4857c83cb 0x7a616783f707b5) (w 0x10c418e84391365 0x32f421741ed886e 0x1ba42cc831d0c26 0x7b60f6815102ea)) (q (w 0xd0a0f7c28704c5 0x22a422b41f187f6 0x1664302861307b6 0x118452241f38b3a) (w 0x7fe53b801883f7 0x816333807d0e31 0x81e33e807d0ec9 0x1e02107c07b1585))) (q (q (w 0x75a108c67d18c6 0x2aa43bc877d092e 0x3d439341d78f02 0x1ec34e42138d2e) (w 0x1c74554867101fe 0x2ad426e8362842b 0x111c532422f80f2 0x8e629080188467)) (q (w 0x263211dc39708b6 0x57c42c423d8486 0x58c482801882bf 0x257462380a50bd2) (w 0x23f43ba423f96ae 0x1e9465d824181fe 0x1a4065867d0e82 0x1d9410f8219011a))))))))) (q (q (q (q (q (q (q (q (w 0x51436682a3047e 0x866490872b0f26 0x904122c84916cd 0x1b3415182430eca) (w 0x68c3958793028a 0x223433e821b00d2 0x248400281cd03ba 0x10aa0e6c23f0432)) (q (w 0x11842b08a450832 0x11c1f880d68433 0x19f4427869b011a 0x1e0465d836f1302) (w 0x186c4ea874116ae 0x4ac07f82cf125e 0x1e4c0b782190eea 0x241411f879b0eca))) (q (q (w 0x14490872b0546 0x137c3d284610ac2 0x19744de4047839a 0xaa432b85cf098a) (w 0x19f45778741046a 0x1dd454f81810f02 0x7543d2879b0eca 0x118426f8921047e)) (q (w 0x1b3443488590f42 0x11e0e68561008e 0x2b6c04987b90f49 0x2d5a06bc221042e) (w 0x29a43ba41b5836a 0xa440c80ff039b 0x6d410b80d700f2 0x35e490872b0f26)))) (q (q (q (w 0x5dc52180eb0399 0x173c5858599040e 0x35c11082a916ae 0x1cac366823f0f26) (w 0x236a06bc7411242 0x5fc0ce80eb0e16 0x1d0405088e50ac2 0x201406b8b570e56)) (q (w 0x24841518243008e 0x28451c40478032 0x6d614e802081af 0x112444f80e10fd9) (w 0x17a405380d7036a 0x6204dc09b0142 0x1c01080d7900a 0x2342f440078016))) (q (q (w 0x1a44db40e18126 0x6405183a70156 0x26c00380e1088a 0x115428b81348157) (w 0x17dc309838f1716 0x167c2cc879b0346 0x3fc521818f048a 0x84121824b0e56)) (q (w 0x1e041b8877500f2 0xa7c01041358eca 0x19f43668135031f 0x2fb465d87a4826b) (w 0x84125872b01fe 0x1dd400c81350eca 0x38433e87410156 0x26e04d86cd000e))))) (q (q (q (q (w 0x27c05280070bd1 0x8dc569409b8136 0x1f40018669035e 0x1c540d28079158e) (w 0x1adc01082430496 0x32aa04fc72f0e6e 0x21c0b88b6b0596 0x54c0ae8b6a810f)) (q (w 0xfc41fb81b08157 0x321457b863c81c3 0x1cf4334836715be 0x7f44ab84571082) (w 0x166430286130156 0x1cdc39686d70b3a 0x2ae223872f0e62 0x2ac4ca80871485))) (q (q (w 0x32ac42b85fd01c2 0x92c38a80ff0596 0x27c21d843d0042 0x158428384470e5e) (w 0x1cb436b86a10d6e 0x1ccc22287310e6a 0x227425787f8810f 0x14ac038883d02fa)) (q (w 0x27e22384450ac2 0x1cc24882c90549 0x9450e829703be 0x112400b85610006) (w 0x152c13c83f1088e 0x302462e838680e7 0x152c0398b61036e 0x92c12184450ac2)))) (q (q (q (w 0x8404f851308da 0x1ce04f81bf088e 0x31fa055c16702ad 0x8404f851300e6) (w 0x22b40f18bd480e7 0xaa413c82211696 0x48c30585d9054e 0x227414e83f1010e)) (q (w 0x1c41cb883d02fa 0x5c2b0852b016a 0x111c22484450496 0x84039845f010f) (w 0x158411b8b0680e7 0x38659386cc813f 0x6209ac5190031 0x145c00c41538a3a))) (q (q (w 0x576295801882af 0x620b3c3a30031 0x92c00c41718a2a 0x6c61278018834b) (w 0x620dfc8fd0031 0x269400c41cd9292 0x81e48e801883c7 0x6210bca1b0031)) (q (w 0x27d400c42198f52 0x8fe38680188437 0x62120c9dd0031 0x147c00c42499286) (w 0x93655580188497 0x62094c5070251 0x21bc00c424f93be 0x9564c1801884a3)))))) (q (q (q (q (q (w 0x6212bca450031 0x24ac00c42598c36 0x9ae5a5801884d3 0x62035c06b0031) (w 0x2ec400c426d8906 0x9c6534801884df 0x62139cb6d0031 0x217400c4275975e)) (q (w 0xa165ec801884fb 0x62146c8ad0031 0x26400c413d827a 0xa3e54380188133) (w 0x62149cbf70031 0x248400c429598c2 0x2d605a80188533 0x6214dc8770031))) (q (q (w 0x2a400c42a19052 0x1c603880188153 0x62151c3270031 0x217c00c42a58a0e) (w 0xb2e2968018858b 0x620aac1550031 0x2fc00c405d80ba 0x66e0cd8018817f)) (q (w 0x620e9c1d30031 0x5f400c406580ca 0x7560ea801882fb 0x62051c0a30031) (w 0x21c00c41fb83f6 0x660398018810f 0x2bea039cc9d0cd1 0x227a168c44d02c2)))) (q (q (q (w 0x1c1cd82d78386 0xb460b082d1089a 0x5140fdc55b03f5 0x4a40e1825d191a) (w 0x4a60b082d10eba 0x13c2006c2370019 0x51636486bf0fd2 0x2642168c36f12c5)) (q (w 0xe0433342bd857a 0x18743378c870e32 0x9bc42684570e2a 0xd9c39084411096) (w 0x321c38a426f8872 0xb66390860d0cce 0x187416c826f0e4d 0x10e41b3844108aa))) (q (q (w 0x212c188829a84df 0x1c7439087b504de 0x31d41fc87de84df 0x70c19b894c85b3) (w 0x1c2c15342df8132 0x11141f342e38e2a 0xac014820685cb 0x20942638554840f)) (q (w 0x5c0c887390332 0x1ec403c80a30e76 0xdcc56c86fd09d2 0x1c5443280910cd2) (w 0x1940734091840e 0x24604886d900d2 0x1c9c3338c850171 0x646390836f06e2))))) (q (q (q (q (w 0x13742ce8a2f0e4d 0x1c8c2b1894d02e6 0xaf420f8275091e 0x3ac29180b50e56) (w 0x95c10c824907e2 0xbc12e86b502a2 0x10c40b2824f021e 0x6660e1844507de)) (q (w 0x110c30e8a351205 0x9541f8871d08a6 0x5940b0824f0d6a 0x10e439081c3088a) (w 0x258a0eac1d502a2 0x1c6438e833d0322 0xfc412487f3058e 0x95417082e7004e))) (q (q (w 0x594164824f0146 0x2642188199063a 0x111439081ff03aa 0x298444c40278386) (w 0x6462188151129a 0x9c0e184450299 0x271c0fe8726829b 0x22641a282bd0e32)) (q (w 0x25b41b3845f0322 0x5cc2cc871d0c26 0x3ac087811b0d6a 0x28c12a83f1029a) (w 0x70c2188151004e 0xa1436a411b888a 0x264218806d0236 0x1bea04cc1c3088a)))) (q (q (q (w 0x117c57987151772 0x7f430e85d9004e 0x11141f887190e3a 0x102c171411b8e4e) (w 0x18742ec83390812 0xfc4390871d08a6 0x1bea0a6c0990872 0x24043338b411456)) (q (w 0x65c41381750146 0x6fc12089b702a2 0x2bfc5a286b5029a 0x70c22287190236) (w 0x114c30e85a3004e 0x26421c83f10e3a 0x3ac08a835e8237 0x109c1958271032e))) (q (q (w 0x114c30e85a3004e 0x10e41f887210e3a 0x28c03c811b0132 0x65c0ad86b4822b) (w 0x6fc0a8895f02ea 0x8c403c80a3022a 0x168c3da8027088a 0x1c8438e84530c3a)) (q (w 0x46c04c843907e2 0x456013811b119e 0x9c3908a2308bd 0x9e08a82190132) (w 0x21aa04cc44910c5 0x1b0c3ad800302c2 0x26e426180eb0352 0x172c421826104be))))))) (q (q (q (q (q (q (w 0x125c29f86530c96 0x2b4c3c9859b1392 0x456390819f10aa 0x5e456880ff03c1) (w 0xa7c1f884230286 0x21c0f18297027e 0x2e9c08a826b0536 0x1e2c3bb847108de)) (q (w 0x95c42a80210486 0x1c846468397033e 0x11b423982a504d2 0x10e46418002810f) (w 0x78c00c83f115e6 0x2b4c238846f0536 0x21c3c58777033e 0x1ddc0dd8ccc810f))) (q (q (w 0x2b4c3c9872110aa 0x11cc12b808704d2 0x1bc2043c19f08da 0x2eb42448033170e) (w 0x11bc160846d09b6 0x3fc0bc86c2822b 0x44c14d813f0286 0xb3c3c98a890d22)) (q (w 0x21543ad8ccd18d6 0x158c0d4825709ba 0x2fb414f87210006 0x1ddc569846f04d2) (w 0x90c0cf8115174e 0x10e46468397058a 0xa94236883d00e2 0xe4a038c473010e)))) (q (q (q (w 0xdf44c940878872 0x2745388910822b 0x14fa08dc0db0052 0xe041ae413f908a) (w 0x2c820a1c071011e 0x2062017c02f053a 0x53646d86b51276 0x1c5435b820f0cd1)) (q (w 0x6140688279029a 0x1ec4010824301d6 0x1fd4010802f0006 0x2bc00b8167118a) (w 0xc422381c10046 0x6e406d812b0052 0x59c1c0402380e2 0x4ac0e08023005f))) (q (q (w 0x1c422381b901b6 0x840b88a028047 0xd74211832501a3 0xa4018802f09ba) (w 0x6e401180db0256 0x8ac621402f80e2 0x1c9433b87950352 0x56e0b88020829b)) (q (w 0x64626e842301a1 0x18741fb8bab0dc1 0x1094137845503c2 0x840b88a030872) (w 0xd9c18783110536 0x111c163819106ba 0x1ec42708017042a 0x59c26e84e50006))))) (q (q (q (q (w 0x56c2af419180e2 0xc941ae8341067e 0x5343ce415b8322 0x16dc0408144829b) (w 0x90c13285c7112a 0x1b1417c81a90042 0xbc0ad86b50d8e 0x139427084dd0006)) (q (w 0xa401880eb0046 0x70c0dc80db0256 0x19ac33a805e8047 0xc49d807b010a) (w 0x702014c04f03a2 0xbe03884dd118a 0x108c192816701a2 0x6e422780db024e))) (q (q (w 0x82027c1c30046 0x13c083832b14e2 0x7840eb404f8046 0x1ed41888549164a) (w 0xc4083835d144a 0x70c1498171002e 0x113c21980eb0c92 0x139400184dd0046)) (q (w 0x6e40278a7309c2 0x1b8430e403180e2 0x21341fb8bab0422 0x5c219843903c2) (w 0x1df4069873280bf 0x17c38e8aa910a2 0x90c0b887b10a9a 0x2a9c0c08139026e)))) (q (q (q (w 0x5ec06d80eb024e 0xc26e8023089e 0x13c53984e109ca 0x1c401880050372) (w 0xc6011811b0386 0xb241f283dd002d 0x8a027c39701d6 0x2c12011c03102c2)) (q (w 0xb1a018c0710812 0x1c4205405f80e2 0x206038884a80f7 0x22068c0710fdd) (w 0x1c4204400980e2 0x46e0388a0481b7 0x1ed2093c0710435 0x1c411f414580e2))) (q (q (w 0x6460388a2482b7 0x18f20ccc07114e5 0x1c4126419f80e2 0x70603888d68377) (w 0x297a0eac07114c9 0x1c4462420780e2 0x8660388aca841f 0x9c210dc07104b1)) (q (w 0x1c45c9423180e2 0x906038865a847f 0x3212024c0710091 0x1c4147424980e2) (w 0x966038860c849b 0x2c1a134c07118f5 0x1c45ce427180e2 0x32e03880ca84eb)))))) (q (q (q (q (q (w 0x74a0cdc0710335 0x1c40d741d380e2 0x27e038809e835f 0x32119c0710465) (w 0x3d40f7400d80e2 0x7be121825080e3 0x26e2142c5230269 0x5a403a428f90a2)) (q (w 0x16242bc80b102ea 0x1d42dc8ca680eb 0x134c26885e70b0a 0x5b41dc84f108d2) (w 0x79c00a41698456 0x2cc0c4801f018e 0x2204105817702ea 0x19042bd85a30b16))) (q (q (w 0x8ac494845502d2 0x31e26384f0803f 0x185c2bd889519b5 0x7e115801f0c3a) (w 0x1442dc85890161 0x8ac0fb880d0762 0x1d42bf803880a3 0x13cc10081db025e)) (q (w 0x5dc494845509e2 0x207c31b80b10166 0x16e43e985890af2 0x15fc03a40398456) (w 0x24a422a812f002a 0x562bc881f02ee 0x2ca03ac63f018d 0x7d403a8589002a)))) (q (q (q (w 0xad401c820b0762 0x8ac00f82b70002 0x1d12000c07900a2 0x6e438b82310e36) (w 0x2ecc07581510e86 0x15e42fc817702ea 0xac415782ad0b72 0x251403d824c802b)) (q (w 0x1a2422284190222 0x6a433987450e96 0x840d287170e36 0xac4156818f0e5a) (w 0x2f8a00ac0150416 0x2e1a00fc74501fe 0x2bdc10e802d060e 0x32c10c81b710f6))) (q (q (w 0xb65f684db0042 0x1c2c50e8089129d 0x6422480250d72 0x8412186f1088a) (w 0x96c3a1802d0006 0xfdc3a3402d94b6 0x125402c866a8073 0xd3c23c807d06ce)) (q (w 0x181c2fb862506aa 0xabc15680ff17c6 0xb43a587450566 0x945008be280a3) (w 0x1cb202cc0d50302 0x19ac02c86890502 0x2ecc03c807f0d72 0x18242fc82af06aa))))) (q (q (q (q (w 0x1bfc0d4847f0c4e 0xb43a582ad0566 0x1445a286b880b3 0x22028c4df12ee) (w 0x35c06580a51796 0x96c0e884df0042 0x2601680510e86 0x9ac3a982830e59)) (q (w 0x92c26b805f096e 0x1643a18447017e 0x90c12f819f04f2 0x11fc31485cb0042) (w 0x117c00486ff0352 0xacc156802d0e96 0xb64cd87528013 0x19743d98a5d0e85))) (q (q (w 0xab43a382a90b9e 0x8a4004874f055e 0x14639680090e9e 0x16615982ad1191) (w 0x1ff2028c0510dfd 0xab44cd86290bb2 0xa0c004874f0566 0x57448f825e80eb)) (q (w 0x84263824309de 0x15ec2e586370ff6 0x1d431486210ea6 0x1d3c11481a900b2) (w 0x1a2202cc74d0012 0x19ac075818111b2 0x1e403f817f02f6 0x1d1a03ac0090e9e)))) (q (q (q (w 0x18dc10484c703b2 0xd542fd865d0af6 0xabc156816100ea 0x1d6004874f0452) (w 0x1d435c80890029 0x1d3c11480210486 0x13843a1874d0012 0x1cb42b080590e96)) (q (w 0xf5a00ac0510dfe 0x1d1415882ad0072 0x10602080148073 0x181c31280b50059) (w 0x3ac011845f0c02 0x1d2c15982ad10d6 0x1043a280090e9e 0x21f401c402d802a))) (q (q (w 0xb201cc7531336 0x21b400a402d82c2 0x18944cd87530032 0xb435c801f0c0e) (w 0x1d2c15982ad0082 0x95a00fc0090e9e 0x1d4c016c45f02ba 0x1ecc2fa88ff1336)) (q (w 0xacc15782ad0e8e 0x1d0c004874f0e96 0xdbc4d84041803e 0xab421c87470f66) (w 0x641504051855e 0xab402880390042 0x1d2c004874f0566 0x7e020801f0e86)))))))) (q (q (q (q (w 0xa0c1538a110f65 0xabc156872d0e8e 0x1d0c3a980090e9e 0x642b1400994b6) (w 0x5400f84e30012 0x240e387168013 0x56220811a8013 0x9aa00fc1610e11)) (q (w 0x98201cc28d17fe 0x702020c57502b2 0x374175819500da 0x70c118893507de) (w 0x1df2028c4450042 0x114a02cc43900ae 0x1df2036c77d0ee6 0x1c203ac36708aa))) (q (q (w 0x2445840718352 0x296004856e80fb 0xaea058c009087d 0x242f340b38012) (w 0x31e00485a8817f 0x6aa06ac0090ac9 0x245b540dd8012 0x4be0048c148223)) (q (w 0x4720b4c0090b7d 0x2408c411d8012 0x26004816a8233 0x54a0b5c5b30461) (w 0x54e291861d0572 0x1c9c22988bf1441 0x47c08784390062 0x11141188431128a)))) (q (q (q (w 0x9541f880070386 0x47c13b403182de 0x8dc007411f834a 0xcf4060803f0006) (w 0xb7c0e0867904d2 0x1d8416489570886 0x43c03d888507de 0x54459c8697024a)) (q (w 0x1df439e816f0062 0x1c9c12a83f10146 0x11140e18901023e 0x3c00f86c8801f) (w 0xa6a007c4450146 0x1a5c38987a501b6 0x25143be873d0216 0x10c421c816b04da))) (q (q (w 0x3c2d984450386 0x340fd813c803f 0xb9416483910006 0x4844da807b0cf2) (w 0xa643b0801f0d92 0x1ac18e832b0872 0x10dc218894501d6 0x3c2d9816b0bca)) (w 0x1c0e184450efa 0x1b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,354085007338062996816653443089),(1,1425454),(3,147),(4,123323420558933362234490909),(6,16107888752),(8,14899667022),(10,1121528262906446024),(11,14362787926),(12,2040031),(13,1458263),(14,827042477460455760500823244872),(16,178),(17,14161666199),(18,14966702233),(19,14429896758),(20,421988354485751952682584368252063246893071),(22,16711991511),(23,8892330559207405445255),(27,999899734335545479),(28,1121513967308841112),(30,23878314304442856693293078),(32,231450956193814),(34,8892330556458223673479),(35,9150620984692910014584),(36,8892330559207405863110),(38,136901480046743),(39,1540347084393595031),(40,15503909014),(41,106691651544554202632413198),(43,1585333595798208599),(44,12987588813306249216087),(46,15168364691),(47,14228750536),(48,1116992773749678110),(50,116008074436672),(51,9150553451042148909206),(54,12987588809460038893660),(55,1117024661197946937),(56,93696215596118192817561625),(57,1116992772810154000),(58,1585399024256417884),(59,74962256289203563610505272),(62,264949393471234821048244518918),(64,1810632),(65,100952906644960378473758734),(67,1585388572453380175),(72,716152614698229824),(75,132505043869835),(76,10671538318),(77,136351187067000),(79,1004400035427917966),(82,1823976541990764550),(84,69823620475981601290240174),(85,34457817331762641699512330),(86,136901547188390),(87,963870386419859607),(88,3689767695691845009436),(89,1805998431794724936),(90,16711958738),(91,14765605023),(93,932341340871843994),(94,55011733035045336729772046),(95,1837523629186318408),(97,86448526675474818955157523),(98,12655011432797665943577),(99,1769969634775760968),(100,10552186181290064863254),(101,132503165083823),(102,113810125013131),(103,544971292731129878),(104,74962256325246109491986630),(105,34154552733074675485499430),(106,1751918947952836614),(107,12013617286),(108,5829716113430503948318),(110,255045873156951779398740230154),(111,932332544376094855),(112,9150296712870456139806),(115,14094516383),(118,113643491678320666228826199),(119,16040714286),(121,103366957998188231465033759),(123,122060556353675),(125,122059616346259),(128,544971292731129894),(130,968358042658750528),(134,999895335215243409),(136,15089589791726120427526),(137,26297162157928486757777430),(138,13577312604388260847633),(139,1695919),(140,6510901100099409209559073666826257),(141,1121528263376208072),(142,2454453846526653377813211638865942),(145,846820507706706249576388157522),(147,16711885015),(148,14429839519),(151,14942074387581001416719),(154,16376414418),(157,846820506821127387566534443087),(159,1544801199621603384),(160,34155733486838174628380719),(161,7822351843439678726283),(162,14832836817),(164,1080977166776803392),(165,299615645461887276137289482254),(166,594280738806873792583014014998),(167,7626800098753644282063944331755574),(169,13024347136285880016918),(170,16711876777),(171,15235440819),(172,51),(173,136905372623048),(174,2040053),(175,999895335282401419),(179,1745107),(180,4206091864025759563782),(184,16443400371),(190,2040024),(198,16175128791),(200,999914029798981786),(201,94018043199622),(203,124804368777350),(204,1071970524324905102),(205,1121517817613091000),(206,8191142586083341181063),(207,1466536),(208,36574175471421784959868953),(210,1499315),(214,4464634536726975143992),(215,1071953480082661518),(216,1466515),(218,171),(220,1695927),(221,122059482529946),(223,14430060698),(224,122059885199560),(225,1761491),(226,1974479),(227,183),(228,1035927981531660455),(229,34155991763778153507987503),(230,15168323767),(231,4169401058206027358255),(233,14429708438),(234,122059885183130),(235,614090803521047506708350033967),(236,111225344855148633803726895),(240,67102836166825372690341910),(241,16712040668),(242,34155733486820580630077454),(244,103367622153040725921095702),(246,67103131058016026829774862),(247,16711958579),(248,12618117929805699014681),(249,5821640882809749832906627359629334),(254,1585329197751664719),(255,15168364722),(258,7600878292668978028559),(259,1040448076048294042),(263,132505379938511),(264,106394622792091010771681367),(265,8855256894083166822423),(266,39881505278419084474163074529543708703),(267,15168364757),(269,122059213717643),(274,122105197422654854925770786),(278,117277610963816738915106833),(279,596754201993279238681049554959),(280,14429667478),(281,115462614089882),(284,15168323762),(285,11946188883),(286,1950157048633409558),(287,1401000),(288,74962293218733706215817416),(290,23878314304437908421132305),(291,16174997711),(292,132503165083793),(293,15168422101),(295,1017913580605980726),(296,16711958706),(299,16376414423),(300,132505379938449),(302,14765670559),(307,36574286196931570010882095),(311,995410428828237871),(312,130853629132942),(313,16375988371),(314,16711958696),(318,16711876792),(322,15168323701),(327,767597784472799113673240363039),(329,95667847512198),(330,1121528264047075497),(332,12282314906),(333,16712007896),(337,12282183830),(338,115),(357,136904366006482),(360,4169401058206027432006),(361,995414829023428760),(362,12027736546106405347334),(363,999917328601923722),(364,29319661219454987001913369),(365,1040450824827379878),(379,235860076011608),(401,11437274089914821189654),(425,15237447501882203758617),(430,936862535504150670),(452,16443392159),(453,569517102945257196904988704902),(454,14965915678),(457,1585329197751697487),(483,131955220938833),(486,1020135438933372122259253633049),(496,12618009843414642122777),(515,113647623771502378138214455),(524,118211661447347),(559,1884387),(582,1585320400987488281),(606,11142342363015744405542),(629,86744892178375571109584952),(637,1071953480082710663),(673,9003096597541013831886),(697,15089887040847405711394),(698,3449143),(699,4169432579004432842800),(700,3514655),(704,65289410679054060817121415),(707,2398328957002448101393),(711,3449113),(712,3514649),(716,3383583),(721,3547423),(726,1663117),(736,1860035030454681622),(737,3383607),(738,20871389240),(741,3547447),(742,711649014735487006),(748,3547457),(756,1116972981198831736),(759,134156593627341),(763,3481935),(764,3514703),(770,3449175),(772,3514711),(780,4169432588351825109009),(804,97868213076106),(810,29058670640),(811,508966136890007600),(814,3383631),(818,136905372188702),(826,8486322008206566809616),(838,4464404830053416173606),(876,80273610948672),(877,11843201539279130247199),(882,1121530463137374361),(886,2914918868503522131982),(888,16175128798),(901,136351656902713),(905,544988887400325145),(984,131951059410991),(992,1117019159009239136),(995,2398328957551734112270),(996,3449209),(997,36574175471422335386845231),(1000,23689961520),(1001,3383599),(1007,157786428866640),(1008,34155733468823774910734358),(1010,36573843430029008950460454),(1014,11946770591),(1022,1441214007528063023),(1030,1771099123350428139534),(1039,3514721),(1041,1117005969499996217),(1045,13893214362),(1048,36574286156372784414244886),(1049,1445722008624758840),(1052,1544765462205054998),(1055,2810143),(1057,3383639),(1059,2547999),(1062,1117010367546597430),(1063,3579064714900986707990),(1064,136351656443961),(1069,999886538719518865),(1076,999895335215218827),(1077,932341340804694166),(1080,292760367212576782),(1081,1508772402132869200),(1085,1085494517078286505),(1087,3247018808625449869326),(1090,968389382498336903),(1092,2398328957551734079502),(1095,1771099121151404851214),(1098,3481969),(1100,8523395675534191083655),(1103,999914579822854282),(1105,1035929631336022183),(1117,136346555850807),(1123,13872496542762075086873),(1128,7464540800160039567491540285898769),(1132,34154552728568326877552662),(1133,292764765796057110),(1137,12215189558),(1147,31133086873890275574669337),(1151,3449191),(1161,9187577558973267247304),(1171,436899747295928368),(1172,1585329197751664657),(1179,2398328961401300058134),(1182,3247018815222519644182),(1184,87971601793166),(1191,2066283061724846407694),(1193,544999332492353592),(1201,3579064711052628934726),(1203,3209985700644520189978),(1204,2066283061724846440470),(1205,3247018815222519611406),(1206,3579064711049407315990),(1211,1949911),(1213,968387730009702535),(1219,6715326495144419672203),(1226,1288077325875011610),(1228,34155364430346315150647310),(1232,616567892931446430686386995406),(1244,11437373169657520209951),(1246,100949475365906288218857546),(1250,222109201236019),(1256,594273485251992125911155195951),(1258,14228545685),(1259,1080995317645164591),(1271,12618009843415447429145),(1275,23018872888),(1276,999886538719502471),(1278,10551893424772149927961),(1279,710650429112027053534472577049),(1281,134156526518476),(1294,963870386419859479),(1302,3579064711052628934670),(1305,1071983720075436198),(1309,569517707961641409315949715604),(1313,1288077325875011598),(1315,7637771781922016583734),(1317,4169450606599229603919),(1318,1585333595798167632),(1325,1892559),(1336,98416425255046),(1340,100949106403997718168330257),(1344,1049465171377447046),(1352,1071983720074961031),(1355,783711007356829830),(1359,963870386017198219),(1364,1035927976296177703),(1367,1035947225669755014),(1370,927828394320977935),(1374,12617969311018801094687),(1387,824256600088977543),(1391,1035945575864393792),(1396,614090803816416128954730102918),(1401,15503966383),(1407,16175194339),(1410,549710667370013839713662861458),(1413,788223404620783751),(1418,65289816399337291370348680),(1419,616567892525618061064776859854),(1421,1085495067505451184),(1422,9150548930945954291766),(1423,1117024664621293736),(1425,136349643120727),(1426,136353804386393),(1429,8892398118700247040206),(1438,8855364996965891448886),(1440,7600878300365559554063),(1441,119311374590104),(1452,1022439174761242778),(1456,1859752),(1459,1288072926217814033),(1463,819738700904136727),(1470,122056126210131),(1474,8486430102296889712670),(1483,8486430115490425069607),(1485,2066283055127776673814),(1489,1376352),(1493,9150620988537844391975),(1500,175929444278319),(1501,226506979156015),(1506,2398328957001978265617),(1507,122601989398551),(1517,8523395675534191108231),(1526,16175055023),(1527,792729753094307879),(1532,100617327558790),(1534,8486466127797655748697),(1542,87421510402190),(1544,1801504180029521972),(1547,8855473083357954695207),(1548,1771099123350428106766),(1551,34155069282441684479819793),(1556,175929981149239),(1560,122607760752670),(1561,11946811531),(1564,55012581810496695578968118),(1575,62871559003796005113151628),(1576,108202661326189092844003375),(1577,31132754692872166214721561),(1586,4169450602749730758703),(1589,391848905400533017),(1593,1288072927291629590),(1594,10551929466763308425241),(1601,4169401060405654593583),(1607,1292580927314640918),(1611,927820692370874383),(1614,9150404794861318774800),(1615,13023946287331674546193),(1616,11807033199946923253807),(1617,569517102317950776764696772622),(1618,34155364493402208028975135),(1641,1071971074416623758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3e019802b06b9 0x23da00fc34b0105 0x111416b402b87f2 0x3fc64789948063) (w 0x18406c86cc8067 0x75c59181e0807f 0xc3414d8b15143a 0x10dc1e18aaf1502)) (q (w 0xd72035c0170866 0x1afa03dcaaf028a 0x1522041c003042a 0x8441ae89130616) (w 0x28e22a805706ce 0x21341fb80ff0d99 0x2a041eb83dd0a92 0x1b12060c0170592))) (q (q (w 0x366364866111a2 0x3fc4ca80291485 0x9bc188854901b2 0x2254060835d0322) (w 0x185c2d185cb1086 0x5c4051861d0c26 0x5c03d80830036 0xc00282a50386)) (q (w 0x10e41cb84dd022e 0x6e40cc84e10866 0x111c21b8023019a 0x98438a40298656) (w 0x182c2ec85cb054e 0x320c39340a387ba 0x3fc38a871d109a 0xe2c13c803f0146)))) (q (q (q (w 0x5c1cb824313aa 0x5c0c1801b0592 0x10e421b816700d6 0xa6c21981bf05e2) (w 0x1ec06681431502 0x10cc270802302ce 0x25c0df8199086e 0x2c00284470052)) (q (w 0x45c00181b90656 0xfe19581be8053 0x1c9c392837d0001 0x25ac35f40018cce) (w 0x2c5450e8b2303c2 0x2a04557830d0536 0x4ac00b8079040e 0xa404e81b9000a))) (q (q (w 0xf0c1cb803f0016 0xcac2198081086e 0x6a40f2400b888e 0x1ad436486610d8a) (w 0x305c44a811480d7 0x167c26380650cea 0x290c0a68c19111e 0x43d8807901fe)) (q (w 0x124054808300d6 0x45c00181850016 0xa404e808f00f2 0x10e401f81b9002e) (w 0x111c21b84330786 0x10c2000c1650656 0x2df4229400b8386 0x175c421881f07b2))))) (q (q (q (q (w 0xdbc0f640298b9e 0x1261fb87de807f 0x25a2032c8330555 0x27fa035c28701e2) (w 0x43c442407b86ce 0x25e0758050811f 0x27622981530359 0xc1419980b31821)) (q (w 0x231c29f80e501c6 0x4c4099845708a6 0x170c2c8881f0c96 0xa9412182610b92) (w 0x28e20282870042 0x115c30e85d91851 0x111400c8b248153 0x994121823a8167))) (q (q (w 0xb62060c1a918a2 0x185203dcc7500f6 0xe5c1a940cd8082 0x276229809d0c26) (w 0x210c06cc3670799 0xb3c2b081e9109e 0x38e43d88e281b7 0x81203dc56100f5)) (q (w 0xb2443f8079035e 0x1ec00180cb01c6 0x1c5438c80170ac2 0x27c0d7407b888a) (w 0x32e0018079013f 0x307c08e81770cce 0x38e38f856109d6 0x1c9c06d807b0e45)))) (q (q (q (w 0x8438a870b01c6 0x2cc3958c310e32 0x28742238017054a 0x1ee0e384450892) (w 0x841218c6b0e81 0xefc05540db802e 0x192c09889ef118e 0x17242e185910c12)) (q (w 0x1ac4a7826100aa 0xa1c04e80210486 0x5c15280b301b6 0x71c2228449143a) (w 0x171435b406b80f6 0xa1c010824304c2 0x287403d806b0d9a 0x1ae0e384450892))) (q (q (w 0x32a03dc2870081 0x16740648a4318e6 0x111c3ab856100f6 0x1c743c084490d7e) (w 0x5c2248a1d00d6 0x236a035c445038e 0x694342870b143a 0x1a1c22280210486)) (q (w 0x1ae00c844900d6 0x11a03dc1670595 0x2762f481f902ca 0x2a2052c0a50449) (w 0x1adc36686b507ee 0xe4c02b87648153 0x73421482988157 0xa8a059c1970326)))))) (q (q (q (q (q (w 0x2b5c059810302c6 0x1ac01281a51866 0x68c14e821e8167 0x32e1218561048a) (w 0x19f204fc561013d 0x1245b340cb8196 0x1cac333804986e2 0x8404d80ca81b7)) (q (w 0x19a464e88da8137 0x26c02480210486 0x5c035802501b6 0x30e2024c0b3088a) (w 0x35a04dc09f0126 0x23604f8093011a 0x8403580250092 0x1c6441188da8093))) (q (q (w 0x2cc22380490e5e 0x8b2024c0210486 0x187419085d901aa 0x8141b88a4d145a) (w 0x1cac392809b0cce 0x1c6438f86d3109a 0x3e407f80fd0e2a 0x9401081b10092)) (q (w 0x2cc00b844700d6 0xdc40544049888a 0xe34010808d0cc2 0x112403580250092) (w 0x1260598445002e 0x842ce808d0191 0x1c744288bc70082 0x9402486bf0eae)))) (q (q (q (w 0x2cc224844700d6 0x9637880198032 0x158a024c1f10d0d 0x8a432a406b8032) (w 0xc00c8af2811b 0x185407580408127 0x1bba04dc1fd00a2 0xa04fc189097a)) (q (w 0x645f640a997de 0x32619d8a028167 0x15da065cb3d1499 0x6401f40d5846a) (w 0x292c26282d0807f 0x7a40fe879681b7 0x2cc00140e387ee 0x396093817c8167))) (q (q (w 0x70c0ae81271341 0x49c58b41038032 0x45600c81c302ba 0x994131825302d1) (w 0x5dc02a81a9010a 0x1562d185cb02e6 0x57a042c13f03e1 0x172c038411f8032)) (q (w 0x6421940718c16 0x49600c84368243 0x5e2095c019085d 0x6421841318032) (w 0x4f600c824a8267 0x70209fc0190375 0x640ea41438032 0x53600c8898828b))))) (q (q (q (q (w 0x27e20a9c0191609 0x6444f415f8032 0x59600c821a82c7 0x2f6a0b4c01916b1) (w 0x640f0416b8032 0x3de00c80f682db 0x21a20b7c01910b5 0x642a141778032)) (q (w 0x5ee00c8b2a82f3 0x43207dc01901f5 0x64008410d8032 0x11600c80448023) (w 0x67201bc019006d 0x640f6417f8032 0x62600c822e8307 0xba0c7c01903e5))) (q (q (w 0x64005402f8032 0x6600c80288017 0xa64f7813b0d15 0x2ba20c8c3970275) (w 0x6cc0014193832e 0x65e10181c8832b 0xa050c0a10005 0x8dc00140a7814e)) (q (w 0x67610188a28333 0xa0d2c2030c91 0x21ac00141ab9616 0x6be27d8002835b) (w 0x2a5a0d9c20304e5 0x5dc00141b78406 0x6e6101829282ef 0xa0ddc2710005)))) (q (q (q (w 0x2ec001410d821a 0x45e08b80028177 0xa01bc0370005 0x11c001417f82fe) (w 0x4a60948002808f 0xa041c2030105 0x47c001409d813a 0x194440f81fc8007)) (q (w 0x19c208fc4970a7e 0x21206ac3c701aa 0x2163b3868f164a 0x4aa024cadf0091) (w 0x8a4277412b872e 0x7061cb8132837f 0x46a00ac2bf0029 0x78a040c0811056))) (q (q (w 0x175c267881f010e 0x1aec043cbb918ca 0x72635b86bf0d92 0x520e6c1a90201) (w 0xa7412840158586 0x75614f803083a3 0x95c0ea855b01ed 0x8408b845f0386)) (q (w 0xcc18e812a81ef 0x10e43cd82cf137a 0x17dc30980ab01c6 0x166403788230c0a) (w 0x26544b3859d0b3e 0xb3c06d403381fe 0x1c64392884d092e 0x5c393872b0e46))))))) (q (q (q (q (q (q (w 0x1841fb811e8157 0x1b2435d86c50d9a 0x52456f896281b7 0x5b4067831d0e5e) (w 0x3fc0a8804707ee 0x90c05580db0066 0x33a019c0170042 0x1afc3c0873301fe)) (q (w 0x8412180330e3a 0x3240904033802e 0x184c229843903c6 0x5f41f881231086) (w 0x117c05a839702ba 0x44c03c80a8808f 0x3fc16783f112d6 0x1de43ab817d052a))) (q (q (w 0x11c5d1871d0d7e 0xcc05a8397053e 0x8412180f7002e 0x71c08b81b508be) (w 0xa440ca80ac8067 0x1e6c0798764808f 0x48c42683f70d9a 0x2cc01940a9802e)) (q (w 0x11e023823e8067 0x6bc0bf8199030d 0x8c11c80d70376 0x29c00080bb035a) (w 0xcc0b0845f01de 0x2c940bf809c814f 0x2b60b0812907ee 0x1c2c01480eb1071)))) (q (q (q (w 0xe5c050817f0132 0x4a400b816301ae 0x213a014c24302c2 0x641e38c2915be) (w 0x2a7c04e80eb021a 0x2ac014800502ee 0x2b401080a70166 0x4a400b8161000e)) (q (w 0x43404240298066 0x2cc3be87c101aa 0x1ccc4288757059e 0xa438e87790f02) (w 0xcc0948017014e 0x4dc13e4029838e 0x5dc0018a9f0272 0xa4094802101ae))) (q (q (w 0x6ac0cf40038066 0x25040bf818703a2 0xc01081610142 0xe019802908be) (w 0x1fb4026817717f1 0xa40018037008e 0xa7c12840038066 0xce0a787268053)) (q (w 0xa01bc0490e81 0xa3c38e40038126 0x12636d82a6808f 0x15d430280a9008d) (w 0x3041ee404d802e 0x62c04f86d6810b 0x2760a48a4c8127 0x7a204fc289054d))))) (q (q (q (q (w 0x1e22050cc73107e 0x29e2338469037e 0x6da055cb1f0299 0x22e00189410116) (w 0x1a2a048c0910e79 0x692056cb970646 0x2ce001800114e2 0x1a12042c2cf0109)) (q (w 0x253c651871d0056 0x1b3406283e08177 0x19fc35f86b5170a 0x1cbc62987388183) (w 0x31634386b70e2a 0x32635f80e1039d 0x1cbc343814905b1 0xa0438c40cf8e66))) (q (q (w 0x10439340d58d16 0x31cc444859d0452 0x1a4a020c0030112 0x15d40018281010a) (w 0x1c8a042c8ff0c0a 0x21438e86850056 0xae0018c730b3a 0x1a1c39c8071006d)) (q (w 0x54c093870a806f 0x1c121841904c2 0x15d407880718042 0x1c5435b89fd0b3a) (w 0x21600186870e5e 0x21400b8025019d 0x992042c0030d6e 0x3140d4870b03de)))) (q (q (q (w 0x15d4042845f0e72 0x1a1c4fe80f10b3a 0xc35b87150e5e 0x8a404380bc810b) (w 0xc0448103001a 0x63404b8040817b 0x2362062c0bd0e16 0x28c35140cf82b2)) (q (w 0x33c3b081030eca 0x1d5c345871901e2 0x31600180c50eb2 0x36e4dc87fd0e4d) (w 0xe4070cb6104e9 0x9e401280da8073 0x36e00b80030072 0x136c34280d90e55))) (q (q (w 0x11c02089b908ae 0x184c06d870b164a 0x166412185750b9e 0xc639801b0b3a) (w 0x943b04047802e 0x11c3458719019e 0x21400180c5143a 0xc407d8986808f)) (q (w 0x211c03840318462 0x19a038c00318e6 0x85c03880eb0386 0x21405e804708be) (w 0x5440184071804e 0x2e5c06a80f11736 0xc038868b0e32 0x2ea018c047010a)))))) (q (q (q (q (q (w 0x224015801b0486 0xae50e80170006 0x354038c5c50159 0xc450e802b0e32) (w 0xae0428003008e 0x940e480c90019 0xac04286bb0006 0xa042e282628063)) (q (w 0x45403340478cfe 0x117c10b80210832 0x6a402380eb015b 0x1ad400180310d8a) (w 0x302018c02b010a 0x33c3648665004a 0x1ad40188017143a 0xa94042802b0cfe))) (q (q (w 0x1da015c1c70006 0x1014397800d0136 0xc634387330e82 0x3ac023c0a30d41) (w 0x1d040188025015a 0x1a1c39a80e50e16 0xe2018c7330e2a 0x172c121826104f2)) (q (w 0x1ccc246861d0036 0x8f430540778d0e 0x2b7c0d483e10036 0x1dc0a480250e72) (w 0x5c5b787150006 0x1de34387330062 0x1d0439980cd0139 0x1c2c3a08037004a)))) (q (q (q (w 0xc400b8b6f00ee 0xa8a018c7150006 0x10e405b403782c2 0xc60e3803080ef) (w 0x33a042c9d700d5 0x1a3c38e809b81ea 0x207c0368393015b 0xa9c21c85d713a2)) (q (w 0x5541f88b431406 0x57401c8279052e 0x39400b80310006 0x7418e80b680db) (w 0xee418080c70bd6 0x7f42bb8439066a 0xf4c1b7814103b2 0x207c2e7865d0452))) (q (q (w 0x175444a80a70bae 0x25c067401d8ffa 0xc347871d012f 0x1a2c04b8718814f) (w 0xac23a80a7003a 0x1b438580030062 0x760018085001a 0x73c345809b0e31)) (q (w 0x28c3554097815a 0x1a5c10987a50f12 0x2c9404b87270efa 0xc036801d002e) (w 0x27dc09d401d8062 0xa5c1cb815507e2 0x5c01c80b504f2 0xc4081806b15fe))))) (q (q (q (q (w 0x1c2036c01d004a 0x1a2c38c80d501ea 0x40c00b800300da 0x1b600e80250062) (w 0x95a038c0250039 0x117c01084190712 0xae0158071012f 0x1c600d824318d5)) (q (w 0x1c434d81cd0d25 0x5c00d82430006 0x74036802b004a 0x6440bc40718062) (w 0x173c29184391086 0x9415389530e26 0x1c64342871d0e56 0x1c2c00e803100e2))) (q (q (w 0xac0368b25002e 0x6843a0401d838e 0x1a1c38a873d0e72 0x30c09789c48057) (w 0x1a4c1ec83b71112 0x6a45fe80650d8a 0xcc13082631756 0x210c3e4858f0126)) (q (w 0x174c2cc87d30b86 0x287411487fd0b9e 0xc600b870b0056 0xb4019ca5b0039) (w 0x1014329853e805b 0x1d040788055092e 0x1a1c38a87330e72 0x4438580030d6e)))) (q (q (q (w 0x196152801d0696 0x170c03380eb04c1 0x173c12180270386 0xc03287fd0042) (w 0x741a580110e16 0xcc22f8217005a 0xb600e8247001a 0xb6c5a182d30235)) (q (w 0xe414b81df02aa 0xb400e834b0022 0x1ccc02387408073 0x4439a86870e2a) (w 0x1ff403a40478696 0x207c2e78cd30872 0x17242e180790266 0x9844a782e902a2))) (q (q (w 0x90c06b815712d2 0x427080030036 0x1c7408e872a80cb 0xc38f86850e4e) (w 0x33c3644067854a 0x12c458f406d8cfe 0x2a4424480d119a6 0x403280d705d2)) (q (w 0x1b400dc01b09c2 0x287400b804700ce 0xb401c870b0006 0xe600e834b0022) (w 0xfc404a816d0105 0xa5c0f58155006a 0x280c0cd8423033a 0x35c415808105ba)))))))) (q (q (q (q (q (q (q (w 0x94405a80010052 0x287400b800302ba 0x4401c845f015e 0x11e016801d0696) (w 0x1b243938c170091 0x11c385802b0062 0xb400b80030072 0x71400e834b0022)) (q (w 0x5ac333402d803a 0x37c0db403186ce 0xe600181610002 0x57405a81b30046) (w 0xb400e845f0006 0x25ec06b40478066 0x12601081610002 0x44016802b002e))) (q (q (w 0xcc023801d0696 0x28c399402b8006 0x25dc00b8b6f0d42 0x1a1c39a802b09ba) (w 0x741a580110e2a 0x75a015c0470e82 0x9742e48b2505ee 0xe4075802304c2)) (q (w 0x5c01080070486 0x1c2c01680030092 0xd2c0088033008e 0xbc0dc4065803a) (w 0x5840008039027a 0xb4017c003000e 0x194019845f003a 0x12458e87ca80cb)))) (q (q (q (w 0x1c2c01680030e4e 0x1cac01987230056 0xd2c008804700ca 0xb422f802f003a) (w 0xfa008c01d0066 0x1e44a7401d8112 0x108c2a6835d04f2 0x1ce2015c24302e2)) (q (w 0xb639787410142 0x2d041148b3d0295 0x1cac39387190e46 0x2eaa017c7150e3a) (w 0x222444780338506 0x57437280e0807f 0xc4401540478022 0x10540ad402b8536))) (q (q (w 0x12600880b502fa 0x3ac07f8231002d 0x7600e800280cb 0x134c40f85730011) (w 0x195c2eb827f04f6 0x2607f82a911b6 0xaa033c0850005 0x35c20a8a0305ba)) (q (w 0x4400080811056 0xa4032806702ba 0x11c22f8251016a 0xae023845f0092) (w 0x51c01a8a470309 0x160416e8043033a 0x204011824f082a 0x6c44ea87190002))))) (q (q (q (q (w 0x94405a8029010e 0x1c7438a80110006 0x124393845f00f6 0xae015804708be) (w 0xac0018a5b0391 0x9e40694043804a 0x3a404084150b02 0x90c0d880230b9a)) (q (w 0x2d400080150052 0x1adc00881c904a2 0xc36281a908be 0x1ad402186650d92) (w 0x439740158056 0x1440e18105003a 0x25433440298022 0x26544b6818f06fa))) (q (q (w 0xb542e0402b81fe 0x44402b85ed0c26 0x4cc35082f50872 0x1cbc1fb86d70466) (w 0x6f4055404382a2 0x55c5198a910912 0x5444158043027e 0x1b6400982e90056)) (q (w 0x1f8439784e10002 0xa400b80ff07ee 0xc23a8021000e 0xa6399873d0e82) (w 0x24dc06b80011045 0x8a4075810f003a 0xc00680510386 0x208a015c2430022)))) (q (q (q (w 0x90c1148937194a 0x102021c0ff0042 0xc021876100de 0x24357404181fe) (w 0x8a403c814d06ce 0x1bc3c886f71332 0x6c0c988bb0506 0x3fc02084e10002)) (q (w 0x1c001802b002e 0x5a004c0210486 0x24dc07580ff00a2 0x243be88510452) (w 0xa400180210486 0x1f440654009802a 0xc200dc7270452 0x64c3e88a4d1252))) (q (q (w 0x13843938229000e 0x9c00b801b0002 0x9c42680030e56 0x2400a871d0e2a) (w 0x6e11489368013 0x192004c0250011 0xc01e8029853e 0x221436c402b8486)) (q (w 0xac3978001020a 0x4400187390352 0x2e5c069402b8386 0x76001801d1046) (w 0x22401e8033129d 0x2c2ab85048063 0x544110849504b2 0x25a449b8831156a)))))) (q (q (q (q (q (w 0x208c5cb8765129e 0x148c10b80030062 0x117c0ff824304ae 0x2e22f81ff0052) (w 0x1f043c0885104cd 0x70c005800d003a 0xac12182570a46 0x5422f805d03fe)) (q (w 0x35a005c0090006 0x7fc0058001011e 0x2422f80110386 0x15e408889948017) (w 0xccc2e480b1017e 0x99400983b5059a 0x2af41ed8057149a 0x182c30e82430db2))) (q (q (w 0x15401080070002 0x1ce401683f70352 0x1b5c39a87330e82 0x3607f82a50006) (w 0xc45cb81010ec9 0x3fc00180210486 0x9942e18bba8027 0x3fc00187a51756)) (q (w 0x70200ec0210486 0x182440f8abd00b2 0x24dc2e481510452 0xa0c1fb89b912ce) (w 0x90c07f8003003a 0x88401f401d8042 0xb740228b1b0312 0x67c1078241096e)))) (q (q (q (w 0x35c00e84dd027a 0x3fc001845f0042 0x1143be401d8002 0x35c41580d3027e) (w 0x8433881510486 0x2aa44288bc51736 0x340098001003a 0xc005801701fe)) (q (w 0x2a2005c0150012 0x27c06e400d93ee 0x166411183210b9e 0x5440ba87c70dda) (w 0x18c62740138e3e 0x58c0a2812500d2 0x199c0098249003b 0xe5c0c1836706e2))) (q (q (w 0x1c9438a8011001a 0x3e401782cf1682 0x1cac38e87190142 0xc0048723002a) (w 0x840058027002e 0x88c02d80dc8027 0x17d432a817506aa 0x2a4026860b0b3a)) (q (w 0x292014c017059e 0xae376880d0642 0x92401581510039 0x60c1b383710cce) (w 0xa2403e8029072e 0x1b4c00881a70026 0x2d0439287150e3e 0x3e407e82cf005e))))) (q (q (q (q (w 0x1cac38e87190142 0xc0048723002a 0x90c0058027002e 0x155c09a40138042) (w 0x92412c850502f6 0x1f943338397092a 0x1c7438a8587001a 0x1c64167884d0e56)) (q (w 0x54017813d0e46 0xc0058027002e 0x4c010800908be 0x11fc2648354801b) (w 0x16d42dc88ff0bf2 0xa2c144807d041a 0x1c5438f8013001a 0x3f41678b410e4a))) (q (q (w 0x1c7438c80a101f2 0x2439180150e56 0x2c01380170006 0xb74415813e801b) (w 0x8c49e803502a2 0x645dc4013872e 0xa1407640198006 0x5440b9859d0f92)) (q (w 0x16b405c40198032 0xc0cb800f03ba 0x62007c0110076 0x3a451d40138026) (w 0x660088167082e 0x50c192813d00bd 0x3ac01a82dd0032 0x291c01d800f0026)))) (q (q (q (w 0x186413c83670cce 0xc24b87cb0396 0x1cac38e845f0022 0x9c42680170e46) (w 0x401080d7000e 0x3c0e28726801f 0x2c00a87150012 0x3ac00d4009801a)) (q (w 0xc01280510d92 0x94364400b8d6a 0xfdc00186bb039e 0x1f242038490801b) (w 0x1ff406985d30346 0x3c0e286c8801f 0x138400085cd05d2 0xc0058017001a))) (q (q (w 0x1b12005c2430d6a 0x1c121800b039a 0x1adc35a80030042 0x2435f86cd00c2) (w 0x1da004c1c7002a 0x187400f8455063a 0x37a005c08d0bf6 0x325c029400d820e)) (q (w 0x2cc1be809d0e5e 0x41c3d88669002e 0x250404c81810216 0x1d0439e809102c2) (w 0x4400187330e76 0x123a007c0070012 0x39c0b484b1009e 0x68c03481650c16))))))) (q (q (q (q (w 0x21c40cf80d7011a 0x4c44a0810700f2 0xc11481610022 0x4408581d28027) (w 0x7c26284f0802b 0x2c2fd86410ef6 0x24da005c229011a 0x264333807301d6)) (q (w 0x90c005807900fe 0x2932005c2290042 0x19b43b28719193e 0x6041e3800b0eae) (w 0x8400880030026 0x5400b8047001e 0x464155400b8012 0x4c40c087b10cf2))) (q (q (w 0x1aac3b088db01d6 0x1c9c037877d0f12 0x4409680030016 0x11c00780210486) (w 0x2ca005c00902c2 0x5840058039020e 0x9400380090022 0x400681b8800f)) (q (w 0x6008800302c2 0x24001806b13ae 0x584045400b800e 0x440c0815f02de) (w 0x124005400d8012 0x25a007c00708be 0x29e2009c009000e 0x1cbc3a0837110e6)))) (q (q (q (w 0x5639987390cd2 0x199c33e86750201 0x3c0098017002a 0x90c0018007001a) (w 0x4e418d40198042 0x1a41798941181a 0x4fc196804b000a 0x157c2f784f709ea)) (q (w 0x97405b8171033e 0x160b080210022 0xfdc2e18bab04c9 0x328449385cf109a) (w 0x90c00180eb002e 0x6e00284390042 0x249c43883f71755 0xc00d809900f2))) (q (q (w 0x160028439002e 0x1c743c08aa90d19 0x1ac00c8227000a 0x5c00a800b0012) (w 0x1c006800f0026 0xe01082430006 0x600180010011 0x240008109006d)) (w 0x22 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h16 h55 h59 h61 h93 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1095 18),Z2240,Z3706⟩,⟨Z314,Z1400,Z2621,Z3921⟩,⟨Z539,(R u34 Z1813 34),(R Z2909 u128 128),Z4022⟩,⟨Z808,Z2041,Z3359,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z103 1),Z1182,(R u109 Z2303 109),Z3784⟩,⟨Z343,(R u94 (R u93 Z1481 93) 94),Z2665,(R (R Z3946 u78 78) u96 96)⟩,⟨Z559,Z1868,(R (R Z2964 u123 123) u125 125),Z4043⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2093,Z3465,(R Z4160 u117 117)⟩⟩,⟨⟨Z175,(R (R Z1232 u86 86) u96 96),(R u126 (R u109 Z2361 109) 126),Z3832⟩,⟨Z406,(R u98 Z1737 98),Z2699,Z3973⟩,⟨Z609,(R u98 Z1943 98),Z3111,(R Z4077 u96 96)⟩,⟨Z961,(R u98 Z2145 98),Z3561,Z961⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1364 u31 31) u59 59),(R (R Z2539 u97 97) u117 117),Z3897⟩,⟨(R u65 Z452 65),Z1781,(R u127 Z2849 127),Z3996⟩,⟨(R u109 (R u93 Z660 93) 109),Z2008,(R u127 Z3260 127),Z4110⟩,⟨(R u82 Z999 82),Z2203,Z3635,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1153 u31 31) u55 55),Z2252,Z3722⟩,⟨Z320,Z1407,(R Z2641 u123 123),Z3926⟩,⟨Z544,(R u98 Z1827 98),(R u61 Z2918 61),Z4027⟩,⟨(R u18 (R u1 Z833 1) 18),Z2053,Z3397,Z4145⟩⟩,⟨⟨(R u65 Z125 65),Z1191,(R u109 Z2315 109),Z3792⟩,⟨Z347,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z2679,(R (R Z3956 u78 78) u117 117)⟩,⟨Z563,(R u109 Z1887 109),(R Z2990 u62 62),Z4047⟩,⟨Z935,(R u109 Z2103 109),Z3493,Z935⟩⟩,⟨⟨Z186,(R u93 Z1273 93),(R u127 (R u109 Z2424 109) 127),Z3854⟩,⟨(R u1 Z421 1),Z1746,(R u61 Z2717 61),Z3977⟩,⟨Z614,Z1955,(R (R Z3118 u123 123) u128 128),Z4088⟩,⟨Z965,(R u98 Z2157 98),Z3578,Z965⟩⟩,⟨⟨(R u65 Z233 65),Z1370,(R u34 (R u18 Z2560 18) 34),(R Z3903 u96 96)⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z1791,Z2859,Z4006⟩,⟨Z680,Z2013,Z3319,Z4116⟩,⟨(R u82 Z1009 82),Z2218,Z3642,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1158,Z2259,Z3756⟩,⟨Z331,Z1429,(R Z2645 u123 123),Z3933⟩,⟨Z548,(R u98 Z1837 98),Z2946,Z4031⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2061 u112 112),Z3437,Z4149⟩⟩,⟨⟨(R u65 Z129 65),Z1199,(R (R u109 Z2325 109) u125 125),Z3813⟩,⟨(R Z377 u16 16),(R u34 (R u1 Z1668 1) 34),Z2683,Z3962⟩,⟨(R Z588 u16 16),(R u34 Z1910 34),(R u126 Z3003 126),(R Z4068 u96 96)⟩,⟨Z941,Z2117,Z3506,Z941⟩⟩,⟨⟨(R u1 Z199 1),(R Z1285 u90 90),(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨(R u65 Z434 65),Z1764,Z2756,Z3982⟩,⟨Z618,(R (R Z1982 u47 47) u55 55),(R Z3123 u128 128),Z4097⟩,⟨Z970,(R u98 Z2163 98),Z3615,Z970⟩⟩,⟨⟨Z244,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),(R Z3909 u112 112)⟩,⟨Z518,(R Z1796 u97 97),(R (R Z2883 u55 55) u64 64),Z4010⟩,⟨Z735,Z2020,Z3327,Z4120⟩,⟨Z1021,Z2223,Z3670,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1177 u95 95),(R Z2271 u112 112),Z3762⟩,⟨Z335,(R (R Z1443 u90 90) u96 96),Z2653,Z3937⟩,⟨Z555,(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z4038⟩,⟨(R u18 Z891 18),Z2067,Z3460,Z4155⟩⟩,⟨⟨(R Z165 u2 2),Z1215,Z2329,Z3828⟩,⟨Z402,(R u34 Z1723 34),Z2693,Z3967⟩,⟨Z598,(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),(R Z4073 u96 96)⟩,⟨Z951,(R u34 Z2128 34),Z3542,Z951⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1308 18),(R (R Z2461 u16 16) u64 64),Z3872⟩,⟨(R u65 Z446 65),Z1777,(R (R Z2802 u86 86) u117 117),(R Z3988 u96 96)⟩,⟨(R u93 Z656 93),Z2002,(R u126 (R u94 Z3221 94) 126),Z4106⟩,⟨(R u18 Z985 18),(R (R Z2193 u47 47) u59 59),Z3619,(R u18 Z985 18)⟩⟩,⟨⟨Z300,Z1394,(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨Z525,(R u34 Z1801 34),Z2889,Z4014⟩,⟨(R Z773 u95 95),Z2028,Z3337,(R Z4135 u112 112)⟩,⟨(R u93 Z1063 93),Z2230,Z3686,(R u93 Z1063 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1129,Z2241,Z3716⟩,⟨Z315,Z1401,Z2623,Z3922⟩,⟨Z541,(R u34 Z1814 34),(R Z2910 u128 128),Z4023⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z2043,Z3375,Z4142⟩⟩,⟨⟨(R u65 Z116 65),Z1184,(R u109 Z2307 109),Z3787⟩,⟨Z344,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2670,(R Z3949 u78 78)⟩,⟨Z560,(R Z1877 u45 45),Z2965,Z4044⟩,⟨Z917,(R u109 Z2096 109),Z3467,Z4162⟩⟩,⟨⟨Z176,Z1235,(R u126 (R u109 Z2363 109) 126),Z3847⟩,⟨(R u1 Z411 1),(R u98 Z1739 98),(R u61 Z2705 61),Z3974⟩,⟨Z610,(R u98 Z1944 98),Z3112,Z4079⟩,⟨Z962,(R u98 Z2148 98),Z3572,Z962⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1366 u31 31) u59 59),Z2541,Z3899⟩,⟨Z471,Z1782,(R u127 Z2850 127),(R Z4000 u112 112)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2009,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4111⟩,⟨(R u82 Z1000 82),Z2205,Z3637,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1154 u31 31) u55 55),Z2253,Z3724⟩,⟨Z328,Z1412,(R Z2642 u123 123),Z3928⟩,⟨Z545,(R u98 Z1828 98),(R u61 Z2919 61),Z4028⟩,⟨(R u18 (R u1 Z836 1) 18),Z2056,Z3399,Z4146⟩⟩,⟨⟨(R u65 Z126 65),Z1192,(R u109 Z2317 109),Z3794⟩,⟨Z348,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2680,(R Z3957 u78 78)⟩,⟨Z564,(R u109 Z1893 109),(R u126 Z2992 126),Z4048⟩,⟨Z936,Z2106,Z3495,Z936⟩⟩,⟨⟨Z187,(R u93 Z1274 93),(R u127 Z2425 127),Z3858⟩,⟨(R u1 Z423 1),Z1751,(R u61 Z2718 61),Z3978⟩,⟨Z615,Z1958,(R (R Z3119 u123 123) u128 128),Z4091⟩,⟨Z966,(R u98 Z2158 98),Z3579,Z966⟩⟩,⟨⟨(R u65 Z237 65),Z1375,(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z512,Z1792,Z2878,(R Z4007 u117 117)⟩,⟨(R (R Z692 u16 16) u30 30),Z2014,Z3323,Z4117⟩,⟨(R u82 Z1010 82),(R Z2219 u123 123),Z3644,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨Z88,Z1159,Z2265,Z3758⟩,⟨Z332,Z1430,(R Z2646 u123 123),Z3934⟩,⟨Z550,(R u98 Z1838 98),Z2947,Z4032⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2062 u112 112),Z3439,Z4150⟩⟩,⟨⟨(R u65 Z130 65),Z1200,(R (R u109 Z2326 109) u125 125),Z3817⟩,⟨(R Z378 u16 16),(R u34 (R u1 Z1669 1) 34),Z2690,Z3963⟩,⟨(R Z590 u16 16),(R u34 Z1916 34),(R Z3015 u90 90),(R (R Z4070 u96 96) u112 112)⟩,⟨Z948,(R u34 Z2119 34),Z3536,Z948⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1290 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3864⟩,⟨(R u65 Z440 65),Z1768,Z2757,Z3983⟩,⟨Z619,(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63),Z4099⟩,⟨(R u18 Z973 18),Z2170,Z3616,(R u18 Z973 18)⟩⟩,⟨⟨Z255,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨Z519,(R Z1798 u97 97),(R (R Z2884 u55 55) u64 64),Z4011⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2021,Z3328,Z4121⟩,⟨Z1023,Z2224,Z3680,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1179 u95 95),(R Z2272 u112 112),Z3763⟩,⟨Z340,(R (R Z1446 u90 90) u96 96),Z2655,Z3938⟩,⟨Z556,Z1850,(R (R Z2960 u123 123) u125 125),Z4039⟩,⟨(R u18 (R Z900 u2 2) 18),Z2080,Z3462,Z4156⟩⟩,⟨⟨Z172,Z1218,Z2342,Z3829⟩,⟨Z403,(R u34 (R Z1729 u2 2) 34),Z2694,Z3969⟩,⟨Z599,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),(R (R Z4074 u96 96) u117 117)⟩,⟨Z952,(R u34 Z2131 34),Z3543,Z952⟩⟩,⟨⟨(R u1 Z212 1),Z1341,Z2488,Z3875⟩,⟨(R u65 Z447 65),Z1778,(R u127 Z2837 127),Z3993⟩,⟨(R u109 Z657 109),Z2005,(R u126 (R u94 Z3222 94) 126),Z4107⟩,⟨(R u18 Z986 18),(R (R Z2195 u47 47) u59 59),Z3620,(R u18 Z986 18)⟩⟩,⟨⟨Z308,Z1395,(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨Z529,(R u34 Z1802 34),Z2897,Z4017⟩,⟨(R Z774 u95 95),Z2029,Z3339,(R (R Z4136 u112 112) u117 117)⟩,⟨(R (R Z1072 u86 86) u117 117),Z2233,Z3688,(R (R Z1072 u86 86) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1135,Z2242,Z3719⟩,⟨Z317,Z1403,Z2632,Z3923⟩,⟨Z542,(R u34 Z1815 34),(R Z2911 u128 128),(R Z4025 u112 112)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),Z2044,Z3380,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z117 65),Z1187,(R u109 Z2309 109),Z3789⟩,⟨Z345,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2671,(R Z3950 u78 78)⟩,⟨Z561,(R u109 Z1880 109),Z2968,(R Z4045 u117 117)⟩,⟨Z922,(R u109 Z2097 109),Z3488,Z4163⟩⟩,⟨⟨Z184,Z1251,(R u127 (R u109 Z2420 109) 127),Z3848⟩,⟨(R u1 Z414 1),(R u98 Z1742 98),(R u61 Z2708 61),Z3975⟩,⟨Z612,(R u98 Z1948 98),Z3113,Z4081⟩,⟨Z963,(R u98 Z2151 98),Z3575,Z963⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨Z472,Z1789,(R u127 Z2852 127),Z4002⟩,⟨(R u109 (R u93 Z664 93) 109),Z2010,Z3317,Z4112⟩,⟨(R u82 Z1007 82),Z2211,Z3639,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1155 u31 31) u55 55),Z2257,Z3726⟩,⟨Z329,Z1413,Z2643,Z3929⟩,⟨Z546,(R u98 Z1829 98),(R u61 Z2929 61),(R Z4029 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2058 u112 112),Z3420,Z4147⟩⟩,⟨⟨(R u65 Z127 65),Z1196,(R u109 Z2320 109),Z3799⟩,⟨Z350,(R u34 (R u1 Z1663 1) 34),Z2681,(R Z3958 u78 78)⟩,⟨Z565,(R (R Z1901 u97 97) u117 117),Z2994,(R Z4065 u96 96)⟩,⟨Z937,(R u109 Z2109 109),Z3496,Z937⟩⟩,⟨⟨(R Z189 u66 66),Z1277,(R u127 Z2427 127),Z3860⟩,⟨(R u1 Z424 1),Z1754,(R u61 Z2720 61),Z3979⟩,⟨Z616,Z1965,(R (R Z3120 u123 123) u128 128),(R Z4093 u117 117)⟩,⟨Z967,(R u98 Z2160 98),Z3613,Z967⟩⟩,⟨⟨(R u65 Z238 65),Z1381,(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨Z513,(R Z1794 u97 97),(R (R Z2880 u55 55) u64 64),(R Z4008 u117 117)⟩,⟨(R (R Z695 u16 16) u30 30),Z2016,Z3324,Z4118⟩,⟨(R u82 Z1011 82),(R Z2221 u123 123),Z3651,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1171,Z2269,Z3760⟩,⟨Z333,Z1440,Z2647,(R Z3935 u117 117)⟩,⟨Z551,(R u98 Z1839 98),Z2948,(R Z4035 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2063 u112 112),Z3449,(R Z4153 u117 117)⟩⟩,⟨⟨Z139,Z1202,(R (R u109 Z2327 109) u125 125),Z3823⟩,⟨Z400,(R u34 Z1714 34),Z2691,Z3964⟩,⟨Z596,(R u34 Z1922 34),Z3071,(R Z4071 u96 96)⟩,⟨Z949,(R u34 Z2122 34),Z3539,Z949⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3866⟩,⟨(R u65 Z441 65),Z1769,(R Z2778 u62 62),Z3984⟩,⟨Z620,(R (R Z1984 u47 47) u55 55),(R (R u61 (R (R Z3149 u29 29) u45 45) 61) u62 62),Z4103⟩,⟨(R u18 Z981 18),Z2179,Z3617,(R u18 Z981 18)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1392 u95 95) u123 123),Z2594,Z3912⟩,⟨Z522,Z1799,Z2886,Z4012⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2025,Z3333,Z4122⟩,⟨Z1027,Z2228,Z3683,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1180 u95 95),(R Z2274 u112 112),Z3764⟩,⟨Z341,(R u94 (R u93 Z1478 93) 94),Z2656,(R Z3943 u78 78)⟩,⟨Z557,Z1852,(R (R Z2961 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨(R u82 Z901 82),(R Z2089 u45 45),Z3463,(R Z4158 u117 117)⟩⟩,⟨⟨Z173,Z1227,Z2344,Z3830⟩,⟨Z404,(R u98 Z1735 98),Z2696,Z3970⟩,⟨Z600,(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),(R Z4075 u96 96)⟩,⟨Z953,(R u34 Z2134 34),Z3559,Z953⟩⟩,⟨⟨(R u1 Z213 1),Z1349,Z2513,Z3881⟩,⟨(R u65 Z449 65),Z1779,(R u127 Z2840 127),Z3994⟩,⟨(R u93 Z658 93),Z2006,(R u126 (R u94 Z3223 94) 126),Z4108⟩,⟨(R u82 Z997 82),(R (R Z2196 u47 47) u59 59),Z3632,(R u82 Z997 82)⟩⟩,⟨⟨Z309,Z1398,(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨Z530,(R u34 Z1803 34),(R Z2906 u128 128),(R Z4019 u96 96)⟩,⟨(R Z775 u95 95),Z2031,Z3352,(R Z4137 u112 112)⟩,⟨(R u18 Z1083 18),Z2235,Z3697,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1151 u31 31) u55 55),Z2247,Z3721⟩,⟨Z318,Z1404,Z2633,(R Z3925 u96 96)⟩,⟨Z543,(R u98 Z1826 98),Z2912,Z4026⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z2047,Z3395,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z118 65),Z1190,(R u109 Z2311 109),Z3791⟩,⟨Z346,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z2678,(R Z3954 u78 78)⟩,⟨Z562,Z1882,Z2969,Z4046⟩,⟨Z924,(R u109 Z2102 109),Z3489,Z4165⟩⟩,⟨⟨Z185,(R Z1260 u29 29),(R u127 (R u109 Z2422 109) 127),Z3849⟩,⟨(R u1 Z417 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2709 61),(R Z3976 u117 117)⟩,⟨Z613,(R u98 Z1950 98),Z3117,(R Z4085 u112 112)⟩,⟨Z964,(R u98 Z2154 98),Z3577,Z964⟩⟩,⟨⟨(R u65 Z232 65),Z1369,(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R Z483 u2 2),Z1790,(R Z2855 u117 117),Z4004⟩,⟨Z678,Z2011,Z3318,(R Z4115 u112 112)⟩,⟨(R u82 Z1008 82),(R Z2217 u123 123),Z3641,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1156,Z2258,Z3745⟩,⟨Z330,Z1428,(R Z2644 u123 123),(R Z3931 u112 112)⟩,⟨Z547,(R u98 Z1836 98),(R u61 Z2931 61),Z4030⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2059 u112 112),Z3434,Z4148⟩⟩,⟨⟨(R u65 Z128 65),Z1197,(R (R u109 Z2323 109) u125 125),Z3800⟩,⟨Z351,(R u34 (R u1 Z1666 1) 34),Z2682,(R Z3959 u78 78)⟩,⟨Z574,Z1905,(R u126 Z2997 126),(R Z4067 u96 96)⟩,⟨Z940,(R Z2114 u97 97),Z3505,Z940⟩⟩,⟨⟨Z194,(R u93 Z1280 93),(R u127 Z2428 127),Z3861⟩,⟨(R u1 Z426 1),Z1763,Z2753,Z3981⟩,⟨Z617,(R (R Z1979 u47 47) u55 55),(R (R Z3122 u123 123) u128 128),Z4095⟩,⟨Z969,(R u98 Z2161 98),Z3614,Z969⟩⟩,⟨⟨(R u65 Z239 65),(R Z1388 u95 95),(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨Z517,(R Z1795 u97 97),(R (R Z2881 u55 55) u64 64),Z4009⟩,⟨Z724,Z2019,Z3325,(R Z4119 u117 117)⟩,⟨(R u82 Z1012 82),(R Z2222 u123 123),Z3661,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1176 u95 95),(R Z2270 u112 112),Z3761⟩,⟨Z334,(R (R Z1441 u90 90) u96 96),Z2652,Z3936⟩,⟨Z554,(R u98 Z1840 98),Z2958,Z4036⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3452,Z4154⟩⟩,⟨⟨Z141,Z1214,(R (R u109 Z2328 109) u125 125),Z3826⟩,⟨Z401,(R u34 Z1715 34),Z2692,(R Z3966 u96 96)⟩,⟨Z597,(R u98 Z1932 98),Z3091,(R Z4072 u96 96)⟩,⟨Z950,(R u34 Z2125 34),Z3540,Z950⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3868⟩,⟨(R u65 Z443 65),Z1770,(R u126 Z2793 126),(R Z3987 u96 96)⟩,⟨(R (R Z643 u29 29) u45 45),Z2000,(R u126 Z3220 126),(R Z4105 u112 112)⟩,⟨(R u18 Z983 18),(R (R Z2191 u47 47) u59 59),Z3618,(R u18 Z983 18)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R (R Z1393 u95 95) u123 123),Z2604,(R Z3913 u117 117)⟩,⟨Z524,(R u34 Z1800 34),Z2888,Z4013⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2026,Z3335,(R Z4134 u112 112)⟩,⟨Z1039,Z2229,Z3684,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1181 u95 95),(R Z2275 u112 112),Z3773⟩,⟨Z342,(R u94 (R u93 Z1479 93) 94),Z2664,(R Z3944 u78 78)⟩,⟨Z558,Z1855,(R Z2963 u125 125),Z4042⟩,⟨(R u82 Z909 82),(R u109 Z2091 109),Z3464,(R Z4159 u117 117)⟩⟩,⟨⟨Z174,(R (R Z1230 u86 86) u96 96),(R (R Z2354 u45 45) u62 62),Z3831⟩,⟨Z405,(R u98 Z1736 98),Z2697,(R Z3972 u112 112)⟩,⟨Z601,(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),(R Z4076 u96 96)⟩,⟨Z960,(R u34 Z2137 34),Z3560,Z960⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1363 u31 31) u59 59),(R (R Z2537 u97 97) u117 117),Z3895⟩,⟨(R u65 Z450 65),Z1780,(R u127 Z2841 127),Z3995⟩,⟨(R u109 Z659 109),Z2007,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4109 u117 117)⟩,⟨(R u82 Z998 82),Z2200,Z3633,(R u82 Z998 82)⟩⟩,⟨⟨Z310,Z1399,(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨Z531,(R u34 Z1811 34),(R Z2907 u128 128),Z4020⟩,⟨(R Z776 u95 95),Z2040,Z3353,(R Z4138 u112 112)⟩,⟨(R u18 Z1089 18),Z2236,Z3703,(R u18 Z1089 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
