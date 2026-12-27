import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2546102 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3375473) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 7315628109) (lf 130307900334251)) (node (node (lf 113809185431687) (lf 16643981336) (lf 113809185431687) (lf 113809185431687)) (lf 63225610002451) (lf 133605361361107) (lf 1666395090623021106)) (node (node (lf 6107127819) (lf 105565599039546) (lf 6107127819) (lf 6107127819)) (lf 1116994424628740264) (lf 1794139) (lf 25636634718)) (node (node (lf 1368103) (lf 16241279077) (lf 1368103) (lf 1368103)) (lf 11953940565911115726914) (lf 106390194929471084095537232) (lf 3473723))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (lf 1360113478899384334) (lf 12322848423588720623630) (lf 110016824868412175078228012)) (node (node (lf 936845489248239752) (lf 138548935098396) (lf 936845489248239752) (lf 936845489248239752)) (lf 1482805) (lf 14832804051) (lf 68727597867061)) (node (node (lf 4093878299) (lf 12885729344) (lf 4093878299) (lf 4093878299)) (lf 103366643761306) (lf 999920078253867162) (lf 3227907)) (node (node (lf 127005875298439) (lf 138555109113976) (lf 127005875298439) (lf 127005875298439)) (lf 127007486189767) (lf 1612345848116297798) (lf 3342663))) (node (node (node (lf 10403029131) (lf 9663873040) (lf 10403029131) (lf 10403029131)) (lf 62126769446959) (lf 62127843434569) (lf 16175194343)) (node (node (lf 46731190542357) (lf 1335397) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 122610110882003) (lf 2039929)) (node (node (lf 237585) (lf 13825253454) (lf 237585) (lf 237585)) (lf 139101174472891) (lf 68725718491165) (lf 3490079)) (node (lf 15637815465) (lf 15638012103) (lf 66528037642343) (lf 3490135))) (node (node (node (lf 918828891648401546) (lf 286744) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751733905) (lf 1080978823360118928) (lf 13577380161131920359472)) (node (node (lf 5838659591) (lf 131953073193006) (lf 5838659591) (lf 5838659591)) (lf 66524816023607) (lf 1777753) (lf 2072701)) (node (node (lf 319523) (lf 14630559834) (lf 319523) (lf 319523)) (lf 1581121) (lf 6510338127) (lf 3178801)) (node (lf 129204361732267) (lf 99740291233316286277107722) (lf 136904835670185) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 13758980237) (lf 1071986469458690218)) (node (node (lf 783705509597364358) (lf 100066027552796) (lf 783705509597364358) (lf 783705509597364358)) (lf 133602945179827) (lf 133605361344659) (lf 134156727894226)) (node (node (lf 120407060603027) (lf 12483035194) (lf 120407060603027) (lf 120407060603027)) (lf 33539064422427) (lf 12765570287955625000986) (lf 8658067569)) (node (node (lf 30239724199943) (lf 131956831289446) (lf 30239724199943) (lf 30239724199943)) (lf 14228750536) (lf 106994141352965631956762658) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 131403519221927) (lf 131405666967755) (lf 132507057873069)) (node (node (lf 3422773267) (lf 12482723875) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 16443449557) (lf 136905641320661)) (node (node (lf 846763051944411276) (lf 133053792796736) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723839311931) (lf 1810525) (lf 3326211)) (node (lf 8486322021408760414342) (lf 127007486173319) (lf 128108608643271) (lf 3359055))) (node (node (node (lf 11476787339) (lf 100065222246416) (lf 11476787339) (lf 11476787339)) (lf 91882494649641645356941328) (lf 62128917192781) (lf 16040943823)) (node (node (lf 1677910035) (lf 15704809578) (lf 1677910035) (lf 1677910035)) (lf 1396146124410372118) (lf 122610110881943) (lf 13872528070710125199416)) (node (node (lf 532505) (lf 133054732320846) (lf 532505) (lf 532505)) (lf 139100906021037) (lf 139103053766861) (lf 3260709)) (node (lf 8560118009301034123400) (lf 15638143177) (lf 66527500754985) (lf 3440987))) (node (node (node (lf 5301739535) (lf 12482723864) (lf 5301739535) (lf 5301739535)) (lf 7084346957107568115856) (lf 63227757764691) (lf 132507057660081)) (node (node (lf 100065692762246) (lf 105565330604086) (lf 100065692762246) (lf 100065692762246)) (lf 66524816023577) (lf 53332287348761) (lf 14020102025498824769596)) (node (node (lf 1368227) (lf 136354072559706) (lf 1368227) (lf 1368227)) (lf 106115490054320) (lf 778331) (lf 3277107)) (node (lf 102816082649227) (lf 120410416439435) (lf 1117024664621220008) (lf 3506535)))) (node (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 15906611405) (lf 1941613)) (node (node (lf 927837190347636870) (lf 113260167282716) (lf 927837190347636870) (lf 927837190347636870)) (lf 133603213631667) (lf 1744981) (lf 1099011914909499570)) (node (node (lf 120409073868947) (lf 131953878499386) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272302936090) (lf 122610379350219) (lf 8658034785)) (node (node (lf 96218610196615) (lf 131957099724906) (lf 96218610196615) (lf 96218610196615)) (lf 56630687899719) (lf 133056343859362) (lf 3522881))) (node (node (node (lf 110512261177481) (lf 3473789) (lf 110512261177481) (lf 110512261177481)) (lf 1071953480082866318) (lf 8191291231262545068174) (lf 139104396091597)) (node (node (lf 12013707411) (lf 1335363) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 1761367) (lf 139104933028053)) (node (node (lf 8117414155484147122316) (lf 14630469699) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311925) (lf 53332555816989) (lf 3482023)) (node (lf 3825606697) (lf 1646665) (lf 127008828350631) (lf 3539279))) (node (node (node (lf 13624500363) (lf 119856431841296) (lf 13624500363) (lf 13624500363)) (lf 106114751783081) (lf 114912858316945) (lf 16040714415)) (node (node (lf 5838675991) (lf 16643981347) (lf 5838675991) (lf 5838675991)) (lf 101167352135846) (lf 118211661586583) (lf 136905641238713)) (node (node (lf 794689) (lf 14362083414) (lf 794689) (lf 794689)) (lf 106115557073053) (lf 139103053652125) (lf 3326247)) (node (lf 58827831877675) (lf 1663051) (lf 136905372803303) (lf 3244381))) (node (node (node (lf 43433863536651) (lf 14362001432) (lf 43433863536651) (lf 43433863536651)) (lf 8855301943827497287824) (lf 50033618214931) (lf 1085498367650955440)) (node (node (lf 5973155865) (lf 119858981978166) (lf 5973155865) (lf 5973155865)) (lf 106115288719529) (lf 66526426865689) (lf 139104664395965)) (node (node (lf 368681) (lf 15704342624) (lf 368681) (lf 368681)) (lf 12953518256) (lf 14967070935) (lf 3424567)) (node (lf 8633913991695816810658) (lf 1053955576194228362) (lf 58830516477995) (lf 3391851)))) (node (node (node (node (lf 9597689991) (lf 3228021) (lf 9597689991) (lf 9597689991)) (lf 26941189349415) (lf 1695823) (lf 68726792478797)) (node (node (lf 936828446616682632) (lf 126454307012636) (lf 936828446616682632) (lf 936828446616682632)) (lf 8929061901273753084066) (lf 6241853525) (lf 66528306159669)) (node (node (lf 981886983818403986) (lf 113262583201856) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399583387) (lf 121510733373595) (lf 8657838145)) (node (node (lf 127004935774343) (lf 136355548954736) (lf 127004935774343) (lf 127004935774343)) (lf 98530627489893313900199942) (lf 893029) (lf 3227973))) (node (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (lf 62125695688749) (lf 8781650092016033906830) (lf 1080994218401956012)) (node (node (lf 14161207443) (lf 14630469667) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 12617996333166656897094) (lf 1135043461982863540)) (node (node (lf 188431) (lf 16643981379) (lf 188431) (lf 188431)) (lf 95509714830349899516968988) (lf 68725987057749) (lf 3490067)) (node (lf 12416524455) (lf 7047094345) (lf 1044962122311188646) (lf 3342675))) (node (node (node (lf 95118293082253) (lf 131951059927056) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607919) (lf 132505178579089) (lf 62129722695761)) (node (node (lf 3691175955) (lf 105564793733166) (lf 3691175955) (lf 3691175955)) (lf 1515577) (lf 999917878962176150) (lf 136905574121656)) (node (node (lf 4362280977) (lf 131955757547606) (lf 4362280977) (lf 4362280977)) (lf 139100905906333) (lf 1135028616763637916) (lf 3440943)) (node (lf 90067113590792198824411146) (lf 50033081278475) (lf 136904835915945) (lf 3514795))) (node (node (node (lf 5301985295) (lf 15435874328) (lf 5301985295) (lf 5301985295)) (lf 63225878454323) (lf 102158438002440724053245970) (lf 63228563054643)) (node (node (lf 50031738724379) (lf 128655075131446) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 136903762043093) (lf 139104597278908)) (node (node (lf 1417385) (lf 16912449632) (lf 1417385) (lf 1417385)) (lf 680003) (lf 53332555800657) (lf 3309881)) (node (lf 3288703019) (lf 5436448843) (lf 1630361895557480490) (lf 3539307))))) (node (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 14027432139) (lf 131407411962027)) (node (node (lf 113811198713999) (lf 16912449560) (lf 113811198713999) (lf 113811198713999)) (lf 92487031301390908245950482) (lf 133605361377491) (lf 134706483716307)) (node (node (lf 6107389979) (lf 113262180548666) (lf 6107389979) (lf 6107389979)) (lf 1116998273120780456) (lf 51133398278219) (lf 1958111)) (node (node (lf 30239724216359) (lf 16643981413) (lf 30239724216359) (lf 30239724216359)) (lf 1679561) (lf 1859683) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (lf 1360112928808026126) (lf 12322848423588720590862) (lf 110016824881924623227781164)) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (lf 3825639475) (lf 16443416787) (lf 112434528969722038816768052)) (node (node (lf 6241361947) (lf 126456722931776) (lf 6241361947) (lf 6241361947)) (lf 846779546229620890) (lf 999920078253801626) (lf 3260675)) (node (lf 6715398561535624495238) (lf 127008023060679) (lf 1612345848116297766) (lf 3162443))) (node (node (node (lf 11476770955) (lf 85771570872336) (lf 11476770955) (lf 11476770955)) (lf 62125695688721) (lf 62128917192783) (lf 16175194319)) (node (node (lf 99516339626131) (lf 15435874339) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501828646) (lf 119311441748167) (lf 66528306077785)) (node (node (lf 532509) (lf 126457662455886) (lf 532509) (lf 532509)) (lf 103916399665309) (lf 105181121531399715324264476) (lf 3522847)) (node (lf 12416524425) (lf 14564335817) (lf 62129454243913) (lf 3539287))) (node (node (node (lf 918828892453707914) (lf 1335320) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607913) (lf 1080978823360086160) (lf 132507192107217)) (node (node (lf 5838921751) (lf 136351119769646) (lf 5838921751) (lf 5838921751)) (lf 66524279136297) (lf 53332287348821) (lf 68727329366109)) (node (node (lf 352291) (lf 126458467762266) (lf 352291) (lf 352291)) (lf 4362543153) (lf 794719) (lf 3211569)) (node (lf 102815948431499) (lf 120410416455883) (lf 1117024664621465800) (lf 3408231)))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (lf 11879686285) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 927820697673220230) (lf 102265050841116) (lf 927820697673220230) (lf 927820697673220230)) (lf 102816485367955) (lf 981902380739747986) (lf 134156727894194)) (node (node (lf 102814874558603) (lf 12483076154) (lf 102814874558603) (lf 102814874558603)) (lf 32439015923739) (lf 12765570287955624935450) (lf 8658067553)) (node (node (lf 56628540203047) (lf 133056342933606) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 106994141370980030466244642) (lf 3309885))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218744414351) (lf 131405532717255) (lf 139104127639757)) (node (node (lf 5570256915) (lf 12483584058) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 16443482325) (lf 136905641320629)) (node (node (lf 990878240020267148) (lf 136352327729216) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570860085) (lf 53332555817045) (lf 3350935)) (node (lf 1384489) (lf 127008023044231) (lf 128108608413863) (lf 3440975))) (node (node (node (lf 13624270987) (lf 102264245534736) (lf 13624270987) (lf 13624270987)) (lf 106114751783085) (lf 62128917192777) (lf 16040943791)) (node (node (lf 30238247673875) (lf 16107044899) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957927) (lf 119311441649815) (lf 13872528070710125068344)) (node (node (lf 794649) (lf 136353267253326) (lf 794649) (lf 794649)) (lf 139100906021021) (lf 121510733389981) (lf 3309861)) (node (lf 1400875) (lf 14564270217) (lf 66528037642313) (lf 3473755))) (node (node (node (lf 43433863553039) (lf 12885426200) (lf 43433863553039) (lf 43433863553039)) (lf 8855301943827497320616) (lf 47834460741651) (lf 1085498367919587536)) (node (node (lf 117659959222418) (lf 12214362166) (lf 117659959222418) (lf 117659959222418)) (lf 94300641436780481642561560) (lf 66526426882121) (lf 14020102025498287898684)) (node (node (lf 1400995) (lf 138553095848026) (lf 1400995) (lf 1400995)) (lf 106115490054320) (lf 6376054863) (lf 3309875)) (node (lf 129205167055019) (lf 129206509461643) (lf 1925227) (lf 3539303)))) (node (node (node (node (lf 1543626759) (lf 3473779) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 14832738445) (lf 68727060930667)) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (lf 133602945163411) (lf 5973385299) (lf 133605831098546)) (node (node (lf 120409073868939) (lf 136351925076026) (lf 120409073868939) (lf 120409073868939)) (lf 1414162721943142426) (lf 122610379350171) (lf 8658034753)) (node (node (lf 127005338443943) (lf 136355146301546) (lf 127005338443943) (lf 127005338443943)) (lf 56630687948871) (lf 133056612294818) (lf 3547567))) (node (node (node (lf 109962438189190) (lf 3359103) (lf 109962438189190) (lf 109962438189190)) (lf 1071953480082833550) (lf 8781587041621250719886) (lf 139104396091565)) (node (node (lf 14161191059) (lf 13825064995) (lf 14161191059) (lf 14161191059)) (lf 16443154611) (lf 48934106587207) (lf 139104933028021)) (node (node (lf 990895282651824268) (lf 786499) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723839311917) (lf 68725718605909) (lf 3514795)) (node (lf 7046832169) (lf 5436416071) (lf 1071984270166999238) (lf 3162451))) (node (node (node (lf 86321394720907) (lf 9664462864) (lf 86321394720907) (lf 86321394720907)) (lf 97318524493969) (lf 132505178595529) (lf 8855513644349823500462)) (node (node (lf 30238247673863) (lf 16644333688) (lf 30238247673863) (lf 30238247673863)) (lf 101167352135830) (lf 122609976533143) (lf 136905641107641)) (node (node (lf 4362313753) (lf 14362124374) (lf 4362313753) (lf 4362313753)) (lf 139101174472877) (lf 1135028616763703500) (lf 3326251)) (node (lf 32438747488267) (lf 50033081294923) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 3154239495) (lf 14630469656) (lf 3154239495) (lf 3154239495)) (lf 1466419) (lf 63227757748243) (lf 1085497268139327664)) (node (node (lf 1269787) (lf 12214599734) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 66526963769417) (lf 139104127525053)) (node (node (lf 10773348927599370633250) (lf 16107044960) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 106115490054320) (lf 14967070927) (lf 3473719)) (node (lf 8633859947400709554314) (lf 1053962173263995018) (lf 1630362445917470794) (lf 3441003)))) (node (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (lf 25841409253391) (lf 44535523139655) (lf 68726792478765)) (node (node (lf 7674638247921714299016) (lf 128653330300956) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929043885775664726162) (lf 7852466261) (lf 68727329415253)) (node (node (lf 981886983818403978) (lf 117660629778496) (lf 981886983818403978) (lf 981886983818403978)) (lf 102816351084699) (lf 122610245066955) (lf 3162371)) (node (node (lf 100617059360903) (lf 138554572243056) (lf 100617059360903) (lf 100617059360903)) (lf 98531217785703672605851654) (lf 958565) (lf 3293509))) (node (node (node (lf 5033287691) (lf 3473791) (lf 5033287691) (lf 5033287691)) (lf 35737416622121) (lf 1712209) (lf 1135037413930401964)) (node (node (lf 12013756563) (lf 14631067738) (lf 12013756563) (lf 12013756563)) (lf 16443220149) (lf 12617996333166656897046) (lf 1117027414004367540)) (node (node (lf 1812127759) (lf 117661569302606) (lf 1812127759) (lf 1812127759)) (lf 106115557187765) (lf 68725987057741) (lf 3244315)) (node (lf 15637749927) (lf 7047159881) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 112710479126669) (lf 136349106503696) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 132505178546321) (lf 13577380161132188991568)) (node (node (lf 5838659603) (lf 113261375242286) (lf 5838659603) (lf 5838659603)) (lf 31339772813337) (lf 972895731106496662) (lf 136905573990584)) (node (node (lf 6509764625) (lf 136353804124246) (lf 6509764625) (lf 6509764625)) (lf 9298023808194401697964) (lf 1826911) (lf 3457327)) (node (lf 90068884478223274941366282) (lf 58829979607051) (lf 136905372803273) (lf 3162467))) (node (node (node (lf 96216999387275) (lf 15704342552) (lf 96216999387275) (lf 96216999387275)) (lf 63225475784723) (lf 102158438020455122562727954) (lf 1666395641519816786)) (node (node (lf 3959644179) (lf 131953610063926) (lf 3959644179) (lf 3959644179)) (lf 864792845495992488) (lf 136903762043081) (lf 139104060407996)) (node (node (lf 1482921) (lf 15435874405) (lf 1482921) (lf 1482921)) (lf 811075) (lf 6510321753) (lf 3359035)) (node (lf 4094009387) (lf 6241755211) (lf 131407546245323) (lf 3244397))))) (node (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 14832738507) (lf 131407411765419)) (node (node (lf 113811198697611) (lf 10469269532) (lf 113811198697611) (lf 113811198697611)) (lf 92487031319405306755432466) (lf 120410953375891) (lf 134706483716275)) (node (node (lf 85232590957988797898440714) (lf 117660227125306) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1116998273120764072) (lf 51133398278171) (lf 1949918)) (node (node (lf 56628003282983) (lf 16912449637) (lf 56628003282983) (lf 56628003282983)) (lf 1745097) (lf 63229100089443) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 97318524510375) (lf 12322848423038629232654) (lf 139104396091627)) (node (node (lf 3422740499) (lf 12214255651) (lf 3422740499) (lf 3422740499)) (lf 4094074931) (lf 14295916693) (lf 112434676543674628493180980)) (node (node (lf 121506572230797) (lf 128655746220096) (lf 121506572230797) (lf 121506572230797)) (lf 102816283967642) (lf 990912328639266970) (lf 3285391)) (node (lf 8486322024707362447522) (lf 127008023109831) (lf 1612345848116068390) (lf 3244363))) (node (node (node (lf 13624254603) (lf 10939924496) (lf 13624254603) (lf 13624254603)) (lf 62126769446929) (lf 53331750412305) (lf 16175194287)) (node (node (lf 116560313360530) (lf 15436374118) (lf 116560313360530) (lf 116560313360530)) (lf 1396146674501828630) (lf 119311441748119) (lf 66528305946681)) (node (node (lf 794653) (lf 128656685744206) (lf 794653) (lf 794653)) (lf 139100906021045) (lf 139103053766869) (lf 3178789)) (node (lf 15637881001) (lf 15638077641) (lf 62129454243881) (lf 3359067))) (node (node (node (lf 1171471) (lf 11677319192) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 1728595) (lf 132507192074417)) (node (node (lf 118209782145171) (lf 138550143057966) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136281) (lf 66526426882133) (lf 14020102025498824900700)) (node (node (lf 417827) (lf 128657491050586) (lf 417827) (lf 417827)) (lf 11806492703664571351088) (lf 6376087639) (lf 3244337)) (node (lf 129205167038635) (lf 129207314784459) (lf 1080992019110232232) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 927837190414786698) (lf 105563585773596) (lf 927837190414786698) (lf 927837190414786698)) (lf 133603213615283) (lf 1089988771796639890) (lf 134156727763122)) (node (node (lf 120407060603019) (lf 126456320278586) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272303001642) (lf 12765570287405265141786) (lf 8658067521)) (node (node (lf 88859811120682653817520134) (lf 136354877866086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 47834058006599) (lf 133606435250403) (lf 3350935))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (lf 131403384971431) (lf 131405532717199) (lf 139104127639725)) (node (node (lf 5570453523) (lf 12885426211) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 14832803989) (lf 139104664576213)) (node (node (lf 990895282651873428) (lf 138551351017536) (lf 990895282651873428) (lf 990895282651873428)) (lf 68723570860077) (lf 53332555817037) (lf 3416479)) (node (lf 3288670247) (lf 1035941177416278150) (lf 131407143526599) (lf 3457359))) (node (node (node (lf 11476885643) (lf 105562780467216) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 62128917192721) (lf 16040911055)) (node (node (lf 47830433718291) (lf 16107462768) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957911) (lf 122609976631495) (lf 13872528070709319761976)) (node (node (lf 532497) (lf 138552290541646) (lf 532497) (lf 532497)) (lf 106115557138589) (lf 139103053766813) (lf 3326245)) (node (lf 32438747504683) (lf 15638012041) (lf 66528037642281) (lf 3490139))) (node (node (node (lf 3154239499) (lf 548888) (lf 3154239499) (lf 3154239499)) (lf 8855234388183685070992) (lf 63228026200147) (lf 1085498367919587504)) (node (node (lf 117659959222406) (lf 113261912113206) (lf 117659959222406) (lf 117659959222406)) (lf 106115288719541) (lf 66526426882073) (lf 139104664527069)) (node (node (lf 1466531) (lf 827488) (lf 1466531) (lf 1466531)) (lf 12953551032) (lf 778327) (lf 3359031)) (node (lf 129205167022219) (lf 129207314768011) (lf 59930565173323) (lf 3309929)))) (node (node (node (node (lf 2617368583) (lf 3506547) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488486540) (lf 15906480269) (lf 62129722712141)) (node (node (lf 114910844559501) (lf 10469769244) (lf 114910844559501) (lf 114910844559501)) (lf 133603213598867) (lf 6241820755) (lf 2007157)) (node (node (lf 837755303000948874) (lf 138550948364346) (lf 837755303000948874) (lf 837755303000948874)) (lf 103916399648939) (lf 121510733439179) (lf 8657969249)) (node (node (lf 100616656707719) (lf 138554169589866) (lf 100616656707719) (lf 100616656707719)) (lf 47834057990151) (lf 827491) (lf 3178821))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (lf 1071952929991475342) (lf 8781650092566125297806) (lf 132507057627309)) (node (node (lf 10403111059) (lf 13825761358) (lf 10403111059) (lf 10403111059)) (lf 12685090997) (lf 48934106587159) (lf 136905641074869)) (node (node (lf 221207) (lf 15704342595) (lf 221207) (lf 221207)) (lf 95507501207548606221221916) (lf 68725718605901) (lf 3547567)) (node (lf 7046897705) (lf 5973286983) (lf 1071984270166999206) (lf 3277139))) (node (node (node (lf 95117487743115) (lf 126453501706256) (lf 95117487743115) (lf 95117487743115)) (lf 132503030849705) (lf 114912858284177) (lf 1974385)) (node (node (lf 47830433718279) (lf 16912449571) (lf 47830433718279) (lf 47830433718279)) (lf 101167352037526) (lf 999917878962176198) (lf 136904835801273)) (node (node (lf 6509797401) (lf 126458199326806) (lf 6509797401) (lf 6509797401)) (lf 139101174472861) (lf 995415378645057692) (lf 3359023)) (node (lf 58827831894059) (lf 58829174317131) (lf 132506789404841) (lf 3375457))) (node (node (node (lf 5301723143) (lf 786456) (lf 5301723143) (lf 5301723143)) (lf 32439284441139) (lf 63228026183699) (lf 1990771)) (node (node (lf 3959660571) (lf 12214640694) (lf 3959660571) (lf 3959660571)) (lf 136901614297257) (lf 66526963769369) (lf 139104597410012)) (node (node (lf 1384611) (lf 16241279072) (lf 1384611) (lf 1384611)) (lf 581699) (lf 14967038159) (lf 3506487)) (node (lf 8633913990596238000266) (lf 1053962173398212746) (lf 1630362445917470762) (lf 3457387)))) (node (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 1360113478899417126) (lf 43435743043599) (lf 68727060930637)) (node (node (lf 936845489248256140) (lf 131951865233436) (lf 936845489248256140) (lf 936845489248256140)) (lf 8929061900174174208146) (lf 7852499029) (lf 68727329415221)) (node (node (lf 981886983751221386) (lf 119859653066816) (lf 981886983751221386) (lf 981886983751221386)) (lf 103366643826858) (lf 120410684874907) (lf 3187075)) (node (node (lf 127005875364007) (lf 136355683172466) (lf 127005875364007) (lf 127005875364007)) (lf 98531217821732469624815622) (lf 1892455) (lf 3342661))) (node (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (lf 62125695688745) (lf 62127843434573) (lf 1135039063399170220)) (node (node (lf 14161240211) (lf 786467) (lf 14161240211) (lf 14161240211)) (lf 16443154581) (lf 12617996333166656798742) (lf 1135041812513849524)) (node (node (lf 1288081172219478030) (lf 119860592590926) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 106115557187757) (lf 68725987057693) (lf 3408159)) (node (lf 12416589993) (lf 14027399367) (lf 1071983720075411622) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 138548129792016) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607917) (lf 1080978823360118984) (lf 13577380161132188991536)) (node (node (lf 47832446984211) (lf 117659421818926) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 999917878962077846) (lf 1121530463204868280)) (node (node (lf 6510092313) (lf 138552827412566) (lf 6510092313) (lf 6510092313)) (lf 9298010295745849426076) (lf 6510338139) (lf 3506479)) (node (lf 102816082665643) (lf 99739700883462732043010058) (lf 136905372803241) (lf 3309923))) (node (node (node (lf 113809185431691) (lf 16107044888) (lf 113809185431691) (lf 113809185431691)) (lf 32439284424723) (lf 120410953392339) (lf 1666395641519816754)) (node (node (lf 6107127827) (lf 136351656640566) (lf 6107127827) (lf 6107127827)) (lf 9150449853405433594024) (lf 119311374647496) (lf 1139544861982818492)) (node (node (lf 1482925) (lf 15704342629) (lf 1482925) (lf 1482925)) (lf 630857) (lf 6510321745) (lf 3391803)) (node (lf 4094042157) (lf 7315497035) (lf 131407546245291) (lf 3342701))))) (node (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 15906480331) (lf 1071986469458690250)) (node (node (lf 113811198697607) (lf 10940022812) (lf 113811198697607) (lf 113811198697607)) (lf 102816619602099) (lf 133605092909203) (lf 134706483585203)) (node (node (lf 102814874558611) (lf 119859250413626) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 12765570287955625001034) (lf 8658067577)) (node (node (lf 56628540153895) (lf 128658296356966) (lf 56628540153895) (lf 56628540153895)) (lf 1745101) (lf 106993846205060452603936802) (lf 3244349))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 97318524510351) (lf 122609573945547) (lf 132507057873101)) (node (node (lf 5570224147) (lf 12215148598) (lf 5570224147) (lf 5570224147)) (lf 7852171315) (lf 14832836821) (lf 139104933028083)) (node (node (lf 121508719730843) (lf 131954281152576) (lf 121508719730843) (lf 121508719730843)) (lf 1548349) (lf 999919527894007962) (lf 3293443)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 1612345298024710182) (lf 3342667))) (node (node (node (lf 10403045515) (lf 95667175669776) (lf 10403045515) (lf 10403045515)) (lf 91880723694654925561987088) (lf 62127843434513) (lf 16040943847)) (node (node (lf 1237015) (lf 15704342563) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 122610110881991) (lf 13872528070710125199448)) (node (node (lf 204817) (lf 131955220676686) (lf 204817) (lf 204817)) (lf 103916399599773) (lf 121510733455517) (lf 3227941)) (node (lf 15637749897) (lf 14027399305) (lf 66527500755017) (lf 3391835))) (node (node (node (lf 3154255887) (lf 12214255640) (lf 3154255887) (lf 3154255887)) (lf 132504104607889) (lf 50033618231379) (lf 132507191877809)) (node (node (lf 118209782145159) (lf 102266795671606) (lf 118209782145159) (lf 118209782145159)) (lf 66524279119897) (lf 66526963769431) (lf 14020102025498824900668)) (node (node (lf 811043) (lf 131956025983066) (lf 811043) (lf 811043)) (lf 106115557171377) (lf 6376087631) (lf 3162419)) (node (lf 129204227498123) (lf 129207314800843) (lf 1117020816129196200) (lf 3457383)))) (node (node (node (node (lf 89070240874630) (lf 3391859) (lf 89070240874630) (lf 89070240874630)) (lf 12684992653) (lf 14027432077) (lf 1071985919098699946)) (node (node (lf 927837190414786694) (lf 10469531676) (lf 927837190414786694) (lf 927837190414786694)) (lf 102816619585683) (lf 1089990970819895442) (lf 1099011914909499570)) (node (node (lf 120409073885339) (lf 128655343566906) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272303001626) (lf 122610379350227) (lf 8658034801)) (node (node (lf 100617059377319) (lf 138553901154406) (lf 100617059377319) (lf 100617059377319)) (lf 56630151028807) (lf 128658297348258) (lf 3375425))) (node (node (node (lf 110510650499207) (lf 3441021) (lf 110510650499207) (lf 110510650499207)) (lf 1071953480082866342) (lf 8781650092566125297862) (lf 130307900154029)) (node (node (lf 82814444134824463330082835) (lf 12886237248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12416622771) (lf 16443416725) (lf 139104664576181)) (node (node (lf 990895282651873420) (lf 13825065027) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723570860061) (lf 68725987057755) (lf 3449251)) (node (lf 3825541159) (lf 1035945575462789254) (lf 131407143526567) (lf 3490127))) (node (node (node (lf 13624369291) (lf 113259361976336) (lf 13624369291) (lf 13624369291)) (lf 132503030849709) (lf 132505178595533) (lf 16040911023)) (node (node (lf 3691192343) (lf 16241680498) (lf 3691192343) (lf 3691192343)) (lf 100617327796375) (lf 122609976631447) (lf 136905641238745)) (node (node (lf 794641) (lf 119861129461846) (lf 794641) (lf 794641)) (lf 139101174472885) (lf 139103053717661) (lf 3162407)) (node (lf 58827026571307) (lf 8560262142083443769480) (lf 108807751488355205353373736) (lf 3539291))) (node (node (node (lf 5301723147) (lf 13825064984) (lf 5301723147) (lf 5301723147)) (lf 8855301943827497320592) (lf 63228026216531) (lf 1085498367919390896)) (node (node (lf 5972893719) (lf 117659958689846) (lf 5972893719) (lf 5972893719)) (lf 136901614297269) (lf 66526963769429) (lf 139104664527037)) (node (node (lf 1859747) (lf 15435874400) (lf 1859747) (lf 1859747)) (lf 12953551024) (lf 778319) (lf 3408183)) (node (lf 6862972516324592599178) (lf 981897982156300426) (lf 59930564976683) (lf 3359083)))) (node (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 8707854109071898132620) (lf 62129722712109)) (node (node (lf 792713258540826760) (lf 10469810204) (lf 792713258540826760) (lf 792713258540826760)) (lf 6863008549520194945170) (lf 7852433491) (lf 68727597867123)) (node (node (lf 981870491076804746) (lf 12885450816) (lf 981870491076804746) (lf 981870491076804746)) (lf 103916399648923) (lf 121510733439131) (lf 8657969217)) (node (node (lf 127005875314855) (lf 133057014022256) (lf 127005875314855) (lf 127005875314855)) (lf 56630151012359) (lf 860261) (lf 3195205))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 8781650092566125265038) (lf 139104127393965)) (node (node (lf 12013723795) (lf 14362632278) (lf 12013723795) (lf 12013723795)) (lf 12416622741) (lf 47834326425623) (lf 139104664330421)) (node (node (lf 221199) (lf 16107044931) (lf 221199) (lf 221199)) (lf 95509714816837451367415836) (lf 68725718605853) (lf 3383707)) (node (lf 11879653543) (lf 7047028807) (lf 8781695141208057757862) (lf 3293523))) (node (node (node (lf 95118293049483) (lf 128652524994576) (lf 95118293049483) (lf 95118293049483)) (lf 106114751783057) (lf 132505178595473) (lf 70926084186217)) (node (node (lf 47832447000599) (lf 16912769148) (lf 47832447000599) (lf 47832447000599)) (lf 100617260679318) (lf 8191327264458147414166) (lf 136905574121688)) (node (node (lf 6510092317) (lf 128657222615126) (lf 6510092317) (lf 6510092317)) (lf 139100905971869) (lf 1135028616763703452) (lf 3408175)) (node (lf 58827026554891) (lf 58829979639883) (lf 136904835915977) (lf 3490145))) (node (node (node (lf 43433863536647) (lf 827416) (lf 43433863536647) (lf 43433863536647)) (lf 63225610018867) (lf 102157552558725185994768402) (lf 64329148424243)) (node (node (lf 6107144219) (lf 126456051843126) (lf 6107144219) (lf 6107144219)) (lf 136902151184565) (lf 66526426767385) (lf 139104597409980)) (node (node (lf 1417379) (lf 16643981408) (lf 1417379) (lf 1417379)) (lf 614467) (lf 122610177982670) (lf 3522871)) (node (lf 1417261) (lf 1679437) (lf 1630362445917274154) (lf 3506539)))) (node (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417102) (lf 12322848423588720623686) (lf 68727060930605)) (node (node (lf 936845489248256136) (lf 136349911810076) (lf 936845489248256136) (lf 936845489248256136)) (lf 8929061901273685835922) (lf 14564368595) (lf 68727597867093)) (node (node (lf 1286173) (lf 12885688384) (lf 1286173) (lf 1286173)) (lf 103366643826842) (lf 999920078253867210) (lf 3195139)) (node (node (lf 127005338427527) (lf 138554706460786) (lf 127005338427527) (lf 127005338427527)) (lf 118211393167559) (lf 57731273482279) (lf 3211591))) (node (node (node (lf 5033385995) (lf 3539327) (lf 5033385995) (lf 5033385995)) (lf 35737416622097) (lf 53331750412361) (lf 16175194347)) (node (node (lf 14161436819) (lf 1335392) (lf 14161436819) (lf 14161436819)) (lf 9002857885867424759956) (lf 12617996332616565440534) (lf 1135043461982617780)) (node (node (lf 237593) (lf 13825212494) (lf 237593) (lf 237593)) (lf 106115557187741) (lf 68725718556701) (lf 3473695)) (node (lf 11879653513) (lf 14564270279) (lf 1908841) (lf 3473751))) (node (node (node (lf 112711552966797) (lf 10469212184) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 941365585509941392) (lf 13577380161132188794928)) (node (node (lf 3691175943) (lf 11677728814) (lf 3691175943) (lf 3691175943)) (lf 35737953558553) (lf 999917328870719638) (lf 136904768684216)) (node (node (lf 6510092305) (lf 14630518874) (lf 6510092305) (lf 6510092305)) (lf 9298023808193998979228) (lf 6510338135) (lf 3522863)) (node (lf 96218878664843) (lf 99740291179273090748661770) (lf 132506789159081) (lf 3342691))) (node (node (node (lf 96216999387271) (lf 16241279000) (lf 96216999387271) (lf 96216999387271)) (lf 63225878470707) (lf 133605092925651) (lf 1666395641519685682)) (node (node (lf 3959644171) (lf 138550679928886) (lf 3959644171) (lf 3959644171)) (lf 1116998273120780468) (lf 136354006204616) (lf 1056863)) (node (node (lf 98967590600866) (lf 16107044965) (lf 98967590600866) (lf 98967590600866)) (lf 696397) (lf 6510288977) (lf 3440955)) (node (lf 7315267629) (lf 6241787981) (lf 130307900334283) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x237a4d1c48309a9 0x23624d2c8530486 0x2132122c243048a 0x91612288470482) (w 0x211e2218561083d 0x23660b081670b45 0x10d24d3c3c30711 0x1f824d4c439077a)) (q (w 0x208c3ac49ab906a 0x25da4d7c7e5135b 0x21e24d8c96f0b82 0x13d443e49b389ea) (w 0x1e424dac99912e6 0x26cc4b747918e6a 0x3cc18f49b3931a 0x26e64118820936f))) (q (q (w 0x200e41088231005 0x16ca410c1031211 0x20d43aa49bb8b1a 0x26f62e086c68eab) (w 0x26fe4b181031219 0x270639b88330e01 0x1b2a4e1c835103d 0x20d441949c585d2)) (q (w 0x272638087d5138f 0x1f9a4e5c8350ef5 0x27362d387e78e62 0x207a4e7c1b905a5) (w 0x274638089c7938e 0x270c3b649d3937a 0x275627a88709387 0x17a24ebc3e70a3d)))) (q (q (q (w 0x7c21b49d98376 0x10dc20189a693b7 0x277e41a880093bb 0x20ce38086611066) (w 0x278622884550711 0x1d0a4f1c4170711 0x20743fd47438e6a 0x18861c086210f32)) (q (w 0x8723fdc1eb0469 0x1d5440049e58316 0x27a6276887493cf 0xb4a4f5c2910639) (w 0x20f438049ed860a 0x27c63a0873313df 0x1cfe3ad88070e7d 0x257a4eec9dd0871))) (q (q (w 0x87a4f9c5630ad2 0x53442949f583aa 0xa54007414d82a2 0x20943b349f782da) (w 0xa0e0b982830e8a 0x1afa3b3c2e10585 0xcac37349f98572 0x19724fdc7070d42)) (q (w 0x13724fec23d0b9a 0x1f824ffc3bd0786 0x200c32e47e193be 0x1c1c30985c10d9a) (w 0xeb422783889007 0xc9c4db4a01877a 0x280e1578296936f 0x281610182070ded))))) (q (q (q (q (w 0x1a32503c6250cd5 0x18943034a098d4e 0x28363ec87d69417 0x20ec3d6c8070f59) (w 0xdc2507c7010846 0x1f643d74a1184c6 0x1dc2509c75d0f5f 0x20d43e2472f8e5e)) (q (w 0x1e0e39987828f8b 0x1f3250ac82d0ef9 0xd2c4bc47838f06 0x1c344bc4a179212) (w 0x22ee45d800e9433 0x3a50dc7c51051 0x22bc0074a1d91ae 0x287e45f800e915f))) (q (q (w 0x1e72455c8ab001d 0x1d341c08a218e56 0x28961d2842e9447 0x1d6a41cc8390e01) (w 0xb641634a278e62 0x46c00481189453 0x46e41a876c8233 0xc3a3b6c9c3058d)) (q (w 0x1ccc3ba4a2b84e6 0x1ef641187bc945b 0x202a3ddc8350f75 0x3a517c6610e6a) (w 0x201c41d48a7914e 0x8843adc7010eb6 0x28ce39a875e9463 0xd4c51ac24b06dd)))) (q (q (q (w 0x28e62a48388946f 0x23cc47784e711f9 0x28f63dd87d49477 0x1d0251fc82d1055) (w 0xb844bb47338e66 0x5fa3a0c8f3123e 0x235c4728a418496 0xa1439287689487)) (q (w 0x94447247258e92 0x22dc0bf47699486 0x23963ca8380916f 0x1d3246bc8d702fd) (w 0x1b6a395c1730e56 0x944520474d8d4e 0xdac100831c9483 0xd0418f4a43867a))) (q (q (w 0xc7c026831c948b 0x29260f5860a948f 0xdaa525c6510e09 0x28543b74a4d84b2) (w 0x2946164830f149f 0x1ea2529c6a70d15 0x20b43e34a55906a 0x1c34383892a94af)) (q (w 0x296e35386d694b3 0x2976385870712ed 0x297e387871512ed 0x298648f87111255) (w 0x298438c871312ed 0x64c2ea85ba94c3 0x23cc38888fc94c7 0x1dc64d6877094cb)))))) (q (q (q (q (q (w 0xd4c4d6c25d06dd 0x220c384887c94cf 0x5a40b682d094d3 0x29b615882d094d7) (w 0x8a65358a410452 0x29023d5c8230f55 0x2906535819d14da 0x1692535c3e90a3d)) (q (w 0x1f843304a6d8b82 0x228e451800e8fc3 0x254245ac8b5001d 0x25ba537c56d0ac6) (w 0x16144b84a718ac6 0x29d62b1897514e7 0x263245fc563117d 0x19c253bc96f0e22))) (q (q (w 0xd640984a019402 0x5a40d34a798aa2 0x19b41e285e6834f 0x3d444c4a7b8cde) (w 0x1f6441e4a7d921a 0x25cc3888998907b 0xa1c18e4a5f94be 0xf243384a7f8676)) (q (w 0x1cc44024a818786 0x25e429b895e9507 0x8443054a85912a 0x103431e4a878406) (w 0x1fbe41a87ee9513 0xc421d4c3a9086d 0x2a361978a8b83aa 0xbfe181817b05fd)))) (q (q (q (w 0xc0e0bc817d0601 0xfca408c8231021 0x20d44064a8f8806 0x149c20283f0901b) (w 0x6e40d248358a42 0x23c40c589629523 0x203c416876e9527 0x2a5e40f86cc952b)) (q (w 0x2a6615782b5063d 0x7ca54dc7710445 0x2a7618f83250406 0x1d1454fc8250e35) (w 0x75c550c1730002 0x158c4b84aa3839e 0x2a9e27a86ca954b 0x207a554c82d101d))) (q (q (w 0x7541114aab901a 0x2abe1748874955b 0x23cc558c2e510e9 0x264c17089249567) (w 0x1c7438d8000956b 0x1c761de83ae8e37 0x10da55bca150fc5 0x1a5c33f4ab9804e)) (q (w 0xb1c4e186cc9577 0x10e438e84349387 0x2af641687568e3b 0xb844404abf8efa) (w 0x5a40d24ac185be 0x244c0ea88e2834b 0x135e1c584d69587 0x88a562c4530711))))) (q (q (q (q (w 0x1cd43c24ac78316 0x1e1634b86e88e6b 0x169a553c2e5154d 0x5bc2c84ac98316) (w 0x2b2e19489188b23 0x24224e5c9cb1051 0x13c3074acd864a 0xf9c21c4acf809a)) (q (w 0x2b4e2b7893e95a3 0x2b56024804b0c1d 0x1b3254bc5c1152d 0x18943044ad78b82) (w 0x1ea64ef87a895b3 0xf9c4efc56315a5 0x1a5437a4ad393e6 0x2b7613f890895b7))) (q (q (w 0x198256fc2e510dd 0x293c1614ae1889a 0x2b9631286f495c7 0x23ca573c56310e9) (w 0x151451c4ae98ac6 0x3a575c51f1473 0x12a435d48bf917e 0x203e55e880e95db)) (q (w 0x2b6e33d861115b5 0x237a577c5170641 0xe7c51c4af18ac6 0x201c3fa4af38a3e) (w 0x1bd257bc78115eb 0x8c257cc6fb0576 0x8c257dc2030412 0xaec35d4afd836e)))) (q (q (q (w 0x1be257fc6fb0dea 0x9fc1874b01869e 0x2c160ea85f69607 0x7542fb8af70621) (w 0x2c2641687f0960f 0x2bdc2fa4b0b8ede 0xbc41b54af78622 0x19a63348638961b)) (q (w 0x1cb4193877d0621 0xc9c30886fa961f 0x2c4e39a830c9623 0x87a58ac5d30cd5) (w 0x6042db49e793ce 0x1fc655e87f0962f 0x1bea55ec18b0585 0x20943d94b198956))) (q (q (w 0x1e8a58dc7950f67 0x5ac54e47a3904a 0xd0437c4a9d864a 0x2c7e11b865e963b) (w 0x1baa56bc6ff15ad 0xb944954b218c26 0x13641df83ac9647 0x120c2934b2589be)) (q (w 0x2ca6309865e964f 0x10e2411c8230fc9 0x2892595c64d074a 0x129c1c44a258c9a) (w 0x840148430965b 0x2cc61cf842e965f 0x179a599c4050a41 0x2cd6335866f0382))))))) (q (q (q (q (q (q (w 0x1c12214c4290e09 0xe9c26f4b378c86 0x2cee13982d69673 0x164259ec1790609) (w 0x1af259fc60d0c8e 0x2d0636b86df0572 0x197410e859f0be9 0x1cc440087570fea)) (q (w 0x1df43c087370e5a 0xcbc30983110ef6 0x1c12396c1d50dfe 0x13b436547318ab6) (w 0x9ba3bdc6970e6f 0x2492137c27102f2 0x17ca138c9230b0a 0x16fc36f4adb95b6))) (q (q (w 0x2d1615782fa9687 0x1b5c36d81c50bc9 0x2d260e086de968f 0x197a5a5caf50bed) (w 0x289c10f4b4d93ce 0x1d7e517875e969f 0x28be16981b9034d 0x218c0074b5185ae)) (q (w 0x2d4e11b837090c7 0x2d561b882b506dd 0x2d5e0bd817d04da 0x1e525acc771058d) (w 0x2a7e1c08001153e 0x280c14b82b106d9 0x193c325858e96b7 0x9d413e8aa096bb)))) (q (q (q (w 0x62c3f085a296bf 0xaec35f47e18b82 0x1f825b1c6f116c3 0x5d400747e18dfe) (w 0xdb40de830082eb 0x75457b4b6586de 0x2da62c1868a96cf 0xc925b5c5bf0db1)) (q (w 0xbc41b64b6d8522 0x288e511817296df 0x2dc61b8820906d9 0x1bd25b9c4a90de9) (w 0xc41c44b758d4e 0x1c2c38c892c8063 0x155c1c3855896ef 0x15663ec88088aaf))) (q (q (w 0x148a404c29105ad 0x1a225bcc54907ca 0x12042908b7b8956 0x2dfe1f3842e96fb) (w 0x13ec36b4b818c92 0x71436d4b838bc2 0x1c940b94b858dae 0x2cce59985268e4b)) (q (w 0x1cf25c3c2910d25 0x1c644b9473d905a 0x1c044e386ca9713 0x20da5c6c6971717) (w 0x1c042838b8f94ae 0x1574385852f1723 0xf4c1ec8a9e9727 0xf141de85ba972b))))) (q (q (q (q (w 0x2e662c68688972f 0x148428f804f07e1 0x2e76208863a9737 0x2e7e2fc830b0d01) (w 0x17ca5d0c2630cd9 0x17443384ba38c26 0x1cf639e87c6974b 0x119e2388467153d)) (q (w 0x201c3e3c83b0e01 0x19ac1068b9c9077 0x201c3e54ba78ce2 0x17e428387f58fea) (w 0xaec18e480787ae 0x50442f4ba98566 0x640194bab9082 0x137a00cc0a1013a))) (q (q (w 0x8d25d6c575074a 0x2ebe3288afd95fa 0x1f5a5d8c62b0c0d 0xa4434545598ab2) (w 0x2ece0a588648faf 0xb14516ca2d0f81 0x2ece5d988de976b 0x2db25dbc4430cb5)) (q (w 0x9841b84bb983da 0x2ef61aa836c9777 0x20b441bc8370e01 0x1f02415c82b105b) (w 0x136a41ec701107a 0x20ac3724bbf875a 0x1e763ce83809783 0x1c120e1c1c306e1)))) (q (q (q (w 0x1f643e04bc38c92 0x2f160f689f68f83 0x1c041898735107d 0x1dde3c98776978f) (w 0x1e4e38082c5107e 0x9e26a802709b1 0x2f2621a8023085d 0x16024e4c9c90b01)) (q (w 0xdc22acc65b0ab2 0x7141b84bcb85b2 0x201641d8804979b 0x98c1b7483b8cb6) (w 0x2f463bb82c8979f 0x2f4e01383ad09a9 0x69a5eac2f50dbd 0xb441698bd7804a))) (q (q (w 0xb4c0bd8bd697b3 0x2f5e4fc86bf05a2 0x1b325edc63f0e09 0x20943ca4bdd93a2) (w 0x16823cac3810fb6 0x6f416a4bdf8b82 0x2f8e17882d097c3 0x17642da81b90dbd)) (q (w 0x2f9e323870497cb 0x27223ccc7990701 0x27642de49c98886 0x20b43be49d98b66) (w 0x1b5a416c3110efb 0xf443054be98ba2 0x1b4c1694beb8396 0x2fbe081831297db)))))) (q (q (q (q (q (w 0x142a5f8c1bb0bc9 0x28f42c04bf38206 0x1e6c1c04a3d897a 0x2fd62b487008f37) (w 0xb945fa89c70d99 0x2fd62c18688938f 0x1a2434982b30d7d 0xe04510875097ef)) (q (w 0x7fe0ff86208ea3 0x1f32510cb1b0701 0x44c29347cd8fb2 0x2fe607182c49637) (w 0x1bd25fdc63f1669 0x1441f74bfd8a8a 0xc3a5ffc6090c0e 0x1eac3f24c018efa))) (q (q (w 0xe2c06384da8f57 0x300e193836a8fcb 0x2e3e3808b8f0a11 0xcfc18f4c0581f2) (w 0x30260e2836a980f 0x1352605c393083d 0x17443354c0d874a 0xb4c01282d0981f)) (q (w 0x304e02783ee9823 0x163a60ac2f30db5 0x5b414e458f82de 0x68e0b481a2853b) (w 0xa6a2c9c16f0b25 0x5ac0f7429b82da 0x7c60b581f083df 0x7ca0fac16b03e9)))) (q (q (q (w 0x5a40d441f382d6 0xa7e0b6829e8353 0xa5a14cc16d0531 0x5b4501429782da) (w 0x2c9e2b88b269407 0x2a42512c5751449 0x5bc5ae4a9182d2 0x2d8e2558b6296bb)) (q (w 0x76a5c4c7171711 0x1c3c4de41db82c6 0x1a962cd86a4937b 0xf821cec3750739) (w 0xddc1ef43e186ee 0xf761bb83dc87bf 0x1a8a2e7c5970b9d 0x59414246a38b36))) (q (q (w 0x188e2cc8622850b 0x11da23dc37908f5 0xde423c447786f2 0x7660b181d888f3) (w 0xe6a0c6c1610319 0xdd41cc439b86ea 0x16260b385888733 0x162a2c3c1670b0d)) (q (w 0x17c53c458b82ce 0x29ae2b98a6a94f3 0x2a9a59cc5751671 0x15cc4eb4aa78e22) (w 0x27f638789fc93af 0xa0a5adc16d16b5 0xd9c520428382ca 0x2a8e0b18aa29483))))) (q (q (q (q (w 0x119a5cac3771729 0x157c51e446786f2 0x156638a85588abf 0x2393c7270001) (w 0x1c7c00047298e52 0x1c8639080008e3f 0x2ba000c7230001 0x1d140b940af8e72)) (q (w 0x1ce63a381728e47 0x5ca3a2c74902e5 0x1e5c1c041738e96 0x1c0641f87008703) (w 0x1f6a057c7d9015d 0x20943a74747904a 0x1c7e413871e8e93 0x20621c0c8270701))) (q (q (w 0x2074390474b903a 0x1ce640e87388e43 0x23a7c81d0f31 0x1ffc3a240018ffe) (w 0x1e5e3e987b68e8b 0x1e6a393c7d30e4d 0x1e343a947998fa6 0x1ca63c687288ea7)) (q (w 0x3a0b4c169001d 0x5ac007416f82de 0x5b60b6800e82d7 0x3a0bbc177001d) (w 0x2304007478d9162 0x1ede462800e8f37 0x3a3e9c8cf001d 0x221c00747d9919a)))) (q (q (q (w 0x1ffe469800e8fb7 0x3a40cc8c9001d 0x1c0bf400f908a 0x2e005817e800f) (w 0x1622006c00d02fd 0xdec2c3417f86f6 0x16261bd858a8b0f 0x161a0bfc59502fd)) (q (w 0x16542c445878b2a 0x162e20686688b13 0x1092114c3670451 0x1eb428684bf0276) (w 0x20e43e38a570f7a 0xf5c6054669906e 0x20961668a02903b 0x5b2413c0bf0d15))) (q (q (w 0x122a41fc00b000e 0x20da413c689104e 0xf5c5c8484594ae 0x22c6208866e910f) (w 0x2d42460c04d03e5 0x45a462c0050172 0x2a72464c31f009a 0x1422466c009017a)) (q (w 0x20a452b86e9136e 0x197a467c9c1106e 0x1c9c3b548d3900a 0x26de131800c8ed7) (w 0x2dea51ec6311669 0x128c3494b358942 0x19343824b7b8d16 0x302e32087049723)))))))) (q (q (q (q (q (q (q (w 0x18ea60bc04b07e5 0x30663358671041a 0x306e5d18af50f8d 0x307637c82110c71) (w 0x2fa2199c3330e55 0xe3454f4c1f8d52 0xd441b74c21872a 0x2fd62328bf49847)) (q (w 0x7ca612c0b90915 0x1c4514c278092 0x1a32451c00b001a 0x9cc5b44c2988ca) (w 0x30ae422850a96d3 0x1bea5d3c5d1174d 0xb646014c2d8682 0x234e30988d29807))) (q (q (w 0x222617c4650975 0xc9c1b74089808e 0x2e52619c2371863 0xb641b6447588ea) (w 0x30de11b8bca986b 0x18f258fc611163d 0x30ee3078c39840e 0xb641b54c3d8c0e)) (q (w 0x310606b84ba987f 0x2e52621c02102d1 0x19ea622c395071a 0x1e643f64c478d2a) (w 0x312e3128bfe9893 0x313630f861d1445 0xdba627c32706d9 0x283a628c25d067a)))) (q (q (q (w 0x184c32d4a0f8726 0x307660e86f498a7 0x30f262ac6b10de9 0x18a43364c3d87ce) (w 0x3dc29b850898af 0x231605f88c498b3 0xdba62dc2bb0df5 0x288423c4c5d846e)) (q (w 0xe7600b839c88f3 0x28862a785510711 0x82437d4c5f8df6 0x318e1c384fe98c3) (w 0x2dca3fec72b0ff9 0x319657f8b73894e 0x173433081b10d91 0x31a630986e498cf))) (q (q (w 0x123a635c35506dd 0x123e26e84d50172 0xe8c32085d30b65 0x31be232850898db) (w 0x16ca638c26706dd 0xef43354c738746 0xf143364c758782 0xe7420f4c778cde)) (q (w 0x191c4dd439d8842 0x31e62c686069377 0xaac3524c7b8c8e 0x11fc34446a58d9a) (w 0x1a943634c7d8d5a 0x31fe357868a8d4b 0x32061ff83fb083d 0x107c01d80130e51))))) (q (q (q (q (w 0x29c23d87b90846 0x11da641c4b9097a 0x321633e867b015a 0x321e31383e50c0d) (w 0xf82644c5710e09 0x322e211841f0076 0x281a646c4090131 0xefc27f4a078c7e)) (q (w 0x10041fd85f2991f 0x3246133837287f7 0x31a2649c3a309a9 0xf042da4c698d2e) (w 0xd041904c958b7a 0x32661c286be992f 0x163463c840517fd 0x32761d584dc9937))) (q (q (w 0xc9419082b10535 0x318e1c18c62993f 0x281a650cc7509a9 0x3284651c3c30792) (w 0x1bda650c63f0c4a 0x42c1904ca58d06 0x2ffa654c1ed194f 0x2f42464ca5994a)) (q (w 0x3cc5154cab8a46 0x19ca656c5210d1a 0x3845ca4caf8c22 0x32ce1c984b89963) (w 0x2302466c0bf1199 0x18f265ac31f0402 0x32de307860703ca 0x32e619e81e50641)))) (q (q (q (w 0x10f465dc61d0cb5 0xe141d1848e997b 0x33063188afe997f 0xb421f8c3f10a45) (w 0x151c1c44cc38522 0x104461c4cc58a96 0x1b6261cc6070c1e 0x1e8c4724cc78d2a)) (q (w 0xa40d14c8b9916 0x11941e88ada9993 0x16ca56dc5210a46 0x2e9a664c5b51992) (w 0x138436d4ba78c82 0x176c1c44ccb85b2 0x13ec27c8388999b 0x333e02681ee89f3))) (q (q (w 0x31ca668c5d70b65 0x138c2c04c738bae 0x102c4d34cd38a72 0x176c5a049a7894e) (w 0x32ac28f4cd5870a 0x42608485209957 0x2ec266bc3550df5 0x940744bb187ca)) (q (w 0x1bec18c860c99b3 0x336e1f28b790c56 0xc7419080bb0535 0x2ec43818cda99bb) (w 0x1e9e39487a699b7 0x337e41c88110cf5 0x1692670c5bf0b65 0x339636b8ce38b7e)))))) (q (q (q (q (q (w 0x1b7a673c3590df5 0x18fc2ee866d037a 0x5ec35e4ce98c4a 0x11b423a4ceb8bca) (w 0x11d626385b288db 0x20f641e846f1965 0xc725f6cbed0d15 0x2dd2659c29103ca)) (q (w 0x184c2ac4ced9472 0x97c33945598886 0x33c610886f899df 0x5fa679cc0b0b1d) (w 0xe0c27e47958f2a 0x33de205838899eb 0xc7a67cc0c50261 0x110c6294cfb8522))) (q (q (w 0x1aac146868c98a7 0x11ac3d383e099fb 0x12e401d801306fe 0x1eec42384231906) (w 0x16042af87d514aa 0xd2c2aa40138886 0xdfe3538b750dee 0x2dd21f0c6330ded)) (q (w 0xdaa235c3890c62 0xa445ec455f867a 0x320e00180e88f4f 0x30f461c83871955) (w 0x33fe0e085e49957 0x16ca680c6270711 0xe6a681c64d074a 0x81c0f7437d86fa)))) (q (q (q (w 0x1ad635a86da8737 0x276e1d389db09b9 0x34161c286b1168d 0xf7e47287a307bd) (w 0x31023d1c62d0ded 0x31541c44c4189d2 0xf9c6554c559472 0x341e66285229957)) (q (w 0x34261c2839f091d 0xfac30780490869 0xe043cf43eb8c92 0x34361c285549a17) (w 0x343e2e481870b45 0xa0a688c6770589 0xbcc1b642a38546 0x1e6440d86a29a27))) (q (q (w 0x34562028b2c8d47 0x1a8a617c0c7185d 0x136224dc2ad0936 0x1a22351c48701ca) (w 0x1b9268bc47f0d52 0x19aa24dc6eb0936 0x113c5624d19880e 0x2b162298b30889f)) (q (w 0x18946518b730711 0x289460b84369663 0xac414b4b73874a 0x346e15d836c982f) (w 0x2e8260ccd191831 0x1cf409e4d198baa 0x206e3cc881a9a3b 0x2e42084c4890211))))) (q (q (q (q (w 0x15d438244898ae6 0x137405c8c0c9a3f 0x2762690c3a50aea 0x1b1a691c5b30792) (w 0xe1c6604d25903e 0x19341d08cd09983 0x334620683888743 0x12ea693c3870c71)) (q (w 0x11bc25c4d2988de 0x34b64fb831e9a57 0xc4254bc9c1152d 0x35c16347838f06) (w 0x34c613982d09a5f 0x1b5a699c6b30db5 0x1b5a69ac6f5134e 0x1abc37b4d378dda))) (q (q (w 0x34ee3d787f69a73 0x1b7a69ec777058d 0xae41b64d3f85f2 0x350e10686f69a83) (w 0x1af26a2c23706d5 0x352636c8d478952 0x31326a5c1cb0be9 0x14226a6c6a10d3e)) (q (w 0x16344ec4d4f81f2 0x354e3a086c89aa3 0x355601280b902d1 0x23f26abc15d10cd) (w 0x16343074d5985d2 0x357619786ea9ab7 0x31326afc30306d1 0x10d26b0c5cb0b9a)))) (q (q (q (w 0x2a41414d6388ae 0x3ec07f87289acb 0xc8415883249acf 0x3400588a69ad3) (w 0x35b608783209ad7 0x35aa6b7c259045d 0x52c4334d6b800e 0x33862c18ce09ae3)) (q (w 0x35ce254849f0d11 0x219a6bac07f0465 0x93c11840d181a2 0x35e604284389aef) (w 0x2ebe5d781a90469 0x147a6bdc2b10df1 0x16d26bec523017a 0x127c6124d7f8326))) (q (q (w 0x3096146831c893f 0x183c304840707dd 0x206e40d86a49b03 0xc7a6c1c25b1845) (w 0xd341b64d85852a 0x71c1e680189b0f 0x83437d40198142 0x6ec0d44d898412)) (q (w 0x31e42c68c3a9b17 0x31e61e483889877 0x363614686ab0d15 0x2e8a6c7c6c30dc9) (w 0x64c1174bf597ea 0xc8405d831c9b23 0x3656104866e9b27 0x4ac096820f00c1))))))) (q (q (q (q (q (q (w 0x366607c8a8c9b2f 0x33426cdc047117d 0x19245bf860713fe 0x2cee59d8ae899a3) (w 0x2cea6cec2d715d1 0x203411086810316 0x2cee40588011466 0x10c25b3c32f16cd)) (q (w 0x367e1d38b39003e 0xcbc54689cb1641 0x1be44088c469b43 0x10c2623c3270fe6) (w 0x10da6d1c3a70102 0x2cda6d2c3a70102 0x148259bc9df0ab6 0x1db456b4da79472))) (q (q (w 0x19445388af10316 0x22fa3b6c9df0c9a 0x2b5e53780e501ce 0x156c5848aa915b5) (w 0x1fcc41185a295b7 0x10c46cf80889b53 0x194428f8527134e 0x33ac5a3408989aa)) (q (w 0x21c45f4b419682 0x1a5436e4ceb810a 0xe2420683ea8dbb 0x156c1d3839f117e) (w 0x277c324860714de 0x2b141c443eb95a6 0xfac5bf840d1512 0x1644303860f040e)))) (q (q (q (w 0x156c242848308fa 0x27cc4ef864914de 0x269c26a4a8995a6 0x2bcc4eb864916fe) (w 0x7c02488be958b 0x183c1f58cd10872 0x1214241847d0b22 0x156c3248ad3158a)) (q (w 0xfae4f989df14de 0x197a562c2b30535 0x2a541634af38c22 0x1b7c34a82d90cf6) (w 0x355426e4a958dae 0x129c2904b7f89aa 0x5e41278a7a99a3 0x44c08888be9b57))) (q (q (w 0x331444a8da11212 0x147c4bc80f30a52 0xe7c2158aeb0a4e 0x1bfc2ad84df1672) (w 0x190c4b989f314de 0x2a943288af10ac6 0x2bae4ef87310c92 0x22fc6cf89a7004d)) (q (w 0x156c28c80b50226 0x2bac4f989df14de 0x2b9c172876c9673 0x1db627084f912ee) (w 0x10ac56b84d515d2 0x156c599852707d2 0x190c4b989f314de 0x31c2b189df0e62))))) (q (q (q (q (w 0x1f445f442b95d6 0x2242188d9f1b5b 0x29bc2ad84cb134e 0x2bac05a873113be) (w 0x22621589f30a32 0x28e444a8da112f1 0x22426a839f198a 0x156c2948b391212)) (q (w 0x25cc4f98a6f0dfe 0x194457885630c86 0x277c3988649154a 0x9a044c42b01e6) (w 0x22fc1f18ae90eda 0x224535851f15ae 0x2bac063842b016a 0x156c398864312e6))) (q (q (w 0x158c4f989df14de 0x184c63289788113 0x2aac33d442b8c22 0x2cec32e44cb937a) (w 0x2cbc6d18065134a 0x84431c840d0862 0x1a5c4bc8aff0df2 0x26c421584cb0d2a)) (q (w 0x119437f855b12ee 0x13842b1897508fa 0x147432a84c50986 0x29d4552865115e2) (w 0x27cc04484830c92 0x277c3268a7114de 0x368c0a388528997 0x14742ad86f5081a)))) (q (q (q (w 0x13e44ef89f30112 0x29bc2658ae70ac6 0x32413d80ae8edb 0x1d3c39c87210182) (w 0xf7408787a5112a 0x7540eb81cf1212 0x140420c85f30bea 0x119445e896d1266)) (q (w 0x2bc4079856312ea 0x192453a8aa50ca2 0x29bc4f980890906 0x20544ef864d14e2) (w 0x2252057c81315ea 0x27cc08780c1827e 0x2a2c48440c98ac6 0x184437d83270192))) (q (q (w 0x158c2e285c3015e 0x2bc43268a7101e6 0x277c3248aa50ca2 0x2ba2064c8170e6a) (w 0x168c0c0818b05aa 0x19ec40987e70192 0x11943b686950da6 0x194457884c512ea)) (q (w 0x224241864914ea 0x277c3268a7113e6 0x158c27c83f70022 0x32653784cb15ce) (w 0x19742d182190be9 0x1bfc54187e715ea 0x6040c58d9c83af 0x1944578864d14e2)))))) (q (q (q (q (q (w 0x10ec6d1427b93be 0x200432e865b134a 0x9cc13d85a31356 0x156c0eb88130d02) (w 0x158c4ba84650dfe 0x29d4552865115e2 0x27cc04484830c92 0x277c3268a7114de)) (q (w 0x17d43f8821c8edb 0x1e743958239039e 0x9cc153869b04f6 0x170c05786810cf6) (w 0x25e4309876d0b8a 0x13e41fb8ae70192 0x25b449980110996 0x158c4ba8465117a))) (q (q (w 0x1944578851d098a 0x120c3248a75154a 0x29c453789f30112 0x1bea057c9df0c9a) (w 0x87c4bc8757161e 0x214c4d280670e5a 0x7541c4840d08a2 0x10c448488950786)) (q (w 0x22fc0238113021a 0x29c45788aa5015e 0x156c32686510c92 0x11f4242856313be) (w 0x14740798a6f0986 0x2be39889f30112 0x27cc2ad8ad30a45 0x1bfc3af82208193)))) (q (q (q (w 0x2bc20e7c217134a 0x114421d81cf010a 0x13e445f83e3085e 0x348c2df81810042) (w 0x277403285b30b7a 0x158c4ef855b0c9a 0x130c4f9847d090a 0x73e32a808914de)) (q (w 0x156c398842d0a45 0x9ee05789f313be 0xac2f981811b51 0x22fc1e589b10856) (w 0xf8c1f4838909f2 0x29d413d852307a2 0x2a942c981cf14e2 0x277c2ad80af0192))) (q (q (w 0x11f424184850ac6 0x29bc26284c313e6 0x2cdc4b940af8112 0x279a057c563015e) (w 0x25e2064cb2903aa 0xc9c30886950dee 0xc442fa867b1652 0x28545848aa91002)) (q (w 0x75410f87570eaa 0x120c4ba84650dfe 0x158c53789f30112 0x1f8454a8976839f) (w 0x44c56b8ae90316 0x269403381cf1212 0x10ec1e2845510a6 0x224241897508ca))))) (q (q (q (q (w 0x3cc578856313e6 0x277c1cf84dd018e 0x366a13dc55b14de 0x9ec215c431003e) (w 0x277c2ad839f09ba 0x29bc4f98089090a 0x156c268842a84f7 0x27cc044848513be)) (q (w 0x311c4bc442b94de 0x7545b385f515ee 0x105c48488950c22 0x22fc0208113021a) (w 0x119421584dd074e 0x3cc5788975090a 0x120c53a827b0712 0x19345388649154a))) (q (q (w 0x156c291864312e6 0x2bc39889df0ca2 0x27cc537808908fa 0x50444a43a78ac6) (w 0x73c484810f0857 0x114442989a500ce 0x9ec1c483a70876 0x2bc455280f314ea)) (q (w 0x1924291897314e2 0x1cc4321864d0ca2 0x120c2b189df0ab6 0x27cc537808908fa) (w 0x10a44ef41cf815e 0x25e213dc1cf0ab6 0x2c2456d83a79746 0x29d40c585a30fc6)))) (q (q (q (w 0x16fc4b98a7115e2 0xf3c321864d0ca2 0x6c574827b13b6 0x22fc1cf84dd15ae) (w 0xfa428e8aa50712 0x73c1e88ad307c6 0x12144ef855b015e 0x224241897508fa)) (q (w 0x2be2b18a6f13e6 0x2b320e7c3eb1511 0x1a040e581d504e6 0x277c0408dac84f7) (w 0x29bc4f98089090a 0x2040a088528103 0x15341cf88950862 0x277c2b1855b1472))) (q (q (w 0x27cc04480af0a2a 0x51c57343eb94de 0x2062b1808110a6 0x184c63481d71061) (w 0x2d044b989771362 0x10d41cf84c30c86 0x156c57880810862 0x14a44ba847d0dfe)) (q (w 0x120c0e78a75154a 0x14544ef8a2514e2 0x29bc4f98089015e 0x292c2b183eb12f2) (w 0x10aa0e7c9df0ab6 0x1bfc59489790a9a 0x114c4b989a50876 0x1924552845510a6))))))))) (q (q (q (q (q (q (q (q (w 0x14542ad80810872 0x73c2058389073e 0x27cc044847d015e 0x75e4ef8a6f0ac6) (w 0x28cc406827b043d 0x29d40eb880b1002 0x19343248a71154a 0x269403380810872)) (q (w 0x25d4232855b15e2 0xe7c28a85170906 0x1154429845312e6 0x11f4057840b0712) (w 0x73c4f98a6f0112 0x10e2040c56313be 0xe7c040865119d6 0x14540e7840b0712))) (q (q (w 0x224242847d015e 0x156c53789df13e6 0x226201845e8103 0xefc5998cd10711) (w 0x5b2057c4df09b2 0x128467b41cf816e 0x75e1de85270a46 0x1a4c34482b3052d)) (q (w 0xfae547843684f7 0x1a4a214c4830d25 0x10ae24186890566 0x1a4a216c1fb1541) (w 0x10ae241842b052e 0x1c12228c1e9193d 0x5a411a44538c8a 0x81c336445582d6)))) (q (q (q (w 0x16f40dd81a28997 0x7544b8455b8b66 0x1a6e0a988748ac7 0xea237fc5631211) (w 0x2b8c18743a98c9a 0xc9419d829a8e5b 0x2afc18647318642 0x183c1cd86068ebf)) (q (w 0x1db63f885f68737 0x62c56387710591 0x1f861e485ba8ee3 0x16f23f1c27f1155) (w 0x179436c480b874a 0x204e1c585a6901b 0x75e21c81d70869 0x156a40bc3a30711))) (q (q (w 0x10442aa48bf874a 0x212a4d5c6f90dee 0x9fc33f49df8486 0x27ce308860a93cf) (w 0xe62535c58f0d25 0x19fa537c3751a16 0x28cc10e4a719552 0x2a2613f82c294eb)) (q (w 0x2a2e1bd85951541 0x16ea547c25d0abd 0xf0426e4a95874a 0x62c2c34aa18792) (w 0x2aae108863c954b 0x16f23afc75f0445 0x148a55fc0210046 0x2b1e58d848d0942))))) (q (q (q (q (w 0x34c24e2c4ed1389 0x1cd410e830d0302 0x12842464acd9466 0x2b5e0c5896e95a7) (w 0x2b6e13a832b0619 0x3402571c6370df5 0x184c3734ae79502 0x2bae1df83ae95d3)) (q (w 0x1f5a578c5850cf9 0x31e436c4af78d4e 0xc5414b4b0f9406 0x1bdc20282b10c1a) (w 0x183258dc62b0dea 0x1bd437b8515062a 0x2bbe3798aee8a2b 0x2cbe30787030a45))) (q (q (w 0x17ee2fd851b0e09 0x2bbc37c8317165d 0x1c1428786f895df 0x17ec57785fd062a) (w 0x209c36c8a030a2a 0x2c6c1c484f90792 0x1a9c3458689017e 0xd2437b450f9ae6)) (q (w 0x280c157883f0c5a 0x2fc28786db170a 0x143e353868b0d12 0x101e30484070c1d) (w 0xf9438284c1104d 0x14566b986890c0a 0x181603c8067109d 0x35cc38284c109f9)))) (q (q (q (w 0x1812577c3c90d12 0x223258dc065013e 0x247c597c86b02aa 0x257c62c88949667) (w 0x2004330844312f2 0x87c3ab875514ae 0x2cde5998b890482 0x2ce649f81511231)) (q (w 0x16c0944b37966e 0x20459380c5166e 0x2d061c984229677 0x209c29184130141) (w 0x1a2c05f84651676 0x70458d817b0b7e 0xf241c485e5038e 0x213a59dc6891ae6))) (q (q (w 0x2ddc330844d0886 0x1c24223866096cf 0x2d9c4bc893f10a6 0x91410f87551002) (w 0x2ecc58d85bf1676 0xf242f281c70382 0x1d563ad8222848b 0x26244cd818b0e1a)) (q (w 0x20412288fb124e 0x7040e38bb31636 0x1c0c32483c90bca 0xc541b5851515de) (w 0x143c0e581eb0636 0x7046b983890daa 0xf242f2817b052e 0x9163458689017e)))))) (q (q (q (q (q (w 0xd7e095837106bd 0xd7a28ac18b1461 0x23ca3adc411082a 0x10241af4a3195ae) (w 0x3143ad860d080a 0x5e436a850f0642 0x17940bd82970382 0xf241c4868b017e)) (q (w 0x12ea1afc6891ae6 0x4cc08b475b81c6 0x45c02d80a095af 0x2cca577c047011a) (w 0x5d46548b1b829a 0x130c577809f0056 0xc5c6b98827098a 0x1a2405f817b052e))) (q (q (w 0x53c4264aef8d16 0x13f259dc91f1667 0x71c5f88aef0906 0xd7c18b836b0c92) (w 0x1a2c05f817b052e 0x192c36a85e50382 0xf241c48245080e 0xaa122c6891ae6)) (q (w 0x1eb4212806501d6 0x13841c984b90f7e 0x1eb403c842086bf 0x62c22182c30ee6) (w 0x23bc46e895912a2 0x31021afc2d906be 0x21e436ac0d7176a 0x23764aa896f11ee)))) (q (q (q (w 0x62c1618a2d1881 0x236c476893b10de 0x2a4446e835f127e 0xf9c382816d0c96) (w 0x9cc1e8851b07da 0xd7e05f82d908ca 0x2f0c49f86d510dd 0x2eca1f6c8ed1276)) (q (w 0x14ec64546d5957a 0x1c54221801319a6 0x23d447d88f311fe 0x1f5436a88a511d6) (w 0x1efc3dd87770f5a 0x13841c984b90f86 0x21c40a589508027 0x23741f680130f77))) (q (q (w 0x32dc381864b0c92 0xec41df83cb06be 0x14042418cf509fa 0x9cc28786750bd6) (w 0x20416c8d7308ca 0x2fc12286d91406 0x21ca009c68b0d12 0x52c441435f8296)) (q (w 0x16041af852f07db 0x20e23dfc7150886 0x1f0e3df899b0e16 0x25cc4bc87091071) (w 0x251c38a8838914b 0x1cbc50688a50f86 0x1b5627086d50eea 0xabc65c82f9107d))))) (q (q (q (q (w 0x1f0c0ae88e88f87 0x1f543e2850901e6 0x219c47f852f0f7e 0x23b447888fb11e6) (w 0x57449148a59406 0x1f1428480f30f86 0x21e429787bf0faa 0x258c4b78989131e)) (q (w 0x192c45286d51286 0x209c26087051786 0xb6450180810026 0x9cc28782450db2) (w 0x1a2c34480bf08ca 0x2272009cd7309c2 0x30ea122c91101ea 0x1304413851b19ea))) (q (q (w 0x1a242878be70c8e 0x103422e47bf9ae6 0x209c28d85730c0e 0x35cc34487030982) (w 0xf0c27e47c58786 0x4c6b986890906 0x57443c48dd8f7e 0x1b54475c92312de)) (q (w 0x9cc16c88a50f86 0x1b52452c08109c2 0x262443e892705be 0xdac0328b3711f6) (w 0x16fc5f881c10056 0x4c401688a50db2 0xc6c0f2883f018a 0x143c6c68bc5062a)))) (q (q (q (w 0x1a2c05f846504e6 0x130c26287050c96 0x102c23180810d12 0x100c30681cb081e) (w 0x2374413845d081a 0xf0c3e28bc31ae6 0x2032016c7bf0026 0xb7e14b8a0302f6)) (q (w 0x192c16f802d1765 0x4c1e187c50e0a 0x1a2c34480bf0f7e 0x2a040de86d88027) (w 0x79441f83890bc2 0x146c587860f1b1a 0x18fc2608827190e 0x2fc6b9801317b6))) (q (q (w 0x1822009c68b0d12 0x2b5a016c63f0c52 0x8443078321009e 0x120459a86090426) (w 0x7942038389094a 0x280c5c282af107e 0x4c34580bf0db6 0x53459d42df8d12)) (q (w 0x209a050c0a108bb 0x266a261c6890bf6 0x15d4609451b8e2e 0x130c24187050642) (w 0x182410882df070a 0x280c0f284070c1e 0x2e1436d82af107e 0x1a2c34480bf0026))))))) (q (q (q (q (q (q (w 0x45c062813285bf 0xabc2a980e90006 0x130e50182110642 0x130c10a833d05f5) (w 0x120c1c283830a1e 0xb43238b471542 0xabc41f8a0303ca 0x1a2405f8b850db6)) (q (w 0x1c0c00986d70d16 0x304c190421585be 0x79410682090c1a 0x183402283ee8987) (w 0x120c26182150426 0x191c5a383830c92 0x280c0f2802d05be 0x2e1436d82af107e))) (q (q (w 0x4c3458689017e 0x183428e8320808b 0x8560f28213041e 0xbea261c4430841) (w 0x280c157851d0f86 0x1c545db45fb817e 0x8341b780a08dab 0x8542fd860d0422)) (q (w 0xf341e28045104e 0xb7c3238b47070a 0xabc41f81e5005a 0x1b6c5c286d71406) (w 0x1a2c34480bf0026 0x182455583208027 0x2c4c3804045880e 0x246210ac3290143)))) (q (q (q (w 0x1c3e942df80f2 0x92c00345fb8016 0x92c41f471784a2 0x80c0fa47bf84a2) (w 0x1c45547c3845e 0x5a411747c58016 0x1f4e005800702d6 0x8c411780471885)) (q (w 0x1f1600687c4901b 0x1f4a413cd931019 0x209c19047d3801a 0x1aea452c1dd104f) (w 0x237637d86f70956 0x23d6322824f1019 0x25563458b7b13f1 0x18ea516c645045d))) (q (q (w 0x18ee3368671081a 0x2a461928203063d 0x246a555c58d0b79 0x16d256bc9230726) (w 0xad418e4aef8b1a 0x6f40dc822e961f 0x2cde1c585bc9627 0x1aea59dc34919b9)) (q (w 0x191431c4b199632 0x1be437b81f30822 0x33c437a4a05940a 0x2d9e3228daa8deb) (w 0x18b43044b898c66 0x2c3a5dac64b03c2 0x2c6435c4b0f855e 0x111422689469633))))) (q (q (q (q (w 0x14bc29888a0976f 0x30ee5ae868a9827 0x310644f84f510bd 0x310e4b484f510e5) (w 0x1c12550caa10bcd 0x18943364c478c9e 0x31a63ef817e98cb 0xf5c20f4c798e56)) (q (w 0x66e0cd82d6990f 0x322e17b82f9000d 0x16ea65bc64b1b01 0x78c1904cb98c8e) (w 0x224c29e896a99a3 0x19042c74cd39826 0x1a9c37b4ceb8c7e 0x33d61c988ec99e3))) (q (q (w 0x25c04f840f00c5 0x27e19d836c80c7 0x103e1ec83d308cd 0x7ac67bc4110c71) (w 0x2c3c680c6f90dee 0xabc1804d0b8572 0x32de0f58cb69a63 0x30a23fdc64b0ff5)) (q (w 0x334c5424c298d2a 0x334e17c8370950b 0x33de37b8cf70df1 0xdb26cdc34106dd) (w 0x3a2685c33b1a16 0x35d26cec4d9004e 0xf5c60d4d758322 0x28e42aa4c1b8ace)))) (q (q (q (w 0x367e2558a210816 0x2fc26d4c1e10059 0x36ae36c86db0792 0x12a41c28bf10dbd) (w 0x118a5f8cdab0d7a 0x117a230c4610706 0x13418f4463870e 0x2ea615982bb1752)) (q (w 0x36b6119804903e9 0x6f40dc81791626 0x36be2e0865c9627 0xdaa342c6850b21) (w 0x6dc1b94db18682 0x316c57243738372 0x190458a4c5b8c4a 0x1bdc6cf86fa962b))) (q (q (w 0x1744320866c9b3f 0x19cc32085e69b67 0x204434045e78cde 0x36de17c8db09b6b) (w 0x1b626dcc6250ded 0xf5c2854dbb85f2 0x36fe22d83889b7b 0x20ea6e0c10f0a41)) (q (w 0x17a241dc7090c26 0x7542fa4dc38792 0xf241df89ba9b8b 0x372650982209b8f) (w 0x4726e5ca330f9d 0x1c0c2194dcd809e 0x190c33844318862 0x25e438889a08867)))))) (q (q (q (q (q (w 0x286448f4dcf94ba 0xd6437e4a1996ee 0xbcc1684b779442 0x16144e687c69ba3) (w 0x30ae07c8c2a939b 0x1ffa6e9c3c50bd1 0x1c126eac86309da 0x1b7a114c36d0452)) (q (w 0x139c4f44dd785e6 0x2204274897693d3 0x27544a84dd993d2 0x376e178837093ab) (w 0xacc34380bf0539 0x377e32587049bbb 0x256e6ec89d512b5 0x2f4a6f0c8010cb5))) (q (q (w 0xdaa6f1c4d50782 0x8ba6f2c24b06a6 0x2dc14e4de78092 0x8ca6f4c2d505a2) (w 0x12a45734de79bce 0x2b9e36f863b0db2 0x37ae0e081bb0465 0x37b61c183f31351)) (q (w 0x20626f7c5dd0c75 0xbdc645800b001a 0xa2c18f4df185f2 0x163c0c987d28517) (w 0x34606888ee9be7 0x162a477c6b70711 0x131424f458b841a 0x268e2b889a2893f)))) (q (q (q (w 0x303a524c64b1491 0x15d45954c0f8c82 0x27564f489d49657 0x30324f4c6411a31) (w 0x1ab45fe4c0d8aea 0x2fce2b48bf297fb 0x2ca2531c64114c5 0x15d46d24b298e12)) (q (w 0x368e2ba8da29a33 0x1e1241fc00d107d 0x1c2459047858e0e 0x15b62b6875a9b4b) (w 0x36423adc5651a51 0x18fc6324d298c9e 0x202e326880a98cb 0x20720cdc0e70335))) (q (q (w 0x15a462c481d8ace 0x276e2ba89da98b3 0x2a2a684c5751a11 0xde423c4a8b82ce) (w 0x2dce2ba8b7288f3 0xf7a629c71518a5 0x159c41e43df86ee 0x2ebe3288bae907b)) (q (w 0x22fa6c8c7091b41 0x5f468548bf8c9a 0x36860bc8dee9a17 0x2e324e9c70f13a5) (w 0x159c4034b8d8e0e 0x272638a89c8900f 0x1562633c70f18cd 0x166462645598ac2))))) (q (q (q (q (w 0x35862cb8d60989b 0x3532655c6491955 0x15cc0eb4d4d8b32 0x19a62b7866883af) (w 0x2360468003011d 0x23e075800501d9 0x32f2075c5731701 0x159469540ed8e12)) (q (w 0x2e0627d8d088acb 0x30f2261c5610985 0x19345b94c3d8c92 0x32f62a48cda96e7) (w 0x2722228c00908a1 0x159c44349c98ac2 0x326e3238c9a910f 0x32aa66dc6471aa1))) (q (q (w 0x1c3410a4cab8ae6 0x271e38389c6842b 0xdaa064c7090191 0xc0c2af4d098572) (w 0x25e40a288a09a57 0x2dec35f868a9aa3 0xc00281149bdf 0x37d62c285a2822b)) (q (w 0x37de01485ab1b15 0x37e6176834f06d5 0x8bc6f3820703e9 0x37f61c985a49bf7) (w 0x69a6ffc7df0b11 0x29ea14ec29d000a 0x3806322819d031e 0x17a23d5c7ab0845)))) (q (q (q (w 0x2682701c5b5192a 0x7ba702c98f0b82 0x381e304860700a2 0x24fa704c5af0d15) (w 0x18f2705c853088e 0x2672706c609080e 0x264a4c5c98b0b82 0x1152707c9870b82)) (q (w 0x94438b800b001a 0x343db44558496 0x94412587170016 0x384e49182ed1c23) (w 0x1c005800d0ffd 0x92c17682f31c2b 0xf5c2fc4e17837a 0x386e05a81169c33))) (q (q (w 0xc7a70ec3cd0065 0x230418f40b5816a 0xcec0be8a7f1c3f 0x2c361318b0c9c43) (w 0x17e2711c29112a9 0x18cc37d47f58fea 0x37bc0cb858e9c4b 0x19ee237867a9c4f)) (q (w 0xf863198b1907c1 0x330a714c2070639 0x17ea715c7a7036e 0x343ff8a1d0d2e) (w 0x5ba50ec0070016 0x38b6003800b001a 0x5a2717c287107d 0x92c2af4e31801a)))))))) (q (q (q (q (q (q (q (w 0x1af625186bc9c67 0x38d64cd8697132d 0x38de44f853712d1 0xcec53f822506d5) (w 0x1ce43c38334844b 0x1d163a28788866b 0x1e1e17c825106d5 0x209a3c4c5c10d91)) (q (w 0x1a2271cc1eb0c96 0x38f634a8e3b8906 0x38ba59fcb3f0c15 0xb4a71fc25b04c2) (w 0x39061488cc3004a 0x136426f83bf1659 0x237469386ba9c87 0x129c36d46bb99ee))) (q (q (w 0x11c57d4d278d62 0x2372722c31d064a 0x182235dc6bb041a 0x39267068e47841a) (w 0x1e12725c0e505a5 0x1ba2726c7071056 0x20a4614c5091852 0x393e4f789c10f9a)) (q (w 0x1b7a6a4cd491bad 0xbe42ec86d91a8e 0x358427586c69a8f 0x270a728c707189a) (w 0x270e17284ed01ae 0x38b2729c27f0589 0x36ee36c8dbb05ee 0x395617782f51c59)))) (q (q (q (w 0x395e4f787af0849 0x218a72cc2fb0db5 0x396e003800b001a 0x3400580071031) (w 0x34003816a9cbb 0x39867168dee9cbf 0x22d2731c2f305e2 0x22d6006800b000e)) (q (w 0x39964a1818b11d9 0x27d2733c0f51125 0x33223b6c1d50eda 0x203c10e4e698ba2) (w 0x28cc4fa480f8cfa 0x169c20e85f89cd7 0x289c3f38af50446 0x62c0ea830d0f02))) (q (q (w 0x1edc72e88b50b0a 0x190431f86431146 0x331a736c27f0c8a 0x20442d1867d0b7e) (w 0x1dfc2c2818b0fce 0x39a418687b70f02 0x9fc160821703aa 0x331c6b788a2998f)) (q (w 0xc9c7368ad91cba 0x17ec0b583410f8a 0x5a4716883f14a6 0xd4c006800b000e) (w 0x35aa663c36d069e 0x1c0b48cc705a2 0xd4c005883f001a 0x1b62663c36d069e))))) (q (q (q (q (w 0xf5c4af4d6f8d4e 0x40c7334e69927e 0x39b61318cd29ccf 0x2c2c1614cc7998e) (w 0x9fc2c2818b1b8a 0x39be3208cc89617 0x3122738c3410639 0x6cc2e783fd092e)) (q (w 0x17e4340867d076e 0x2c2c10e85a30b4e 0x1f9c513858503aa 0x1dbc554877315ea) (w 0x1dbe0c5827f0586 0x37c456cc63f15b1 0x17ec73887c50ede 0x1e6c3c687b714a6))) (q (q (w 0x1b0432a816d02d6 0x38b41798d6b05b2 0x1e3666382f705f2 0x1e323cdc3410ded) (w 0x331c17c82f7000e 0x331c17b82f90016 0x331c17c82f7001a 0x1e342e88e6e8f1b)) (q (w 0xbe471682f3042e 0x1f4a3c6ccc705ee 0x1e3445182590c8a 0x1e3666382f905ee) (w 0x228e07180cf10e1 0x287a3c6ca670f19 0x2c2e005800d000e 0x4cc096804100c1)))) (q (q (q (w 0x15be2b7842280c3 0x21e2068c8a301a1 0x214a451c18b019e 0x3a624c1470296) (w 0x1c3db4cc78016 0xdb26f8c00b001a 0x342fd4e73869e 0x87c50984208bf7)) (q (w 0x18441e885f69427 0x29d653a87009ceb 0x62c4c64e778316 0x39ac3804e7991fa) (w 0x39ee22b84329cd7 0x2be2b88483015d 0xf061e083c91345 0x39f61de83c31345))) (q (q (w 0xb1a73fc7090f8d 0xe42164e8181c6 0x2da201cc221043a 0x1b243b385a30d2a) (w 0x10b64dc872f1046 0x21d23b3c28d18fd 0x9f41644b698292 0x6bc15581729d07)) (q (w 0x176469f42ab8b36 0x2ea405a81689a7f 0xb4416980250576 0x24fa05ac2b30572) (w 0x2da448f4ba980f2 0xaec742c36d16d3 0x16c2a94e878572 0x350202dc12d0252)))))) (q (q (q (q (q (w 0x1b43934d418576 0x279e23789e69d13 0x27d447c818b130d 0x6f41354e8b8442) (w 0x3a3e3098dc49d1b 0x9aa748c009052d 0x6fe04e8099037e 0x27aa749c25706dd)) (q (w 0x333a74ac33d03c6 0x181c3068cbd0c96 0x333e148868c997b 0xdba74bc0b709b1) (w 0x5f459e4e9984b6 0x1c2422388d2967b 0x1e0e3c1850a888f 0x8ca74dc1811c05))) (q (q (w 0x27443644e9d8322 0x3a7e29c879893a3 0x32ea199c3310665 0x72c2fb4cbb8892) (w 0x14ec29c879c9d43 0x3a7e29d8e9e9d47 0x87410f80150319 0x16d46f58e02831b)) (q (w 0x363e6c785809bd7 0x3a9617182dd0e55 0x3912753c95b1715 0x14c0944e4583d2) (w 0x1c8c3a4818c9d53 0x100620086208e93 0x35f2310caf50be9 0x3a943ce4eab87ce)))) (q (q (q (w 0x3abe1f48d549d5b 0x1c6a5e4c3e71791 0x174436c4eb181fe 0x184c3108e7e9d67) (w 0x1bac2f7850a9d6b 0x3ade12c836e8bdf 0x30a651f8a571851 0x39fa75ccdad1a51)) (q (w 0xbdc36d4ebb9506 0x37c38d4ebd8d56 0xac41578a4c9d7f 0x1bec63b8a209d83) (w 0x31bc3464ec38c66 0x3b16105812898df 0x362a763cc771471 0x14c46a74ec98042))) (q (q (w 0x3a9e0408ea68a63 0x3002765c6a70df1 0xae437c4ecd84fe 0x19146328b129d9f) (w 0x3b3c1b54ed1838a 0x3b4e38787889d9f 0xf5c5834ed58d2a 0x169c1db85ce9daf)) (q (w 0x10441c445cf8b46 0x19ca76cc66f1502 0x99c73d40198032 0xb8c0c182c29db7) (w 0x2f2e5e582c69dbb 0x4ee111813b0591 0x1c8c758c0fb1d61 0x4ec19681890306))))) (q (q (q (q (w 0x28cc5e3830d15b6 0x2b6e38087350eee 0x168a75fc0d91d7d 0x60c5af4edf8b12) (w 0x3b860e681d30312 0xdb2771c4f30b01 0x14bc3744ee585ee 0x2860ea80a09dcf)) (q (w 0x143a774c0c71451 0x17646dd4eeb8b1a 0x3a260398e889b77 0x1f72776c0bf052d) (w 0x19ba777c17f1d12 0x3bce3128ef18c7e 0x4f276cc4a71db1 0x3afc39149f193e2))) (q (q (w 0x32e42c985b89deb 0x14bc0818c288b73 0x2b5402681d69853 0x7543a44ef78c1e) (w 0x40c5158c288e93 0x30a61eb8bf29457 0x3be6100820d0c15 0x19bc33886351999)) (q (w 0x333622c8dbe8c6b 0x7541864dbf8c6a 0x3bf61448bd89df7 0xc4418680a90545) (w 0x3bfe2c28eb48547 0x3b42780c2b50ded 0x38045164ed184aa 0x3c0615c8f009c03)))) (q (q (q (w 0x1d346b783c919fd 0x3b2c1e48a2099ff 0x31fa6b7c74d1ade 0x116c58a4f038512) (w 0x188e3fe86229e0b 0x20ca3fec6b319ed 0x3c1462f48338b82 0xac415a82d098bf)) (q (w 0x3c1e1c785a09e0b 0x19b2582c3d71609 0x9645ec4ae795ce 0xa12784c2f30ba2) (w 0x7a465342858ed6 0x329e2ea8e7a8ed7 0x416390873b0209 0xcda39dc0870465))) (q (q (w 0x163420343378e8a 0x39ee317860a8e8b 0x2b9a785c3931591 0x178436f4f0d8bba) (w 0x8246d945e18712 0x79473d4f0f8422 0x3c361318f0c9cf7 0x2edc427844310b1)) (q (w 0x3c462ec8b0a976f 0x13f2789c70912e5 0x1b6c36c84a70792 0x1774132867089fb) (w 0x9341184f1588ae 0x35644334f1783ba 0x2c8c4354d599582 0x12c40684ac19582))))))) (q (q (q (q (q (q (w 0x3c660f2802c9647 0x38b272fc00b1cbd 0x2c08b4f1b970a 0x19c42c4f1d801a) (w 0x291c1a4800a9e3f 0x33260db8cc89e43 0x1bda714c3491c51 0xc7205ac345016a)) (q (w 0x9943364e1f9c3e 0x1822791c7030bba 0x3c963818e2d1cbe 0x2122712c3491c49) (w 0x19c2793c85b05c2 0x5a41684f298bbe 0x3cb6003800b1e57 0x3c7672f8f1d0649))) (q (q (w 0xde449888871269 0x62c6e48b409e5f 0x3cc61398c009b93 0x37a2134c1c104d1) (w 0x165c3634f33832e 0x6dc3364f358b36 0x3ce6184821e9e6f 0x3cee4a780e311e1)) (q (w 0x88a79ec0fd153d 0xa3470f4f3f8396 0x3d0e21d80989e83 0x3d160018005022d) (w 0x4a278ec83f1e39 0x3d1e1a38321040a 0x331a668c34719a1 0x20fa663c007001a)))) (q (q (q (w 0x1408e4f498566 0x9a43354f4b8006 0x2b8a134c7030cde 0x37a2571c3590aa2) (w 0x3d3636f874d0376 0x3caa796c83f1e59 0x2b0c4c9416d82da 0x329e1328ca69587)) (q (w 0xc745238c1102d5 0x42c0838a1e948f 0x3cae34b89789823 0xb227a7cd610cc1) (w 0x6e42da4a9b9536 0x36027a8c703038a 0x60453a4d818e06 0x39de0e58e769ea7))) (q (q (w 0x37f221fc43f1dc5 0xe4c2d34dfd8316 0x251430989468b4f 0x23b4170894a9dc7) (w 0x1c00687da9eab 0x343ec4f578016 0x22427acc00b000e 0x11bc3404f5b82ae)) (q (w 0x24c45114f5d84fe 0x288a7afc9611172 0x3d86465897f126e 0x2a2a342c6851b55) (w 0x84431d407780ee 0x83c0954dab8cda 0x80c703420f86b6 0x1a2a7b1c7030c12))))) (q (q (q (q (w 0x1822776c6891dda 0x34142f04f658422 0x341635586d88bc3 0x1bea234c469153d) (w 0x7545f745118a22 0x7543fa8bf297df 0x4041ed850c8feb 0x3d9e50d86e487b7)) (q (w 0x7047b4c2011cbd 0x3db60c58df49ed7 0x25127b7c35307c1 0x1e344c94f7180f2) (w 0x224a7b9c9951322 0x1e244c94f75828a 0x244a7bbc9871322 0x3de648689110f12))) (q (q (w 0x3dee1a9834f1c59 0x3df60a2814f1085 0x3dfe1a9834f1c29 0x3e060be834f19ed) (w 0x268444f80f51519 0x1c2c4cd4a8d9226 0x7544c84f838e2a 0x20fc7304f859222)) (q (w 0x3c742b888b69cc3 0x382c03580c89e3b 0x3cb2064c93f10a6 0x7543af4f2d801a) (w 0x277e4ef89108ebf 0x3e1e4a38243109d 0x36027c4c14f109d 0x2d327c5ce2d1cbe)))) (q (q (q (w 0x283a5a6c1cb0c22 0x25e44b78e0b0e12 0x283e49f897312a2 0x3e360be86af19ed) (w 0xdaa74cc33d1d31 0x5744934f8f84ba 0x52c4354f9190fa 0x2f927cac1511f27)) (q (w 0x385223ac70308ea 0xdb412d826105da 0x1c45d4f9786de 0x396a45dc00d0016) (w 0x53c0a5884104b6 0xdb40de82ed1f33 0x51442f4f9b86de 0x18944f44f9d8296))) (q (q (w 0x3e861c989889f3f 0x39c2177c2ef1a65 0x3e967178fa39cbe 0x356e6ad820718f5) (w 0x3e9e45a8575116d 0x3ea644184f51341 0xdba29ec53d113d 0x99c7ac4fab9f32)) (q (w 0x14f44d04fad84b6 0x3ebe0a58e5a8a7b 0x3e6c7ce834d06a2 0x3ec61308cd29f37) (w 0x6dc0e08cc31a91 0x21027d9c2f102f6 0x2eec7dac14f0296 0x28427cdcf9b05e2)))))) (q (q (q (q (q (w 0x5544484a1185e2 0x2e342fd4fb790de 0x21f40aa889c8bf7 0x3ee67828de882ab) (w 0x3eee4a68ee30dd5 0x3127cdcf9b1f29 0x4be094812f095a 0x39727dec25b06d1)) (q (w 0x3dba7dfc89b1846 0x18947034f6f82fa 0x33ac7114fc18c7e 0x1e9e60587050f4e) (w 0x20227e1c33d1965 0x12a44d14fc5803e 0x255434685ad13f2 0x12ac5cd49a38906))) (q (q (w 0x4c24fcc9f9070e 0x4c61a8836b0416 0x398a5cdc3511d89 0x3ef2762c2ed107e) (w 0x16c426f4fc786a2 0x2454081896a9f93 0x3f3669184dc9f97 0x2f8a7e7c40b0aa5)) (q (w 0x398a713c17b1c4e 0x16bc2c74e6385da 0xb4c40482f31c46 0x39c0b74fd18522) (w 0x2f9c5ec4fd381ca 0x235c2fd8e149fab 0x2a3654689928bf7 0x3f5e4cd8b8d132d)))) (q (q (q (w 0x26527e6c3a51f99 0x28927ecc91503aa 0x374c6068cbf1d5e 0xe946818d2313b2) (w 0x3bfc4cc49d99c06 0x26744c689931586 0x5ec7994dd39342 0x38861438e209d5f)) (q (w 0x137277fcfd71331 0xd4c7c74f33874a 0x19cc4ff8d9e9f1f 0x2d424ffc63304ba) (w 0x27fa5a8c83f000e 0x33ac7818b5106a6 0x1c14320878d1542 0x2c0038e3093ff))) (q (q (w 0x350e6a18cf69543 0x137a3d1c3530f45 0x2772647c4d9191e 0x1e8a4eec3a50c9a) (w 0x2c661a9862d1632 0x23141788e4102d5 0x180c7818b871cbe 0xc7c02686531f86)) (q (w 0x23161a089eb0522 0xb4c16a81b71c5d 0xbc45a84e319b62 0x27043718de096a3) (w 0x110c2e089d31392 0x18ee2ea863a9bc3 0x5ca7ebc17904c6 0xcfc1b64fdb8472))))) (q (q (q (q (w 0x3d4e0ea8f529fbb 0x3a6a136c20d04d9 0x75475a8a750b06 0x222c07b89069fbf) (w 0x3d3e7a7865e9fc3 0x37a23bec77d1519 0xac45ec4a8d97e2 0x98477e835c97e3)) (q (w 0x3bf61b6837116e2 0xa765ec829d1bd1 0x215c42c86131b5d 0x20fa7f2c85d1fc7) (w 0x85c7f3cbd90512 0x264471a8af09fd3 0x1a5c5744997932e 0x26b61a889ac95d3))) (q (q (w 0x37ba578c6131781 0x330c3828e210b5e 0x183a2d7cbe70522 0x7b40b64feb82d6) (w 0x3ef619e8fbc9fdb 0x274a7f7cda512cd 0x5dc7624ff18d2e 0xf1c0194ff385e2)) (q (w 0x1f621e3c097013a 0x1f663db87ff152e 0x1ffe42d806b1295 0xaaa0e3c1c71c39) (w 0xb0459142ab82c2 0x33460858cd09647 0x3eb26adc6471ab5 0x15cc5684e1d84c2)))) (q (q (q (w 0x15ae2b58b4095a3 0x14c25a0c567190d 0x190c78a45318aba 0x11d62ec8474990f) (w 0x3dba1edc56907b5 0x5f458c45698f1a 0x351e0bd8d469633 0x3c2265dc7091975)) (q (w 0x1c3c6d74f098bba 0x10fe388843e9b5f 0x277278acf991f29 0x5f41f049dd8aea) (w 0x37ce5ae8df287c3 0x3b82200c5990801 0xbd47a64ee182ca 0x188e2cc86229e9b))) (q (q (w 0x35225afc16516bd 0x15d47e64d4985e6 0x395e2b38e569edf 0x363a786c78d1e19) (w 0x15d44ec4d8f8e22 0x3d3e3838f4e93b3 0x28aa40dcf351035 0x1924568455d8aba)) (q (w 0x10fe2b0843e9457 0x36f22b0c70b1dcd 0x5ec7a645678ace 0x896176822495a3) (w 0x36fa469c70911a5 0x18ac65e4dbd84be 0x36fe1ac8ec2997b 0x10822aec70b0ab9)))))))))) (q (q (q (q (q (q (w 0xe142314ec3888a 0x26644cb898888c7 0x12841c383f0932f 0x215a1f8c835091a) (w 0x198432e844d0c26 0x12361038e5e889b 0x23ba773c83f1f45 0x23be51c86f91982)) (q (w 0x212c481806b1d85 0x330610081f29097 0x39ca6edc2611bb5 0x2d447184e7385da) (w 0x38c6309897096a3 0x14fc3638d610dcd 0x393417389b9147e 0xcbc5c68839106e))) (q (q (w 0x16fc33942e78d2e 0x1bdc19382a28a7f 0x2f7434a86110c2e 0x26c44e981851b5e) (w 0x1ac49f864d12de 0x2004513873513ea 0x29d44e087c70e02 0xa8e4b6897703aa)) (q (w 0x1ac33087a90ad5 0x382c4b789b10f53 0x25c45e18be7127e 0x214c10b89a50546) (w 0x3d360878c068547 0x3e664b88be712dd 0x2f0c507806b127d 0x283e4298bdb17ce)))) (q (q (q (w 0x201630988051b5d 0x385445b84ed1715 0x1f627d1ce5b143a 0x2e3470247d99baa) (w 0x51c4404dd597ba 0x220a7e6c85b1f5b 0x51c4214ff5828e 0x396c09f8f569fef)) (q (w 0x25e45428e4c9eaf 0x21727fcc97712ea 0x6dc6f44ff59fea 0xb641788fa29ff7) (w 0x4fc7ee88949ffb 0x25dc43a8ea705b2 0x25d44bc86971f36 0x22727eecf9b12ee))) (q (q (w 0xcec70a4fff827e 0xcfc6b65001867a 0x87c44a81cb1adb 0x214c4d280670282) (w 0x1f1c5138f9b042e 0x40161a68b0aa007 0x31246c1836d1d5e 0x274c44a82d912de)) (q (w 0x21d434b82e7171a 0x25e44b9890912b6 0x3e6c4998977117a 0xd3470a42e79fba) (w 0x25d2803cd831fbb 0x2252173cf9b05ce 0xdc409f8209200a 0x21d45c682d906da))))) (q (q (q (q (w 0x25dc4ba897912b6 0x4fc7fb50099422 0x51c42d4bab9756 0xb9c7cd90089fef) (w 0xcec7d98b0a85cf 0xac47ea50098412 0x2a327eac35d02f6 0x3f541a68d491e22)) (q (w 0x1c0456681d512e2 0x3e6c10b90091212 0xdc41048237064e 0x2a361738d1305e6) (w 0x2c00681691ba1 0xcec7d9883f000e 0x7046a44dd18412 0x3c2436c4f1182f6))) (q (q (w 0x3c2617982b10576 0x3c246a485d10539 0xdc46e88f11151a 0x85c17382f31a26) (w 0x3e6c7fd8b0a85cf 0xe4c4b14a8d86e2 0x21f26a4c4bd0eb6 0x2a326e8c859028e)) (q (w 0xdb4546c34106a6 0x39c2784c2e71ce6 0x1aec316848d1c5e 0x17043a44e2f91ba) (w 0x25c434c8a270b9a 0x2c6475387c717ba 0x2424585895b03ee 0x22f44b6897512e6)))) (q (q (q (w 0xdbc11b8e2f12ee 0x3e6c78482d905e2 0x1a661738e730582 0x1a643a4c3531615) (w 0x39cc7cd8f0905e2 0x2844585469985ce 0x3e6c34c8b1994ce 0x344a34cc2e71ce6)) (q (w 0x39cc34c82f3151a 0x80473142e785ce 0x3f7a34cc29113d6 0x25c44d880c90c9a) (w 0x242412d8a0f17ba 0x25e44b98b0b12b6 0x1d42546c23712ee 0x17dc0c683f906f6))) (q (q (w 0x184c0ea8b291d1e 0xdee76282e6831b 0x17042e5869f0319 0x2e2c79a8e050b9a) (w 0x270440f880117ba 0x1f1c51388371612 0x1d463098dae87f3 0x27f44fd859518f1)) (q (w 0x2a324fec6131d1e 0xdb416c82ed0d32 0x3e6c1738b6f06de 0x2a364fe89708d33) (w 0x1a3e3478c2f05ad 0x1a543de8181107e 0x7545c5883914ea 0x22dc3e28e5d09da)))))) (q (q (q (q (q (w 0x97472d8e151c5a 0xdbc16c82ed046e 0x1a645ed87a706da 0x1a66173821716de) (w 0x2422594c5af1c55 0x9cc5b7c9710142 0x2ca45f1c1b717c6 0xc9c10b82e706ce)) (q (w 0x2642617cf9b0d32 0x1c1263cc9110142 0x3c145ec8d139c12 0x8243e282890576) (w 0xb9c34c83671652 0x344c7824e09842e 0x75472e82890576 0xa263808fe9159a))) (q (q (w 0x30bc11b83271c12 0xb9c34c820906ce 0x3e6c6ed8a0e985f 0x30bc5f38fe7185e) (w 0xb9c10b83670412 0xcf473143678d32 0x4fc4344a0f8522 0x1f141a8888b9116)) (q (w 0xdc45078b5505e2 0x30be173869906ce 0x25dc4b889d51005 0x22f4546480392de) (w 0x2004401859d12ee 0x20dc58489c11052 0x7dc16c86751f36 0xbc41bd83511aa2)))) (q (q (q (w 0xd9c1b882e7185e 0x91418848038d32 0xdec1a888031f0a 0x20dc50a82f1064e) (w 0xd9c1b88a0f185e 0xa0a1bdc2e70d32 0x3a3c4fd80a90b2a 0x184c05081d50622)) (q (w 0x1e642a08d5c9007 0x2f740b985cb1ac2 0x1cdc27686a10d3e 0x24d44be8fbf10f6) (w 0x207c4018957118e 0x2c2450a89c11052 0xd443be4803906e 0x1df650782f11c2a))) (q (q (w 0x28418882a71ac9 0x26547ec88830e6e 0x1df4401898512ba 0x19d4160823d0472) (w 0xbc416c8b55064e 0x20dc50a89c1103e 0xb9c34c8371141e 0x2f740d982828efb)) (q (w 0x7dc27686a10152 0x3d6443e87370622 0x25644bf8f8518f2 0xdec3be89991336) (w 0x270441b881f142a 0xc9c33a82c1185e 0x283c17882d916aa 0xb9c34c836706e2))))) (q (q (q (w 0x27544d88bdc8153 0xb647cd89770507 0x2a45f3836706e2 0xdc416c828286f7) (w 0x108e03c84228507 0x30aa141c28312ed 0x150438d847b07b2 0x3d8406680d50f2e)) (q (w 0x12f425c81730e46 0x17242e386a10d3e 0x22745ee8b8b0f7a 0xd4427683931072) (w 0x21f44c4894703ee 0x232c4bf89111eb2 0x26644cd8959126e 0x2a45f38bc306f6))) (w 0xdc416c82f1141e 0xb9c33a836716aa 0xa98d32 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,9187577560622870315190),(12,8892393607401084952716),(19,999917878962176135),(22,1085496717980573866),(24,954875282531164297),(28,3367548648892260790728930442054176270729756678),(34,623994324130717185555184304282),(45,623987674079266906143974391953),(48,66498447197157976588845200),(49,53199082445646305766228104),(59,2008154161005492309167694952914954),(64,95),(68,941365585442832528),(70,113261375783055),(71,14362787991),(79,106115422945461),(80,38689574254271261716135983),(84,41875712499084877746781964077600849967),(87,1094495120403939478),(90,1139540460647669941),(96,10469769241),(100,4178532942866659605908065427521583),(104,14362787863),(117,1058466322915647686),(118,13577366650333038239821),(130,1825580289944514897476308764278790),(132,8966117539901095518355),(138,102265051635847),(140,119859250954395),(141,3383607),(151,6936786505969716838540),(152,66498041350774506225090708),(157,767614100285683728870908674075),(166,1179713),(170,131951865233505),(180,91819019944070),(181,94018043199622),(182,828762946549137542),(183,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(191,194621209362531),(198,2256104344301295213395069454528988990630340687700190158888),(205,968374537145409671),(209,819750800968704134),(210,1035927981531660455),(211,1035923583082487942),(212,1035927981128999046),(223,594274090083935937876026572940),(225,106114684625033),(227,15637487750),(231,98416425255046),(235,8781636581217151434894),(236,10994520702001000833034),(237,10994736874783114616842),(247,837765199746654346),(248,1053944579064430763),(249,1053937981860438154),(250,1053944578930204810),(255,2515288693821595292415957181939761),(263,5111711971772919562686222809907348),(266,4612109392530448465962),(274,7121285486199667286183),(276,8191223664622475550895),(290,1080966175620202523),(308,596758433787095266784433242256),(310,8855504605810728960144),(311,1080969475564880016),(312,8634112159971199967296),(317,8966135548799832473746),(321,5030607098808338125364395395252318),(322,2312358120432819174024336059219974),(324,181855564647247583008655789139437037139489463208378415),(325,846779546430816403),(331,837769598330101906),(332,1089973376620331187),(333,1089971177462849682),(334,599232499111769452597506064552),(335,1089973376620322962),(337,1551071084821837539758901569265296421729823464912375431215),(341,1819518574713471015),(367,927847080649941007),(371,599230082293188423860047560751),(375,1139547609419407541),(383,136352328261814),(385,136351858475181),(409,123617277192009961460531234),(410,2028399435128454376716930002468892),(411,2515266397298923014271456770277404),(431,14630527066),(441,106115489931431),(446,12027736546106740891654),(447,626472924476854018960980017339),(448,14499591248083033849922),(460,12027664488512367419398),(461,71939757254709658328088714),(462,6775131975356348764950071230414920),(464,1121523315976560841),(467,109417084343102678267330634),(468,8523395675534191083655),(480,1094502817254269129),(483,6494010598407284031622),(493,1558304301049856011),(494,12175256455500821782538),(495,262473514573395310948597170186),(496,9335169527061702738093),(501,4827792908710909820252891741536394),(502,16912449633),(504,4908922547125553426963671872061578),(508,188591443095120989623295184220840279021468926890868783),(509,1630361895557636173),(512,307042076882487431396084695084),(515,1071985919098724522),(519,2028466291749516073564784185065478),(529,12322848423588720590895),(532,1094498968963571890),(533,73450582456316567458594962),(534,69955552220664109067963232467118645286),(536,936862535504150670),(537,1085495067505451184),(543,12987052816778924777545),(547,37783101309054662545375249),(550,7464506133608252709602844006424624),(551,132505379938511),(552,8929066404873044705419),(553,16175055023),(554,8781519472781755277454),(558,1573008),(560,131955422773392),(561,117112015798416),(563,2028466291749516060052333485178886),(564,156546505898354161178027518096747805097990),(565,76473745663681218024734920),(566,2332724719933924086383570313297926),(570,9187519004481060266153),(571,12470404365078758055954),(572,282280555275775397087943393298),(573,12470512453668838203410),(580,15503941839),(582,130304208887976),(583,73148203422957272563351750),(589,4237315833064303522959802078134545244209348674),(591,119861331779735),(609,12322934001327489499150),(613,8892402627794479456427),(619,8191327264458147020871),(636,136903762043084),(638,1121530462466654392),(647,9335174031210683580598),(648,9335115473419337556156),(650,38689426680315922522431502),(653,1135039056150757441),(664,12765583798204147130397),(670,9298275991627162722397),(671,1085497266528452713),(683,138553297944732),(684,309519165923820841466545766479),(685,71939609680754869359984774),(686,1032536902406527520764768780347),(687,869297544769175725),(688,14020088509750865256508),(689,1053895093322637355),(690,12618090910408166268998),(691,12765628834750780792858),(692,1139543762806513837),(693,12322888959833724805134),(694,1540279456911474743),(695,1504246261309030414),(707,194620672491619),(708,194621209395299),(709,130307833077937),(711,15705358563),(712,16242229475),(713,16242262243),(723,13208332681419566997542),(727,41875712506515238360736286024773591214),(732,1089998668676251814),(743,891425031574052344718489354278),(752,626472924366146531820909822121),(755,74962293209714411527602344),(759,517286689427102108695301729244003095109658),(765,5111781311526360184714158991409208),(770,113259361722383),(784,1914089222441812010),(785,307042983687456028022492430370),(794,75264524673627467636146349),(797,623994626362167588360891498665),(820,38688983926947801589170246),(829,13651113095330339184727),(834,75264487744118767924699303),(839,56829446329455614728034298082785689687),(844,41875712454516617706083275828944945199),(845,6442983453),(849,8966117537701804040339),(850,7627107077052457967525339046019156),(858,1121515068766748853),(861,626472622208523650349258932401),(862,1135041812513841332),(874,13577312604388730871887),(878,1121523865061097589),(890,139104597278893),(895,1053944573828915243),(896,28992077918),(907,869293696008708231),(909,14351864145614343323654),(910,589328980125787104889837568134),(911,14499438098204019736582),(912,14647012050793696149510),(913,14315123789751604543522),(914,2312442300355490579888528234397714),(915,14942159955973048975366),(916,15089733908562725388294),(917,15089887040847405711394),(918,18136064262251954405949466),(919,3449143),(920,73147133372170714242826386),(921,3514655),(922,3547451),(924,14647165183078376472610),(925,8781582520977380917383),(926,2842911),(927,2482463),(928,1116998272918749241),(929,3547423),(930,8966189605742276354218),(931,3187043),(932,9334921799941045420128),(933,3252597),(934,1139547611231617208),(935,14647165200672710262850),(936,111225787635561995961163824),(937,3350827),(938,4722789847075960176654),(941,12618090910408166268950),(943,32340979549720044529565710),(947,1139544311555645621),(948,9298028306845622304814),(949,846779546028187787),(950,32644945066125572801159182),(951,163354646046384696539016463816118745096239),(952,31131869222130632009891854),(955,3547447),(957,930969599781064652067789275161),(961,232760536037143348928926007322),(962,14020088512500852293692),(963,1121502422705234089),(964,113643749955257346237980728),(966,139104932995265),(968,3547457),(969,4722789852024635015190),(970,282281160255261593010564563010),(972,14942313105852063088706),(973,1139544861982597307),(974,15052993570294320398402),(977,1139544861915488429),(979,5111781311830842367585241552765096),(980,21269940102366527826526793113729884177),(981,13245185627274198171662),(982,3481935),(983,3514703),(985,3187027),(987,1035908187906162790),(989,1753174),(990,3449175),(991,7121253958802984001682),(992,3514711),(993,589330187833995492820373520522),(994,837768498281513018),(995,28455207006),(998,3514715),(1001,8781460923787441963176),(1003,1099011914909311159),(1004,41210936217133817416515543696430260280),(1005,702641815480746012),(1008,8781690629910171271334),(1009,56220437682920203387068467),(1010,972895731105456151),(1011,3481959),(1015,3383659),(1016,2973999),(1018,32342381650910975959195695),(1021,1058448728514674830),(1022,76473745650166568704188588),(1023,9150512881256066572303),(1026,316950433453541338962274795568),(1027,32342381650910976496230442),(1028,1094477526070509718),(1029,1040455773166624934),(1030,8781442908838840983698),(1031,287236849347309189185243791398),(1032,3449203),(1033,1612398074918617126),(1035,1040449725651321031),(1036,1053922586415644778),(1037,511805950012342414503419243233543486767170),(1038,100949254004974105169363023),(1040,102261024579611),(1041,3449191),(1042,837771247530205330),(1043,8781496958631842013354),(1045,25569525854),(1046,4722789854223926640666),(1049,38690090848697360352673840),(1050,70730351788228314701971594),(1051,27918336094),(1052,28186771550),(1053,4612194984016132948048),(1054,38689869442725882091987023),(1055,98968060395688),(1058,23287824478),(1059,12322934001327489499206),(1061,6774834895136207209545971211386927),(1073,80273610948632),(1091,4722848418613416312911),(1093,12483526714),(1105,1035858154019414039),(1106,8781496958631842013357),(1107,819735405792378934),(1109,837749804301860922),(1111,864771402066083904),(1112,8892402621749313249456),(1114,927840490828922958),(1115,963869287847886934),(1117,981883686357368922),(1119,69823804979453883109982342),(1120,1053937981860438171),(1122,42041764586515112497630545053251723438),(1124,65893393987040003142942866),(1126,1053958323832209555),(1127,3793251341227086400811801053454418),(1129,4612194984015461744688),(1131,1135006073687965820),(1132,196819561537571),(1134,9335169527061367193780),(1138,14315123807345938333762),(1141,15436611686),(1143,626472622208528145703354466485),(1146,8892118868581959295122),(1194,9298276039463032791218),(1197,16644751449),(1221,9150675058121249792105),(1227,7505115550093248009750285254524978),(1233,5111781311830768621158937694511282),(1234,783705507583754289),(1235,14832836817),(1236,8781650092016033931406),(1237,9335151499467107565724),(1238,132504104575133),(1239,2941231),(1240,1117019159009239136),(1241,136354877718617),(1242,136355548889177),(1243,8892199937224012562579),(1244,3449209),(1245,1094503917638443206),(1246,13872496542763753201752),(1247,1035947773545725979),(1248,27717009502),(1249,38690090808156164995727385),(1250,113643749955257344492838937),(1251,37783396443447394352685081),(1252,508960090381549647),(1253,3121467),(1254,38689869460746878073749542),(1255,824256599686439062),(1256,4722911482203211546680),(1257,4464634545523806421080),(1258,14362288217),(1259,1058466873409683663),(1260,41210976806739634230923910271968018583),(1261,8781623074816718921863),(1262,8523373161384681005198),(1263,8855274904080005603375),(1264,116562259992721),(1265,71334740879533037279838348),(1266,11142297321521979711530),(1267,111829918476942290041921591),(1268,1085497268072095913),(1269,1094478076094898346),(1270,74960485190089013101658262),(1271,28723642462),(1272,576512431094939662),(1273,1071985917487825005),(1274,11142315338119512449038),(1275,1094477525801844870),(1276,5111781312435047022993118204641465),(1278,34714767716475112885402438281566097306805923577890),(1279,42041764588985854088007068924184428694),(1280,596759038582145557614388707462),(1281,837771247731761298),(1282,76473561178222231981219978),(1283,1139543212648366288),(1284,1139547611231568050),(1285,9335137999664885547210),(1286,3514721),(1288,132504104657065),(1289,232756908816962640674497576974),(1290,3416379),(1291,851266649558089786),(1292,16913006721),(1293,3121499),(1294,76171477310752275358351477),(1295,80273610948704),(1296,139103053611165),(1297,2028448957264014187371642338213922),(1298,1040449725382910154),(1299,3481903),(1300,1396217593001721878),(1301,1058466322848465038),(1302,1085464278964977830),(1303,69519986937908557633470598),(1304,1035927976296177703),(1305,3547439),(1306,106115489980589),(1307,139101174358189),(1308,139103053766856),(1309,1117010367546597430),(1310,626472622171621152804904214728),(1311,3416445),(1312,8523265060698026549423),(1313,869297544769192109),(1314,1139516821147631770),(1315,6936818046012461826194),(1316,1062978718233223343),(1317,14899863727),(1318,1085473625686343855),(1319,2580791),(1320,18136064257745605194104854),(1321,1139547611231699122),(1322,3383631),(1323,3416411),(1324,136352327803005),(1325,1139547611231748312),(1326,16644055165),(1327,16644964481),(1328,16644571265),(1329,1085494517078286505),(1330,136351656714294),(1331,139104395731117),(1332,138554572283928),(1333,1094503367748239538),(1334,13208413754460270542886),(1335,247614002861602096447494873094),(1336,1878064824006098994),(1337,1053905541636317280),(1338,4722789847626051567654),(1339,136354877939814),(1340,9334975834338937225364),(1341,74962293218737005958398120),(1342,1035930179346415643),(1343,869297544702107818),(1344,1085498366644265136),(1345,3481969),(1346,138553096110173),(1347,1071985917487980717),(1348,11437499272096421175334),(1349,29922832695026112912244742),(1351,1085473625619234989),(1352,102816283992218),(1353,8486484158686758821927),(1354,8781695141207319634086),(1355,38690090848697360352739384),(1356,102816753819802),(1357,16624574905800796888285198),(1358,8633918497494601515146),(1359,2028448957264014187361744988487686),(1360,98967590600871),(1361,2170465435547780508135207559380998),(1362,13060772240176380764199),(1363,13872496542762679066649),(1364,3416435),(1365,8966189605742276296870),(1366,11142315338119445266446),(1367,66526896463929),(1368,66526896398391),(1369,100063679086649),(1370,9150639008432972570679),(1371,2941243),(1372,71939277558301695017074823),(1373,13651153631026661179442),(1374,11437445227251558137903),(1375,1071983720074961031),(1376,136352327213111),(1377,9150639005139001606187),(1378,1103514961828012178),(1379,4908892835657731691631724427624587),(1380,13208332681418425950255),(1381,7600923318221502128187),(1382,1072111691360620170398830813226),(1383,1071985919098314891),(1384,9335174016363987919017),(1385,1089992620221554834),(1386,1071985919098216587),(1387,8486466149785069477952),(1388,1139543212648317098),(1389,174245343079428345645767602044337928880162),(1390,837732759052410931),(1391,927808048926761015),(1392,111225898279992692725645329),(1393,139101979648157),(1394,1139544862318485724),(1395,623997044324505297010300420268),(1396,940873120095347694268727517244),(1397,1035947225669755014),(1398,1117027414004408500),(1399,8966189605742343676070),(1400,38690238436166247341867100),(1401,13577871061738244931632),(1402,3481963),(1403,9335174031210079281335),(1404,139104060407989),(1405,1071960626908471438),(1406,1071952929991499918),(1407,9335169527061367455956),(1408,1139544860908855477),(1409,11585073225236054728730),(1410,109411771653779054783848495),(1411,32644945066126123295170586),(1412,3416427),(1413,98967590600800),(1414,1085473625686335657),(1415,102816753819818),(1416,139102985756733),(1417,8781704123665549222057),(1418,1085497268072218825),(1419,8781695141208057757735),(1420,9335137974922383884384),(1421,12886179984),(1422,1139544860908855483),(1423,13577871088677286715472),(1424,114852675792884724251983932),(1425,5838921751),(1426,69521425950599287017750662),(1427,1094495120404332698),(1428,41875712506512517207703973586877685934),(1429,1040449725315760270),(1430,121510599164104),(1431,105563586043968),(1432,1139543212648243404),(1433,105562780737600),(1434,133605831188693),(1435,1071983720075149383),(1436,13825998926),(1437,76473487157030168680571050),(1438,136352328261805),(1439,1090000867967975594),(1440,12322906976431257542726),(1441,136903694680169),(1442,864792845495984296),(1443,9187577558973267247304),(1444,1121515066820534441),(1445,1914089222441615402),(1446,586835264922934209310628372494),(1447,1914056233065988110),(1448,5132019140479514595132232758034582),(1449,12953518129),(1450,12953493680),(1451,1080970025589129360),(1452,1364621477110136854),(1453,869296994879168658),(1454,16040878255),(1455,2028404386284037923462673126735878),(1456,1135043461982617789),(1457,136355885326525),(1458,1116998823077920948),(1459,9150670557827942441133),(1460,1572960),(1461,136905573728361),(1462,1094477526070542490),(1463,579412158158968929024360202287),(1464,12953518253),(1465,70730683825120790760251596),(1466,1139547611231781084),(1467,9335151509361906786461),(1468,9335110969269954388122),(1469,133605831123122),(1470,8966135555399117086874),(1471,8191327264457341853834),(1472,9187568539678377894089),(1473,1121530462063894697),(1474,136905573990569),(1475,1094498968359362743),(1476,9335169526511208620205),(1477,4722911482202540408888),(1478,4612231017210527285304),(1479,4722789871818260496410),(1480,15503966415),(1481,563003285842837578),(1482,2028466290842674116885172300431366),(1483,1071983718934585510),(1484,1099011915513651410),(1485,7121240444704224657556),(1486,1135037413930541228),(1487,7505387856700126030729720984199195),(1488,8892402629997260972201),(1489,13356005721448725102666),(1490,9187564047074940551344),(1491,76171514199766513923891408),(1492,113256140496911),(1493,1278096),(1494,1040449725517127830),(1495,69520872399639044158505094),(1496,9335124487216131956941),(1497,1425454),(1498,1139539913509036205),(1499,1080977169931051089),(1500,8966176068551893532811),(1501,106115221495953),(1502,139101174431901),(1503,569517707998579937309006938246),(1504,4722929496601989464156),(1505,15772401871),(1506,8966176068551625236614),(1507,4722789853673566847002),(1508,71939757236704607144108167),(1509,11437850617188719050774),(1510,128106058088617),(1511,132504104698025),(1512,1950088878576943126),(1513,69521425955105635693084872),(1514,1121523865061089449),(1515,623996742240588306150480822446),(1516,8486331036855090659496),(1517,16175161566),(1518,4722911475605470642232),(1519,13208413754460270772294),(1520,824256049930616982),(1521,318536366836378038731944678894056107376687),(1522,9187550532427432263849),(1523,15772475614),(1524,1121530463808970968),(1525,1071986469457453099),(1526,75264598406563314047271062),(1527,11585037213481465954351),(1528,69520208325863988654358696),(1529,1558296054712582203),(1530,896342341883292443312474710090),(1531,9298276039463033012434),(1532,1396163716999209010),(1533,74962293209729256948105416),(1534,1139544312226996437),(1535,71939794188743398680805580),(1536,4722789854223926706202),(1537,106114683740217),(1538,38689094629935189986861085),(1539,869297544366366874),(1540,1049444828667314345),(1541,16175128798),(1542,1040450275608510671),(1543,1121528814205984976),(1544,842259452384034912),(1545,1134992874514653275),(1546,1121530462130938039),(1547,851282596369686674),(1548,76171219038350535755956427),(1549,38690238422652149320867919),(1550,9335151511563212128460),(1551,9187573055923462799573),(1552,16617114724944771795730637837180223498),(1553,106114684657821),(1554,1094478076094881962),(1555,1053937981860438159),(1556,12765628834750780792891),(1558,1139540462862344379),(1559,41875712454516617706060727591956332591),(1560,12953452605),(1561,12952510513),(1562,12953550905),(1563,12952477745),(1564,76171182144862937690120394),(1565,1099011915781652655),(1566,76171182131347190535807180),(1567,106115489988665),(1568,1116978476005138460),(1569,1117012560865607769),(1570,2028466291749552967052931537059858),(1571,15503966383),(1572,1179673),(1573,626470506440742849764356899020),(1574,2535581007851665260734022372622370),(1575,12953518141),(1576,132504104689837),(1577,111225787599529900205940815),(1578,9335174027361318961352),(1579,8892402629447505019053),(1580,1558314196654506013),(1581,1139543212648267957),(1582,12953550897),(1583,76473450484245341574242449),(1584,1139540462862213293),(1585,16644776141),(1586,1139543212648366256),(1587,113652604392412726822567977),(1588,224308023312483),(1589,139101174366365),(1590,1085494518957662409),(1591,856728260626398954849586339866),(1592,132504104698001),(1593,9187550532427432255689),(1594,1085498367919333575),(1595,1085498367919333552),(1597,1094504467595583690),(1598,1139544311555875029),(1599,1139544311555596466),(1600,12322848430735546228806),(1601,100065692762251),(1602,916177787583101432530488442964),(1603,1121528812259319953),(1604,15973703895),(1605,1121502422503882887),(1606,7674768884196946591880),(1607,9150584977888942637206),(1608,1085473625686343825),(1609,8523395679932775022793),(1610,1071983720075436198),(1611,1139516821147566234),(1612,1135043461982527668),(1613,73450951463264434129682638),(1614,8523395679932774531207),(1615,8929066404872709161106),(1616,76473450479736795956920521),(1617,1139543212648243401),(1618,42041764581562445830645806811278049468),(1619,1085494517682217105),(1620,1058449279075721355),(1621,623994928667413969166757707983),(1622,6369280803736230665563365718851643),(1623,1085495067505197165),(1624,16617195862012337906097615701350211602),(1625,8966176069101918019757),(1626,70729097265498520244568235),(1627,71032730812578761746538634),(1628,1058473471284658342),(1629,13577366650333038387277),(1630,626468692609219500911581560987),(1631,73148535482366097423524041),(1632,1053939631262097546),(1633,1094477526137757862),(1634,121510733349021),(1635,810742502202146832),(1636,589329584920792334981152489639),(1637,136905572950073),(1638,132505379938449),(1639,1099011913835569335),(1640,102815948316811),(1641,136902151110825),(1642,9298280542513911234761),(1643,1139540462862344349),(1644,100066766545042),(1645,74962367014719950362837190),(1646,8929070911221921120426),(1647,4722888963654916227154),(1648,1071983718195601507),(1649,1612416766616059942),(1650,108208048433055081739894822),(1651,1139540462862180509),(1652,9335174030111171870889),(1653,16175194339),(1654,9335174031210750632136),(1655,8892393620597372199057),(1656,1139547611231781052),(1657,132506856480990),(1658,7600878270131204579382),(1659,9335151511563211866284),(1660,544757697290793402271590924428),(1661,1094478076094898330),(1662,1121529911972421813),(1663,76473745663680668939780273),(1664,626471413208682846405227020459),(1665,1044962122311327951),(1666,1121529913448792245),(1667,8191340768109532520602),(1668,1103488024195801264),(1669,9335133471323024957615),(1670,995415378108162204),(1671,13208413748962376736809),(1672,93696068076206599713513494),(1674,121510599155912),(1675,1121529913046393045),(1676,8781618567368733237383),(1677,134703127920821),(1678,1562800749489078286),(1679,15973671119),(1680,1040450275608486035),(1681,74962256325246109492125894),(1682,15200693644017212915800),(1683,1139547609755197624),(1684,1040428282691272873),(1685,9150454358104572559533),(1686,8965964399367460831366),(1687,11437373169657520111641),(1688,1116994424628732072),(1689,1139547609419415733),(1690,9335174031760506552529),(1691,9335174027911947329752),(1692,1139544312226742453),(1693,2974031),(1694,1950089428668301334),(1695,1121523315305357481),(1696,16443252917),(1697,9335151511563211866289),(1698,106115490054193),(1699,9298280542513239957673),(1700,6937153602757642903437406078885910),(1701,1630397080600928354),(1702,2535600817311215543840439949131810),(1703,104575551798932480008347677),(1704,16912711804),(1705,7626800087267668160892827654226016),(1706,116009685147786),(1707,100062068219958),(1708,136351656190009),(1709,1094503917571096749),(1710,114852675792881974466011165),(1711,9150454358654328373421),(1712,2535600816102142132265419658395682),(1713,72846562281873423809519758),(1714,282280554095039643588122443803),(1715,15089733922307694616582),(1716,102816485294234),(1717,819754099772031030),(1718,986394433816969373),(1719,9335174031207529119901),(1720,12214607926),(1721,133605831155925),(1722,8781442908838773792903),(1723,8892402596458196713614),(1724,71939277553795349765021835),(1725,1139544860908757171),(1726,999920078253801619),(1727,8781695141208057569449),(1728,71032730835103358228185226),(1729,106114483200145),(1730,1094478076094660755),(1731,106115221594269),(1732,139102986313901),(1733,1049465169229701254),(1734,1121529913046163637),(1735,63145469517485573163278127267844948048),(1736,309519165923766777377276010522),(1737,103366643761299),(1738,8892402629995650326701),(1739,66498447057536491931697290),(1740,94905289007702009469853725),(1741,139101174456496),(1742,8191327264458147283090),(1743,1139540462124204220),(1744,76171514199768713148104873),(1745,7933036814230610911367),(1746,14020088508102268911676),(1747,9335052420824927109274),(1748,1085496717980590253),(1749,76171219038350535755800752),(1750,589330187723269991831885406374),(1751,13577348635934797389872),(1752,1139516821147680944),(1753,1121528814205984944),(1754,1896078671618916402),(1755,9335174003719671251113),(1756,1139544862318485692),(1757,75264635322574957832405161),(1758,9187564047073665196177),(1759,9335137999660925690013),(1760,8191345281055680061597),(1761,1117024664621359272),(1762,13355929156955920621615),(1763,1094503917571219657),(1764,2089320948200596116642836349575182),(1765,2842927),(1766,981896331680506002),(1767,16913465473),(1768,16107307120),(1769,41875712504042078808148148795432960094),(1770,41875712474297663772867697827912548408),(1771,1121523865061171383),(1772,16643727447),(1773,106115154387089),(1774,134704335896755),(1775,15772401839),(1776,2596457950851410630761258081255503),(1777,70428415494743934782554318),(1778,1139516820946280621),(1779,1071953480082833547),(1780,8929061902373466046630),(1781,614090803816416128956676489358),(1782,589330189051624733917454647434),(1783,9298276039463032750258),(1784,1035926881885814886),(1785,70730536080009972552138919),(1786,13208386729564038815782),(1787,128106460790951),(1788,1139516820879220912),(1789,71939831077705953421156518),(1790,108202698242195238399959087),(1791,224308023345251),(1792,74962293209700666021634218),(1793,74962256325246109491724454),(1794,9298276032309361516649),(1795,71939794188743396533059756),(1797,927820695659610193),(1798,76171182144862937689718954),(1799,9150639029324163661929),(1800,8486371567602402451558),(1801,69520060747404500412448832),(1802,1116991675178483832),(1803,7121276479000144109688),(1804,13355924648408021327914),(1805,981870491076845706),(1806,869293696008462448),(1807,8633923006042299809964),(1808,8633945524040772264110),(1809,76171477315281164759933111),(1810,1139543211641364653),(1811,623996742166819333808791634089),(1812,1139541010403442861),(1813,73450729886136926427553966),(1814,124806650757288),(1816,1053911039865626720),(1817,869297544769167533),(1818,9298249016208954138736),(1819,9150566931049000927325),(1820,1058449279075877039),(1821,1099011914909573335),(1822,1094498968963571829),(1823,7121285486199533084817),(1824,1094477526137757831),(1825,8191349782456284315798),(1826,8781492450084345192587),(1827,8781708649254872260778),(1828,76171182144862937689759914),(1829,968375087236792467),(1830,4612231017210527318076),(1831,4929066279031579845472555744329754),(1832,4192710258614144095408718211193115768867061794),(1833,11437499272096421175318),(1834,1121521114201645228),(1835,4722776353871411855374),(1836,75264635255001721230229672),(1837,98967590600728),(1838,1053941280395296874),(1839,98967590625448),(1840,9298276039459945676968),(1841,76171292622637906039029932),(1842,8486430115490425069607),(1843,119857236893723),(1844,981897975645864011),(1845,38689574254270711222099982),(1846,136905372475561),(1847,72846340961487379959759016),(1848,1139516821147631786),(1849,139101174423733),(1850,1630433370859986986),(1851,51686301618930709220950063),(1852,9150620988537844391975),(1853,8781708637711678005421),(1854,1094495120404390089),(1855,233104854622302),(1856,1396163716999208998),(1857,11437247068317056942099),(1858,12617973856),(1859,16443154528),(1860,14942159963120948363279),(1861,747786514375139103323181146126),(1862,8855301948225745174700),(1863,109412398870107956040917039),(1864,837769598330101899),(1865,106115489980561),(1866,8965986917367544127627),(1867,8191327264458147258515),(1868,106115422855313),(1869,74962256325246109491724327),(1870,8781442908838773768327),(1871,122408351372412926619615298),(1872,1630397080600928330),(1873,123315045737123898500644930),(1874,123617129618052973334986786),(1875,9150548901257060188216),(1876,6936682921528617214091),(1877,8670969634721743102099),(1878,20106601885204116591857456178595725346),(1879,8929264565456276480169),(1880,14351864159359312551942),(1881,1121530463808970936),(1882,4612194984015730294826),(1883,132504104698031),(1884,4827792911429812183138106617438374),(1885,202868284858462),(1886,1121529912375124149),(1887,14351864157160289263626),(1888,1085473625216540847),(1889,100948885029553636389298190),(1890,76171292622637906038980776),(1891,76473450493255291823153328),(1892,1049465169229701263),(1893,1139547611231649980),(1894,38689869402176441069002778),(1895,9335043399330544656560),(1896,9335137971074227364009),(1897,13872496542763753201720),(1898,13873054991866326212664),(1899,267427390608980069483643527194),(1900,8892402621749917253808),(1901,1085495067438227601),(1902,11437526291494759424041),(1903,108211921663782136115421222),(1904,247607957310063223079140941863),(1905,8855491110951476633678),(1906,136902151209141),(1907,9334921798841533825192),(1908,1396217599444312102),(1909,9335174031210683621558),(1910,9003105606937009897652),(1911,282281160218219465731658104847),(1912,1085497268340654256),(1913,1139543212648169648),(1914,2028404385075001391856204877324298),(1915,71939757254719005586440331),(1916,1071985917487882413),(1917,11585037196439035723823),(1918,41875611062269292957471832260551606417),(1919,623996742129952822722942402616),(1920,139104060121269),(1921,1139544311555612853),(1923,13208337187768711635017),(1925,108202661326189092844003375),(1926,75264524673617020665036969),(1927,1121528813870096557),(1929,131950053400672),(1930,98967926145121),(1931,8781492448434943303822),(1932,1085496717980688557),(1933,9187577551825501847724),(1934,67404514336541646064418902),(1935,1080943082922696719),(1936,9334894773395344654475),(1937,9187564045974891733137),(1938,8707921671310967931048),(1939,9150404794861318774800),(1940,8892402614602017669289),(1941,1134973634403524704),(1942,828762948831117480),(1943,8634058081589755764803),(1944,6604510890821396422682),(1945,8523395679932774998166),(1947,8892402629997260775591),(1948,91276150149420264703877134),(1949,981902378725490711),(1950,16617195854582279560451134473835200518),(1951,1360181098864492558),(1952,73450877464594764864536748),(1953,653100020690649169),(1954,119857237680263),(1955,842268248611438740),(1956,134702188298408),(1957,119859250946183),(1958,986394433817034909),(1959,61147023406922231373257586619848196130),(1960,1040455773703315625),(1961,50477375817330478824161327),(1962,9150512902143969075257),(1963,98967590600860),(1964,1080962878159519856),(1965,927827291655487553),(1966,111829881506892948957519927),(1967,539769061058762446553242501160),(1969,71335294344913888814252206),(1970,8781708649255677567146),(1971,12802616916633994494044),(1972,98967926169768),(1973,128105185681579),(1974,108203104088588605979025455),(1975,614090803816416128959361179798),(1976,1053955569616281615),(1977,8633945489401927565418),(1978,119857237205082),(1979,7626800101776696917023053826572344),(1980,7626800101776549144912080545464376),(1981,1139535513248047272),(1982,10470162529),(1983,9335169500120178032760),(1984,9335151511563211907253),(1985,138554572284001),(1986,8855491099955487432747),(1987,8855364976073895190575),(1988,113259362132046),(1989,581899224122280501407271682186),(1990,9335147007963584495797),(1991,1139543209829400749),(1992,131954281152609),(1993,12885696576),(1994,1572961),(1995,9150454358654395228280),(1996,122052905058400),(1997,1499233),(1998,1278049),(1999,9335137998015349399721),(2000,8855473044873370263623),(2001,41875712504034218797811075068086435896),(2002,76471679376111494900318376),(2003,8228058599376661692494),(2004,1135043453861503065),(2005,869298094256488545),(2006,16643981329),(2007,98967590600801),(2008,136902151053457),(2010,1179745),(2011,113260167438414),(2012,8929075414271926919334),(2013,7707939643711617773674649356976188),(2014,869297544769151121),(2016,76473450479738993033724076),(2017,8966176071850697089197),(2018,8965959893569615552647),(2019,869295894763380881),(2020,69823841904471627846181014),(2021,1135026965348057115),(2022,16644178040),(2023,1135028616763703505),(2024,623995230861970862932915314838),(2025,1022435325195247754),(2027,76171219038350535688724649),(2028,9298212957725321977899),(2029,1000289707586574404256400736290),(2030,74960522110594359567294584),(2032,981886983817609243),(2033,61149356163810470992470466766716665872),(2034,61149599567608196705190767746540240912),(2037,71939757254709655643439238),(2038,71031291813405979613216902),(2039,940906973449409311594649436220),(2040,37783396492999085888618584),(2041,623995229164649726269585440902),(2042,16912613500),(2043,136349106503705),(2044,623996742129853767720530329660),(2046,343045836833048324321156923633812296958046),(2047,131951865233433),(2048,9150454359204419666040),(2049,4442325604578914203534173376593967),(2050,7121294487350735511648),(2051,74960522110592159805743224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546102,get4 s2546102 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546102 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a066cf9b1211 0x82411b83270512 0x28445ed869906e2 0x1a3a06acc2f0152) (w 0x9cc34a8a750302 0x27545b78ea703aa 0x1ef44bb895112e2 0x359441642899072)) (q (w 0x7dc5ee81b30d42 0x2dbc1448ea703aa 0x25e44b88b0b13aa 0xb042c7897712da) (w 0x1a6419386751f36 0x2f6c10b8a110f4e 0xb6461782e70152 0x2a460580d505da))) (q (q (w 0xd045f183708153 0x2a4178836d064e 0x8047d240d59f36 0x39cc1a089eb06de) (w 0x275412d82a28367 0x25444b989091616 0x343ec428992ee 0xa8e45b80070016)) (q (w 0x6cc144c28906dd 0x19d43828e7301aa 0x2a41608f9b05ce 0x39cc7cd80d50e92) (w 0x1ea442940d58152 0x3e644d8893f1c16 0xdc411b895112e6 0x17ac7cd82f11bb6)))) (q (q (q (w 0xd9e06a8be71786 0x19d47cd82c10511 0x1c145e188c51ce6 0x2a417380d517ce) (w 0xd9c3a48367042e 0x2c640548e731f36 0x2a67cd80a91ce6 0x67406ac64f1c05)) (q (w 0x25cc7f8896e8513 0x2422173c97912ea 0x262a1b3c90509ce 0x38321bdcbdd1baa) (w 0x1506325833d03d6 0x20bc4dc89bd1be1 0x396c30984ed0dce 0x22dc50e88d71eb2))) (q (q (w 0xc9c19d833d1cba 0x2a42298bb28b93 0xb6417685fa8d1f 0x1a66125825106da) (w 0x1a642a085c92001 0x15064ad859104a2 0xcf416c82f10bf5 0x15045aa836f06e2)) (q (w 0x2ecc6238bb312b6 0xbb47d145418152 0x1726125825105b2 0x25da173cf7d05cd) (w 0x256c12b82e71efa 0x2904176836c85cf 0x92c12882891c5a 0x2c82173c2e70bf7))))) (q (q (q (q (w 0x25dc4d089930a7a 0x270477f882906f6 0x1a6632586088a7b 0x84419385910a7a) (w 0x8ba29ec95b0406 0x80c29e819d0c9e 0xdbc1b8835d05b2 0x3842173c2e716aa)) (q (w 0x3d6470a8a1d13a6 0x256c2e4836d069a 0x17ec125825105ce 0xdc41a88ffc8a7b) (w 0xb9c29e8b5506de 0xb9e0548bb30a82 0x227a1bdc37b1dfd 0x1f4a29ec881027e))) (q (q (w 0x2ecc12c864516aa 0x80c70045419422 0x9741b78bb30422 0xb9e05482e70a82) (w 0x388c6f782251985 0x1c141488bb316ba 0x25e4273895c844b 0x38442e0844c8a83)) (q (w 0x95c125834d1616 0xdc41b6823704a2 0x197411b8282889b 0x20044b889b10c26) (w 0x308c15142839382 0xbb41788a971c26 0x20041b0844d05b2 0x401a151c95b1382)))) (q (q (q (w 0x56c42d8f971bb6 0xa0c7ce82a31102 0x25e2141c0a91766 0x377c14182a387da) (w 0x3d62141c0a91766 0x95c6ed8d8316aa 0x25cc0ad815510b2 0x2a45d9828310fa)) (q (w 0x9441258fdc82ab 0x28d20adc37106da 0x3ffc43e428386a2 0xdbc6f387c2889b) (w 0x5542fd819d0c9e 0x2a41128bb31bbe 0x25c2054c68f05ce 0x25dc0aac979100a))) (q (q (w 0x8dc7cd897312de 0x25e45748970833b 0x2742112c97512e6 0xb9e4bc86971362) (w 0x3e6c2e4c0c110e9 0x1a3e1b6833f0bf7 0x25d44b982e712ed 0x3e6c34782d905cf)) (q (w 0x163c7108dee8d1f 0x2ca41b847378522 0xa4439b8fc31cc6 0x1d447ac468f8d1e) (w 0x94411b8e111cba 0x2704400809f0e93 0xdc23a8c3711c66 0xb4414782870f7e)))))) (q (q (q (q (q (w 0x38142c285a30302 0x267c4cd8995131e 0x3fda143c8391046 0xc5c291477d84ae) (w 0x63c2948e3705a2 0xc9c19f90011b4a 0x2e8c1e8877d06d6 0x263444089930b0a)) (q (w 0xa1c3a8899d1332 0x2c244e088290d1e 0x92c3a44287906e 0x1b242e08df0862f) (w 0x28d23a4cf59143a 0x207c3478749067a 0xbc417682d91382 0x40041b74749850e))) (q (q (w 0xa1c17887491c2e 0x29fc6f742878d1e 0x1c141488cc3045a 0x377c2c782871c46) (w 0x6dc14e422d8d1e 0x5ec5f842879bd2 0xa761b8836d050e 0x1da47ac8ebb062d)) (q (w 0xc5e1258251042e 0xdc411682290539 0x21fc27a82e68453 0x207c364837b0d2e) (w 0x3ea4173429d9382 0xb641bd85c1053a 0xdec4d989b50452 0x288a14ec22905b2)))) (q (q (q (w 0x1b9c1fd849d0d3a 0x227a1bdc32f1aba 0x17142e1837b1846 0x184c4c1893911a2) (w 0x270441481f70b0a 0x8ba1bdce7f15ea 0x106c0c0894b0ca2 0xdec41d85a30b42)) (q (w 0x2bd42fa85f30396 0x39fc30985850fce 0x244c4c98dd31c2a 0x26744d08999131a) (w 0xbb4178819d053a 0x36ba0cec22d0452 0x2b32114c61316a6 0x24547ec8b53189e))) (q (q (w 0x8a47cd897086f7 0x2704400870106f6 0xdc412b8ff486f7 0x3f8c0a3887a87f7) (w 0x8a41b8823704ae 0x20041bd8bb307f6 0x2b32114c22d1382 0xdee0ea89fd065a)) (q (w 0xfee42a814710f1 0x8dc1bd8bb304ae 0x20a41b888c30cea 0x1c044e08a8315ea) (w 0x263c48689871cfe 0x8a60ce822d0452 0x14dc3738e3d12c5 0x2b321bdc32f1aba))))) (q (q (q (q (w 0x12765d9841b83aa 0x106a2e2c2571ba1 0x8dc2e28bb3189e 0xdc448887011322) (w 0x632114c22d0452 0x27f427b84f102e2 0x24344c3887907f2 0x554461897b131e)) (q (w 0x28cc40088291612 0x3e6c38089c1106e 0x8b416083171766 0xbb416c819d0cea) (w 0x22520aac229046e 0xd4458541719882 0xc9c6d28a850af2 0x1b2434a8e3b06de))) (q (q (w 0x2a5c41d881f1052 0x6742c780a91382 0x8a417882ed05b2 0x25c20c6c5c102aa) (w 0x63443d8a9709ea 0x25e20c6c22905b2 0xb640c68a971f52 0xd446f8418d8452)) (q (w 0x20a41bd889906de 0x24344c386131382 0x163c054818d131e 0xbc4176819d045a) (w 0x27e20aac1550452 0x38ec64484830ca2 0x9cc2148966831b 0xc5e19780a11b32)))) (q (q (q (w 0x14dc07c85ef1059 0xc5c470818d12ce 0x1cd44c8899b065e 0x295c4e088290e02) (w 0x19c4fa418d906e 0xdbc11b824b1766 0x22741a88d8310b2 0x3d643808a33031a)) (q (w 0xbc40aa89911222 0x163c054822905da 0x38da0aac19d045a 0xcbc6ae86e71c7a) (w 0x8dc24e418d913e 0xdb41b8815b064e 0x29d2114c9130e02 0x2ecc5618e8f0b3e))) (q (q (w 0xdbc11b824b0cba 0xbb41788e1506a2 0x2bd4414818d0452 0x2a473f89c11506) (w 0x26644c986131226 0x6740aa898d1342 0x2f620aac22d0b1e 0x6dc1ae82b11bbe)) (q (w 0xdb41b88fb90412 0xd720c6c22d02aa 0xdb477e8b7116ae 0x554116818d1bbe) (w 0xb647cd82e6831b 0x61476f419d831a 0x1e743cc872b0fba 0x207c07686c90d42))))))) (q (q (q (q (q (q (w 0x13dc2788a830fce 0x2a5c0fb8e7f1382 0x26c449f8933117a 0x25bc4b68b0b10ea) (w 0xbb416c85eb0453 0x6345e1867505e2 0x6746ef8bb31f36 0x25e47cd897302aa)) (q (w 0x92c1b5418d9f36 0xa1e1a68286833b 0x198458582611c15 0x3e6c2e08e7f1506) (w 0xdc411b836d069a 0x9840a3885485cf 0xd3417388791be2 0x3742173c37106da))) (q (q (w 0x2dc41a682e71c3a 0x25ca173c36d06e2 0xb6417682f10452 0x19d40c685eb05ce) (w 0x377c5d98f9b1786 0x21720aac155053a 0x9847fa4229828e 0xdc45b8834d11ae)) (q (w 0x360c11442e786da 0xb9c1788ec51106 0x5560c6829d02aa 0xa1c1b8418d8a7a) (w 0x3fda0adc15b06da 0x3854114c8811b06 0x6340ad82ed05e2 0x3f320adc155045a)))) (q (q (q (w 0x2dc41a68e1504c2 0x3b12116c36d06e2 0x63411682f10452 0x27620aac15502b6) (w 0x340c4058f6f0376 0x20ac112415b8c9a 0x25e444a8909065e 0x8961788eae831b)) (q (w 0x37bc7168e951fe5 0x38842d780e701ca 0xa443278fd11c4e 0x147a072cbe70e0a) (w 0x14a454283d10906 0x3d43098d91160e 0x22544848971065e 0xcbc07a830e8453))) (q (q (w 0x1a242d684de845b 0x120c4d189f9059a 0x2c2c1309002850f 0x3e6c4b98f9b1ff2) (w 0x824193833b1766 0x88214ec36d06e2 0x1c04519841b1ee2 0x2ecc2c9815b1116)) (q (w 0xa747dc818117ce 0xdb41b88327046e 0x2c2a14ec1550152 0xbb47cd8bab1d32) (w 0x63214ec29d05e2 0x5545f3829d1f36 0x25e41148972831b 0x2f9c1438c888453))))) (q (q (q (q (w 0x2ecc7cd8228850f 0x2a40c68be701ca 0x6360aa8c4702aa 0x25cc42989a5088d) (w 0x214a114c971127e 0x25c449f8973088e 0x3e6c1b782371fea 0x2c2a14ec33f17ce)) (q (w 0x3e6c14e82e79b06 0x56c1b682ed05e2 0x2f9c072833f0b26 0x3960c681550152) (w 0x39aa114cf9b0451 0x265448a885d0486 0x56c3028dd10452 0x3945d980a90b26))) (q (q (w 0x8a60aa8be702aa 0x8dc3e28f531cb9 0xdb41b8834d1f72 0xa741768b0a853b) (w 0x2ecc0aa82251f36 0x6341148d8301ca 0x25c2112c15517ce 0x3744064c9090192)) (q (w 0xdc411b8b911fea 0xe22114cbb317ce 0x2e44064429d9926 0x2ecc0aa8be71f36) (w 0x184c0818ed68193 0xdbc42b8851064e 0x8dc4ef8f870486 0x8a45c882870192)))) (q (q (q (w 0x5545f380a91f36 0x3266e88ff51766 0x8a66c1900506d9 0xf5c5838c330ed9) (w 0x22ec30980790206 0x3d6446b8e5d116a 0x8a417682870f8a 0x3246ed8d831722)) (q (w 0x2ecc7cd822517ce 0x6340aa80a901ca 0x25da054c155188e 0x361a054c0a91f36) (w 0x26b458580c985da 0x3e6c43a813f112a 0x2a605480e59422 0x1a2a0aac27317dd))) (q (q (w 0x6363d18e2d107e 0xd545d582611ead 0x39cc1b6837116e2 0x96c62442258152) (w 0x3e6c1b78b0b10ea 0x2a411282f11ce6 0xd541a98f568453 0x39cc11282f10452)) (q (w 0x72c18640a98152 0x36b41174225864e 0x256427389728453 0x1ac4fa42879332) (w 0x1aec17881b2862f 0x39cc1a0836f06da 0x376c173889485e3 0x3e6c43a8c49027e)))))) (q (q (q (q (q (w 0xa3e1478e4a85cf 0x3f921bdc1dd1cbd 0x379a1fcc5c115c2 0xa4c725441b831e) (w 0x12760a58880888f 0x21a228fc16b1c19 0x20222cfc90102ba 0x1a322d6c291145e)) (q (w 0x43468345af8956 0xf9c324839a8b8b 0x1a3e32884388bdf 0x2cba34ec47f0d19) (w 0x153429046a182a2 0x1d260a888ae8d77 0x24923a8c1511255 0x1da64918929139a))) (q (q (w 0x106a3b6ca3d0711 0x63c117441b84aa 0x2d9a3bec64504aa 0xecc2d247978c52) (w 0x2b641018fc08767 0x1ea63798ec68f4f 0x24623e1c2b31af5 0xc41e747d995ae)) (q (w 0x113c21740318bbe 0x2ec05e8692885f 0x200e2c28e188177 0x11a2402cb350aa5) (w 0x19240eb446988e6 0x6f41bd41d787ce 0x13721bdc233046a 0x1ab434e44738052)))) (q (q (q (w 0x20be24386928d3b 0x44c56342938526 0x5bc40541138012 0x222e1d28d2116fe) (w 0x197245bca330445 0x104430348d19a8a 0x13b443748e1880a 0x54c0ac88429203)) (q (w 0x5bc0bb851e9087 0x2e145a2868a8a3f 0x7a45d749058db6 0x74c0e68b5e9253) (w 0x2ce05980c4926f 0xdb249cc1ed02d5 0x103430349519916 0x394c5278b02881b))) (q (q (w 0x256604089c092af 0x266a4aecac111d1 0x159a4c2c70f0e0e 0x3fbc4b2498b908a) (w 0x8c00f84dc933b 0x1c1c3848998933f 0x20408185089347 0x27462328886934b)) (q (w 0x3f3a4eac8451349 0x2044f7446388c6 0x21d24efca0d13b3 0x14524fccfb51892) (w 0x23e44c389fb80f2 0x40c4c549878102 0x54449249fd8102 0x54448e4a0f92e2))))) (q (q (q (q (w 0x24640af884e943b 0x21145f9415f927e 0x28be1a68ee49447 0x21f251ac14b10dd) (w 0x54c4484a3d8296 0xcbc3c1415390de 0x3692197c08101f2 0x20a42fb85670612)) (q (w 0x27bc4e08af50f9a 0x20430987091cfe 0x57443d478387ae 0x2474194899c82bb) (w 0x29066148966933b 0x293e0408f311c9d 0x29fe1c183850aa5 0x293a546c4651725))) (q (q (w 0x293a563c1030652 0x62c3aa4acd8206 0x28744af47558102 0x16342088804943b) (w 0x14a456648059936 0x247a566c3291432 0x2b365668ad79f2a 0x2872458c40b1161)) (q (w 0x31c44fc4acd959a 0x2e9c60f8fce95c3 0x24fc4c5897095d3 0x159c43d498b8102) (w 0x40c294883714ae 0x262c0a5886f0102 0x27524c5c1030a52 0x99c4fc4b0388ca)))) (q (q (q (w 0x214c18b8bb2960f 0x24fc11b826704b2 0x2c665aa8b0a862f 0x2c86205841117f5) (w 0x4f2594cbcd0cd9 0xe2c20e84db018e 0x293c1938ae0965f 0x2d160818acd0a52)) (q (w 0x2d5e2028ef91161 0x2c2a5b3c26716a9 0x39b44d68b6f945e 0x2d143858a5d175f) (w 0x2efa52ecacd0aae 0x257a566c005016e 0x7543aa4b4586be 0x625dfc8f100f2))) (q (q (w 0x104c208840b04ce 0x2f8e0a788508033 0x2d125f8c5530032 0x17745ea4a5d94ba) (w 0x2fee0a8892c97ab 0x2b345014c2392f2 0x297652e82a29407 0x1a3460a8a030db5)) (q (w 0x3eea501c4a10956 0x2492614c9190652 0x295c52785670652 0x2492615c081106e) (w 0x2b2a617c9270f06 0x14a40818a4f1856 0x2b2e52e89a3149f 0x14a4565882b1339)))))))) (q (q (q (q (q (q (q (w 0x20ae0408a5d1346 0x184c4cecf9112e5 0x30ae23289a49597 0x2ecc0a78e93109d) (w 0x119434485831b8a 0x2f041938695134a 0x24fc77189451f76 0x20dc51f8b0914ae)) (q (w 0x2902619c0811346 0x1e40ed47838f06 0x29c3a98bc7027a 0xcb423c879d015a) (w 0x157427783d907a6 0x10fc0818bf3134a 0x25f44c889931392 0x30cc797878312e2))) (q (q (w 0x1d0c39a8a57141a 0x12c4380883713de 0x14a404089a30cea 0x20ea0edc82b14ba) (w 0x110c4e48af10d86 0x25a44b2895f0102 0x76c49e83d392ce 0x76e52e89a30a52)) (q (w 0xa5a361c75112ed 0x26cc4e44751890e 0x61c163479d92de 0x30ac5e9418785c6) (w 0x20dc52b8a7f0a52 0x29744d181db100a 0x28f44b9482b8102 0x30ce51a893e92fb)))) (q (q (q (w 0x30cc3ce8b2f17bd 0x11941e88c390b06 0x25f408185090a16 0x1d0c294882b0e06) (w 0x208c41b8a570e02 0x268c0ed88051072 0x25da3cec08114ba 0x1e763ce882b893a)) (q (w 0x1b22597cf9b12dd 0x353462686e90552 0x1d1c2c485a3035a 0x10fc33084ef11ca) (w 0x257c2218de10daa 0x200440f882301da 0x270441c8a3f141a 0x19d4294883713de))) (q (q (w 0x22e44b089310bd6 0x20144b185c1127a 0x29744b389a303b6 0x76e040879d12d2) (w 0x28fc3758acb1321 0x25c23cec081106e 0x1bac3ce861302ba 0x20dc51f8c2f0652)) (q (w 0x20dc51f8c290102 0x20140408a5d0a52 0x1e76563891882bb 0x30aa1ddc3bb1e0d) (w 0xeec23c4ac78a52 0x27245e38493015a 0x160c0e58103134a 0x182c4938923123e))))) (q (q (q (q (w 0xca41fb84050c0e 0x1ba42a986110b32 0x2d1c34a84ab1782 0x1e745638bd30e06) (w 0x28fc4118a4f14fe 0x57441b883914ae 0x297433a85290962 0x33820aec08103b6)) (q (w 0x2d042f98c530716 0x20c452a87ef1506 0x369430984431052 0x2dc41243bb87ae) (w 0x184c7b385668f3b 0x1c243868926904b 0x57652e815d0e1b 0x1a222aeca150ab9))) (q (q (w 0x1a2a418c6d70b52 0x1f3c2c1873502aa 0x40c1eb85670fea 0x1fd60a5887a82ab) (w 0x360c4fc4a4f92e2 0x22d46c18f8894ab 0x20947ac4ac7927e 0x20144c54acb9cba)) (q (w 0x1a2c17b87509317 0x305660a86db0d12 0x1194614c08113a9 0x3ec47c44c2b97a6) (w 0x334a563c93f158e 0x261a5a4c2f91692 0xdbc5d9823713fa 0x40c56583510506)))) (q (q (q (w 0x2b1c5a485e51bae 0xdba4c3cb470d2a 0x2d2479283511df2 0x10146158703130e) (w 0x280c1c486ab0822 0x262c2ab8a7f168e 0x57452e83070a52 0x1c2c789415d83b6)) (q (w 0x5765a28a5d02ba 0xa8a0edc9851341 0x29fc27f415d82ba 0x261e7188972930b) (w 0x288a4c5cf9516d1 0x24fc4b883d70a52 0x644fc49fd8102 0x280e38489730033))) (q (q (w 0x129c2a9895f13fa 0x295c3c1899093fb 0x20438588371392 0x13842948a350032) (w 0xd7c4fe84a70aa6 0x1e0e4c5815d13fa 0x27f649e844312cd 0x1e404e82571765)) (q (w 0x1ccc624813d00ca 0x40c47980cf13de 0x3ec44fc409d8102 0xbcc0648b711616) (w 0x21d4209840b013a 0x13fc4af893f1406 0x129c2ab8a7f0aa6 0x28f2501c98b02ba)))))) (q (q (q (q (q (w 0x28d45ed8a239392 0x574501852909c2 0x129c4c24a038f06 0xabc1b6498582ba) (w 0x29065208990947b 0x247a52ec3d71745 0x9cc7ca8081042a 0x269c33586cf0d1a)) (q (w 0x856381860b0396 0x854563ca2316d1 0x261427085291672 0x29fc2608d150f06) (w 0x129c50185530822 0x1a14169421582ba 0x272342c2f305aa 0x24fc43a89730e12))) (q (q (w 0x288c51a409d92be 0x64342809d1597 0x1e0c4028607042a 0x34542088413130a) (w 0x132453f8553134e 0x13842948a030e06 0x2fda04ec15d094e 0x274151415d93a2)) (q (w 0x221c6a7889a813b 0x20441b8a570102 0x28744438a0e842b 0x2252342ca610a52) (w 0x3e41c5889d108e 0x1ebc232856709aa 0x20dc4f7821514ae 0x224210ac08107ae)))) (q (q (q (w 0x14c649f893d0a62 0x1a8448f869b1129 0x25c47348bf28d37 0x9ec05b86928d43) (w 0x2114350478389b2 0x18fc63b48458102 0x31f42aa49858c4a 0x274664d858d0822)) (q (w 0x326c3768b031731 0x280e040809d0a52 0x38b25b8c3831a19 0x301444a4b998d5e) (w 0x7fc3304c058102 0x27242e084ef0daa 0x227444c843f0886 0x14c444f8897111e))) (q (q (w 0x1f5440087cd1a9e 0x7fe04089c113de 0xd92298c14d1665 0x1e745044b338482) (w 0x20c426d4c2b899e 0x257c0aa893e9063 0x5544c84c2f92e2 0x3dca620c967128e)) (q (w 0x25a4388894b02aa 0x2a4626cc2f0e22 0x1b844d5834f052e 0x121c3458c7d0caa) (w 0x2ecc605858f0d12 0x2744c5830708a6 0x24fa627c0810a52 0x31e652f8971042a))))) (q (q (q (q (w 0x324e2948f9d185d 0x1c145e987511875 0x2a46498bb3188e 0x313c7c0830714be) (w 0x324e040809d1316 0x251a403c1d5100d 0x264264dc94b0e1e 0x259a661c9930e1e)) (q (w 0x1a22670c9690e1e 0x1c142c78c3b0ea2 0x2dc0744751988e 0x9e26c80270d1a) (w 0x24f4733807913e1 0x25a24f8c0811852 0x1c3c64d8cc302aa 0xe8c26e80c713e2))) (q (q (w 0x121c14b868b0b1e 0x2ecc620802708ca 0x9e7c083070ea2 0x1a240aac29d0b1d) (w 0xc3a14ec3850706 0x26943e787351862 0x2eca3a8c5290206 0x1a2c61d8583100e)) (q (w 0xc9c6a18750900f 0x1cd44038273061e 0x338408189a50f9e 0x326c661829d08ca) (w 0x324c01380a90e0a 0x262c04e8529189e 0x2efc4b140278102 0x1f344d2893d12ca)))) (q (q (q (w 0x31b43a8c08113de 0x30bc6268f9b19e6 0x14a432a84531766 0x288414e84650dc2) (w 0xa76013809d1316 0xd546a18d5f19ed 0xa740138a5f0152 0x9e040809d1316)) (q (w 0x252a14ecaa710e5 0x19ca403c93f0e22 0x38524f8c5e71812 0x9745dfcb0b0e22) (w 0x99c5d54c2f84c6 0x2d8c3768d9f13e2 0x2dc44c5809d004e 0x8540a2889a93e3))) (q (q (w 0x85652f8c791f6e 0x854620cf7512bd 0x1e0a10ac9f10a52 0x1c444b8415582aa) (w 0xc1c5d981d51586 0x25a4388895e93e3 0x1d5c52b89a5189f 0x1e40c589f10446)) (q (w 0x1d4453b880714ca 0x1d462298c6d1766 0x31e604089d51279 0x27560408a5f13a9) (w 0x257c4b38c431391 0x1d4452f8c7913aa 0x14a40aa84650d06 0x28842a886ad060e))))))) (q (q (q (q (q (q (w 0x556013809d042a 0x20fc3a8c25d0ce5 0x13543498de3077a 0x40c68e4c7998da) (w 0x313c649c081134a 0x31c03c8c7908ca 0x114c5868bb313fe 0x1c1452f880719d6)) (q (w 0x85451081550152 0x9c3768b630d5e 0x20404e898b0a52 0x1374012855a804f) (w 0x191c2c683a3192a 0x297c0ff8c0482ab 0x12842aa83f71882 0x2dc44e88bd308ca))) (q (q (w 0x17ac370852917b6 0xe220ffc09d004e 0x189431f8ca51942 0x251c5ef8942842b) (w 0x40c09e80791296 0x27bc41c87331046 0x1eac5ef49ff8102 0x259c4b180790886)) (q (w 0x27fc49e896912be 0x1e0c063838b0b06 0xc1c5d984d909aa 0xe240aa821514be) (w 0x7fc2a8854f06aa 0x9c04e898b1bbe 0x1f344d241558102 0x11944ea8b448f07)))) (q (q (q (w 0x153c1aa821502aa 0x9c29481ff0aa2 0x297a0aac09d1316 0x9c0aa80a917b6) (w 0x1722013c0811316 0xd5475b40a99f3a 0x2744c580a902ab 0x27a4376868c83ff)) (q (w 0x9407481a3016e 0x174c1d184db0b76 0x31d426d42158e06 0x9ec34986ed016e) (w 0x288410a858f0d12 0x7fc58182158e06 0x9c4c5809d0a52 0x7fe04083070152))) (q (q (w 0x31b43e788a3116d 0x1a0c4d28c931442 0x27c4626807908ca 0x201c0aa8bb3042a) (w 0x1b8429481ff14ca 0x2a4013898b013a 0x21420aac655060e 0x5544af814f18e2)) (q (w 0x2744c580a906aa 0x7fe74989f882ab 0x3e345b2421586aa 0x2a40aa83550f57) (w 0x2e620aac09d1316 0x2ffc37b826304ba 0x272428c625130a 0x33c09e4215842a))))) (q (q (q (q (w 0x23cc43a810300f2 0x2bcc78048b78102 0xdbc1b68b65046e 0x22dc511857f136a) (w 0x27bc40087331866 0x2ecc0408a5f1382 0x28844288529042a 0x274381855106aa)) (q (w 0x262c0548155168a 0x3e6c4af4155804e 0x37e46df87d2936b 0x27561aa8b0d04b2) (w 0x5542948f9b1089 0x28845838c7693ff 0x14a44ff8c4d0dda 0x27545d986550dc2))) (q (q (w 0x262c054870302aa 0x28824eac09d004e 0x21461aa855110a2 0x27442889d51369) (w 0x55401387031316 0x297c4ff40278152 0x3bc54b4851804e 0xdb43a182d9027a)) (q (w 0x1e45018b2f0e02 0x24fc4b988750206 0x8545d98f9b12ee 0x554054835510a2) (w 0x9c52f898b013a 0x136a013cb450102 0xe2425084d51856 0x163c20885d70b52)))) (q (q (q (w 0x38b47bd87a319e2 0x1b5c5c28c1505ee 0x262c01386a70e9a 0x2462013c09d060e) (w 0x2dc427f40ef9eb6 0x2c820aac027094e 0x211210acb7113a2 0x2a5c4b744d58a52)) (q (w 0x21146518dc712e6 0x25dc48f887505d2 0x3e540408a6109c2 0x27401381551442) (w 0x22da2d4ca1d0a52 0x2ecc49f86a10e7a 0x18cc3a8473d88a6 0x2c347818b0a8ea3))) (q (q (w 0x14a4605873d0b1e 0x372c18b473d86aa 0x1cf43818a810d42 0xe244d383c90ea2) (w 0x14a40aa855112e2 0x2742d48027094e 0xc5c52f84d4862f 0x2cc42a88214862f)) (q (w 0x206c2c18f06842b 0x125c40f88230d12 0x274c4e088390d2a 0x25bc4d883f708ca) (w 0x14a44e88555180a 0x129c27086e10cea 0x25cc52f893312ee 0x9c18b893f042a)))))) (q (q (q (q (q (w 0x234226ac081013a 0xb6440086f70c22 0x274c54b89c10d2a 0x28846e3896f1362) (w 0x297c4b984d506aa 0x138418b8977042a 0x20404e85a9004e 0xc5e1aa8ae0842b)) (q (w 0x55226ac7110939 0x2b2c2d4809d062e 0x85401384e10a52 0x28840544155968a) (w 0x274013815509f6 0x2684389892c804f 0xa445eb409d94b2 0x1a545fa41558fae))) (q (q (w 0x20dc57888871612 0x11cc2d6421587ae 0x20410a44739012 0x179c5e68672842b) (w 0x76e4d181da89f7 0x1b922d4cc591121 0x1a8677189470e12 0x2122372c0790ea9)) (q (w 0x23a239ec8550316 0x206e16f89230eaa 0x29fc2538ba709fd 0xa340ee883e908b) (w 0x224674b8d9c90a3 0x18ee32081790c75 0x16ba45bc76b1a59 0x21122d7c3890942)))) (q (q (q (w 0x211625385530816 0x21461908851063d 0x2022468c9f71539 0x5aa4d1c1a101ce) (w 0x27ac67d804d020e 0x21164228ae8936b 0x243a2cfc59f1211 0x2ce24e9c903110e)) (q (w 0x2cd45fb84650d0a 0x9c2cf46858b1e 0x25bc4fd88f293ab 0x3e5458549fb8102) (w 0x280e24f8bec93ff 0x3b047eb82831cc1 0x129c346858f183e 0x154c25084ab166a))) (q (q (w 0x296612c86451162 0x11e42c186190be5 0x22c42a98491166a 0x10fc42580ab04ce) (w 0x2c243ea87ad0ace 0x20dc4e087c714ae 0x12c432089091726 0x2ecc48586750a52)) (q (w 0xf5c2ab898b14b2 0x24543838903121e 0x572055c081004e 0x1c1c055858f166a) (w 0x240c48789151226 0x3982055c0270a52 0x26b40aece1f051a 0x186619f86411fae))))) (q (q (q (q (w 0xdb41318d3112a9 0x163c39bc73706de 0x2964055833f0c32 0x2532055c5571316) (w 0x154a425c93f0e16 0x21142c78b350032 0x186200cc98b0156 0x154a055c33f1d6e)) (q (w 0x1cdc12c86451162 0xcfc055858f166a 0x262c0138019120e 0x2fc44af40ab8aae) (w 0x2ac422858f166a 0x314a00cc98b0032 0x283440088291b1e 0x110c30987f70fde))) (q (q (w 0x6fc22e40ab8102 0x25c410a89728c33 0x202239bcf9512f2 0x3b8c2fa47ef899e) (w 0x1172422c94d128a 0x67c2de4955849a 0xc7252cc64f0756 0x29864fb810702d6)) (q (w 0x25e23b5c76b116e 0x65c16848b7930e 0x26d2565c2911caa 0x42c5304ae19346) (w 0x2ba6668800a94c3 0x2ce2468ca6111a1 0x280c5c34ac7958e 0x8544884a038522)))) (q (q (q (w 0x76c481890f122a 0x298454c8b6495e7 0x762581c33f06da 0x121c3a988ab006a) (w 0x2cd45fb8a590fbe 0x17dc2c1817f03f6 0x184c1dd80ab1746 0x2444489890907ae)) (q (w 0x14a4481890f122a 0x193c10b859d0cea 0x17a41288c088157 0x1dac1d5819f0b76) (w 0x2ae32780ab067e 0x2bcc19f89b51605 0x262c29480270032 0xc0c0ae41d98aae))) (q (q (w 0x268c1b7836d037a 0x2ac579833f03b2 0x155c013852914fe 0x25aa055c98b0032) (w 0x76c055893d07a6 0x21a2055c0190a52 0x766484815d8296 0xcfc3b5828312a1)) (q (w 0xf4e146812e8777 0xc846c2831f0086 0x10e19f8a6111a2 0xcfc1b68a551915) (w 0x7641dd80438086 0x155c013898b0156 0x76c29489d28157 0x1a1605586848777))))))))) (q (q (q (q (q (q (q (q (w 0x142407983d3063d 0xcfc0ed883714ae 0x154c20986850102 0x155c01385290776) (w 0x2fdc24384650032 0xeee055858f166a 0x17044af8c430ab1 0x25944b3896912c6)) (q (w 0x14a41dd893d12d6 0x8521ddc0ab0032 0x1c24481890f0a52 0x24b210ac9151222) (w 0x2d1a1e9c70d0a36 0x1cda28dcbd30d0e 0x14a400c8b3907a6 0x1dac38b836e87a7))) (q (q (w 0x36341e98043067e 0x642ab8027042a 0x10e1dd80ab0b1e 0x20ec51f85c30935) (w 0x258449888371392 0x20422186130e12 0x14a42a9895f07ee 0x24f43608b350cea)) (q (w 0x644b3896512d6 0x163c1dd804312c6 0x1d8c12340198156 0x762021c3810c3e) (w 0x101452440ab804e 0x118c33842158822 0x6440b48d8b00f6 0x20fc12a8a2d0462)))) (q (q (q (w 0x25ca03dc64b0f2e 0x1f94162419182a2 0x25bc479874117be 0x1b540218660848f) (w 0x1704687814f01da 0x248c474843f0886 0x24b44908919122e 0x283410b824702a2)) (q (w 0x1cbc4e0880113de 0x20404e88391046 0x2760a889768087 0x10e4ce80430d85) (w 0x10c3df833f104d 0x9cc146829500f6 0x129c667868d0b06 0x124425084ab166a))) (q (q (w 0x192c40282150aa6 0x642ab852903d6 0xb8421640438156 0x12842538bd280f7) (w 0x1e4c45182c2848f 0xe0604088390e5e 0x35641c08d5711e5 0x23a44ae8abc8703)) (q (w 0x20e439783811246 0x1a3413983818102 0x2c842a984a10956 0x373c53f80431766) (w 0x2d921ddc019100a 0x12ac34683d3851a 0xcfc59085530942 0x29fc05585570776))))) (q (q (q (q (w 0x37ba1ddc019100a 0xc7c19283430c06 0x2b41ec8284885b 0x1424285801106f2) (w 0xcc418f80f314c2 0x9cc0b28675064e 0x9044ce40ad8102 0x2b5c6ac80ad06ca)) (q (w 0xe0452b878f1846 0x373c41b89c11672 0x9c2948bb30102 0x201402180ab0aae) (w 0x31ba056c3bb0032 0x2d941b680f30572 0x20419f8529063e 0xcfc41b8a5707a6))) (q (q (w 0x2ac2ab80ad0102 0x13fc23940ad9b9e 0xa1630581ed1fa6 0x10b4301812713d5) (w 0x5542088405050a 0x29fc2ab82470aa6 0x5561488019100a 0xa1625084ab199d)) (q (w 0x16b440480210c31 0x1c0c5908e7b099e 0x104c2058a7f02aa 0x2f5c6678553080a) (w 0xa4400c8805050a 0x3f0c7318a4682ab 0x333c2438155067e 0x2b4148828517ae)))) (q (q (q (w 0x155c0558043100a 0x1e410f40438032 0x1a544678c22815b 0x2f4c5a3851b08ca) (w 0x23ea0aac0811432 0x2b1a198c9890316 0x556294815509c2 0xe065e98683168d)) (q (w 0x27540218bdb02a9 0x55600c8a7f100a 0x182c5d982371ced 0x104431f84531162) (w 0x4ba1ddc081080a 0x142437480f3064e 0x119424386950d56 0x295c51f8bd3168e))) (q (q (w 0x24444e4883709c2 0x239c484870b0776 0x14a44818915121a 0x154c2098557004e) (w 0x10c53f8805048e 0x1a097c0810032 0xc740b581e51692 0x2d1c28d84870d56)) (q (w 0xcfc6548bdb17a6 0x288c62e89fa848f 0x25e21ddc33f1866 0xeec205cf831e26) (w 0x2f6c5d9824709c2 0x14a40aa8ddf025e 0x201453f80430aae 0x23d47a3412f8032)))))) (q (q (q (q (q (w 0x1a345c282951c5a 0x12b42558b3519fa 0x8542a984f90942 0x2e1472c415583d6) (w 0x91e25084ab19fa 0x8dc3808a330159 0x101430581cb1162 0x91c2a980810822)) (q (w 0x397a056ca191672 0x33f4134860b1e46 0x269c2608e7b0822 0x2b43818d1509f2) (w 0x29fc2ab81551766 0x10c09787030b3e 0x2d1a056c0270032 0x29fc2a984f90956))) (q (q (w 0x91e0a88b6882ab 0x72c50c82699036 0x101410a860b1766 0x167c05681550822) (w 0x644028043004e 0x38b2056c12f0e06 0x181c73d82631dca 0x104e20884051162)) (q (w 0x12ac59a8cfd1e35 0x104e20985530942 0x104467e82631e49 0x13e44d384c11db2) (w 0xcfc38189ad0826 0x1aac5a48e2c8827 0x2ecc1dd84e1168e 0x101410a86071cf6)))) (q (q (q (w 0x104c20581550822 0x4bc38180ad0156 0x29fc02185570a52 0x2d5a056c019100a) (w 0x3954715412f8c7e 0x18fc458812f0c0e 0x4be10a84050822 0x1a8c07389390c19)) (q (w 0x2db20aac4730702 0x280c30189eb024e 0x29fc2ab870502aa 0x4bc10a84050822) (w 0x201405682850aa6 0x3fb2093c0190086 0x39ec72a8e41051e 0x49c38186070c16))) (q (q (w 0xa142a98411080a 0x2b400c804313aa 0xa4419f8a468033 0x641798447019a) (w 0x155c0138043015a 0x20441c4019968a 0x2b6077893e8087 0xd0467b8d431a55)) (q (w 0xd044648e7081df 0x4be0408b8e824f 0x108a0aac34116c9 0x9647a0428f8102) (w 0xdb4181836f16ca 0x262c1a087ab0682 0x1552179c0190156 0x3c021c0cc7d11c2))))) (q (q (q (q (w 0x2d941ddc7670c02 0xf4c1a08e7106da 0x2ac4c582f30682 0x6f467f42f38032) (w 0x18fc2ee866a87a7 0x108e2608a088827 0x12844188f4501d1 0x364c5b889ab168e)) (q (w 0x2e1417b848d192e 0x1e6c20884f90e9a 0x2ac34d878d0682 0x10b600c82f30d4e) (w 0x1b5c2eb858f1209 0x38b221fc6a709f2 0x143c3168601161e 0x15446b78b83087e))) (q (q (w 0x10fe1a58a210d4e 0xbdc0c68d4306dd 0x2e0c36b85db087e 0xdfc51084f91ade) (w 0x10b42a8854f0696 0x6405582f30d4e 0x7cc59e8e40831b 0x33ec02689ea85e7)) (q (w 0xdfc0cd82f286ff 0x1a6c1a589b513d6 0x63400c89d50522 0xbce1a48cb28337) (w 0x84216c09708b9 0x39044048e8d003a 0x33ec4da812501ce 0x2f6c34d834b1bbe)))) (q (q (q (w 0x6340cd89d505e6 0x6542d6443f8032 0x7b478e8fd31012 0x101410a860b016a) (w 0xe044e885550822 0x63417982850962 0xc1205ac7030032 0x390440481950776)) (q (w 0xd2c4da89eb01ce 0x66c4ea843f016a 0x24220cdc18d0032 0x28440d942158e22) (w 0x2ac00c819b05e2 0x2f9c46241b3831a 0x39c40f5870517b6 0x39c5a842858522))) (q (q (w 0x2d457089b51ce6 0x6cc7e181eb050a 0x2ac14883411ce2 0x2ae0c680190336) (w 0xd141a48acb1c59 0x2bdc4d1816f06fe 0x2d63538ccf090e 0x39543a6849f05a5)) (q (w 0x333c05a858f05e6 0x3343538af70522 0x9c00c818d0156 0xc3c4e587848033) (w 0x2ae04084b8804f 0x142a05ac0810279 0x20428440cd8102 0x6360408506827b))))))) (q (q (q (q (q (q (w 0x12f20cdc0810b01 0x20425f41b38102 0xbc604084ba850b 0x1082179c0810a19) (w 0x20420f43458102 0xe06040842486ff 0x1e4a1ddc0811719 0x2045c544118102)) (q (w 0x10860408700883f 0x1f1a212c081106d 0x2041ce443f8102 0x111e0408bc6873b) (w 0x2732231c0811901 0x20466f44738102 0x126e0408a128923 0x393224fc0811781))) (q (q (w 0x20460044a78102 0x12b60408eb48957 0x234a050c0810141 0x20456d44b98102) (w 0x12f60408d8e8977 0x145225fc08114e9 0x2046e445078102 0x142e040882c8a13)) (q (w 0x2a5a286c0811d99 0x20457845158102 0x154e0408de08a37 0x3b0a2abc0811a91) (w 0x2045ee45598102 0x170e04087688b03 0x2eca040c0811065 0xbdc35a437b86f6)))) (q (q (q (w 0x180e3e081b28baf 0x18d2197c537065d 0xe4c142460d84ba 0x18d601081a88c33) (w 0x1a0e17c82f70fa5 0x1a165168ec90461 0x253449e846f0b51 0x1c2446b45a99276)) (q (w 0xbe417b86a39eb2 0x15d44cf888a8d6b 0x1c36029812a8e03 0x100217dc2b905f5) (w 0x15d426c44018a56 0x19146bb4717959a 0x1d4e0d7821c8e6f 0x36523b1c6411749))) (q (q (w 0x1ac45f447678c66 0x303c10687628ed3 0x1e3e2ba8f328ec7 0x1c4427389df0335) (w 0x1e5e0a5887e8f27 0x2d23cdc0950265 0x1d0c21047ab81e6 0x1e5c4ba47bf816a)) (q (w 0x1f1e51f84248f2f 0x1f9632581eb15f9 0x75422348059766 0xf0c1df80ea9037) (w 0x3be4104851081d7 0x24721e1c7030c5a 0xfac34745118eb6 0x1a3e7cd891e87d7))))) (q (q (q (q (w 0x1a6a416c46f025d 0x1e41bd483186b2 0x33721bdc70300ca 0x1c647c948339a96) (w 0x11bc179471996d2 0x20e615a86f8906f 0x227a41dc6b30db6 0x10141f7487f8286)) (q (w 0x93c265873687df 0x1cde5878cdc8997 0x10ce2ee81bd0865 0x44a11ac2351765) (w 0x1a6a089c1f300a2 0x9fc40748b18696 0x35c474480f8316 0x35644ae48c590d6))) (q (q (w 0x233e13f82c89193 0x2c5a3fdc7fb1765 0x34dc33948d18716 0x44e08981f091a7) (w 0x247a0f8c63319cd 0x164a0a4cf950292 0x296c3208be519d2 0x36f40af48e18bba)) (q (w 0x23843208769116a 0xe22474cbe90d66 0x303c71686310742 0x1acc474844f0ec6) (w 0x1d8e5f4876911c2 0x18cc21986b313fd 0x190c33586df0dae 0x177431989fe8867)))) (q (q (q (w 0x17744ff47698866 0x141c47348e18866 0x27e2474ce8b121a 0x190c470866f04be) (w 0x11bc09e47698ed2 0x20ec510869a91c3 0x10ce21985db0ed2 0x11723b4c46f0509)) (q (w 0x367a219c43308ae 0x53448f48f58c4a 0x181c2018bfe829b 0x176c5bb8152922f) (w 0xbbc45a86330dae 0x564427493197aa 0x12fa49cc63f1b7a 0xff4311823b030a))) (q (q (w 0x2c240ea8dc50bf2 0x36fc4214185884a 0x236c322824f1b7a 0x161433e8279030a) (w 0x10c4088939128a 0x7dc45986550dc2 0x191412788a4830b 0x9cc3688bd8849f)) (q (w 0x97c666867d11a6 0x564021884f1022 0x1bec49c89450b0a 0x240c1a4824f0c66) (w 0x1ac43538949030a 0x22d44a189310d2a 0x1d8c48c8bd505de 0x10cc43784330e32)))))) (q (q (q (q (q (w 0x12dc26d893a82b3 0x1684208838b018e 0x1b5c36d85bf05b2 0x1a5423280431046) (w 0x250c13f867d0d02 0x56447680431022 0x61638c84330ec6 0x54a13cc4330159)) (q (w 0x20ca0a9c6f90696 0x2b2177c6110dde 0x2c2417786fb0696 0x1acc0c28903084a) (w 0x10cc4a481590e32 0x3e9c791815e85df 0x1bb43598453049e 0x3ba426d424f8de2))) (q (q (w 0x11cc2df838b0dbe 0x93c46d8e650b46 0x208c39789431276 0x11940c289030086) (w 0x1d8c38c86950922 0x10cc4a4815911da 0x1534056424f85de 0x93c237893d07fb)) (q (w 0x252438c86950922 0x2b2127c2ef0866 0x54c36b85db1442 0x25240c28903049e) (w 0x24120a9c4331232 0x54a0acc1590d4e 0x163c0ac89490b0a 0x1d8c21989430bd6)))) (q (q (q (w 0xfbc2a6827882a7 0x1894303805115ca 0x54c4a28ad90c7e 0xff41f741598866) (w 0x104c666815e830b 0x61437d8203116a 0x1440ac86b30d62 0x18fc3128ad90c0e)) (q (w 0x1462198153128a 0x176c7168b770159 0x1d3452d86a71e02 0x1894028859119d2) (w 0x1d8c2198153128a 0x19844ac880080a3 0x5661c885a082a7 0x240a0afcf551231))) (q (q (w 0xc720c2c93d1852 0x1c0c3a2424f8696 0xbbe3e0828484f3 0x1b9a1c8c3710e31) (w 0x1c644ec43fd8f8e 0x10ce53884248827 0x14cc17983db1e79 0xe541c68a570a6a)) (q (w 0xf5c3348425110e 0xaec158868c87b7 0x1c0c0f08f64896f 0x166c2ca84908b43) (w 0x58c0b385f88c47 0x188c1ba83da8de3 0x2c24378846f0cd2 0x2d21bac3d7084a))))) (q (q (q (q (w 0x107414243db80f2 0x3a4a20ec2f3016a 0x1eb421f4623867e 0x115c321866e8cd3) (w 0x1cfe39f80b48e8b 0xc823a6cb4b087d 0x1947a14763867e 0x175432086708f8f)) (q (w 0xcf412588269067 0xbdc682482783ba 0x1b5c17d86de9087 0x1b5e57a843e85f7) (w 0xff6309870907f9 0x213e108820d1c71 0x18d61188635045d 0xa6a443c7770841))) (q (q (w 0x33c439b48a5817e 0xb0a469c201041a 0x1ff2443c18b110e 0xb9420f47fd82fa) (w 0x2a6431288c091b7 0x3e3a460cf01161e 0xf5c3a649058606 0x24c666686708e9b)) (q (w 0x128428b80bd0915 0x122e1eb82f2817b 0x15b472986c513cd 0x1ef43e7877701c6) (w 0x145e23787c91022 0x20723e4ca27087d 0x6f47b4481d8cd2 0x24ee1b7836d1273)))) (q (q (q (w 0x180e1c9860313b1 0x36024a2c697093d 0xdd44b349498b1a 0x257638c842492a3) (w 0x6ca36bc6d70bf1 0x9aa2b2c5651e76 0x24aa0bac17702ea 0x40c488426b90fe)) (q (w 0x1bcc5ce487f92ce 0x2f4421046f38422 0x5e43198a7a92eb 0x111e13f84469347) (w 0x281210ec2410439 0x124c23d49a78bfa 0x3bda142c1b3050a 0x100c646447b87ce))) (q (q (w 0x44446688348927 0x70450341118012 0x19244d448cd9de6 0xabc49d49a987ce) (w 0x54450f49ab86da 0x204433e48af915e 0x25bc0a58878936b 0x262c71f83709383)) (q (w 0x29cc4b749cb93f2 0x272e16689ca939b 0x246a3b4c3930ed1 0x155c49e45118a22) (w 0x246e26985bc8aaf 0x1a6c22e810b0e19 0x2edc70589728e1b 0x7b4567804493a3)))))))) (q (q (q (q (q (q (w 0x1541e340458e06 0x7ac34c40558006 0x322468f8018878f 0xa0c7ce46998e06) (w 0x274c1a885c893a7 0xcba2e4c24b06de 0x182430381cb07a2 0x9741b8432f8e06)) (q (w 0x27565b389f893a7 0x85656189f10429 0x277e403878d1095 0x13f469385710aa9) (w 0x1bdc37c8bbd0c56 0x102c1a786b30ffa 0x39417382ed14be 0x6e454c8e5e81cb))) (q (q (w 0x13f606b81b285db 0x63c11449ef89d2 0x100c21b42298fa6 0x1a9c6a149f18872) (w 0x27fe3598f8093f7 0x280e429871110b5 0x3e6c43a80c90181 0x272c16a40c185ce)) (q (w 0xb9e0108fc48193 0x33ec5b6820305d9 0xbb614882d305ae 0x272e21889e113f1) (w 0x26f2503c17d1675 0x94c7b44a0989ce 0xbd406482d09423 0x2a9c43d40c9832a)))) (q (q (q (w 0x10be321842e85a3 0x10a42418fc90b1d 0x1ab4240868c9427 0x39607287189433) (w 0x1a2220dc6450835 0x1e340284a238d4e 0x28b63238aee80a3 0x3f5a4efc9df0e31)) (q (w 0x19446bc4a478c82 0x1ad635a87189493 0x1dea52cc64f1afd 0x213c1e3477b8e0e) (w 0x1560bc8054878f 0x3c32427c3e51979 0x15d44454a5b85f2 0x1a1632286849117))) (q (q (w 0x1c5a1f5c65107d5 0x5f44604717817e 0x11ee324847a9183 0x146a469c20911a5) (w 0x1c3c040451b8e12 0xc61c280308103 0x11a22b2c4b10ac9 0x1c542a9437986f2)) (q (w 0xfe638883f888d3 0x8c203dc71300f5 0x76a2a9c1eb0c96 0x5e452d46b58d6a) (w 0x145638785148e27 0x312a2e1c7190b85 0x2dc38b4a5b8c7e 0x1c1e38389448e2f))))) (q (q (q (q (w 0xc24a2ccc31eed 0x1c24412403188b6 0x178e1c185e2904b 0xc7c58e80bd0d19) (w 0x38c30c40bd8682 0x29863288d1e8c33 0x2dfa538c9e11a31 0x2afc1d2800313ba)) (q (w 0x5da4eec8bf1016 0x1266138049133e 0x267e2fb87f10445 0x1ce639c87650491) (w 0x1d961258afb06dd 0x2272539c00b1f15 0x1d7a53ac8a10e12 0x11c02a4a7f80f2))) (q (q (w 0x2a5e666808a80ab 0x1a32123c2470d1d 0x14bc4394abd8f3a 0x32dc56a87e4957f) (w 0x29cc2ea8a588fcb 0x3a446f74ac39b52 0x7841e38bb51292 0x16345618a730512)) (q (w 0x27dc34e83888513 0xeac6fd8de70c62 0x64c336863b0746 0x1c0c2ea825514c6) (w 0x1a760228cb68327 0x8c231ec63d17fd 0x3dac3354a639c92 0x101c31389170cde)))) (q (q (q (w 0x91e06082468cd7 0xc6c561c12d0d35 0x36045678320958f 0x2a9c47f4acb8e06) (w 0x2b364bc89a11106 0x21cc4b48aa711e1 0x33c2084adb8a5e 0x21d44bb82e515c3)) (q (w 0xcfc5b44aef91e6 0xc9c3748a8515b6 0x3e52374cacd1b9e 0x20a43748aef16ca) (w 0x9cc13d8959103e 0x1a2434a8d171b9e 0x1c5c63e857108fe 0x1ba66b9838516f6))) (q (q (w 0x247c19481030955 0x373c4bc895f1212 0x30414887179f2a 0x2dec1398d170dd2) (w 0x4ca374cc7d0ae2 0x46608e81190082 0x27e2107c20f0259 0x2a2566cf511776)) (q (w 0x2b3473083010262 0x1a242578d170d32 0x9ec05d8c7d0dd2 0x4c623f8f950182) (w 0x4c45b480c115dd 0x345c6e78b7b04e6 0x9cc577413198fa 0x4c41488d171b9e)))))) (q (q (q (q (q (w 0x2d92257cc7d16f6 0x1ba67ca8f9d067e 0x345c0988291095e 0xa44374413196f6) (w 0xe8c69184da895f 0x1c0c60e83890d0e 0x19a44234acd8d32 0x21ec437887d07ae)) (q (w 0xd2c3b5484790e6 0x1a2436784da8ed7 0x27dc5748f9c95b7 0x34a2257c4af08ea) (w 0x2a252cca590382 0x12bc14a8a1f15d2 0x1c340aa8bf695e3 0x1a64381855b099a))) (q (q (w 0x7a452c41558262 0x314578847502aa 0xa4409884af143e 0x360c0a44155852a) (w 0x21d409f889513f2 0x4cc02c89f8895f 0x31434c8f9d068e 0x20fc25782950262)) (q (w 0x1c0c1d585bd0332 0x314c4be415582aa 0x66650785bf17f6 0x14bc09e8a1b0d41) (w 0x1bea09ec93d129a 0x662257c3491c52 0x1a5409e89591002 0x3cc34586d11486)))) (q (q (q (w 0x15d42b884651522 0x13342d985d11f06 0x1a6425787030d26 0x2b3c0f28948827b) (w 0x3a8418e41998e06 0x2a143e5834715ea 0x25c41eb882505e6 0x24fc4bc8973130e)) (q (w 0x17440cc813d12be 0x2a4407984af0d7e 0x16cc2de81bb1542 0x1a2c23284cd0d2a) (w 0x15d438181550d26 0x4f609886990ae2 0x9341068461082d 0x156c0ef8041101a))) (q (q (w 0x1067a58dcd023a 0x55649e81031205 0x1740ccc12b1f39 0xb4c02080c513f2) (w 0xe24267868b0da2 0x2a842e8813118e6 0x13342de85b30376 0x1a6409e8693090e)) (q (w 0x17638185750ae2 0x10241018cf91129 0x356c13c862f065e 0x2974220879483bf) (w 0x1f2c5418af50cb6 0x39a441282f30a66 0x40c0ef898712e2 0x24fc484897912e6))))) (q (q (q (q (w 0x1744b6893312be 0x102c16983f70082 0x294c2e886d10712 0x15c42ba867518e6) (w 0x4f42ce81310d32 0x1a5424384cf08ca 0x6ec55085bf0d16 0x1a4c26685bd0b66)) (q (w 0xd4c34d40418e06 0x77e31b86fb00bb 0x3044f6427995c6 0x174c52f842485a7) (w 0x9e4179838914ae 0x24244b881031cd2 0xcbe38185b312be 0x3d7a1fbc1030915))) (q (q (w 0x1b5416e84ef0c2a 0x1b24363844318ce 0xfdc4b488f112ce 0x269420086d4882f) (w 0x105c49a89651322 0x14b42958eac8803 0x23b44a581850d92 0x24bc49e89411166)) (q (w 0x26e42128a570802 0x6164ac88010086 0x110c1ce8ea50f41 0x239c48883d70d92) (w 0x22a4485890f1226 0x26e40c28903120e 0x297c4ec80430f5e 0x16fc2ce83b10ba6)))) (q (q (q (w 0x61413c8388830b 0xcbc37081f70962 0x16f42d981bb1542 0x15c423284cd0e06) (w 0x16f40dd82d30aea 0x133c38184cd0b66 0x18b47b186fa830b 0x1046f781850512)) (q (w 0x16cc2de81bb1542 0x1a4c34584cd0d2a 0x1a642b885750e06 0x2b0a020c13d0262) (w 0x1a6409941858422 0x83a0ddc5fb00ae 0x82402ac9f900aa 0x4c406285fb0376))) (q (q (w 0x20fc0d082cb02da 0xa5c06085bd032e 0x4f402084cd090e 0x20fc37a87030d32) (w 0x377414b85bd032e 0x1a643818487099a 0x2b320b6c041027a 0x18dc3168e03059e)) (q (w 0x6ee0bc87030c66 0x1bec13cc3590bf5 0x6ee34c86a70376 0x16f436884d305a9) (w 0x144c7030b6a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,9187577560622870315190),(12,1094496220117393614),(19,309521584070553912365539541018),(22,1085496717980573866),(24,72845750544066088493457553),(28,3367548648892260790728930442054176270729756678),(32,73450766955286901938356402),(33,3440768),(34,76171182131347190804078731),(36,579423041738508390003385712783),(40,1139547611097399374),(42,41875144472762850141781891800150212747),(45,623987674079266906143974391953),(46,139100905906332),(48,66498447197157976588845200),(49,53199082445646305766228104),(59,2008154161005492309167694952914954),(61,1042418959786412277015595376678),(64,544997684231667760),(68,941365585442832528),(70,113261375783055),(71,14362787991),(78,16643981377),(79,106115422945461),(80,4722848401019082522671),(84,156),(85,1540279456911474758),(86,113262583840846),(87,1094495120403939478),(89,116562393989269),(90,157231907782670),(93,133605830647955),(94,76473561196225635710099634),(96,1581239),(100,1121499123834757255),(102,1558296054712582170),(104,14362787863),(106,74962256293718159898509478),(114,14966775937),(117,1058466323519627465),(118,13577366650333038239821),(119,626472622282310626644432740534),(130,1825580289944514897476308764278790),(132,8966117539901095518355),(136,70730351788226114403811475),(137,599233709365912283562754015403),(138,102265051635847),(140,66498963705999736903467154),(141,3383607),(147,76472601740338977031028882),(151,576511335945879578),(152,8966135555948604465332),(157,767614100285683728870908674075),(158,73450766955286901938413748),(164,1572889),(166,12886081632),(169,576522881690370096),(170,981897980947316763),(172,13208337187768711700553),(173,74962330121229603585056975),(174,12483043386),(175,9150512907648506642489),(180,91819019944070),(181,94018043199622),(182,73450766955286901938610356),(183,124804368777350),(184,136349911556124),(185,14905419600110310195234),(186,72542633523834856305410182),(187,95117554827398),(191,194621209362531),(194,8744747588421076336788),(195,11437526317883373985814),(198,1558296054712647754),(200,16107044929),(201,601711705507443275628719497385),(204,990876590350106721),(205,12987084341976316444752),(206,869298094524981421),(209,819750800968704134),(210,1035927981531660455),(211,1035923583082487942),(212,1035927981128999046),(217,1540279456911376406),(221,344406467860558168371585564992259203948717),(223,594274090083935937876026572940),(225,106114684625033),(227,15637487750),(231,98416425255046),(235,1058466322848104590),(236,1523770),(237,138555110064257),(239,1139531665762525340),(247,837765199746654346),(248,1139543211641249949),(249,1053937981860438154),(250,1053944578930204810),(255,12953551023),(263,623988277804297955955510034580),(266,9150639005139001679915),(270,11142342363015744405542),(274,1414234198319259698),(276,589330187723301519778324537516),(278,1414199006430904349),(282,1071950180943773742),(290,1080966175620202523),(291,183),(295,1139513522008703133),(308,69520835551190738484453418),(309,136352328024184),(310,8855504605810728960144),(311,1080969475564880016),(312,8634112159971199967296),(316,139100905988269),(317,8966135548799832473746),(321,106114617548957),(322,846853145309220564801958363154),(323,1117024663345430617),(324,616568194793984471116289597606),(325,846779546430816403),(327,1504246261309030447),(329,1094498968694874259),(332,1089973376620331187),(333,1089971177462849682),(334,113647070369190612883423287),(335,1089973376620322962),(337,2064508),(341,1819518574713471015),(360,113647660665000972193112119),(367,927847080649941007),(371,1094477526070321287),(374,1094477526070411414),(375,1932092074401251350),(376,1540279456911474710),(377,1558295504352788506),(381,9187523502581048852648),(383,136352328261814),(385,136351858475181),(395,139104395731101),(408,8855473083357954695207),(409,123617277192009961460531234),(410,2028399435128454376716930002468892),(411,2515266397298923014271456770277404),(418,1504246261309063182),(431,14630527066),(435,963872582959571002),(441,106115489931431),(442,38690238431659348105814095),(444,2332724718724998253256490438705158),(445,67404514359064042112933903),(446,12027736546106740891654),(447,1504246261309063238),(448,1504245711217672206),(456,12349472897),(460,12027664488512367419398),(461,71939757254709658328088714),(464,1121523315976560841),(467,109417084343102678267330634),(468,8523395675534191083655),(473,13208337187767570735142),(477,563016481593032760),(480,1094502817254269129),(481,9335110969819709972653),(483,1058470169796796589),(489,76473745663680668939722921),(493,1288072927291588630),(494,12175256455500821782538),(495,262473514573395310948597170186),(496,9335169527061702738093),(501,579423041812259350695612891274),(502,16912449633),(503,995415378242396298),(504,4908922547125553426963671872061578),(507,12765628834200420999227),(508,61149599567608196705159238151102537776),(509,15436218470),(510,563013732679901244),(515,1071985919098724522),(517,16913399937),(518,8781708649257020006602),(519,2028466291749516073564784185065478),(520,576491542320398358),(521,3506368),(525,1085468127255666827),(526,7018560560291902968519433935601686),(527,576527280542253112),(528,3539072),(529,76473745663671322218782898),(530,3408000),(532,1094498968963571890),(533,73450582456316567458594962),(534,864787895008985224),(535,8892330559207405863110),(536,936862535504150670),(537,576524531696025650),(543,3473536),(547,4722884429266077171738),(550,16107405424),(551,132505379938511),(552,8929066404873044705419),(553,16175055023),(554,8781519472781755277454),(558,1573008),(560,131955422773392),(561,1504253408134668358),(563,2028466291749516060052333485178886),(564,37783396483986388673036367),(565,76473745663681218024734920),(566,2332724719933924086383570313297926),(569,4722884455657577693222),(570,9187519004481060266153),(571,12470404365078758055954),(572,282280555275775397087943393298),(573,1058470171944542347),(580,15503941839),(582,130304208887976),(583,73148203422957272563351750),(584,576524531696156754),(585,923349533773119624),(589,24181431311148993462222862),(590,16643981409),(591,576529479565672540),(595,563016481593065532),(597,576493741612089370),(598,563012083009732650),(599,1139531664554606765),(603,133604757184693),(604,563012083009585200),(605,21270183481367067735327128900281384994),(606,7708187196958688130282974519984208),(607,576487143736950822),(609,12322934001327489499150),(613,8892402627794412347534),(618,16644055137),(619,8191327264458147020871),(636,136903762043084),(637,74962293209714411527741616),(638,12617969311017995788313),(643,4722830383871055749134),(644,255041945181199821217651351566),(645,576493741612023834),(646,4722884429816101527578),(647,9335174031210683580598),(648,846816881224440323224990384150),(650,544997684231733304),(651,104878779481598909382877239),(653,563013732679901276),(655,76171182144862932320731270),(664,12886081633),(670,16644276344),(671,1085497266528452713),(672,1135024762164027481),(681,1058448728581857422),(683,6937153602761000305435512970862614),(684,12322861933837510909966),(685,71939609680754869359984774),(686,126039482375448200147861563),(687,869297544769175725),(688,14020088509750865256508),(689,1053895093322637355),(690,103371201177185291808202822),(691,12765628834750780792858),(692,1139543762806513837),(693,12322888959833724805134),(694,1540279456911474743),(695,1504246261309030414),(704,576527279736946744),(707,194620672491619),(708,194621209395299),(709,130307833077937),(711,15705358563),(712,16242229475),(713,16242262243),(719,12886425658),(720,8670987650767506497709),(723,13208332681419566997542),(724,856730677555863171585989828686),(726,73450729886136376067539078),(727,1094496219177746610),(732,1089998668676251814),(737,73148646198845033249505318),(738,8191340768109532520587),(740,12953444525),(743,891425031574052344718489354278),(747,1121515068766822581),(752,626472924366146531820909822121),(753,1117024664621465805),(755,74962293209714411527602344),(759,71032730817082911062605962),(765,1499292),(769,4722830402015615115286),(770,113259361722383),(774,75264524673627467636285613),(780,12618036865013211848759),(784,1914089222441812010),(785,869297544165040273),(794,71939572589096243238879400),(797,9298244509318174343337),(798,5111761503278835184085114667237548),(820,2744448),(821,596759038692808010957141418164),(829,13651113095330339184727),(833,75264413790486196592697516),(834,72846377850447738093035690),(839,12886401088),(844,133605629862103),(845,1573020),(846,5111761502371808764470017132028079),(849,9298239976027773534337),(850,7627107077052457967525339046019156),(858,1135039059909247105),(861,9335052420824926757018),(862,1135041812513841332),(865,16644571256),(875,576519582752784426),(878,1121523865061097589),(882,4722830397065665044522),(884,1116995524140367969),(888,199018785882147),(889,130307833176253),(890,139104597278893),(895,1053944573828915243),(896,8523368657784717566090),(899,563016481593196636),(902,990897483688345739),(905,1121528814339891369),(907,9298276025716855750706),(908,1572993),(909,14351864145614343323654),(910,589328980125787104889837568134),(911,14499438098204019736582),(912,14647012050793696149510),(913,14315123789751604543522),(914,2312442300355490579888528234397714),(915,14942159955973048975366),(916,15089733908562725388294),(917,15089887040847405711394),(918,18136064262251954405949466),(919,3449143),(920,73147133372170714242826386),(921,3514655),(922,3547451),(923,8929070911222122463402),(924,2271877482961575959455378239143952),(925,8781582520977380917383),(926,8486322008206566809616),(927,166577756618766),(928,1116998272918749241),(929,3547423),(930,1085497266461343889),(931,3187043),(932,864771402066083937),(933,3252597),(934,4722852930459380867114),(935,14647165200672710262850),(936,9335137996364538454189),(937,11142090152090762821673),(938,4722830383870988599310),(941,12618090910408166268950),(943,32340979549720044529565710),(945,869297543829495962),(946,1071962825931726990),(947,9335137999663073304749),(948,103367400792108542871592982),(949,9335146978822566682758),(950,626472622171621152805172674760),(951,163354646046384696539016463816118745096239),(952,31131869222130632009891854),(955,3547447),(957,113643639274792352479641625),(958,1085468127255675049),(961,1932094823784398907),(962,14020088512500852293692),(963,1121502422705234089),(964,113643749955257346237980728),(966,139104932995265),(967,1040450275608486038),(968,3547457),(969,544988887400505424),(971,1982578),(972,14942313105852063088706),(973,66498631664601462463430801),(974,102266997989527),(977,1139544861915488429),(979,76473450479738993235148974),(980,76473450493247045351481520),(981,157240564826126),(982,3481935),(983,3514703),(985,3187027),(987,1035908187906162790),(989,1753174),(990,3449175),(991,70370489188366),(992,3514711),(993,139102986346675),(994,837768498281513018),(995,653098920910135311),(996,2482304),(998,3514715),(1001,8781460923787441963176),(1003,1099011914909311159),(1004,8486466157489234174016),(1005,702641815480746012),(1008,8781690629910171271334),(1009,56220437682920203387068467),(1010,589330491430653589613729669289),(1011,3481959),(1015,73450471757835527735664806),(1016,2973999),(1018,15704342625),(1021,1058448727910498350),(1022,9335174029561348718773),(1023,9150512881256066572303),(1025,109412029908202684592807978),(1026,1058448728111824942),(1027,136353267327054),(1028,1094477526070509718),(1029,1040455773166624934),(1031,2353044271366085089298874074783786),(1032,3449203),(1033,1612398074918617126),(1035,1040449725651321031),(1036,1053922586415644778),(1037,4722848400468722704410),(1038,38689574294820702671994959),(1040,102261024579611),(1041,3449191),(1043,1071962826737049773),(1045,2031736),(1046,4722884447410435317786),(1047,1094498968694833299),(1048,139101107364013),(1049,1085494517749383337),(1050,70730351788228314701971594),(1051,12765664862997775466522),(1052,1139544860908789941),(1053,1139547609688113333),(1054,38689869442725882091987023),(1055,98968060395688),(1057,1121529913448865973),(1058,896344759624742151614636867626),(1059,594281949061138215794157076504),(1061,138552290582606),(1063,76473229078273864857125019),(1064,8965964399368870363290),(1073,80273610948632),(1087,1080983769819512859),(1091,4722830384421281349679),(1093,8523368657784717525126),(1096,8191327264458147283123),(1105,1035858154019414039),(1106,1089987120515678387),(1107,819735405792378934),(1109,837749804301860922),(1111,105562915291270),(1112,139101107364027),(1114,927840490828922958),(1115,1135039063197065312),(1117,981883686357368922),(1119,69823804979453883109982342),(1120,9335137971623983227054),(1122,864791189852258327),(1124,136352328237113),(1126,1139543212648169641),(1127,11437499272096353927190),(1128,8781695141208056717351),(1129,76473745411448850015985837),(1131,1135006073687965820),(1132,196819561537571),(1133,4722911482202137485337),(1134,9335169527061367193780),(1136,12765664863547799822362),(1138,14315123807345938333762),(1140,6125867125761287662362824324538382),(1141,15436611686),(1143,626472622208528145703354466485),(1146,9335137998013873062076),(1152,927808049665204302),(1154,9335169526508725649581),(1163,71939794188743398680830158),(1165,71939609680768615469858967),(1172,569514986882342018429739950214),(1176,8892402627796895400081),(1179,2028404386284037923464322595749894),(1180,101716906614955),(1181,106115490021547),(1186,931005871798913197877985361976),(1192,4868318085423767759209294285430863),(1194,105564995969197),(1195,34758831188952601950634006),(1196,3383424),(1197,16644751449),(1198,3408064),(1210,576490992228941846),(1214,1966192),(1218,1139543212648112304),(1219,1080992561818869856),(1221,192),(1227,7505115550093248009750285254524978),(1230,16107700336),(1231,32644945066118975328665614),(1233,76473708761184222754242733),(1234,1558296054712647739),(1235,76473561178223881248661642),(1236,8670969634171181932686),(1237,106115490013355),(1238,132504104575133),(1239,2941231),(1240,1117019159009239136),(1241,136354877718617),(1242,1896079222515712050),(1243,8892199937224012562579),(1244,3449209),(1245,1094503917638443206),(1246,13872496542763753201752),(1247,1035947773545725979),(1248,1884262),(1249,38690090808156164995727385),(1250,113643749955257344492838937),(1251,37783396443447394352685081),(1252,508960090381549647),(1253,954876934013632654),(1254,1053968764360220768),(1255,824256599686439062),(1256,131955220938833),(1257,132504104665261),(1258,16174817461),(1259,1058466873409683663),(1260,3506304),(1261,8781623074816718921863),(1262,4827785482279747537572206623506606),(1263,132504976629838),(1264,116562259992721),(1265,71334740879533037279838348),(1266,11142297321521979711530),(1267,111829918476942290041921591),(1268,1085497268072095913),(1269,1094478076094898346),(1271,12618009843414642122777),(1272,8781650092016235233422),(1273,1071985917487825005),(1274,11142315338119512449038),(1275,1094477525801844870),(1276,144),(1277,76473745663680669208248497),(1278,8855419053355559501905),(1279,9335174029561348759733),(1280,596759038582145557614388707462),(1281,136349106577424),(1282,76473561178222231981219978),(1283,9335142475223409205418),(1284,113643491678320666228826199),(1285,9335137999664885547210),(1286,3514721),(1287,15705047146),(1288,810745251451199633),(1289,601709589444483044662576472214),(1290,3416379),(1291,851266649558089786),(1292,1139544311086096562),(1294,14631305306),(1295,80273610948704),(1296,139103053611165),(1297,1139547611231699154),(1298,1040449725382910154),(1299,3481903),(1300,1396217593001721878),(1301,1058466322848465038),(1302,1094503917638443174),(1303,136902151151773),(1304,1035927976296177703),(1305,3547439),(1306,13825220686),(1307,139101174358189),(1308,139103053766856),(1309,1117010367546597430),(1310,106115490029747),(1311,3416445),(1312,856727051368718100774339076155),(1314,1139516821147631770),(1315,9298244509318174482601),(1316,8191286724913870004363),(1317,14899863727),(1318,1085473625686343855),(1319,1917034),(1320,18136064257745605194104854),(1321,1139547611231699122),(1322,12953428125),(1323,3416411),(1325,76473450479738995181469900),(1326,109412398870107956041179215),(1327,16644964481),(1328,14430101679),(1329,623994324130717185554378997902),(1330,136351656714294),(1331,139104395731117),(1332,138554572283928),(1333,1094503367748239538),(1334,13208413754460270542886),(1335,247614002861602096447494873094),(1336,8781618569567756492935),(1337,71032620132114319019442344),(1338,1135039057962737692),(1339,136354877939814),(1340,9334975834338937225364),(1341,74962293218737005958398120),(1342,1035930179346415643),(1343,32341680530503393123622950),(1344,1085498366644265136),(1346,138553096110173),(1347,1071985917487980717),(1348,11437499272096421175334),(1349,29922832695026112912244742),(1350,950328247362216010),(1351,1085473625619234989),(1353,8486484158686758821927),(1354,8781695141207319634086),(1355,72845602992634242041725062),(1356,102816753819802),(1357,16624574905800796888285198),(1358,8633918497494601515146),(1359,2028448957264014187361744988487686),(1360,98967590600871),(1361,2170465435547780508135207559380998),(1362,13060772240176380764199),(1363,13872496542762679066649),(1364,3416435),(1365,8966189605742276296870),(1366,11142315338119445266446),(1367,66526896463929),(1368,66526896398391),(1369,100063679086649),(1370,9150639008432972570679),(1371,2941243),(1372,71939277558301695017074823),(1373,13651153631026661179442),(1374,9003105598140916899991),(1375,981853444753825816),(1376,136352327213111),(1377,990897483755503764),(1378,1103514961828012178),(1379,66498004475308455373398164),(1380,13208332681418425950255),(1381,581900131001166710606501732522),(1382,23112760263493862425046894674157015645188122894486),(1383,1071985919098314891),(1384,9335174016363987919017),(1385,1089992620221554834),(1386,1071985919098216587),(1387,1572928),(1388,1139543212648317098),(1389,616567590404861635698158518422),(1390,837732759052410931),(1391,927808048926761015),(1392,576491542320398361),(1394,1139544862318485724),(1395,623997044324505297010300420268),(1396,842272097640358027),(1397,1035947225669755014),(1398,1117027414004408500),(1399,1116992771736731698),(1402,3481963),(1404,139104060407989),(1405,1071960626908471438),(1407,9335169527061367455956),(1408,1139544860908855477),(1410,109411771653779054783848495),(1411,16174817457),(1412,3416427),(1413,98967590600800),(1415,102816753819818),(1416,139102985756733),(1417,8781704123665549222057),(1418,1085497268072218825),(1420,869291496649850976),(1421,12886179984),(1422,1139544860908855483),(1423,13577871088677286715472),(1425,5838921751),(1426,69521425950599287017750662),(1427,1094495120404332698),(1428,8892402629994643587241),(1429,1040449725315760270),(1430,121510599164104),(1433,96718788444595699669467183),(1435,1071983720075149383),(1436,13825998926),(1439,1090000867967975594),(1440,12322906976431257542726),(1441,136903694680169),(1444,136903694753961),(1446,586835264922934209310628372494),(1447,1914056233065988110),(1449,12953518129),(1450,12953493680),(1452,1364621477110136854),(1453,869296994879168658),(1454,16040878255),(1455,2028404386284037923462673126735878),(1456,1135043461982617789),(1457,136355885326525),(1458,1116998823077920948),(1460,1572960),(1461,136905573728361),(1463,9187347838004714774624),(1464,121510666248348),(1465,70730683825120790760251596),(1466,1139547611231781084),(1467,9335151509361906786461),(1468,9335110969269954388122),(1469,133605831123122),(1470,8966135555399117086874),(1471,8191327264457341853834),(1472,9187568539678377894089),(1473,1121530462063894697),(1474,136905573990569),(1475,1094498968359362743),(1476,9335169526511208620205),(1480,15503966415),(1481,563003285842837578),(1482,2028466290842674116885172300431366),(1483,1071983718934585510),(1485,7121240444704224657556),(1487,7505387856700126030729720984199195),(1488,8892402629997260972201),(1489,13356005721448725102666),(1492,113256140496911),(1493,1278096),(1494,1040449725517127830),(1495,1121528811319697504),(1496,9335124487216131956941),(1497,1425454),(1498,1139539913509036205),(1500,8966176068551893532811),(1501,106115221495953),(1502,139101174431901),(1503,1116991675178483841),(1505,15772401871),(1506,8966176068551625236614),(1508,71939757236704607144108167),(1509,11437850617188719050774),(1510,128106058088617),(1511,132504104698025),(1513,69521425955105635693084872),(1515,623996742240588306150480822446),(1517,16175161566),(1519,13208413754460270772294),(1520,824256049930616982),(1521,119856431898714),(1523,15772475614),(1525,1071986469457453099),(1527,11585037213481465954351),(1529,1558296054712582203),(1531,9298276039463033012434),(1532,1396163716999209010),(1533,138551351017569),(1534,1139544312226996437),(1535,71939794188743398680805580),(1537,106114683740217),(1539,869297544366366874),(1541,16175128798),(1542,1040450275608510671),(1544,842259452384034912),(1545,1134992874514653275),(1547,851282596369686674),(1548,76171219038350535755956427),(1549,38690238422652149320867919),(1552,16617114724944771795730637837180223498),(1553,16913006716),(1554,1094478076094881962),(1558,1139540462862344379),(1559,9150670534185087017089),(1560,12953452605),(1561,1687630),(1562,12953550905),(1563,12952477745),(1564,76171182144862937690120394),(1565,1099011915781652655),(1566,76171182131347190535807180),(1567,106115489988665),(1568,14631010394),(1570,2028466291749552967052931537059858),(1571,15503966383),(1572,1179673),(1575,136354072633434),(1576,132504104689837),(1578,9335174027361318961352),(1579,8892402629447505019053),(1581,1139543212648267957),(1583,76473450484245341574242449),(1584,1139540462862213293),(1585,16644776141),(1586,1139543212648366256),(1588,224308023312483),(1589,139101174366365),(1590,1085494518957662409),(1592,132504104698001),(1593,9187550532427432255689),(1595,1085498367919333552),(1597,1094504467595583690),(1599,1139544311555596466),(1601,100065692762251),(1602,916177787583101432530488442964),(1603,1121528812259319953),(1607,9150584977888942637206),(1608,1085473625686343825),(1610,1071983720075436198),(1611,1139516821147566234),(1612,1135043461982527668),(1614,8523395679932774531207),(1615,8929066404872709161106),(1619,1085494517682217105),(1620,1058449279075721355),(1621,623994928667413969166757707983),(1622,6369280803736230665563365718851643),(1623,1085495067505197165),(1624,16617195862012337906097615701350211602),(1626,70729097265498520244568235),(1627,71032730812578761746538634),(1628,1058473471284658342),(1629,13577366650333038387277),(1631,73148535482366097423524041),(1632,1053939631262097546),(1634,121510733349021),(1635,810742502202146832),(1636,589329584920792334981152489639),(1637,136905572950073),(1638,132505379938449),(1641,136902151110825),(1642,9298280542513911234761),(1643,1139540462862344349),(1644,100066766545042),(1645,74962367014719950362837190),(1646,8929070911221921120426),(1649,1612416766616059942),(1650,108208048433055081739894822),(1653,16175194339),(1654,9335174031210750632136),(1655,8892393620597372199057),(1656,1139547611231781052),(1658,7600878270131204579382),(1659,9335151511563211866284),(1664,626471413208682846405227020459),(1668,1103488024195801264),(1669,9335133471323024957615),(1672,93696068076206599713513494),(1677,134703127920821),(1679,15973671119),(1680,1040450275608486035),(1682,15200693644017212915800),(1687,11437373169657520111641),(1689,1139547609419415733),(1690,9335174031760506552529),(1692,1139544312226742453),(1693,2974031),(1694,1950089428668301334),(1695,1121523315305357481),(1696,16443252917),(1697,9335151511563211866289),(1699,9298280542513239957673),(1702,2535600817311215543840439949131810),(1704,16912711804),(1705,7626800087267668160892827654226016),(1706,116009685147786),(1712,2535600816102142132265419658395682),(1713,72846562281873423809519758),(1715,15089733922307694616582),(1716,102816485294234),(1717,819754099772031030),(1718,986394433816969373),(1720,12214607926),(1721,133605831155925),(1722,8781442908838773792903),(1726,999920078253801619),(1728,71032730835103358228185226),(1729,106114483200145),(1731,106115221594269),(1732,139102986313901),(1739,66498447057536491931697290),(1741,139101174456496),(1742,8191327264458147283090),(1743,1139540462124204220),(1744,76171514199768713148104873),(1745,7933036814230610911367),(1746,14020088508102268911676),(1747,9335052420824927109274),(1749,76171219038350535755800752),(1751,13577348635934797389872),(1752,1139516821147680944),(1753,1121528814205984944),(1754,1896078671618916402),(1755,9335174003719671251113),(1756,1139544862318485692),(1757,75264635322574957832405161),(1758,9187564047073665196177),(1760,8191345281055680061597),(1761,1117024664621359272),(1762,13355929156955920621615),(1763,1094503917571219657),(1767,16913465473),(1768,16107307120),(1772,16643727447),(1775,15772401839),(1778,1139516820946280621),(1779,1071953480082833547),(1781,614090803816416128956676489358),(1782,589330189051624733917454647434),(1783,9298276039463032750258),(1784,1035926881885814886),(1785,70730536080009972552138919),(1786,13208386729564038815782),(1787,128106460790951),(1790,108202698242195238399959087),(1791,224308023345251),(1793,74962256325246109491724454),(1795,71939794188743396533059756),(1797,927820695659610193),(1798,76171182144862937689718954),(1799,9150639029324163661929),(1802,1116991675178483832),(1805,981870491076845706),(1807,8633923006042299809964),(1809,76171477315281164759933111),(1810,1139543211641364653),(1814,124806650757288),(1818,9298249016208954138736),(1825,8191349782456284315798),(1826,8781492450084345192587),(1827,8781708649254872260778),(1828,76171182144862937689759914),(1832,4192710258614144095408718211193115768867061794),(1833,11437499272096421175318),(1835,4722776353871411855374),(1837,98967590600728),(1838,1053941280395296874),(1839,98967590625448),(1842,8486430115490425069607),(1843,119857236893723),(1844,981897975645864011),(1846,136905372475561),(1847,72846340961487379959759016),(1848,1139516821147631786),(1850,1630433370859986986),(1852,9150620988537844391975),(1854,1094495120404390089),(1856,1396163716999208998),(1857,11437247068317056942099),(1858,12617973856),(1859,16443154528),(1860,14942159963120948363279),(1863,109412398870107956040917039),(1864,837769598330101899),(1865,106115489980561),(1868,106115422855313),(1869,74962256325246109491724327),(1870,8781442908838773768327),(1871,122408351372412926619615298),(1873,123315045737123898500644930),(1876,6936682921528617214091),(1877,8670969634721743102099),(1880,14351864159359312551942),(1881,1121530463808970936),(1883,132504104698031),(1884,4827792911429812183138106617438374),(1886,1121529912375124149),(1887,14351864157160289263626),(1893,1139547611231649980),(1895,9335043399330544656560),(1896,9335137971074227364009),(1897,13872496542763753201720),(1898,13873054991866326212664),(1901,1085495067438227601),(1902,11437526291494759424041),(1904,247607957310063223079140941863),(1906,136902151209141),(1907,9334921798841533825192),(1909,9335174031210683621558),(1910,9003105606937009897652),(1911,282281160218219465731658104847),(1912,1085497268340654256),(1913,1139543212648169648),(1914,2028404385075001391856204877324298),(1917,11585037196439035723823),(1920,139104060121269),(1925,108202661326189092844003375),(1927,1121528813870096557),(1930,98967926145121),(1931,8781492448434943303822),(1932,1085496717980688557),(1934,67404514336541646064418902),(1935,1080943082922696719),(1936,9334894773395344654475),(1939,9150404794861318774800),(1940,8892402614602017669289),(1941,1134973634403524704),(1942,828762948831117480),(1947,8892402629997260775591),(1948,91276150149420264703877134),(1949,981902378725490711),(1951,1360181098864492558),(1954,119857237680263),(1955,842268248611438740),(1956,134702188298408),(1957,119859250946183),(1958,986394433817034909),(1959,61147023406922231373257586619848196130),(1960,1040455773703315625),(1963,98967590600860),(1964,1080962878159519856),(1966,111829881506892948957519927),(1969,71335294344913888814252206),(1972,98967926169768),(1974,108203104088588605979025455),(1977,8633945489401927565418),(1980,7626800101776549144912080545464376),(1981,1139535513248047272),(1982,10470162529),(1983,9335169500120178032760),(1984,9335151511563211907253),(1985,138554572284001),(1986,8855491099955487432747),(1991,1139543209829400749),(1992,131954281152609),(1994,1572961),(1998,1278049),(1999,9335137998015349399721),(2000,8855473044873370263623),(2005,869298094256488545),(2006,16643981329),(2007,98967590600801),(2008,136902151053457),(2010,1179745),(2014,869297544769151121),(2019,869295894763380881),(2021,1135026965348057115),(2028,9298212957725321977899),(2029,1000289707586574404256400736290),(2032,981886983817609243),(2037,71939757254709655643439238),(2050,7121294487350735511648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546102 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5e26385ab0dbd 0xb2c14b8adb0b65 0x1a243818289059e 0x65c48d82d48513) (w 0x1afc0dd883f1ea2 0x10409887030512 0x3e520cbc16d0d12 0x297c57781bb86e2)) (q (w 0x20fc2ea81c10513 0xa5e2da86a704e6 0x29e47018f8f0d35 0xe24353829702f2) (w 0xd4c37d4297992a 0x71441f82fd0c6e 0x32542da8389052e 0x2ec09886990e06))) (q (q (w 0x4f40cb827b0162 0x5b434486a70082 0x1d9c54b8afa852f 0x3cda165c83f0346) (w 0x18c437d82cb0baa 0xa22165cc6d0712 0x77a144cf51036e 0x68c5da8acd14f2)) (q (w 0xa5c1658289107e 0x1a642ba87030d4e 0x1434482730262 0x2dc05880bb0012) (w 0x4f40b6819704f6 0x17c09541df8082 0x20fc1c486990152 0x77c5fb847518e6)))) (q (q (q (w 0x65c13d80bb0162 0x1c0c09e804102da 0x2b5421640418262 0x1234109836b1b02) (w 0xf345ff8211041a 0x1c0c0bc85e50706 0x5b66698f94827b 0x5b60b68cd316d1)) (q (w 0x24fc4b786e511e5 0x29cc0e0816c832f 0x1042b88575027a 0x18d209ec0130da2) (w 0x5b453981df83c2 0x284472441e18e06 0x15c438189f903c2 0x181a109c0410aea))) (q (q (w 0xa2638184150812 0x392214bc25313f1 0xb2e0b687031272 0x662169ce9103dd) (w 0xa5418d8199818a 0x1b7c260869305a6 0x72c14481970596 0x1c0c0bc8e0d0c7a)) (q (w 0x4c434c85710aea 0x84c5d9840b0082 0x147a581988513 0x66609886990ae2) (w 0x244019809b13f1 0x245c5ff83830332 0x79c1028207032e 0x1c0c0e581e50402))))) (q (q (q (q (w 0x29cc5d9840b0082 0xbea019c5710aea 0x392427c821106de 0x29cc01984070c12) (w 0x15c409e82130512 0x65a019c5750e06 0x2ecc0e5809b8dd2 0x3bb4022869d1b02)) (q (w 0x15c42ba80330d7e 0xce20580410262 0x2f5c0f280c91cbd 0xa443eb8d8102d6) (w 0x2b3c5614045808a 0x1a6438181ef06b6 0xa4c02280c50182 0x15d409880410066))) (q (q (w 0x474561413d8ae2 0x1a6409e820303ce 0xa4c02280c50182 0x15c409880410066) (w 0x2b3c0c240458aea 0x1147068d810c12 0x15c42ba8703018a 0x30414981310d32)) (q (w 0x2b3c08e40458066 0x6162d0835a827b 0x4c434c80c51585 0x6143818293027a) (w 0x1142ba85710d3a 0x2b0a019c0330182 0x32435f404586b6 0x32614987d702d6)))) (q (q (q (w 0x104389871904d1 0x7bc06481cb1766 0x18a453981311b02 0xcc381866b17fe) (w 0x218a09ec5710aea 0xa5434941858296 0x373c04d4197890e 0x7bc0e580c9027a)) (q (w 0x29cc02081311b02 0x1c0c3358bff0c52 0xcc5d985710aea 0x3045dc80448137) (w 0x240628acf0d32 0x19ac5ff86290262 0x1c0c01985710aea 0xc44fc40458136))) (q (q (w 0xe24064c4c1099a 0x2ffc3148a730262 0xcc2b885750cd6 0x6f4500413d8e06) (w 0x2fdc27c86df09b6 0x177c02280e9027a 0x26c00180090712 0x18a453980410262)) (q (w 0xcc381866b17fe 0x1afa022c5710aea 0x1040988eed03c2 0x29cc02287e504aa) (w 0xcc3358bff0c52 0x26e38185750ae2 0xa4c0b5807f13f1 0x63c119841b0efa)))))) (q (q (q (q (q (w 0x29cc02282550136 0x15d43358bff0c52 0xce38180330ae2 0x2fda022c1b717c1) (w 0x4c416a84cf02da 0x37bc13987168137 0x4f606082f51c46 0xd6c08cc1191585)) (q (w 0x66606086990ae2 0x6645c384cf0b59 0x1040ca818f018a 0x63e09881790526) (w 0x26a0cac7ef170d 0x2fdc16686df0382 0x4c426484cf0d26 0x4f416a409b831e))) (q (q (w 0x26e2b8818f0136 0x83a09ec05502ed 0x1a6409e818f9e96 0x4c406280c10ae2) (w 0x30441f869b0526 0x4f616b81950136 0x17ea0ccc3cf13c5 0x1a6410582090266)) (q (w 0x31408c41e1818a 0x82406086990ae2 0x11e023811c83cf 0xb5c09e81e7107d) (w 0x65404d82930262 0x79e0608118827b 0x15c02f811d1b2d 0x1540e7405780b2)))) (q (q (q (w 0x15c434c81e70412 0xa4c06281950182 0x133c349809b107e 0x1a6c09e80e70262) (w 0x133c34940558182 0x11c57d405f859e 0x30402b8133041e 0x15c0c781a680af)) (q (w 0x1a642b887031542 0x15404d80c10082 0xa4c09880c50bf6 0x804102842c80af) (w 0x5a44f582e7003a 0x2a840608ae9068e 0x3d1472281a681cf 0xbb455080e7022e))) (q (q (w 0x15402f80570522 0x15c438182930136 0x3c5c22e40558082 0x66202bc703104e) (w 0x82c106824d08c2 0x26e38184ca80bf 0x8140cc809708c1 0x26c02f8635040e)) (q (w 0x5e434c85750e06 0x1b440ce842c80bf 0x1c0c31a820515f6 0x1413d84c100be) (w 0xfd402b8eed0d7e 0xa42b885750006 0x840988033034a 0x10402a81a9003a))))) (q (q (q (q (w 0x1b440ce895502f2 0x1413d84c100be 0xfd402b8eed0d7e 0x7401485750006) (w 0x2bec09885710066 0x69438181a90042 0x760bc804100aa 0x2a2010c0bb008d)) (q (w 0x24045404794aa 0x2c44174057800a 0x11c22e405f818a 0x17941e280988117) (w 0x9ec26082fb038e 0x1047a580bb0042 0x36f402381790ae2 0x1c0c0988eed0d7e))) (q (q (w 0x2a4045805900aa 0x2a4023805f041e 0x2a2010c1310d32 0x4c402f80211e8e) (w 0x27e47de814880b3 0x21d406787bf06f6 0x27e2045c93f11e6 0x15d40458f951d32)) (q (w 0x3cc010801d00aa 0x3144205401d80b2 0x76010801d0e32 0x24fc4b888b70e99) (w 0xd12010c40b12be 0x1662b383d7026e 0x8cc6f3807f0309 0x36845fb408b84a6)))) (q (q (q (w 0x2e4c261846510fa 0x21bc439887b07ae 0x52c38589d90f5e 0x15d43818507046e) (w 0x28d204bc5710e16 0x25e2ba809700f2 0x1c6420587131b9d 0xfb404b89c08133)) (q (w 0x4c40458bb31ae2 0x15400e8faf032e 0x27e438180410066 0x25e38180988117) (w 0x2a419f8fb116c9 0x2c2c43a89f90292 0x22e00e80550116 0x6e40db837116d1))) (q (q (w 0x6e40dd40999616 0x22c04c8faf036e 0x6dc0b6408b803a 0x2eec7ca40999542) (w 0x26e0b681bd13f2 0x22ec7ac852f0a35 0x15c404d8e5d11ae 0x2ecc3c3891e8137)) (q (w 0xff40ea83270652 0x242445b89730e9a 0x24fc585897912e2 0x15d4205809b12be) (w 0x9944fc409b8ae2 0x1c0c5858da10163 0x2ecc30288e881cf 0x8dc12a82651466))))))) (q (q (q (q (q (q (w 0x1c0c04b8da10842 0xf5c546827a822f 0x397400688d7116a 0x39c08b88bb022e) (w 0x3bb434a86bf0136 0xcc02a801d0116 0x10409885710aea 0x109452b83f6803b)) (q (w 0x385413d871108ca 0x22ec58588b50f8a 0x21a2006ce5d001a 0xce4738913154e) (w 0x295c4dc82f30206 0x13541eb84250086 0x1a14498805680ab 0x2c1202bc2550462))) (q (q (w 0x2ecc0198efb1622 0x285458489b900ae 0x7d426a84250086 0x1a4c13d82730012) (w 0xce381805508ca 0x26e402acaa710dd 0x23b4403894b0086 0x7d402b40338066)) (q (w 0x26e416840578012 0x23e44c987110086 0x26e414e40338066 0x23c44b487110086) (w 0x15c42ba86990066 0x19b40e586848067 0x293419386ef0622 0x1f3c52b873512ba)))) (q (q (q (w 0x15c13d846505e6 0x88a02bcb1304aa 0x75403c80cf0e7e 0x15c5d988751462) (w 0x23cc484810307ae 0xcc4af893f12e2 0x15d40988703001a 0x7477686a70ae2)) (q (w 0x18cc630400d8082 0x3bb4353800d1346 0x7402086990e06 0x7845ba8a7a801b) (w 0x1a6438181790c66 0xa4c00e80410262 0x19bc66689f88067 0x32441f40578e06))) (q (q (w 0x1bbc34586890712 0x4c401980570c62 0x3334794408b803a 0x3cb204dc7030712) (w 0x17ea064c0c1060a 0x32404d869900c2 0x17c02b86310116 0x34019801d0262)) (q (w 0x15c05880c880af 0x20fa02bc00d0066 0x294c353846b1706 0x1a64006803300ae) (w 0x22a006c01d0262 0x133c019883f008a 0x1a2c3448eed0df2 0x7434c800d0d2a))))) (q (q (q (q (w 0x2745578364801b 0x1e440c882411f2a 0x304072868f0842 0x2ecc14b82288067) (w 0xce0bc87030066 0x1a6401983270231 0x304149800d0ae2 0x2b42019c13100be)) (q (w 0xcc51180458982 0x84441f4033803a 0x15e5298ecb16ea 0x32413c805f0231) (w 0x304149803300ae 0x15c400e81310d32 0x25dc4d88d528067 0x2902045ca5f12e6))) (q (q (w 0x3de420f87890af6 0x10c4dc842514ae 0x11e4051827a8163 0x250c3c4894a81cb) (w 0x25bc3c4897681cf 0x40c2bd8566822f 0x295c20f878912c6 0x46602189b9084a)) (q (w 0x12541c7852d01c9 0xfdc5a0856708ca 0x26344c189690206 0x39c08b84430232) (w 0x1ebc2128a570cea 0x39602189b913b2 0x251c4c480b11331 0x25147bc80e512e6)))) (q (q (q (w 0x2c652f80431372 0x23ec4cc8aa710f9 0x2c7c1b540e592e6 0x51444c40e78df6) (w 0xd545a986610b82 0x2564400844301ce 0x1a6455982d914be 0x26e425880b101ca)) (q (w 0x1a543538a5f0086 0x14f208bc5750ae2 0x25dc22180e706aa 0x25644008699022e) (w 0x12c405882d901ca 0x10402189b91316 0x3bb434a86a714be 0x15c400e800d0066))) (q (q (w 0x1544a540b18aea 0x26e4058893f11da 0x1a543538a5f0086 0x15d400680331dda) (w 0xd545b2400d803a 0x3e5400e8f9d0067 0x26e4558878880ab 0x23cc4b989770086)) (q (w 0x10452f805512de 0x296a02aceed0d2a 0x91c02a40b18cd6 0x15c400e800d0162) (w 0x15a02ac7030aea 0x154511850f008a 0x3600e8699001a 0x288c02b84c11709)))))) (q (q (q (q (q (w 0x11600e86990d4e 0x1a6458e88b10df1 0x1a6a02ac01d001a 0x65c2b8801d024e) (w 0x1ba45b44057801a 0xe2401880608163 0x2c2018c1790c62 0x7402b834b16ca)) (q (w 0x1543438045001a 0x15c4e7880880af 0x3426780550d0e 0x33341de845e80ab) (w 0x15e33686710c62 0x2b2a030cc2d05fd 0xeb41c1863903da 0x2d9417f40b18006))) (q (q (w 0x1bbc022800d170e 0x1a640308689003a 0x1545c38045003a 0x178c31c4061801a) (w 0x7cc1908e1b0062 0x2b1c565403182f2 0x22c437d803101cb 0x1c0c6d882330392)) (q (w 0x15d42b8801d0d32 0x18402080450d26 0xc098805f09a6 0x3a400d801f004a) (w 0x340cb8055170e 0x15d42b880e48063 0x1a64098805f001a 0x10540df826e80c3)))) (q (q (q (w 0x162c1e783890eda 0x114098870300c2 0x1a6400e86fb0082 0x134c022817916ca) (w 0x2e1c074801b003e 0xc40e0800d032e 0x22c2030c0550d26 0x7403080e58682)) (q (w 0xc60188297001a 0x27dc01182971d39 0x1bec38181790162 0xe242ef80568047) (w 0x1bec011863104aa 0x7434c80e50e06 0x3434985750ae2 0x15401884db0082))) (q (q (w 0x221c43340238262 0x13d420f403190f2 0x23240188ae111fa 0xc638c8aef0e32) (w 0x8c5d980e516ca 0x1a543498273003a 0x1140068b870d12 0x72011c0550082)) (q (w 0x2a0202ac00d01ca 0x13fc1c1863904aa 0x15c42ba87030fca 0x5e4022800d0262) (w 0x7402a86fb0046 0x2d9456140618d32 0x2a0431c8acb0636 0x5e42ba85710e06))))) (q (q (q (q (w 0x15437d800d170e 0x13043498699003a 0x4c427f838300be 0x2b0a058c023008a) (w 0xc6c015808d04c2 0x5e431c8acb178a 0x98c018402b836e 0xe0c1e580b10056)) (q (w 0x1845d9805f09fe 0x9cc34a80550df6 0x131c3498689170e 0x1a6401184c10992) (w 0x15c400e80410262 0x8e022800d0aea 0x37c403c87110a0d 0x22d470a80c91ad6))) (q (q (w 0xae7128bb31616 0x12bc738800702e9 0x20fa02acf691e42 0x8dc01580551b12) (w 0x1be434a80308057 0xc041a48bb30abe 0xc61398291107e 0x35ac38884f511b5)) (q (w 0x2c2c70a80c91cb6 0xc434584af0d2a 0x93c78e402b8056 0x18d2018c83f1cbe) (w 0x77414886fb041a 0xac01884af0692 0x340cb80450046 0x1c0c2588041003a)))) (q (q (q (w 0x38b2006c6990aea 0x2dd200ec00d008e 0x382a011cecb0422 0xd12015c3450986) (w 0x1062f980319a76 0x1b5a00ec01d1315 0x251a022c9711cd2 0x31ac7ce404780f2)) (q (w 0x25c4734804080ab 0x2ecc308807900aa 0x64c419843b1866 0x15d42c7863b13d2) (w 0x7413185830ae2 0x2afa02ac98b001a 0x1a341398aef0296 0xa8c37386eb0d2a))) (q (q (w 0x15c44fc809b08fe 0x25c4ac882904c6 0x304381801d0e26 0x15431386111316) (w 0x262c38182631652 0x98c1b78327003a 0x319202fc98b003a 0x74131805f179a)) (q (w 0x3ae202ac0551316 0x5e4381858f1be6 0x1861aa80a880bf 0x2d9202fc25100bd) (w 0x1a6403080c11d96 0x52c423408d9316 0x24242b180448163 0x7142dd838b0162)))))))) (q (q (q (q (q (q (q (w 0x2ecc4fc8bbb0372 0x160c2ba870300be 0x7404b898b00aa 0x2342b8800d0b1e) (w 0x25cc60d8978808b 0x160c4af893f12e2 0x2642dd405f812e 0x1c0c2ec8d3f098e)) (q (w 0x744c5858f02f2 0x15d402f86e9001a 0x344c580c100aa 0x1140468571003a) (w 0x17e2ae8868808b 0xdbc3748425064e 0x27e40a582611f62 0x23404b898b0182))) (q (q (w 0x15c41af83ed003a 0x11e41794099811a 0xe5c081827d172a 0x3b448484f709e2) (w 0x26c419f89c717be 0x3ec41b7897715de 0x4fc44a8c4904c2 0x10c40087cd1046)) (q (w 0x21d44bc895913b2 0x24fc479896f12e6 0x2644b688bd12be 0x23404b80450b1a) (w 0x744c580c100aa 0x19d4258800d0b06 0x4b2006c5710aea 0x2ecc15b8ba90f56)))) (q (q (q (w 0x262c1a68e9306da 0x33c09f8c49112a 0x23cc4ec873310ea 0x373c2ba800d0d32) (w 0xd3c34d401d848e 0x15637c804586ae 0x3434c801d0d5e 0x1f0c211883a803b)) (q (w 0x262a046c00d0d32 0x1aac34684c11d7a 0x3a1200ec01d001a 0x3400e82af0562) (w 0x26847bf86f8803b 0x2344ea8f82812f 0x340bd8699012e 0x23600e87110e16))) (q (q (w 0x23435586af1341 0x74006870b0e22 0x130425b836c811b 0xfb204bcebd05ee) (w 0x7400686991602 0x3d3a04cc00d1a82 0x27245aa84ef046e 0xa84638887d0886)) (q (w 0x2c6297886d10c2 0x2c4193833b00bd 0x21cc4ac84251002 0x28d44fc849d0296) (w 0x342b88575012e 0x262c04c808d003a 0x761c980aa801b 0x17e2918ad30a4d))))) (q (q (q (q (w 0x21e2046c3e90b89 0x3e844a3409781ae 0x25e04b88f68133 0x2c64a385091311) (w 0x2ac2b68cf5012d 0x2dc14f409785e2 0x3963248d1e8193 0x39e03582430a11)) (q (w 0x3f8208bc3d70689 0x75428541199cce 0xce0608032824f 0x24744b489c510e5) (w 0xdaa098c719129e 0x12c44541338372 0x12e4ed8a25086e 0xba444480c11119))) (q (q (w 0xae441c413d85ca 0x4f609e885e8293 0x1d5204fc2f7013d 0x3a0a038c1d300e2) (w 0x6bc2d140dd81ba 0x163405d4169836a 0x371c5bf8c9482db 0x191c2c6800d0746)) (q (w 0xad41088b0a82eb 0x63e0ea89e4830b 0x3c2a0c8c7af0701 0x1d5402185f11046) (w 0x64e1c986690702 0x3bd20cac6471555 0x3b7416482dd03f6 0x40c544850d088e)))) (q (q (q (w 0x65e210877704fe 0x142a0ccc33b1849 0x36da0cec4ab1dc2 0x2f40cc883f07a6) (w 0x2d3430741a58d4e 0x145c4d241a78c0e 0x27341d341a988de 0x254a0d7c97312e2)) (q (w 0x16544b089810cf6 0x1f0417841bb8b36 0x71e00f8ab8837f 0x72632485731791) (w 0x1c64388870b1ee5 0xc0428928839f 0x16d40e28e02810b 0x79e232843283c3))) (q (q (w 0x1f540cd86590e0d 0xeec44f41ef92b2 0xb14053847683eb 0x30415288891576) (w 0xccc0fe888d0e56 0x32142c383fd0972 0x108402187771022 0x207c36487890b9a)) (q (w 0x23943ee87b312b2 0x13cc2bc8ea31d3e 0x14ec09e81f509ce 0x221444b8c130a72) (w 0x1a5c370870f111e 0x3492053c895113e 0x29c0b8895903de 0x227c34b870f112a)))))) (q (q (q (q (q (w 0x4f61e38e0c814f 0x7544fa89e51ddd 0x3a243aa817e82e3 0x8f439181730e8e) (w 0x75474781710472 0x7be006870482e3 0x1b6a0fac9f10711 0x11fc35484d9157a)) (q (w 0xe940fa4205801a 0x298c0cc859083eb 0x192c2a9825908aa 0x7143e9420783d6) (w 0x19141b88b5518a2 0x21d44e189768417 0x192c09e420d91e6 0x3b9449d413d83d6))) (q (q (w 0x84e19f836e841f 0x30d2114c33f18e1 0x674163424f864e 0xdbc1b8832705b2) (w 0x17ba0cec4210eee 0x139c0d9425588f6 0xb9416341b38726 0x9a627684fc84cb)) (q (w 0x19ba137c98511e9 0xa2663b82799b3e 0x36e23880db0839 0xa461198df7086d) (w 0x19c2137c26f1de5 0x6dc65c42918522 0x30418041b78382 0xa4632282908527)))) (q (q (q (w 0x1e1214ac64d1529 0x32b214bc1230242 0x1a5c1fe429d8906 0xad62c28a5c854b) (w 0x129c28685050865 0x1e5a162c69704fe 0x8141c44195832a 0x54443a420589f2)) (q (w 0xb360ea84ba8597 0x9fc13a827d02e1 0x10fc1668a3315ea 0x10a43cb41718842) (w 0x22043c6887c859f 0x3c52168c7110e2a 0x1be4169c2b904c2 0x15341aa8bbd06de))) (q (q (w 0xdb4169836e85ab 0x21d4165886b05a7 0x12a40848d9c85af 0x3ec45b086b908fe) (w 0xb5c1a8834d1cb6 0x21ac2b882d50182 0x396a16bc8750596 0xd445b1834d1f62)) (q (w 0xb2c43582d705a6 0xa345ad42d790ea 0x120c721868d016e 0x323a173c5710182) (w 0x15c4064829f090a 0x31c16c84108193 0x12140618e43057e 0x21ba061c54b0ae2))))) (q (q (q (q (w 0x3ae27080eb1392 0x32406181e71b39 0x151c2b8886904fe 0x14a466280eb0f2e) (w 0x2242061c87510ce 0x43c18f827303ce 0x146c43d80eb0186 0x15c417387970d2e)) (q (w 0x21f443a88830e16 0x14a4060888118e2 0x12f2061c54b198a 0x15fc2bd84ef1ac2) (w 0x1f5434b83bb0d92 0x1c2c4ac8829103e 0x21b44308c350193 0x1e5c638887d1106))) (q (q (w 0x21d4165886b05aa 0x1a346e08b5a81d7 0x30c07584830212 0x15c416a80c11102) (w 0xb2c43582d710ea 0xb2c4358ee50542 0x2d947d88faa8187 0xb2c43580c10186)) (q (w 0x4d420840c390ea 0x390a075c27f0a1a 0xa74346854b0f3a 0x3ac39a87970906) (w 0xc9c2b882d90842 0x304433833f10d2 0xd3472d826106e2 0x1c2c16b80c306a2)))) (q (q (q (w 0xb2c43582d51106 0x21d47ce89f910ea 0x1c2c16888828187 0x4267ce887481d7) (w 0x138406384d7051d 0x27243df84650f5e 0x1e4221812f13b2 0xaa439141e781d6)) (q (w 0x3afc25582c3053b 0x8f40fc81d316be 0x21e445185070eaa 0x1efc06380df175a) (w 0x1ddc43b886d10c2 0x2d0c440429f8842 0x66c53685a509c2 0x10d421c843b0716))) (q (q (w 0x192453542bf81d6 0x9fc16c82bf0f2e 0x62c16482c704e6 0x19409c8b2b10f2) (w 0x1f3406683d1053e 0x1ddc41184650faa 0x10c097895913b2 0x3ac06088670842)) (q (w 0x40c43a82cb10d6 0x396a14fc0c310e6 0xafe7d88d83145e 0x21d40f3829f10dd) (w 0x21cc08182cb10d6 0x6ac49b41e78186 0x37c72d84ab0a16 0x31c40ce8b55064e))))))) (q (q (q (q (q (q (w 0x79c43e89ad04ce 0x21d4075887710da 0xb2c43580c110ce 0x42406188730206) (w 0x220c2ae8796833b 0x7fc19383550a1a 0x30c43984250206 0x21d407588670212)) (q (w 0x2194165886b0182 0x21f458f86fc853f 0xd5463882d306de 0x14a4297857d1106) (w 0x2564400829f033a 0x30c439887501d6 0x426165886b0212 0x218c32f802f0f8d))) (q (q (w 0x18445108125043e 0x2c7465481cb020e 0x2c3c11b8a991e02 0xb4c4328cf710fa) (w 0xdb41b782bf0066 0x27e40ff8e9918e2 0xbe43a80eb1f3a 0x3b9c0cc86af1a01)) (q (w 0x366c12c82510496 0x342c77341258682 0xd041b7825904a2 0x6740ee8a06833b) (w 0x23ca092c0c1024a 0x21d20cec8fb0e2a 0x234c5b240eb81d6 0xd04060836d06de)))) (q (q (q (w 0x18040d241dd82fa 0x33c467b8eeb0a1e 0x7741a080c10d4e 0x24ec66e41a58f1a) (w 0x28f41a081a50182 0x83c18e41a58682 0x257a0d2c341034a 0x24fa14fc9670e2a)) (q (w 0x23cc429897301ce 0x39e4e888df12de 0x258c4b3851512d1 0x1e5c41687050a26) (w 0x17f405e80f30a52 0x2a6452f8b1d19ee 0xae47808b0f055e 0xdb45b282d91182))) (q (q (w 0x4941a080c10f76 0x2f60d2895b03ba 0x25bc4b985c10419 0x83652f89771462) (w 0xb4643984ed12d1 0xdbc11b84bf1765 0x6f405e8a5f1d36 0x330430088c10396)) (q (w 0x1344d3836f024a 0xae47808b0f1532 0xdb40d280c116ca 0x1c5437f404d8682) (w 0x2ecc10a878d1f0a 0x25c438a81ce817b 0x24243858fd8824b 0x75410b8719017a))))) (q (q (q (q (w 0x4fc53a40bd824a 0x216403580b0834b 0x2162058c41911f6 0x235a0e7c85d0e12) (w 0x27c10acb0b0e16 0x1c64628878d1cda 0x2c3c0de8ee685a7 0x373c1a0836d06de)) (q (w 0xb4e38c8c5105a6 0x1ff41b789fb19b9 0xb4c2058a5f0682 0x72c38c80c1017a) (w 0x25bc385898e817b 0x2174385885285a7 0xcf419d821485ab 0x3ac38c42d78e32))) (q (q (w 0x27944d78f6c81d7 0x23cc38588fe85cf 0xb9a174c7190182 0x35c07542ed96d6) (w 0x1eea17dc2e905eb 0x210c33282fb03de 0x1cbc16482ed0f2e 0xba44f2818b0eb2)) (q (w 0xbdc1598eb305a6 0x8dc1398dcf042a 0xace38c825d04c6 0x299217dc0cf01d5) (w 0xbd638c80c105ea 0x1e345df8a3d0e31 0x97405e81250566 0x220a159c71904c6)))) (q (q (q (w 0x29d409f844d0e12 0xbfe159840a85fb 0x3302182c0c116c9 0x1ff466e8ac50012) (w 0x27ec38c80c11a86 0xc6c3fe82988637 0x1c640608a5f13f6 0xace17f82b3042e)) (q (w 0x9e61c1863104f1 0xacc17fc36f0e31 0xb4c17d87708567 0xc6e4db871885f7) (w 0x190c33786ef1dd9 0x20cc03c858f13be 0x305c14c8bbf0636 0x3041a083530f1a))) (q (q (w 0xc6e15982b10e32 0x321c3a282110429 0x19c42582d504ce 0x84638c8dcf00f2) (w 0x19c4ef84571405 0x8443c6831b00f2 0x84615982b10e32 0xc6e48487111225)) (q (w 0xca615980610e31 0xd740c58f0f05a5 0x373c19383070ebe 0x1c2c48a432f85d2) (w 0x291c17d43339212 0x9cc05e871905ae 0x85216bc2e90566 0x62c1a882d3148e)))))) (q (q (q (q (q (w 0xb5c199875f065e 0x1c64108832905d2 0xacc158832704e6 0x36ec7164211824a) (w 0x2fc3538a230b1e 0xd041a98c170532 0x1c640608a5f0816 0x2fe15982110562)) (q (w 0x1cbc4f28c371511 0xc343c0877f144e 0x8460c5871904fe 0xa6638c8b0705fd) (w 0x1c64054814b175d 0x156a158c0eb1b9e 0x1a4c3cb42b38006 0xd3c35b86f885af))) (q (q (w 0x18cc3188bbf0712 0x2efa17dc7190f1a 0x1c643c689e915f2 0xcbe1808f8e8653) (w 0x3b3a194c2fb0651 0x1c64158834f04ce 0x7141c8434793f2 0x1d143198347177e)) (q (w 0x1e344fc82671db6 0xd1e4ef87190562 0x9fc6fa8ab70619 0xd4c1a78bbe86af) (w 0x1e3414c835b8e32 0x13214cc7190562 0x19ba1aec71903de 0x2dec345844f0dda)))) (q (q (q (w 0x329c4fc437b8c86 0x1c64131837b0b1e 0xc9c1ab831a86f7 0x29dc6cf8db10316) (w 0x19bc63b85bf038a 0x3045328ba113d2 0xd5e38c82630f1a 0x190c2ea81330b69)) (q (w 0x280a099c71904c6 0x3db42df8edb00ce 0x1fcc51988230446 0x62c2c285f50ff2) (w 0x1844379813314ee 0x3043c68a65024a 0xdec2c987970e32 0xac44ef83470532))) (q (q (w 0x1e5c1ab80bd017e 0x190c1a3829906f6 0x2fc05e812513be 0x19d446e41338562) (w 0xd1e5e787188533 0x1eec1e88b27189d 0x15ac1a2811701e6 0x1d7450a87af0622)) (q (w 0x280c03582230eae 0x29940c5843b199a 0x13ea1abc7190182 0x2dec1ab86730bbe) (w 0x29dc2c78263017e 0xd0418d832713d2 0x2f40998125068e 0xd5e38c82b10f1a))))) (q (q (q (q (w 0x29940c5827f14fd 0x1e5a1bdc7190182 0x27a453b837b06ae 0xd1c1a0831b064e) (w 0xac43c68133024a 0x256c00e43478e32 0x1eec349835788ca 0xf5c3de8c4f0852)) (q (w 0x1e4111899f0eb2 0x49409980bf017a 0x29940c583470c22 0x1c6406082b10f1a) (w 0x2eaa1bdc59d0b1e 0x313c2918a190136 0x98c3c683d107ae 0x1e4020409b8e32))) (q (q (w 0x1cd418880f30136 0x1a2c2c185f50ff2 0x2f437983550dde 0x18440928133017e) (w 0x20cc21d83470c62 0x19041ae831b04c6 0x1c643c6837b14ee 0xc42fb40418562)) (q (w 0xe241b98b968063 0xc41eb8c4f1432 0x4cc05f80bd00f2 0xd1c3188611024a) (w 0x29dc419843b0c82 0x98c158878d06f6 0xc9c020409b8e32 0x23442b740418136)))) (q (q (q (w 0x20cc21d80790ebe 0x161453b86410baa 0x1e043d68af50bea 0xd0418d827f061a) (w 0x3043c68a65064e 0x149204dc71904c6 0x3ac25180cf0f56 0x15143d886f90e86)) (q (w 0x10641c580570ade 0x98c060878d14ca 0x1fc42fa40578e32 0xdee0c585850446) (w 0xf441eb8057189d 0x10ec38c878d0062 0x19042ea88330b66 0x26c03c837b14ee))) (q (q (w 0x184402087970b26 0x4cc05e8263068e 0xac43c68a65024a 0xbea020c7190182) (w 0x1e341ad8d9f1472 0x3b3c38c40578e32 0x26c2a68baa8137 0xd6c319858b177e)) (q (w 0xf5c627805708b6 0x4cc05e843b0062 0x10438c878d024a 0x233c18d409b8562) (w 0x1eec026818105ea 0xdec53b8c6d0b6e 0x1abc39787970b26 0x97410f8bbf0eb2))))))))) (q (q (q (q (q (q (q (q (w 0x26c37b8289046e 0xef41ad80c114ca 0xc41eb8c4f00ae 0x49409980bd0876) (w 0xac402087190f1a 0xdac78083008137 0xf1404d86670cc6 0xc41eb8c4f00ae)) (q (w 0x49409980bd0876 0x1e34020835b0182 0x1a42018c2b10e32 0x1d445df86af06ae) (w 0x10a43dd8dfd0b7e 0xf5c3de8823189e 0x88c4cf87970eb2 0x163c53b818b06f6))) (q (q (w 0x49409980bf017a 0x1e3402080c114ca 0x15e01882b10e32 0x2c242fa85831cdd) (w 0x19c411b821f0eae 0x49405e82170ba6 0xc438c80410182 0xe0204dc0570c82)) (q (w 0x1fdc0c087af166e 0x19041eb85f7133e 0x28e42b4832885eb 0x19d42c982f5189e) (w 0x1e340928133017a 0x26c02087190562 0x97413c42f580ae 0x2dec63f8389177e)))) (q (q (q (w 0xca638c878d06b6 0x179c13c85af05f5 0x1fe4519821f046e 0x1e5c19485830bea) (w 0x15c320809b05ea 0x49405f80bd0062 0x1c643c6804106b6 0x3a1c37b40318562)) (q (w 0x23bc62783d70ab2 0x99c5018125162a 0xd6c12e8bbf1a72 0xc6a02bc7190f1a) (w 0x1bdc34a8e1f101e 0x85c02b8a770b0a 0x3045328125017e 0x8dc10f875d0f5e))) (q (q (w 0x2efc69c8797017a 0x1e4018861104ba 0x1e34020835b0266 0xc6a02bc2b10e32) (w 0x1a5433e827f1c3e 0x10ec24d85ed0dee 0x2aa469c879700ae 0x97410f8bbf0eae)) (q (w 0x2fc05e8217046e 0x18440608a65024a 0x1041ad80790062 0x1c64158878d0266) (w 0x1bdc6848bbe80af 0x1c643c6835b0ad2 0x24145df409b8cea 0x15c04d87971a72))))) (q (q (q (q (w 0xd6c03c80310c22 0xac43c680c10082 0x39c2018c1330e32 0x1c544844041996a) (w 0x1c5444a40579222 0xa7c35d809b913a 0x3cc2328bef01ea 0x15c13f83130cfe)) (q (w 0x297c0ce89fb0f2e 0x1a5438180c1024a 0x2aa450a80311a86 0x2f411b821f0eae) (w 0x85c05f82ff0082 0x4ce018840b0e32 0xc3213cc0310815 0x1c5458542b196be))) (q (q (w 0x4fc07542f59eb2 0xd5401882fb8136 0x1c6409982790627 0x1cf412183308267) (w 0x297a13cc223043e 0x1c5478f43298062 0xbd21a3c06710a6 0xd5e38c825b04c2)) (q (w 0x9fc07580cf14a1 0x15c04d80f506f7 0xbfc193834106aa 0x163c5188a530f2e) (w 0x67405f8ba90c9a 0x4cc1a383570182 0x1c64194840b13fe 0x9141bd42ff8062)))) (q (q (q (w 0xc9c1a0835500ae 0x102c38c80c1033a 0xcc4529879706de 0x1c544a3864d0b1e) (w 0x1e41a3835705fe 0x27fc0608133017e 0x1c6401883290816 0xdbc1a982f48267)) (q (w 0x916205871919a6 0x203c16c869505d9 0x17d41bb86570ede 0x1d5c2cb8b090bf2) (w 0x1b044f2858505ce 0x25bc38a898885cf 0xbfe66485b485db 0x350c38c86d106d9))) (q (q (w 0xb9c17682ff0062 0x4cc05e80c100ae 0x27ec2c98797046e 0x85c05f80410062) (w 0x49438c836f0e32 0x304018819c8083 0x1c6418980410e32 0x1abc7c040418652)) (q (w 0x1a8c1a882fc817b 0x1c645aa8cd306de 0x10420540bf83b6 0x361c35140318062) (w 0x11940df40418d6a 0x175c66a8388824b 0xbd2099c78d1d7a 0x18ac59641db85ee)))))) (q (q (q (q (q (w 0x1b6437b86f90792 0x1c6417b834f0d66 0xbf664889f885cf 0xbfe4b5870b12bd) (w 0xc4e38c82f71a35 0x16441b58f6317b5 0x1aa412e8629151e 0x17740998389042a)) (q (w 0x85c2ed85d10da2 0x4ce38c878d0062 0x18fc38c825d18ad 0xbe417b82148653) (w 0xca436f83318e32 0x1c643c680310266 0x98c18982148267 0x1b4c367832915ce))) (q (q (w 0x1e34018863f0266 0xcc41b641338e32 0xaee15d87190f1a 0x852189c14701d5) (w 0xaee38c878d0576 0x1b442018a8706d5 0x18fc12e83290c1a 0x2e821a3c3870e32)) (q (w 0x189c1a382bb0bba 0x1c64018863f0266 0x4cc19886d88267 0x1c6215dc7190f1a) (w 0xaec2ee821513aa 0xb210ac7190f1a 0x974018836b0406 0xdfa016c719042a)))) (q (q (q (w 0x1eec3d7884b0726 0x2f6c10287e9084e 0xb42c185910b46 0x80c30583d10806) (w 0x18fc63b8a8f06d6 0x3bc421d83290b7e 0x9746d982d30316 0xba401882150c52)) (q (w 0x1eea016c7190f1a 0x1fac00687771a5e 0x160c2c885a317b6 0x1d140a382d4840b) (w 0x1f9c6fe89df028f 0x4c3cb8a890ee6 0x3c6419981330182 0xb4c0c580eb040a))) (q (q (w 0x9746d983290b7e 0x85401882e90c52 0xb416c87190f1a 0x1c6412e81468267) (w 0x245a0a3c0310c52 0x2f6a15dc0310a02 0x51c15d42d58ae2 0x4cc3dd82d505fe)) (q (w 0xb416c80eb040a 0x3bc42df82d30316 0x97431483291b66 0x18fc3c682e9042a) (w 0x912016c0310e32 0x76a099c02d02fa 0xdc40a3c71905f2 0x1c64099c02d0266))))) (q (q (q (q (w 0x81600c8b7483b7 0x34cc36f81c105e9 0x18ac0a384f9042b 0xb420580310c5a) (w 0x51c10a840a848b 0x1dfc54589b4842b 0x74c06980cb05b6 0x2944396830f039a)) (q (w 0x15c07c827f0422 0xc9c1aa83410136 0xb40ce818b0816 0x1a541b687190182) (w 0x3ac0d581c10db2 0x51c10a82e705ea 0x1c6401680310816 0x15540628b9a8197))) (q (q (w 0xfbc2028009009e 0x80437d86b1167e 0x32c0be83530f46 0x76c12282050f2e) (w 0x1c645e18be705da 0xb414f80310816 0x1acc1ab89f8809f 0xb420580c58dee)) (q (w 0x164426381b68197 0xd04703821514e6 0x9140658353069e 0xb4018840b0e32) (w 0x15d400682170e06 0x13e38c8133009e 0x1bec2a6813f0135 0xdac0a380eb0c5a)))) (q (q (q (w 0xb402780310816 0x213c5bc409b8e32 0x34e27c85e08197 0x18ac0658ced0b21) (w 0x51c17a80d30706 0x102c38c8353069e 0x15c40188be7005a 0x914062404f809e)) (q (w 0xb4205804f0136 0x1c540588946809f 0x8dc12d89d101ce 0x13c3dd802d042e) (w 0x9541b787190182 0x13c02682170b22 0xd4c01887a30d4e 0x26e016840b0e32))) (q (q (w 0x26c5f383c306dd 0x102c38c803106a6 0x1e0c40a409b805a 0x26c14f846f13ce) (w 0x1a9c37d87970a52 0xd4c3d1862d0d2a 0x3043dd8031033a 0x102c027804d00ae)) (q (w 0x2eaa027c02d0e32 0xdc41aa834f06ae 0x102c027814706da 0x280a016c719005a) (w 0xd6c13782670626 0x373c52f87191f3e 0x313a027c031005a 0x295c0798519019a))))))) (q (q (q (q (q (q (w 0x3d247038757148a 0x8dc12e826313ca 0x1bec1378db90a52 0x1c640608a65042e) (w 0x72c0278a770c4a 0x18fc50583d115b2 0xc40168dcf14be 0x15c1a087a680af)) (q (w 0x297c01882170e32 0x227a02bc02d1b9e 0x26e01688950e22 0x3e41888beb0199) (w 0xc6c29487a9189e 0x98c193859106ba 0x1fa43e687eb0e6a 0x3dec5d085bf0b46))) (q (q (w 0x297c01886250c7e 0x160c0608a650316 0x26c0278a7700ae 0x1c640168dcf06aa) (w 0x1ac79f860a8137 0x113c50189df0112 0x26c57286ad199a 0x16fc2d187eb1466)) (q (w 0x98c4668ba1130a 0x373c312863f1ef6 0x29dc0c58a5f0062 0x1c64060802d14ca) (w 0x13c02b85910b06 0x9bc69c8c2e8113 0x13c02b85910112 0xb452f8dcf0c4a)))) (q (q (q (w 0x297a016c7190062 0x1c640168bb31d6e 0xc43c681468063 0x28dc38c836d0e32) (w 0xc638c802d1766 0xbea027ced106e1 0x94417a405786aa 0xd4c0168bb304b2)) (q (w 0x22638c8031069e 0x2ecc52f804f06b5 0x1c640188341005a 0x1e3402b404f8112) (w 0xc638c8031009e 0x13e1b7820b1b55 0x373a02bcdef0f2d 0x1a2c3cb40898062))) (q (q (w 0x1a0c78786348137 0x19141b8836f1cda 0xb45d980c104b2 0x2fc058c0890e32) (w 0x92c02040bf8062 0x2fc12880b10062 0x1060168bb30e32 0x73c020814114e9)) (q (w 0x2ecc38c80bf04ae 0x10601880b1005a 0xdc41b782030d05 0x1c6412c80410112) (w 0x2c60168bb30c8a 0xbdc05fc2031275 0x692062c3910d6a 0xc45348719069a))))) (q (q (q (q (w 0x1c6405880c48197 0x22602080890062 0x94472f80cb06d9 0x96412586b50082) (w 0x1c640168bb30112 0xc6210802d8062 0x22616480418eee 0x4fc495833f113d)) (q (w 0x2c61908881013a 0x216c36186230a79 0x172456b40c59f5a 0x35c16588c48197) (w 0x39e165886a81a7 0x3e744fc814b057d 0x3e60168b3281d7 0x2762099c02d02a5))) (q (q (w 0x25444cd4141805a 0x2a6a0a3c02d1322 0x54e0b1816502c2 0x127a0cece0f1321) (w 0x69601685350c3a 0x6de08083d905e5 0xd1206dc0fd01b5 0xae47c040fd988a)) (q (w 0x9fc10d89748383 0x1e5a0e7c02d088e 0xa343cb41db8906 0x82e3468796840b) (w 0x164a108c58d0f2d 0xb41b242158cea 0x91633a829a8437 0x1e5a12ac6a70f2d)))) (q (q (q (w 0xb4365428d8d5a 0xa7e01686cc8537 0x1b2215dc02d0d8d 0x11fc3cb42bf805a) (w 0xb4e24087968597 0x197a16ac4870f2d 0xb432d42db805a 0xba601686ea85cf)) (q (w 0x1b9a176c02d0cb9 0xb40cd42f5805a 0xbee59387968337 0x2bb217fc6750b21) (w 0x2df43cb43118cea 0xc6e01684108627 0x123a194c67515fd 0x26ec3cb43318cea))) (q (q (w 0xd1601689588667 0x10a1a3c02d083d 0xb42124043805a 0xd5e016843e86a3) (w 0x1e5a1adc02d0d49 0x31ec3cb435d97fa 0xdde33a8cbe86cb 0x1e5a1bdc02d1079)) (q (w 0x35cc3cb437f99b6 0xe0e33a8b808703 0x1e5a1c7c6751955 0x4c3cb43918856) (w 0xe5e33a87308027 0x11ca1cec67508a1 0xb424843a5805a 0xeb661d8796874f)))))) (q (q (q (q (q (w 0x38d21dec67507c1 0x33c43cb43c38cea 0xf1e33a8d46878b 0x1e5a13dc27b0f2d) (w 0x2bc3cb43c99cfa 0xf2e0168e56815f 0x2821e0c3c10f2d 0x3bac3cb40a1805a)) (q (w 0xf4e01684be879b 0x142a1f0c02d0a0d 0xb428643ed805a 0x56e33a815a87eb) (w 0x265a1fbc6750ad1 0xb42c043fd8cea 0x100e33a85c28803 0x1e5a05dc0bb0f2d))) (q (q (w 0xb43aa40198032 0x101e4288796880b 0x4ba03dc07b0f2d 0xb4416412f805a) (w 0x102e33a85b88813 0xfc2089c6750225 0x19d439b43f18cea 0x105675e87968823)) (q (w 0x1f2220bc6750d79 0xb4223441b805a 0x107e5168796883b 0xdd2210c02d0c05) (w 0x210c3cb4375805a 0x109601686d68847 0x2072213c4b70f2d 0xb43df4429805a)))) (q (q (q (w 0x10b633a8c9e8857 0x10ca21fca130f2d 0x19d402f4433805a 0x8e011879680bf) (w 0x206a220c76b0f2d 0xb446d4447805a 0x11560168aee88a3 0x1c2006c00d0f2d)) (q (w 0x7bc3cb4071805a 0x5d60ba879683df 0x49a0ccc1990f2d 0x5b43cb4127805a) (w 0x64e016819282db 0x65a0ddc6750375 0xb40d34197805a 0x117e33a88a4834f))) (q (q (w 0xb32162c02d0589 0xb40b842cd805a 0x2f605e8796805b 0x4ca0b8cf271099) (w 0x9640274133846e 0x39a40d7404f8c8a 0xd0475b8d0a835f 0xafe34b82be88c3)) (q (w 0xc6a235c64f1bd5 0x1614310447384fe 0x40c20e447586ae 0x11e61a2880088ef) (w 0x239a23dc5c11be9 0x11fe487890d1eda 0x10a240c27f088d 0x12163ad84838f7a))))) (q (q (q (q (w 0x121e433814b11e5 0x2c6a245c2730415 0x9762a6825f04ba 0x1ffc222823f0a11) (w 0x220211fc94b10b6 0x37f43f487c113de 0x8fc22d86730b7e 0xcbc4a583931256)) (q (w 0x5f44bb88e3131a 0x190c16087bb02f2 0x18cc63b86410c8a 0xcbe1608904847f) (w 0x16fc429845b0ce5 0x10c0c9807b00d6 0x25c449f8a3112de 0x1692035c2c1123e))) (q (q (w 0x1e4c411843b0a7e 0x62c29483930086 0x18cc63b86451766 0x55c491407b9472) (w 0x1ac056807b1132 0x190411f832f1766 0x31dc4c286430c8a 0x153431987bb04ba)) (q (w 0x97c58d407b9472 0xf041e487510ce6 0x15343198a3900f6 0x9ec05d852080f7) (w 0xb843ec80aa815b 0x10c3de87bb068e 0x9d411d80768157 0x2ab406e80711e16)))) (q (q (q (w 0x28c44b780a10436 0x247c3a08971127e 0x1eec05584e706ce 0x1ddc51987910582) (w 0x9ac02188230062 0x76c5c48bb303ee 0x18fc67580ad08ca 0x7c44d187030c86)) (q (w 0x1bd434a8353064e 0x1bec10482c11c4a 0x2c6a038c63300f6 0x19043b38077999a) (w 0xd4c0f8835d00e2 0x1c6319807b0df6 0x31542ed8d350ce5 0x9541e285490412))) (q (q (w 0x8e31980710046 0x2c6c038c45b19dd 0x15343198a390bb6 0x2c6a03dc02307ee) (w 0x8c1fb81f11b7a 0x2ae03d86f50d62 0x19fc07984651b4d 0x2ecc23f827f07ea)) (q (w 0x176c05587030c8a 0x208c34a82c10b7e 0xbfc56c80431022 0xc9c37a8f0f0406) (w 0x1ec71286330df6 0x1dc33940ab8046 0x1bd410486b10156 0x18cc03d86fb03e2)))))))) (q (q (q (q (q (w 0xfd203bc02307ee 0x20c41de407b81ea 0x8e01183f700ee 0x9fc4898367068d) (w 0x1d6c09840778636 0x1dd408d87c1103e 0x167c4ad80d31ca6 0x2dc2055c2c10f76)) (q (w 0x8c05540ad86b2 0x2b419440ab94ce 0x2b61c28633077a 0x299c3198b770d35) (w 0x8c05680ab0d2a 0x5f41a482988157 0xd1a055c6330156 0x190403540ad89ce))) (q (q (w 0xa341c482890c86 0x2ecc13786330dee 0x299c22e406b815a 0x2dc422c85e6815b) (w 0x2e2403540d38aaa 0x1b0c2a886950f76 0x1bdc146825f01a6 0x5e431980230df6)) (q (w 0x317c0558a67015a 0x5e4056825f01a6 0x1bdc14686fb0046 0x172035c0ab0c66) (w 0x1ae035805d86b2 0x7bc37d86430031 0x1ac02e8633077a 0x299c56040238046)))) (q (q (q (w 0x1e3434d40238046 0x176c038405d8046 0x1ac51081f080d7 0x174298806b8c66) (w 0x1ac0a680230f1a 0x8e011878d00ba 0xd5a02ec06707c1 0x1c62d1806b8fce)) (q (w 0xb1c05282a70e49 0x5143ed40a58586 0x53c00740ab943e 0xc5c054400f943e) (w 0x2f0c00c40ad9316 0x139c28a40d3801a 0x4c61b981a28237 0x53630085fd03c1))) (q (q (w 0x1e42218601034d 0x24ec43783ef1e02 0x8dc208857512fa 0x32a41b7836d17ce) (w 0x153406080ad009a 0x55e323814b06aa 0x72c1af847710d1 0xc40b855a8327)) (q (w 0xe241c1815a8347 0x191c0d1839b07de 0x241c33b818c82b7 0xb64729807717f2) (w 0xfbc1c483a106da 0x191c294839b07a2 0x5043e680310eee 0x1de07180c102b6))))) (q (q (q (q (w 0xdb40de82b70015 0x30409841a386de 0x68c754826c8263 0xdbc0de8acf1c0e) (w 0xdbc0c98e4706da 0x3040ad87bb00ee 0x21ba03bc6470296 0x62423687bb144a)) (q (w 0x26945f981a90bfe 0x218443b8f01032e 0xd7c440886910da 0x6f452a800b01d6) (w 0x5043e6836f06da 0x52c0608487006a 0xefc3f0400b86aa 0x21cc7ae8868806b))) (q (q (w 0x2e5c005415b8f76 0x191c29480030262 0x55c03b83890762 0x121c2a68355042e) (w 0x153c2a880ad0182 0x21f422181328017 0x16ec43785bf06de 0xd40ad83a31a42)) (q (w 0x160c0a5816f0262 0x29c4236886e806b 0x204401a8bf30022 0x10c005812f0f9a) (w 0xec40818bb30282 0xd54510887303fe 0x2a406188750a9e 0x21a4056898b13f2)))) (q (q (q (w 0x191c294886110ee 0x73c215400b842a 0x40c0ff8bb30023 0x262c4af890906aa) (w 0x53407740358a9a 0x3c0415c81811462 0x1ddc58582c7041e 0xc40de82d90822)) (q (w 0xd40ee836f06da 0x121c05680cf0296 0x3041aa81ff1766 0x1da077c0a91316) (w 0x21d42a8854f0016 0x1cd413f8bef10f6 0x2004017886910e6 0x121c0188a33068a))) (q (q (w 0x7fc5d980ad0a9a 0x2a44c583550182 0x1c0c0f3400b81de 0x72c00582ff0c1e) (w 0x2fbc20e83d110f6 0x21a413f810317e6 0x1cd440087cd005e 0xc41a281411466)) (q (w 0x14a4077887310fa 0x2ecc243854d015a 0x262c060835503fe 0x40c097400b8152) (w 0x52c439886908de 0x1eec02680d1006a 0x262c06084870016 0x2e29480a90a9a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,16980353139),(6,14967038066),(7,80274013634694),(8,4243016879570935824406),(9,9187577556224219463794),(12,995415378846400626),(14,12618036865563303231567),(16,76171182126839191988600874),(17,139104395567159),(19,309521584070553912365539541018),(21,100952906644960378473758734),(22,2535581007247792619711620637384738),(23,111232318377483225856958488),(24,432),(25,1139547058120065181),(28,3367548648892260790728930442054176270729756678),(32,311),(33,420),(34,16980091061),(35,1080977167783157775),(36,579423041738508390003385712783),(37,589329282357251020144835682502),(38,139102583791803),(39,9298244509315624296623),(40,1139547611097399374),(42,139104597278901),(43,9298276030114096889970),(44,104584406303642405363646543),(45,623987674079266906143974391953),(46,463901001410535441),(47,67103463626397585247453299),(48,16980123837),(49,53199082445646305766228104),(53,359),(56,57181517660198),(61,517946946456313885),(64,544997684231667760),(66,8486434621845811880075),(68,30239925518358),(69,931005871798895162593184219232),(70,8191340770858311590027),(71,14362787991),(75,103371644007166285533864018),(76,8855473096552094556231),(77,134155586650226),(78,16643981377),(79,136902151200949),(80,481918149437308975),(82,421969577253844349444863903249165602570274),(83,9150287690829002579996),(84,156),(85,85771705991302),(87,986406526230118514),(88,1116995523334848632),(89,116562393989269),(90,157231907782670),(93,124255217016946),(94,9335133493863415980146),(95,106114953093291),(96,1581239),(97,14698602520),(98,136351992635512),(100,2535600816706752579986630627459106),(101,11745468480),(102,1558296054712582170),(104,14362787863),(105,1058467423098429554),(106,74962256293718159898509478),(109,104584702257691367991533587),(110,11437373171306787553299),(114,15772344527),(115,1572888),(117,16711688289),(118,13577366650333038239821),(124,11806425149670160793647),(126,454633859402235799525011484646539853447182),(130,1825580289944514897476308764278790),(132,999917324507504664),(136,70730351788226114403811475),(137,579423041849184350846082965619),(138,102265051635847),(139,12322906976431257542670),(140,119859250954267),(141,4464621029226963460152),(146,1932160244524965910),(147,481918149437284378),(151,50583642456090),(157,767614100285683728870908674075),(158,9298240006267967332527),(160,428),(163,623994323983066610743913406543),(164,139102986379445),(169,247723820377620494),(170,981897980947316763),(172,13208337187768711700553),(174,12483043386),(175,9150512907648506642489),(180,1612345298024603689),(181,94018043199622),(182,1058472916428152946),(183,124804368777350),(184,9150449851753615007760),(185,14905419600110310195234),(186,8671010164368401842290),(187,95117554827398),(191,194621209362531),(194,1067457027952148576),(195,11437526317883373985814),(198,1558296054712647754),(199,91277847448039477437923375),(200,1932087675817869326),(202,1058472919313989746),(204,869297544567799922),(205,1585320401323098192),(206,9150666053128802877545),(209,869298093719462027),(210,563013732679770189),(215,60152678570769512973758263825886175328),(217,103367622153040725921095702),(219,1558295504352829451),(221,1666451723256750181),(223,1932092624492707862),(224,9335133493863416012981),(225,106114684625033),(227,8781650092566124880007),(228,1058466322915647623),(235,1058466322848104590),(236,1523770),(237,120410953375858),(239,589330491578065396123341004968),(247,15973671026),(249,1053937981860438154),(250,589329282357246514895873704078),(255,12953551023),(258,102816485367922),(259,76170997641370311213834382),(261,134154512908402),(262,74962256289190365713063983),(264,129208120270962),(265,106115422879901),(266,15705333875),(270,11142342363015744405542),(274,1414234198319259698),(276,1085473625619013777),(278,1414199006430904349),(282,1071950180943773742),(290,819754100241612915),(291,183),(295,12952510521),(306,11437526291493953937430),(308,12618117929805699014681),(312,8634112159971199967296),(316,747788327763868571996120236046),(317,8338874179505261527154),(321,106114617548957),(322,846853145309220564801958363154),(323,1117024663345430617),(325,846779546430816403),(327,1504246261309030447),(328,596754201993319784273983955086),(329,1116998822876577960),(330,1044962121573064870),(331,14020088512500851777563),(333,1693419988130136120),(334,117269494126184688160931874),(335,1693419987324829752),(337,2064508),(338,4612231017211802509372),(341,1819518574713471015),(344,427411269541433626037819477481425268195334),(345,71939609680754869359984779),(346,896306371617738378730550288463),(349,1693419988130267224),(351,13872514559911175979064),(354,37783396492986988374745143),(357,118211795902578),(358,2535566149850446600698311792255010),(359,1017933926738837618),(360,1117012560395837527),(361,120410819158130),(362,118211661160562),(363,124258908258418),(365,1657386792527724592),(367,927847080649941007),(371,1657386792527921232),(372,1711436585126035516),(374,1657386792527921200),(375,1932092074401251350),(376,1540279456911474710),(377,1558295504352788506),(378,1711436585663037500),(381,986406529451376754),(382,132504104698040),(383,15436898419),(385,136351858475181),(386,136352395395252),(392,1117027412326383731),(393,8338928240844812271730),(397,30790016974870),(408,67103426741923787801411699),(409,1058473471284658290),(410,2028399435128454376716930002468892),(411,2515266397298923014271456770277404),(418,413),(419,66528238829624),(424,416),(427,424),(429,931043344219167655751412547668),(431,14630527066),(434,1062978720179503218),(442,4612203991214515216463),(443,69823657419017042332819571),(444,2332724718724998253256490438705158),(445,4243215057748501389391),(446,12027736546106740891654),(447,74962256311735308865028210),(448,124259378307186),(455,623994324019996184869802205299),(456,68312389450507019835555954),(459,58337570698438026057629811),(460,12027664488512367419398),(461,71939757254709658328088714),(462,6899902034917157068915),(466,517972787932479526),(467,63779392733266),(468,8523395675534191083655),(470,1099009712664731762),(473,13208337187767570735142),(477,563016481593032760),(481,9298239943588489093232),(483,9298280536463375671411),(485,409871001766641678),(486,9335174026812368273522),(489,26391433527334),(493,1288072927291588630),(494,12175256455500821782538),(495,262473514573395310948597170186),(496,463901001410535438),(501,579423041812259350695612891274),(502,32989308600346),(504,4746633558828518346236402448023667),(506,517946946456313882),(508,61149599567608196705159238151102537776),(509,15436218470),(510,7505115550093174195750185911320626),(512,66527433523256),(513,70730646814484068185931814),(514,463901001343385614),(515,6936818041063652671602),(516,517964540790104090),(517,1044962120431878259),(518,8781708649257020006602),(519,2028466291749516073564784185065478),(520,6936818046562150465651),(521,3506368),(522,1121515067424546930),(523,1135041810433212531),(525,303),(526,517946396431958042),(527,1058473471284396146),(528,463919145969901590),(529,1121523863517569138),(530,58830449360938),(531,115461405974642),(532,3948067152569081397327),(533,1745010702),(534,6899902032168378056819),(535,8892330559207405863110),(536,936862535504150670),(537,63779392602162),(543,579423041849188856644397875314),(544,9334894770645156020338),(547,481917599077490714),(550,16107405424),(551,132505379938511),(552,544999332492271641),(553,16175055023),(554,136351656443954),(558,1573008),(559,950359589014364275),(560,1139516821147656367),(561,1504253408134668358),(563,2028466291749516060052333485178886),(564,37783396483986388673036367),(565,74962256293718159898493070),(569,517946396499173398),(570,517973337956999210),(572,369),(573,108203325485551235583762470),(575,7261682063565781206096727329161263),(576,4243233054552609906714),(577,343),(578,517963990832963606),(579,1490998),(580,15503941839),(581,134154512384051),(585,923349533773119624),(590,16643981409),(595,563016481593065532),(598,563012083009732650),(604,563012083009585200),(609,12322934001327489499150),(636,136903762043084),(648,846816881224440323224990384150),(655,76171182144862932320731270),(670,16644276344),(672,1135024762164027481),(683,6937153602761000305435512970862614),(688,14020088509750865256508),(690,103371201177185291808202822),(691,12765628834750780792858),(693,12322888959833724805134),(694,1540279456911474743),(695,1504246261309030414),(707,194620672491619),(708,194621209395299),(711,15705358563),(723,13208332681419566997542),(724,856730677555863171585989828686),(743,891425031574052344718489354278),(770,113259361722383),(780,12618036865013211848759),(785,869297544165040273),(794,71939572589096243238879400),(833,75264413790486196592697516),(834,72846377850447738093035690),(845,1573020),(878,1121523865061097589),(884,1116995524140367969),(888,199018785882147),(896,8523368657784717566090),(899,563016481593196636),(902,990897483688345739),(909,14351864145614343323654),(910,589328980125787104889837568134),(911,14499438098204019736582),(912,14647012050793696149510),(913,14315123789751604543522),(915,14942159955973048975366),(916,15089733908562725388294),(919,3449143),(921,3514655),(922,3547451),(924,2271877482961575959455378239143952),(925,8781582520977380917383),(928,1116998272918749241),(932,864771402066083937),(933,3252597),(935,14647165200672710262850),(937,11142090152090762821673),(941,12618090910408166268950),(945,869297543829495962),(946,1071962825931726990),(948,103367400792108542871592982),(955,3547447),(957,113643639274792352479641625),(967,1040450275608486038),(968,3547457),(969,544988887400505424),(972,14942313105852063088706),(973,66498631664601462463430801),(981,157240564826126),(983,3514703),(987,1035908187906162790),(989,1753174),(990,3449175),(992,3514711),(993,139102986346675),(998,3514715),(1001,8781460923787441963176),(1009,56220437682920203387068467),(1011,3481959),(1018,15704342625),(1021,1058448727910498350),(1025,109412029908202684592807978),(1026,1058448728111824942),(1029,1040455773166624934),(1032,3449203),(1033,1612398074918617126),(1036,1053922586415644778),(1040,102261024579611),(1041,3449191),(1045,2031736),(1050,70730351788228314701971594),(1051,12765664862997775466522),(1055,98968060395688),(1058,896344759624742151614636867626),(1087,1080983769819512859),(1096,8191327264458147283123),(1107,819735405792378934),(1109,837749804301860922),(1111,105562915291270),(1114,927840490828922958),(1115,1135039063197065312),(1119,69823804979453883109982342),(1127,11437499272096353927190),(1132,196819561537571),(1136,12765664863547799822362),(1138,14315123807345938333762),(1141,15436611686),(1152,927808049665204302),(1181,106115490021547),(1195,34758831188952601950634006),(1197,16644751449),(1214,1966192),(1219,1080992561818869856),(1221,192),(1230,16107700336),(1236,8670969634171181932686),(1237,106115490013355),(1240,1117019159009239136),(1241,136354877718617),(1244,3449209),(1246,13872496542763753201752),(1247,1035947773545725979),(1248,1884262),(1252,508960090381549647),(1253,954876934013632654),(1257,132504104665261),(1259,1058466873409683663),(1262,4827785482279747537572206623506606),(1264,116562259992721),(1266,11142297321521979711530),(1271,12618009843414642122777),(1273,1071985917487825005),(1274,11142315338119512449038),(1276,144),(1278,8855419053355559501905),(1282,76473561178222231981219978),(1284,113643491678320666228826199),(1286,3514721),(1287,15705047146),(1291,851266649558089786),(1294,14631305306),(1295,80273610948704),(1299,3481903),(1300,1396217593001721878),(1301,1058466322848465038),(1304,1035927976296177703),(1305,3547439),(1306,13825220686),(1307,139101174358189),(1309,1117010367546597430),(1311,3416445),(1314,1139516821147631770),(1316,8191286724913870004363),(1317,14899863727),(1319,1917034),(1322,12953428125),(1328,14430101679),(1334,13208413754460270542886),(1335,247614002861602096447494873094),(1342,1035930179346415643),(1346,138553096110173),(1348,11437499272096421175334),(1353,8486484158686758821927),(1356,102816753819802),(1358,8633918497494601515146),(1359,2028448957264014187361744988487686),(1361,2170465435547780508135207559380998),(1362,13060772240176380764199),(1366,11142315338119445266446),(1370,9150639008432972570679),(1380,13208332681418425950255),(1383,1071985919098314891),(1390,837732759052410931),(1391,927808048926761015),(1397,1035947225669755014),(1402,3481963),(1412,3416427),(1413,98967590600800),(1417,8781704123665549222057),(1420,869291496649850976),(1425,5838921751),(1426,69521425950599287017750662),(1436,13825998926),(1444,136903694753961),(1447,1914056233065988110),(1450,12953493680),(1452,1364621477110136854),(1454,16040878255),(1455,2028404386284037923462673126735878),(1463,9187347838004714774624),(1465,70730683825120790760251596),(1480,15503966415),(1482,2028466290842674116885172300431366),(1483,1071983718934585510),(1487,7505387856700126030729720984199195),(1489,13356005721448725102666),(1492,113256140496911),(1493,1278096),(1496,9335124487216131956941),(1497,1425454),(1501,106115221495953),(1502,139101174431901),(1509,11437850617188719050774),(1513,69521425955105635693084872),(1517,16175161566),(1521,119856431898714),(1523,15772475614),(1532,1396163716999209010),(1533,138551351017569),(1537,106114683740217),(1539,869297544366366874),(1541,16175128798),(1542,1040450275608510671),(1544,842259452384034912),(1548,76171219038350535755956427),(1552,16617114724944771795730637837180223498),(1553,16913006716),(1560,12953452605),(1562,12953550905),(1564,76171182144862937690120394),(1566,76171182131347190535807180),(1567,106115489988665),(1568,14631010394),(1571,15503966383),(1572,1179673),(1576,132504104689837),(1581,1139543212648267957),(1585,16644776141),(1588,224308023312483),(1592,132504104698001),(1601,100065692762251),(1603,1121528812259319953),(1610,1071983720075436198),(1611,1139516821147566234),(1612,1135043461982527668),(1614,8523395679932774531207),(1620,1058449279075721355),(1623,1085495067505197165),(1624,16617195862012337906097615701350211602),(1627,71032730812578761746538634),(1629,13577366650333038387277),(1632,1053939631262097546),(1634,121510733349021),(1635,810742502202146832),(1637,136905572950073),(1643,1139540462862344349),(1644,100066766545042),(1649,1612416766616059942),(1650,108208048433055081739894822),(1653,16175194339),(1672,93696068076206599713513494),(1694,1950089428668301334),(1702,2535600817311215543840439949131810),(1704,16912711804),(1706,116009685147786),(1713,72846562281873423809519758),(1715,15089733922307694616582),(1716,102816485294234),(1718,986394433816969373),(1722,8781442908838773792903),(1726,999920078253801619),(1729,106114483200145),(1739,66498447057536491931697290),(1745,7933036814230610911367),(1746,14020088508102268911676),(1749,76171219038350535755800752),(1751,13577348635934797389872),(1752,1139516821147680944),(1753,1121528814205984944),(1754,1896078671618916402),(1761,1117024664621359272),(1762,13355929156955920621615),(1768,16107307120),(1772,16643727447),(1775,15772401839),(1778,1139516820946280621),(1782,589330189051624733917454647434),(1784,1035926881885814886),(1786,13208386729564038815782),(1791,224308023345251),(1807,8633923006042299809964),(1832,4192710258614144095408718211193115768867061794),(1833,11437499272096421175318),(1837,98967590600728),(1839,98967590625448),(1842,8486430115490425069607),(1844,981897975645864011),(1846,136905372475561),(1850,1630433370859986986),(1852,9150620988537844391975),(1856,1396163716999208998),(1860,14942159963120948363279),(1865,106115489980561),(1868,106115422855313),(1877,8670969634721743102099),(1880,14351864159359312551942),(1887,14351864157160289263626),(1897,13872496542763753201720),(1898,13873054991866326212664),(1917,11585037196439035723823),(1930,98967926145121),(1941,1134973634403524704),(1948,91276150149420264703877134),(1949,981902378725490711),(1958,986394433817034909),(1963,98967590600860),(1974,108203104088588605979025455),(1982,10470162529),(1992,131954281152609),(1998,1278049),(2008,136902151053457),(2010,1179745),(2019,869295894763380881),(2021,1135026965348057115),(2029,1000289707586574404256400736290),(2037,71939757254709655643439238),(2050,7121294487350735511648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546102 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88201ac34f1615 0x3afc3918183047a 0x7f410f40778272 0x2b618482a90672) (w 0x3be2c382ab0cf9 0x2b418680a1039a 0x62439387dd0f16 0x3fc09b80fb0316)) (q (w 0x9fc008831b0592 0xc439a87771466 0x19f2050c0431022 0xaa41568a89154a) (w 0x74c39380770fba 0x111c1fa841d039a 0x28406f80d9026a 0x10c51987771022))) (q (q (w 0x2ba050c27f0062 0xe4416780bb016e 0x2be34a848a815b 0xc4205dc3b902b1) (w 0x35c72940df8da6 0x502098c8f31212 0x184c23a413385de 0x5365258bb2826b)) (q (w 0x2920abc10307e9 0x90c02e40a58472 0x19406387aa80bb 0x117403e88ae82b3) (w 0x1f44f0843082b7 0x21547b6885680fb 0x5f412241939092 0x65e2168a9d03e6)))) (q (q (q (w 0x2eaa0d3c5411341 0x91c04741a99b2e 0xdba072c0e5011f 0x1f8a0e7c33f0f36) (w 0x16143a48681072e 0x5ac4538a1f0f6e 0x119400f81591032 0x20444e581598172)) (q (w 0x202c0a080430e66 0x76c10a82471aaa 0x23c268847d01ca 0xe9c36e885a82d7) (w 0x64c2c2847b0b7e 0x10c411805d10ae 0x1ddc0c58a290316 0x37441fd84870062))) (q (q (w 0x29245d988bf00bb 0x10bc0b5800300fa 0x15d41238465018e 0x85423e84d1098a) (w 0x5ae072808f03b6 0x1194063805d1765 0x35544058a61098a 0x39410a816b07d2)) (q (w 0x17604781db048e 0x190c22781c7001d 0x11f42ba80b900ba 0x3e047816b07d2) (w 0x22ac2c28b9f0901 0x39e202ec8190f6e 0x1a5443c86db05ca 0xb2433f82d90316))))) (q (q (q (q (w 0x16fc23f827f1ca6 0x2ecc02e801b079e 0x56421b8651032e 0x1ddc41188111612) (w 0x10c1a884870e66 0x3c4f081410062 0x15d405c8465018e 0x14741e884d1098a)) (q (w 0x202c23e83e30712 0x8540b583e91aaa 0x23c0ed824701ca 0x1c045cb81f4801f) (w 0x1344262804b1aaa 0x3362025c5750c9a 0x320a02ec0b9048e 0x36d20acc2470172))) (q (q (w 0x22ac2c2804304fe 0x2f2a0b5c8190f6e 0x4ac01880950eee 0x2a44c58bb30316) (w 0x7c6d183eb1382 0x31c24381a902d6 0x202c25084a508ca 0xfcc123821500ba)) (q (w 0x13142688331070e 0x474072808f0aea 0x17600780b902b2 0x27e405481cf1315) (w 0xfcc074801f0862 0x128425283870172 0x15d426284d10662 0x91c072808f001e)))) (q (q (q (w 0x91c05c8c8300ba 0x124c00d80e880bb 0x91c05c843107e6 0x3940ac800f09a2) (w 0x17416589f913c2 0x1d8c455401b811e 0x101421581d501e6 0x56c40c87b70156)) (q (w 0x6c032801f0092 0x15d405c80c71766 0x56402580e5098a 0x121c047805d0596) (w 0x20c1f5401b848e 0x3c0ac89f90036 0x23c268857501ca 0x6e06b8264801f))) (q (q (w 0xdc41b682510069 0x944802401f9bca 0xd6141837106da 0xbdc17c80cb1615) (w 0x1ec484404986c2 0x2c2c2df833b0846 0x92c193889505da 0xdb401a823704a2)) (q (w 0x22dc23c804906e2 0x1264b980c111e6 0x28dc17b82f91615 0x2b72024c049003e) (w 0x30447980bd08c2 0x3b4c06a89b28097 0x17610a86970776 0x8bc03dc25713f1)))))) (q (q (q (q (q (w 0x36bc235896e811f 0x25dc4b98237044e 0x72c2fa858316aa 0x22dc02e83ad011e) (w 0xb1c0c0804b12f2 0x26e439788011612 0x10c1a2835108aa 0xae41578875019e)) (q (w 0x3044b8897311e6 0x12e16c804912ee 0x17612580bf045d 0x15a047c22b0ec9) (w 0x29240bb4095946e 0x137c1e88e6905aa 0x2542c185b11746 0x10fc0478635033e))) (q (q (w 0x1eec13980c7001a 0x60474082c3058e 0x25e412582d900ba 0xd4458480430e5e) (w 0x1240258b0b146e 0x25c44b980c111e6 0x9cc116890880bb 0xa0c02b833d112a)) (q (w 0x92c02e8b5d06de 0x28dc018873512f2 0x176024804b1616 0x25e402e8c310549) (w 0x12c585824b146e 0x1244bb897112e6 0x17610980a88097 0x12422a827f1212)))) (q (q (q (w 0x304479804b037a 0x12c0de805c811f 0x25bc76a809a80bb 0x193c5ae89b904e6) (w 0x174589804308aa 0x25cc16c804b011e 0x12602489770182 0x21d409f80351129)) (q (w 0x12e11b8dae806b 0x13a01ac0490069 0x12612c836f0682 0xdc40248b130525) (w 0xd412c8b550c8a 0x13c6d98684809f 0x614585866d0406 0x2d541b880491626))) (q (q (w 0xd4322825906de 0x1a401540358182 0x2fe2015c93f10a6 0x3f42b740498e82) (w 0x1765918132809f 0x3e606800f0f1d 0x1a6499814b10d9 0x844007838113b9)) (q (w 0x247a047c5750c92 0xa2a04ac979009a 0x1a54665409b8686 0x2ae219831b090a) (w 0x72205cc00d0aed 0x192461e83e7081a 0x35627c86de817f 0x27e2072c17903bd))))) (q (q (q (q (w 0x302c1bf40e984c2 0x3f4367801281fb 0x5d419981950342 0x340018c9d0756) (w 0x345f340138422 0x3f62e0829e801b 0xbcc01b8463153d 0x13945ca83cb031a)) (q (w 0xde034846f09d6 0x5840b385a71185 0x4ae0348c20823b 0x4c01283ab0329) (w 0xa3c3d784128027 0x56620d89f4804b 0xda20adc3270619 0x13a0b5c22f044a))) (q (q (w 0x6a027c1410f5e 0x11c215401b8316 0x5d60348aa2808f 0x20bbc0690e41) (w 0x1a4393400180d2 0x6360348728830b 0x1e620c9c0690e9d 0x1a4472419580d2)) (q (w 0x67e034871a832f 0x35320d0c0690e3d 0x1a46b341a980d2 0x71e0348e50837b) (w 0x3a2201cc0690071 0x1a45af41c980d2 0x76e0348eb0839f 0xb2082c0690209)))) (q (q (q (w 0x1a4158402d80d2 0x32603480c883bb 0x1da0efc0690599 0x1a4050407780d2) (w 0x28669e803080d3 0x2be1a380af0635 0x26a206fc2b901bd 0x194439d41e18ae6)) (q (w 0x39632580e483cf 0x4ca0f8c65507f1 0x10ec25c41f588ca 0x34409987ba83ef) (w 0x234054420f88ca 0xe7c02f408d8ae6 0x15cc046838500fa 0x2364fc83e90012))) (q (q (w 0xbec1c58247041d 0x15cc29382d300fa 0x1f61f489f9011a 0x2a2046c2810591) (w 0x3faa03ec07d021a 0x5bc03e85731d56 0x4362b98d7d00fa 0x37d20b7c5c70765)) (q (w 0x19dc0df406b80d6 0x35c228831b0282 0x344414d41bf85ca 0xf4187420f85c2) (w 0x2b7c4a5403d861a 0xba40e28cae842b 0xdbc5aa83270602 0x67c391421b86e2))))))) (q (q (q (q (q (q (w 0x2104133821a833f 0x20a40cd843b088a 0x21f40a08345141a 0x21cc29780e71392) (w 0x95c7da421b9106 0x39a110c0e710ea 0x33144eb422596aa 0x84413d422788ca)) (q (w 0x1d6c2bd84088457 0x502116c139026e 0x9a20c8c3930322 0x4ba04cc87d0132) (w 0x14bc383423b81e6 0x40c54c8908847f 0xd34215836d01e6 0x9845d98b0b1752))) (q (q (w 0x40c4ab424384ae 0xdc4193890905b2 0x33c121836f0426 0x27e40608d83090e) (w 0x257c4c580a910ea 0x90e2b885750172 0xd5443482c50545 0x2e40ff8623064e)) (q (w 0x15c41af80a90aea 0x1274060848713f2 0x946121898b01d6 0xc9c19f815710d1) (w 0xa8c4f981c082af 0x3240e582db07a2 0xa8410f84430986 0xc1411b887d05b2)))) (q (q (q (w 0x55c1b78c7106da 0x20041288bb300f2 0x5041a28a330f5e 0xd7c05487030062) (w 0x2e4060848713f2 0x262c075849d0ae2 0x52c430857510de 0x33ac02b40b98486)) (q (w 0xfd4127831a80af 0x74c03b415784fe 0xfd420e8a330656 0xd8403480110062) (w 0xfd203bc0c1090e 0xd840348077065a 0x40c034c0c1090e 0x3041818fc680ef))) (q (q (w 0x26f424b812e8383 0x112400b8a6f026e 0x5bc2bf857d0886 0x170404085a507c2) (w 0x208c1a2881f0316 0x7dc5b940818086 0x21ec05e8c631106 0x21f4060808f001e)) (q (w 0x18441b2887a801f 0x130c16d811707a2 0x3c43780790886 0x20043d7808110f2) (w 0x21dc25883450282 0x95c5d9823710e6 0xd3417e887d06d2 0x121c4408bbb1cb6))))) (q (q (q (q (w 0x3ac0e080c30182 0x3e0a58f9d13f2 0x1ba405e80d30291 0x52c06180c10452) (w 0x3c0758f9d13f2 0x52c05c8108811f 0x52c4fc808f10d2 0xae4157820a811f)) (q (w 0x426084886881a7 0x5be0a589f90172 0x62c04080a51da5 0x7140dc829510f2) (w 0x218443b84b10356 0x20616c80c310e6 0x2a64052c4650475 0x25f4040830101a6))) (q (q (w 0x1ddc0b783070452 0x2ecc1a28031103e 0x3ac4408f9d13f2 0x14bc00780c1090e) (w 0x30c439808f1106 0x4b2040c1ff0296 0x29615b80d3014a 0x2cc09780f300b5)) (q (w 0x82a02dc4650596 0x16c4488bd31932 0x396c0e281b9083e 0x1f3402c887b014a) (w 0x504270857f0f5e 0x20443780190436 0x3ac0e080c10172 0x14bc00789f91f3a)))) (q (q (q (w 0x30c439808f1106 0xcfc084400f8296 0x3e740a580b9001e 0x14bc013400f93f2) (w 0x21a4441810304fe 0x66193833f06aa 0x21cc440800f06de 0x98406084870186)) (q (w 0x3e7407581c11cb6 0xcd2013c9f90296 0x129c11f82e30c3e 0x2ef4441852f0192) (w 0x47c430887706c2 0x3e7400c82fd10fa 0x2ecc03b80c1090e 0xda417e825710fa))) (q (q (w 0x47c4fc886110ee 0x3042438f9d0032 0x2ecc12b822480b3 0x27e4430887700d2) (w 0x9c0078f9d023e 0x52c06188730206 0x16c638887c80b7 0x121c7ce801913f2)) (q (w 0x3ac440800f0182 0x16e0a580c310e6 0x2004519802f1105 0x21f41a280310192) (w 0xb6402d815d0452 0x6401382a100b2 0x3e740758881001e 0x2184060848713f2)))))) (q (q (q (q (q (w 0x3e0a580c310e6 0xfb40e681d3039d 0x660188735061e 0x1b042538537014d) (w 0xd405c8dde804f 0x360c58c402f801e 0x15c6d54059801e 0x77c016827312e6)) (q (w 0xd54484897908e6 0x71417c8305067e 0x25b445e8bb305b2 0x25c40bd8875019e) (w 0x3c060848706e2 0x22202bc059005e 0x28c4050405b9462 0x304239841f00d3))) (q (q (w 0x1dc109890880ef 0xdc416c81c50372 0x121c067805900ae 0x2ecc00788750182) (w 0x68c0944057805e 0x287a029c34d00a6 0x2c2c60880530136 0x17a2029c25b04c2)) (q (w 0xeac2058dc306ee 0x1ddc16381811462 0x115202cc0b90062 0x30402c8f4d04e6) (w 0x21d44bb82e5019e 0x28c45ac89e480b3 0x72c0f9801312de 0x14c00180590332)))) (q (q (q (w 0x30404f897705ca 0x99c58580cf046e 0x96c13088751766 0x2ecc06080688007) (w 0x2f401689788027 0x25cc4b688bd12e2 0x11cc009800d1212 0xd340018909186a)) (q (w 0x98412d8b0b019e 0x304243805704ce 0xbc5d9800f10ea 0x2272001c9f90152) (w 0x2422006c8a1014e 0x262a007c97102b2 0x20c5d940038006 0x15f40fe82e88027))) (q (q (w 0x65417382ed02e6 0xbe34f8cbb0352 0x112c3c986e305cd 0xb8c16e82bb005e) (w 0x100451f8801103e 0xbe2738351068a 0xe92029c0b90e09 0x1d4a02bc015002e)) (q (w 0xdb407340598362 0x256c075887480d3 0x2c2a03bc0b901ce 0x29545a48131013e) (w 0x1ddc4c580a90182 0x3c44ad84e10062 0x2e43dd807709d2 0x2e427487ba8103))))) (q (q (q (q (w 0x2954585407780ee 0x262c05484151692 0x256c270808100ee 0x1d6c4b440778172) (w 0x121c0df882a8103 0x1dc3dd898b0182 0x49405740898172 0x20ac172808f8282)) (q (w 0x121c06b808900ee 0x22605c82470f76 0xb641dd409b81ce 0x6346ff80ba8143) (w 0x83c17840a5881e 0x29e4dc872f0f7a 0x153401981491779 0xd3478a40338152))) (q (q (w 0x21d403483711776 0x2a44fc88830142 0x34424288730066 0x220405c887100ee) (w 0xce04d80c10112 0x82421380e91cb5 0x15b41b8836d08ca 0x50404787c105b2)) (q (w 0x219c438888100ee 0x30406880890066 0xb1a019c0b90136 0x108449f40698302) (w 0x226242855680ef 0x2dba047c24b01c9 0x2a44fc8a551f62 0x262c019809b81d6)))) (q (q (q (w 0x23e060808e8067 0x202050c82112bd 0x1444040c7bd014e 0x38c46740a78f7a) (w 0x2ce10187d2815f 0xba05cc24d01c9 0x110c21440bb8b82 0x26644c68993017b)) (q (w 0x1f7a061c94b12d2 0x2592064c589031a 0xcc60540cf805a 0x35e0198dde81a7) (w 0x2ecc072c03308a5 0x3a60198be681cf 0x2e42075c03317b5 0x35c5d940f18066))) (q (q (w 0x49601987048213 0xc4c169816d0455 0x311a094c0330422 0x4c65d9812d8066) (w 0x5260b0821d1195 0x17d20acc30b0591 0x10da0aec1d10c36 0x2eca0b6c033089e)) (q (w 0x38401b407f80fe 0xdec1c980db0ed2 0x1f343e087af0e66 0x13ac23340378282) (w 0x4e403a806f0842 0xc3dd82f30322 0x4cc2758cb080df 0x14cc0378503003a)))))))) (q (q (q (q (q (q (q (w 0x1ccc3e080db0a6a 0x1eec1c981410f9a 0x118c037401d8006 0x1eec1c9856707ae) (w 0x13ac1ad406f8006 0x150c3e8874b0326 0x18541ff82e680eb 0xbcc066849500ea)) (q (w 0x1f341a2881f1002 0x5453640758282 0x13ac25980b508ce 0x2942b54015896a) (w 0x10841ec813901c2 0x1f343d7811d00de 0x11c402188230282 0xf6400a80030f76))) (q (q (w 0x200400187bb01da 0x170446c8733068a 0x33409780431046 0x148a00ac1410f9a) (w 0x12b446a406f9872 0x2960b18167118e 0x371205ac0351765 0x3364848979130e)) (q (w 0x1bc4212818d18d1 0x3861a88b0903aa 0x3a076c9011295 0xdc2007c9f50fea) (w 0x56c1b4411d80f6 0x3ba097c2370432 0x6f40e681850fbe 0x3bec01e830d01f6)))) (q (q (q (w 0x10c408827f07ea 0x6240b080310e6a 0x4409b8f38807b 0x2ecc008c12f007a) (w 0x1cd416c80af023a 0xc418d872f1466 0xc3dd80e30086 0x1674060848704fe)) (q (w 0x28cc008403d83b2 0xc6c16c80310e6a 0x1cbc057827f01c6 0x121c00187bb0086) (w 0xa745fc40118182 0x6240e781dd03b6 0x2ab444b81ad0472 0x3d407f8153043e))) (q (q (w 0x10c39780e3026e 0x1eec01887351466 0x33a077c1d50006 0x21fc7e5815312c2) (w 0x1eec07181370206 0xb645fc40cf8006 0x8e40c48369039e 0x25841aa8237047a)) (q (w 0x21fc067800f155a 0x1cbc09b810301fe 0x1eec0188a330086 0x293c06084870006) (w 0x40c5f180a0801f 0x16642718196819f 0x37141c6856d07aa 0xa142328845019a))))) (q (q (q (q (w 0x1f7c3dc852702fe 0x3840ed81bd07a2 0x3ec0a98aad0312 0x38c079813701fe) (w 0x5043e08a4f03aa 0xd4458480311466 0xcc28080030f76 0x2504016894c819b)) (q (w 0x33402383db014a 0x5043998a4f01c6 0x1132052c0030f76 0xf44291854d01de) (w 0x3ec556818901c2 0x28cc079813701fe 0x2ea2066c0330062 0x3be21583db146a))) (q (q (w 0x38c2ce80a5019a 0x293c5d980f1007a 0xc3dd81410e66 0x462052c0c1090e) (w 0x294077800f801e 0x121c07181410e66 0x3c400187bb0182 0xcc03740a59766)) (q (w 0xb24185822280df 0xf941c48c950302 0x38c079813700de 0x28cc021872f0c8e) (w 0x3bc00187bb0062 0x1ccc1088bb301c6 0x3d600187bb0282 0xb5c232895b0ad9)))) (q (q (q (w 0x32540c082c904e6 0x3d41e68bb10712 0x50402187c10e5e 0xc3dd848701c6) (w 0x3c409486470422 0x3d6060803d014a 0xf441c582b30735 0x2844fe84c3051e)) (q (w 0x4dc081887f02aa 0x1ebc07786471766 0x121c07181410e66 0x3c400187bb0182) (w 0xf405282111766 0x6040b5403d81ea 0x1cbc18d82c905b2 0x29601887350086))) (q (q (w 0xf6069812d0079 0x762077c2d90635 0x153466b403d807a 0x440c580ae81eb) (w 0x30400187bb090e 0x2be021872f0023 0xb64bd802d131d 0x153407a8e750a45)) (q (w 0x8e40e740f58066 0xb44c440fb847a 0x7542028153005b 0x8dc61f82c681ff) (w 0xb408cc18f0316 0x111c0938165064e 0x10c39780ff026e 0x30424380311466)))))) (q (q (q (q (q (w 0x4dc20280cc805b 0xdf41ee40cd83aa 0x1e943cf80e1050a 0x5dc0d081190f6a) (w 0x59413e83270002 0x111c093807300da 0xb406683db0856 0x1cbc519848701c6)) (q (w 0x10c01887330f82 0x140405687bb0282 0x293c01e858f0182 0xce2000cbb3015e) (w 0x5fc0a28dc50c2e 0x1f743c5896f1312 0x2c2437081c90232 0x9f4193872f1466))) (q (q (w 0xb4215816504ea 0x49c021803106a2 0x121c00780e3088e 0x2bc00080030f76) (w 0xf406083611766 0x38c0ab4001949e 0xbdc0658e5a801f 0xb608e836105f2)) (q (w 0x47416c811b1056 0x21f40a580030f76 0x401a89c10296 0x2b606b8001807a) (w 0x292064c1670191 0x192c06084870442 0x52c00187bb01c6 0x32e060848704fe)))) (q (q (q (w 0x32c057c0af1765 0x45411381328197 0x784515871d0716 0x2702066c3e703ae) (w 0x56420240ff807a 0x4dc07f81158316 0x2ecc24387bb01c6 0xc05680430e5e)) (q (w 0x170417540ff8182 0x3243bc85a302d2 0xb1c06e82750392 0x250c4598e650592) (w 0x1cbc0608361008e 0x1ccc1ed80431046 0x10ac03680730282 0x1924066404781c6))) (q (q (w 0x3fc2158065008e 0x52c06580ad1766 0x38c01e80010bd6 0x30424380030f76) (w 0xf4401540478066 0x3cc12b838f00de 0x192c00780a5003e 0x447298bb305b2)) (q (w 0x1eec07182ff04fe 0x5043d78973090e 0x30400180430e5e 0x38c09b8114803f) (w 0x28aa015c0030f76 0x1b45d480c91026 0xac215806500e6 0x2ecc02d8a3104fa))))) (q (q (q (q (w 0x1cbc411801f01ae 0x17ac023896f0086 0x1eec071803d0002 0x7e06084870006) (w 0x3c0528257019d 0x9fc0088bb30c96 0x121c3dd80e30002 0xc021872f003e)) (q (w 0x40c1af400f8182 0x300c1634011803e 0x8cc0e5818107da 0x11e021872f0462) (w 0x1be00180bb0f75 0x194325807b008d 0xc3dd80e30856 0xe2023c0c1090e))) (q (q (w 0x165c00c81cf03fa 0x9d4064807102d2 0xb2416380dd02ca 0x1cc03689c10316) (w 0x10ac0238bb30033 0x208c519800f0022 0x17ac02180310e5e 0x1eec071803d0002)) (q (w 0x4606084870006 0x3240e68169039d 0x3ec13e82c707a6 0x16c518807300da) (w 0x1cbc41180d71766 0x284021800f0856 0x444b6896f12e6 0xf400085eb003e)))) (q (q (q (w 0x121c00187bb01c6 0x20c14840018182 0x263a007c03308ae 0x25ec53e81df01ea) (w 0x4ec0b08a930316 0x120413f80f30206 0x10c39781d50182 0xd4458480311466)) (q (w 0x292008cbb3007a 0x4322801f84b2 0x121c00187bb01c6 0x9fc52780110182) (w 0x7a008c0c1090e 0x121c00187bb01c6 0x121c13f80af0182 0x4008863f0182))) (q (q (w 0x2c4c05986348023 0x96408e836f16aa 0x7e01e80c10c8a 0x1f7c124817f02b9) (w 0x76c0de898f0ec2 0x26fc0c1818901ea 0x54c10f8aad14fa 0xd8407981370056)) (q (w 0x75424387bb01c6 0xc451980430e5e 0x30400183511612 0x190c6b14039807a) (w 0x38442a894307a2 0x194039806d0232 0x10ac1ed827d064e 0x28cc01c8447024e))))))) (q (q (q (q (q (q (w 0x10c01887330e5e 0x293c00f8bb30282 0x38c01e80010caa 0x30424380030f76) (w 0x7e0198011029e 0x3c4ad842110dd 0x96401689c113f2 0x121c00187bb01c6)) (q (w 0xac4e040398182 0x30424380430e5e 0xf40a580391766 0x28cc00c40478002) (w 0xc4215872f1046 0xc3dd80e30086 0x11c00cc0c1090e 0x7c2f580391766))) (q (q (w 0x401e814b0022 0x46419383ec8023 0x1cbc51981d50056 0xd402180311766) (w 0xc3dd80e3149e 0x7e4b780c1090e 0x3945d980410055 0x25bc06084870002)) (q (w 0x1da015c03d0022 0x1a0c6248dd9001e 0x96408e8039011e 0x121c00187bb01c6) (w 0x3e31f896f0182 0x2ecc02d827f0031 0x7c2f5802b001e 0x1eec24380e30022)))) (q (q (q (w 0x401e80c10006 0x3b407e400183b2 0x251c4a1894b042a 0x46019814c801f) (w 0x10da00cc03309b9 0xcc21c401f8066 0xd601984348057 0xea201cc03309b1)) (q (w 0xcc592403d8066 0x16e0198834808f 0x44a038c0331bd9 0xcc1f840778066) (w 0x20e01983ea80f7 0x17a047c0330221 0x13b40df40338066 0x266536809880bf))) (q (q (w 0x28600d85c110f9 0x2eca052c64b1765 0x21c5d940ad83d6 0x2be1178bb2810f) (w 0x2eca059c21703e5 0x85c04840bb83d2 0x3261298bb28123 0x2eca065c2170ca5)) (q (w 0xe745d940cd8ca2 0x35e65b8bb2819f 0x2eca06ec4071765 0x85c54e40e19d26) (w 0x1de10b807681cb 0x387a041c0831765 0x85c04740f5842e 0x3ee10b8cc0811f))))) (q (q (q (q (w 0x2eca07ecd751765 0x4f45d94085810a 0x40e1038bb281ff 0x2eca088c1e71765) (w 0x11045d940c5818a 0x2e605c8bb28227 0x1eea016c02d1765 0x1bc4a641158006)) (q (w 0x25044a3894b1166 0x2644404119927e 0x1ef4411839313de 0x26608a80430232) (w 0x262a055c46f0155 0x16fc36e40018002 0xe2c23285a50866 0xb2406380190072))) (q (q (w 0x10c41180310eee 0x2fc61c810c8233 0x90417640bf87ce 0x247415a8924821b) (w 0x248c49689271232 0x4760b181488237 0xd41c58ce31831 0xd6321844f02da)) (q (w 0x3340418071075d 0x49e1c5801e80e3 0x2260a087c10111 0x132094c3070001) (w 0x132096c00103de 0x2682097c0010006 0xafa09bc98d026a 0x264c4ca819d156a)))) (q (q (q (w 0x4e61a2881f11f2 0x11d209bc1371331 0x7c209dc96f116e 0x8d40578013046e) (w 0x4e066847b0302 0xb2057cd6d0001 0x4ec4b8402d8296 0x4f610280008277)) (q (w 0x20a4c33b0001 0x7b4000414b83ca 0x2b60568000829b 0x2087c10f0001) (w 0xcfc000410b8216 0x41e0838000829f 0x20a9c31d0001 0xc8c00041558642))) (q (q (w 0x56618f800082af 0x20adc34b0001 0x2ec000415d864a 0x58618a80008177) (w 0x20b1c1e30001 0x4a450b41678632 0x5b654c800082d7 0x20b7cc510001)) (q (w 0x33c00041739952 0x5de64b8000819f 0x20bdcdb10001 0x1fec00040d781ae) (w 0x606094833682ff 0x2082c1290209 0x3a6400041299822 0x37606e8000830b)))))) (q (q (q (q (q (w 0x2072c0e50001 0x1d8c00041898822 0x6466038000831f 0x207ac0f50001) (w 0x23c0004193900a 0x6563868000811f 0x20cbc42d0001 0x291400041998452)) (q (w 0x2160428000833b 0x207fc0ff0001 0x3d3400041038206 0x13602680008343) (w 0x204fc09f0001 0x35a400040b18162 0x31606280008347 0x2089c1130001))) (q (q (w 0x25400041a98426 0x25606480fc8003 0x16c2328dd9012d 0x3847be40c98176) (w 0x4540648167021e 0x440848483016a 0x16c07181f48193 0x23ac59c810f0726)) (q (w 0x45405d80c90d36 0x16e0088109090e 0x2264442889700dd 0x5142268d51113e) (w 0xc05a804d015e 0x424243805b1316 0x262c01680b480b7 0x39c123810900b6)))) (q (q (q (w 0x263430c894a80b7 0x1eec04b8a3b09ce 0x4440148082812f 0x200c50e4029810e) (w 0x72c5278b3911d6 0x35c097835715ea 0x16c06782ff0022 0x5540ad869a8107)) (q (w 0x20e0978083010f 0x258c4c78613047d 0x11bc79d80888193 0xc08a809709ce) (w 0x1f045278137012f 0xbfc07f813b0282 0x3860a8811a819f 0x20c0e58011019d))) (q (q (w 0x4c06440cf80b6 0x9cc19381568027 0xf0c1fe899b0ac2 0x293c05a801312ce) (w 0x4e05882ff01fe 0x2fec47586971411 0x2c440f8115133a 0x1f9c02188110026)) (q (w 0xd14400882906ae 0x324795808a8193 0x20a440f88010026 0x20441ab87e7068a) (w 0x2d2009c0b10086 0x3fc0a087c1012e 0x25e00980b105fe 0x3fc1ab8af501c2))))) (q (q (q (q (w 0x4e40d7801305fe 0x2bd40678013012e 0xbfc04180ff06ae 0x25406e401380b6) (w 0x1a6c22e811302b6 0x4c0668083825a 0x287405e8f90812b 0x4545278b3911d6)) (q (w 0x2b404a805b025e 0x20c0ad8a04812b 0x207c04586950d36 0x2ec04a80b5068a) (w 0x21a009c013015a 0x3a009c01302ee 0xc4e080d10366 0x30c007c487022a))) (q (q (w 0x50440f87c1022a 0x4402d80ad068a 0x21e0c780a88107 0x267447584691671) (w 0x45427380871846 0x4400980830162 0x72c05680208107 0x13940e382f48043)) (q (w 0x61c21082dd0d8a 0x9cc08a80e317f2 0x840aa815d064e 0xd143bb881f1052) (w 0x22f449f89790062 0x23cc4b9897712de 0x16c00980110106 0x29456780d68027)))) (q (q (q (w 0x207c00780c48043 0x440a087c1068a 0xc026898a801f 0x5fc3a080688023) (w 0xa2034c8f30206 0x1a445b80710096 0x10ac3bb880100ca 0x38c0088031068a)) (q (w 0x3cc0428003022a 0x25dc4b988f30026 0x4602d800f12de 0x54c17f813d1615) (w 0x2b401080b90326 0x39a401b80748043 0x56c03f802112e2 0x1a6c22e81430252))) (q (q (w 0x3cc370804d0002 0x257c45e896d12de 0x8608a8003127e 0x25e400e80370029) (w 0x4449f81150042 0x25b445e89b112be 0x3c4b9897712de 0x3e02d801301e6)) (q (w 0x3e007802d1315 0x3c08480b51315 0x2592007c24701ce 0x259c4b1896b026a) (w 0x3e098800e8023 0xb4451d846f00b9 0x5043e087bb0aca 0x5602488f28027))))))))) (q (q (q (q (q (q (q (w 0x249448e83751231 0x289c3028278803b 0x37c0bd402186ae 0x11c32480fb140a) (w 0x1400480530072 0x184122845f016e 0xa6007819d009a 0x18a016c14f1275)) (q (w 0x64405440378386 0x24401b4047848a 0x9840238005005a 0x52c3248e5f0042) (w 0x4940e5800f029a 0x21f40138882800b 0x1f4008813f0a7a 0x6440728327001a))) (q (q (w 0x5e4180401182b2 0x2407d80b306d6 0x32c0088161048a 0x72c0078125000a) (w 0x3ec472f40058052 0x21c00289f9030a 0x2632480be800b 0x3f6a008c27302ad)) (q (w 0x10141e980590392 0x860c58357144e 0x84013c1cb02b9 0xb24139828104ee) (w 0x22b4490818b1d02 0x38c021872f1246 0xa6518800e8043 0xb2410e8273004d)))) (q (q (q (w 0x38c01081510052 0xd5c5138487022a 0x267400780430e5e 0x3ac002c0050043) (w 0x460e58010804f 0x100c014c457024d 0xb632182e102e2 0x15c30d803b033d)) (q (w 0xde2028475084a 0x38c3dd84f90231 0x62c16182c905b2 0xee00780430e5e) (w 0xedc1cc81b51d01 0x62c56485a30b9e 0x105c1c58ce4808f 0x1eec27c80390032))) (q (q (w 0x3c0c580c701c6 0x16fc06a87ba8033 0xd5c3f385a50266 0x161433c88570052) (w 0x6343f687a1008e 0x59414082d90392 0xe1c00c803b058e 0x1b0432a8643006a)) (q (w 0x10c39783570fce 0x1e403980650316 0x66007806700da 0x1ce2014c175006d) (w 0xd8c0d881f91242 0x117404983e1080a 0x19541f0823706e2 0x5a42e7403585b2))))) (q (q (q (q (w 0x2ad40af8585005a 0x98c663402d8caa 0xde4e9837104ce 0x14400f800715d5) (w 0x6422b8c870046 0x117459c802d0c86 0x19c0e487ed006e 0x9dc01a806500f2)) (q (w 0xb2416c81650502 0x38c001818b058e 0xd5c3f38115090e 0x1e00780430e5e) (w 0x21e44c682d90ef5 0x37c41318e6d06e2 0x23ac026816f131e 0x9c1a2881f000e))) (q (q (w 0x1608a8003000a 0xf4a003c1cb0345 0x2d3c1ab40198316 0x8e06c808c803f) (w 0x9e0a4816d06d9 0x9c47580070031 0x1e0028487001e 0x24b401a80170051)) (q (w 0x24841388403124a 0xb241b181b102ca 0x23ac0c58e810046 0x10c397811501c6) (w 0x1c0758027001e 0x1e24380050542 0x55c15e81950165 0x2c62d87c300aa)))) (q (q (q (w 0x3c0038045009a 0x1e001800502fa 0x1c00280270041 0x3ec40c288b4800b) (w 0x69c3ad4007813e 0x4344bf400b92d6 0x41200bc5970b32 0xfc1ca80330146)) (q (w 0x110c261802507a2 0xc34d891f023e 0x3cc28088ad022a 0x7c07980108033) (w 0x5ac5d483db0156 0x1b8434d8b39143a 0x4540a0873301c6 0x249c00c83da8023))) (q (q (w 0x1ebc399891905be 0xa5c1ed40198282 0x340a28977127e 0x17c43540219aa2) (w 0x69409540239256 0x4cc21e812a804b 0x11bc06d8101009e 0x29c48e83db09ca)) (q (w 0xb7c456892b124e 0x1f0439980e31232 0x20440dd81410f9a 0x10f402740278086) (w 0x4cc0db84e50256 0x11bc24280db00f2 0x266c4d0894d11aa 0x1f343e0873312d6)))))) (q (q (q (q (q (w 0x26ac0c740298282 0x602016c14f0322 0x9dc0c1801f03f6 0x54740824101f2) (w 0x1b843a089731752 0x50c0a88361090e 0x28cc08e87770f22 0xd1440080170062)) (q (w 0x4040124015822a 0x1a5c27283db01b6 0x4c59c899d143a 0x1ccc1b08003013a) (w 0x4740a087cd0f82 0x5401480311466 0x200400b80430102 0x45424380e3068a))) (q (q (w 0x5e00c800e802b 0x665d581851ead 0xf1c04782450342 0x3c00b804d013e) (w 0x45424380e30006 0x8c243401781d2 0x58c03b4023822a 0x23c08780af00f6)) (q (w 0x5c011804d0042 0x1ccc24380e30006 0x3a41a288290282 0x45a00bc00f022a) (w 0x247428880010afe 0x246416f8925003a 0x2c2a000c1150006 0x6a44fc825b1e2a)))) (q (q (q (w 0x228200cc09f0032 0x224a00ec96b01ee 0x2592011c89b06ea 0x3dc09081231b4a) (w 0x51c1ed801d0046 0x1f3439980030b52 0x4541a288290282 0x1341e38018803b)) (q (w 0x38c00180010047 0x5043e087af090e 0x5c007811501d2 0x3d410081888003) (w 0xdb416c831b04e6 0x13400e814f0352 0xc00b8001004e 0x3c08a848701c6))) (q (q (w 0x23c0cb400181d2 0x2ea4087801f0396 0xd844ce82410d36 0x3c074800102a2) (w 0x2ce41ba8a1c802f 0x283c120801112f2 0xd840078115133a 0x400b801502a2)) (q (w 0x34c243800f01d2 0x2a40cc89f88003 0x38c16f842a8023 0x1e40038020802b) (w 0xd1421587331052 0x4540718bab0282 0x121c0878003009a 0x400280f3001e))))) (q (q (q (q (w 0x1e400380ec802f 0x5c044842b0c0a 0x3c08a848701c6 0x1e000800501e6) (w 0x540a88ba90855 0x3c08a848701c6 0x6000800501e6 0x91c0008011000d)) (q (w 0x62003c4890003 0x11ec4b740159f62 0x340a28a3112ee 0x3045278bab002a) (w 0x10c4118003009a 0x14004810f089a 0x304026800705fe 0x4001800f1316))) (q (q (w 0x260018022800f 0x2a1400680f70811 0xde2006c1151882 0x15b40cd85cb0a76) (w 0x257c1688969005e 0xf4441b88b912ce 0x1cc01e802b0876 0x10ac28f806500da)) (q (w 0x5cc01680f3020e 0x1f340a7864d001e 0x5043e0800b141a 0x134060848701c6) (w 0x45402188110376 0x42c07d40158006 0x6a41b6802d0312 0x4009838b002a)))) (q (q (q (w 0x24006814f0182 0x3c0038003009a 0x1bc4b440099316 0x22e44b1896712be) (w 0x26c4518806a801b 0x126429a83df12de 0x20dc1168287076a 0x2c006848511c2)) (q (w 0x1f343e0809b0026 0x10c40881bb0282 0x10ac0368003009a 0x454060848701c6) (w 0x262c060800501e6 0x106400780070012 0x444c540018002 0x10400d40018002))) (q (q (w 0x8340c58098800b 0x45400780e91382 0x66402680c1090e 0x2a44fc809b0006) (w 0x3bc1b840079316 0x9cc09e883f04c2 0x4007800701ea 0x30400180d1090e)) (q (w 0x27e404d81c1029e 0xba000c98b0152 0x2184441887d0142 0x10c002872f10ee) (w 0x3c07889c1041a 0x121c08a8003009a 0x2a44fc81990182 0x44c5809b1056))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h55 h59 h61 h76 h79 h95 h97 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546102 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3826,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),(R u34 Z1922 34),Z2733⟩,⟨⟨Z333,(R Z3938 u76 76),Z333,Z333⟩,Z1251,Z2096,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u15 Z633 15),Z4050,(R u15 Z633 15),(R u15 Z633 15)⟩,(R Z1444 u76 76),Z2276,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z917,Z4147,Z917,Z917⟩,(R u34 (R Z1729 u2 2) 34),Z2456,Z3594⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z1982 u55 55),Z2778⟩,⟨⟨(R Z405 u80 80),Z3960,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1288,(R u98 Z2148 98),Z2978⟩,⟨⟨(R u16 Z674 16),Z4071,(R u16 Z674 16),(R u16 Z674 16)⟩,(R (R Z1497 u95 95) u125 125),(R Z2325 u125 125),Z3321⟩,⟨⟨Z963,Z4167,Z963,Z963⟩,Z1778,(R (R Z2615 u55 55) u59 59),Z3651⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3895 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1191,Z2017,(R u127 Z2837 127)⟩,⟨⟨Z472,Z4003,Z472,Z472⟩,Z1341,Z2197,Z3071⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4106,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,Z1530,Z2349,Z3465⟩,⟨(R u82 Z1009 82),(R u98 Z1828 98),Z2652,Z3722⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3920 u76 76),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1225,(R Z2061 u112 112),(R Z2884 u55 55)⟩,⟨⟨(R u15 Z530 15),Z4030,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1401,Z2223,Z3177⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4125,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1606,(R u63 Z2390 63),Z3545⟩,⟨Z1053,Z1877,Z2693,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),(R u98 Z1938 98),(R Z2748 u125 125)⟩,⟨⟨(R Z347 u79 79),Z3944,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1265,Z2109,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z651,(R Z4056 u112 112),Z651,Z651⟩,Z1455,(R Z2299 u61 61),(R u63 Z3266 63)⟩,⟨⟨Z934,Z4154,Z934,Z934⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2512,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1162,Z1987,Z2783⟩,⟨⟨(R u1 Z423 1),Z3985,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),(R u98 Z2157 98),Z2994⟩,⟨⟨(R Z718 u80 80),Z4076,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1504,Z2329,Z3327⟩,⟨Z967,Z1791,Z2623,Z3680⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3901,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1208,Z2025,(R u127 Z2846 127)⟩,⟨⟨(R u15 Z513 15),Z4008,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1367 u31 31) u59 59),Z2203,(R Z3093 u59 59)⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4111,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,Z1535,Z2363,Z3493⟩,⟨Z1021,(R u98 Z1839 98),Z2656,Z3737⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z3924 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1229,Z2067,Z2901⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4035,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1413,Z2230,(R Z3200 u61 61)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4131,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R (R Z1653 u80 80) u95 95),(R u63 (R u15 Z2398 15) 63),Z3559⟩,⟨Z1063,Z1893,(R Z2699 u114 114),Z3791⟩⟩⟩,⟨⟨⟨⟨Z88,Z3837,Z88,Z88⟩,(R u82 Z1120 82),(R u98 Z1948 98),Z2753⟩,⟨⟨(R Z352 u79 79),Z3949,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1274,Z2117,(R Z2963 u125 125)⟩,⟨⟨Z663,Z4061,Z663,Z663⟩,(R (R Z1471 u31 31) u61 61),Z2304,(R u63 Z3270 63)⟩,⟨⟨Z949,Z4158,Z949,Z949⟩,Z1754,(R (R Z2538 u97 97) u114 114),Z3619⟩⟩,⟨⟨⟨Z186,Z3877,Z186,Z186⟩,(R Z1179 u95 95),Z2006,Z2793⟩,⟨⟨(R u65 Z440 65),Z3991,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),Z2170,Z3003⟩,⟨⟨Z722,Z4083,Z722,Z722⟩,Z1513,Z2333,Z3335⟩,⟨(R u18 Z981 18),Z1799,Z2636,Z3688⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3908,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1213,Z2041,(R u127 Z2852 127)⟩,⟨⟨(R u15 Z519 15),Z4013,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1389 u95 95) u123 123),Z2211,Z3112⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4115 u112 112),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,Z1540,Z2375,Z3506⟩,⟨Z1032,Z1852,Z2678,Z3745⟩⟩,⟨⟨⟨Z316,(R Z3929 u76 76),Z316,Z316⟩,Z1233,Z2077,(R Z2910 u128 128)⟩,⟨⟨(R u16 Z584 16),Z4040,(R u16 Z584 16),(R u16 Z584 16)⟩,Z1425,Z2239,Z3222⟩,⟨⟨(R u18 Z890 18),(R Z4136 u112 112),(R u18 Z890 18),(R u18 Z890 18)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 Z2420 127),Z3575⟩,⟨Z1071,(R Z1901 u97 97),Z2719,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3845,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1130,Z1958,Z2761⟩,⟨⟨(R Z401 u80 80),Z3955,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1283,(R u34 Z2128 34),Z2969⟩,⟨⟨(R Z667 u79 79),Z4067,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1481,Z2311,(R u63 Z3274 63)⟩,⟨⟨Z953,Z4163,Z953,Z953⟩,Z1768,(R u34 (R u18 Z2560 18) 34),Z3635⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1186,Z2010,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z447 65),Z3997,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),(R Z2191 u59 59),(R Z3013 u114 114)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4099,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,Z1526,Z2341,Z3408⟩,⟨(R u82 Z998 82),(R u34 Z1811 34),(R Z2644 u123 123),Z3706⟩⟩,⟨⟨⟨Z287,Z3914,Z287,Z287⟩,Z1217,Z2053,Z2871⟩,⟨⟨(R u15 Z524 15),Z4019,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1394,(R Z2219 u123 123),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u16 Z794 16),Z4120,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1546,(R Z2379 u112 112),Z3539⟩,⟨Z1044,Z1867,Z2682,Z3763⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z3934 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1242,Z2088,Z2932⟩,⟨⟨Z628,Z4045,Z628,Z628⟩,Z1438,Z2252,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u82 Z906 82),(R Z4140 u112 112),(R u82 Z906 82),(R u82 Z906 82)⟩,(R u34 (R u1 Z1668 1) 34),Z2446,Z3586⟩,⟨(R u18 Z1077 18),(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61),Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),(R u98 Z1932 98),Z2739⟩,⟨⟨Z336,(R Z3939 u76 76),Z336,Z336⟩,Z1259,Z2102,Z2946⟩,⟨⟨(R u15 Z634 15),Z4053,(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1445 u76 76),Z2281,(R u127 Z3260 127)⟩,⟨⟨Z922,Z4149,Z922,Z922⟩,(R u98 Z1735 98),Z2488,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z1983 u55 55),Z2779⟩,⟨⟨Z406,Z3982,Z406,Z406⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z2989⟩,⟨⟨(R u16 Z675 16),Z4073,(R u16 Z675 16),(R u16 Z675 16)⟩,(R Z1498 u125 125),(R Z2326 u125 125),Z3323⟩,⟨Z964,Z1780,(R (R Z2616 u55 55) u59 59),Z3661⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3896,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1192,Z2019,(R u127 Z2840 127)⟩,⟨⟨Z491,Z4005,Z491,Z491⟩,(R (R Z1363 u31 31) u59 59),Z2198,Z3085⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4108,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,Z1532,Z2355,Z3467⟩,⟨(R u82 Z1010 82),(R u98 Z1836 98),Z2653,Z3724⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3921 u76 76),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1226,(R Z2062 u112 112),Z2888⟩,⟨⟨(R u15 Z531 15),Z4032,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1403,Z2224,Z3194⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4127,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u16 Z1623 16),(R u63 (R u15 Z2392 15) 63),Z3546⟩,⟨Z1057,Z1880,(R Z2694 u114 114),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1114 82),(R u98 Z1942 98),(R Z2750 u125 125)⟩,⟨⟨(R Z348 u79 79),Z3945,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1267,(R Z2112 u97 97),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z652,Z4057,Z652,Z652⟩,Z1464,(R Z2300 u61 61),(R u63 Z3267 63)⟩,⟨⟨Z935,Z4155,Z935,Z935⟩,Z1746,Z2513,Z3603⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,Z1167,Z1996,Z2787⟩,⟨⟨(R u1 Z424 1),Z3986,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z2995⟩,⟨⟨(R Z719 u80 80),Z4077,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1507,Z2330,Z3328⟩,⟨Z970,Z1792,Z2630,Z3683⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3902,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1210,Z2028,(R u127 Z2847 127)⟩,⟨⟨Z515,Z4009,Z515,Z515⟩,Z1369,Z2205,(R Z3094 u59 59)⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4112,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,Z1536,Z2364,Z3495⟩,⟨Z1023,(R u98 Z1840 98),Z2664,Z3738⟩⟩,⟨⟨⟨Z310,(R Z3925 u76 76),Z310,Z310⟩,Z1230,Z2068,(R Z2906 u128 128)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4036,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,Z1420,Z2231,(R Z3201 u61 61)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4132,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R (R Z1654 u95 95) u128 128),(R u63 Z2399 63),Z3560⟩,⟨Z1064,Z1894,Z2700,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3839,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),(R u98 Z1949 98),Z2755⟩,⟨⟨Z353,Z3951,Z353,Z353⟩,Z1277,(R u34 Z2119 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z664,Z4063,Z664,Z664⟩,(R (R Z1473 u31 31) u61 61),Z2306,(R u63 Z3271 63)⟩,⟨⟨Z950,Z4160,Z950,Z950⟩,Z1763,(R (R Z2539 u97 97) u114 114),Z3620⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3880,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1180 u95 95),Z2007,Z2794⟩,⟨⟨(R u65 Z441 65),Z3993,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1323 82),Z2172,Z3004⟩,⟨⟨(R Z723 u80 80),(R Z4085 u112 112),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1515,Z2335,Z3337⟩,⟨(R u18 Z983 18),(R u34 Z1800 34),(R Z2641 u123 123),Z3697⟩⟩,⟨⟨⟨Z275,(R Z3909 u112 112),Z275,Z275⟩,Z1214,Z2043,Z2855⟩,⟨⟨Z520,Z4014,Z520,Z520⟩,(R (R Z1390 u95 95) u123 123),Z2214,Z3113⟩,⟨⟨(R u16 Z789 16),Z4116,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1541,(R Z2376 u112 112),Z3525⟩,⟨Z1037,Z1854,Z2679,Z3756⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z3930 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1235,Z2080,(R Z2911 u128 128)⟩,⟨⟨Z618,(R Z4041 u112 112),Z618,Z618⟩,Z1427,Z2240,Z3223⟩,⟨⟨(R u18 (R Z900 u2 2) 18),(R Z4137 u112 112),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R (R Z1658 u80 80) u128 128),(R u127 Z2422 127),Z3577⟩,⟨Z1072,(R Z1903 u97 97),(R (R Z2721 u55 55) u61 61),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1141,Z1959,Z2762⟩,⟨⟨Z402,Z3956,Z402,Z402⟩,Z1285,(R u34 Z2131 34),Z2971⟩,⟨⟨(R Z668 u79 79),Z4068,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1490,Z2313,Z3317⟩,⟨⟨Z960,Z4164,Z960,Z960⟩,Z1769,(R u34 (R u18 Z2561 18) 34),Z3639⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3884,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1187,Z2011,(R Z2804 u114 114)⟩,⟨⟨(R u65 Z449 65),Z3998,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1332 82),(R Z2193 u59 59),(R Z3015 u114 114)⟩,⟨⟨(R u15 Z735 15),Z4103,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1527,Z2343,Z3445⟩,⟨(R u82 Z1000 82),(R u34 Z1813 34),(R Z2645 u123 123),Z3716⟩⟩,⟨⟨⟨Z288,Z3916,Z288,Z288⟩,Z1222,Z2056,(R Z2880 u55 55)⟩,⟨⟨(R u15 Z525 15),Z4022,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1397,(R Z2220 u123 123),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u16 Z795 16),Z4122,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1548,Z2382,Z3540⟩,⟨Z1046,Z1872,Z2690,Z3765⟩⟩,⟨⟨⟨Z329,(R Z3935 u76 76),Z329,Z329⟩,Z1245,Z2089,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z630 15),Z4046,(R u15 Z630 15),(R u15 Z630 15)⟩,(R Z1441 u76 76),Z2257,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u82 Z907 82),Z4141,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u34 (R u1 Z1669 1) 34),(R u16 Z2448 16),Z3589⟩,⟨(R u18 Z1081 18),(R u34 Z1910 34),Z2729,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),(R u98 Z1936 98),Z2742⟩,⟨⟨Z342,Z3941,Z342,Z342⟩,Z1260,Z2103,Z2947⟩,⟨⟨Z643,Z4054,Z643,Z643⟩,(R Z1446 u76 76),Z2283,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z924,Z4151,Z924,Z924⟩,(R u98 Z1736 98),Z2499,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1156,(R Z1984 u55 55),Z2781⟩,⟨⟨(R u1 Z420 1),Z3983,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1293 18),(R u98 Z2152 98),Z2990⟩,⟨⟨Z706,Z4074,Z706,Z706⟩,(R (R Z1499 u95 95) u125 125),(R Z2327 u125 125),Z3324⟩,⟨Z965,Z1789,(R (R Z2619 u55 55) u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3899,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1202,Z2020,(R u127 Z2841 127)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4006,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R (R Z1364 u31 31) u59 59),Z2200,Z3087⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4109,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,Z1533,Z2361,Z3488⟩,⟨(R u82 Z1011 82),(R u98 Z1837 98),Z2654,Z3733⟩⟩,⟨⟨⟨Z300,(R Z3922 u76 76),Z300,Z300⟩,Z1227,Z2064,Z2892⟩,⟨⟨Z554,Z4033,Z554,Z554⟩,Z1404,Z2226,(R Z3198 u61 61)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4128,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R Z1628 u31 31),(R u63 Z2394 63),Z3547⟩,⟨Z1058,Z1886,(R Z2696 u114 114),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1115 82),(R u98 Z1943 98),(R Z2751 u125 125)⟩,⟨⟨(R Z350 u79 79),Z3946,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1268,(R Z2114 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z653,Z4059,Z653,Z653⟩,(R (R Z1469 u31 31) u61 61),(R Z2302 u61 61),(R u63 Z3268 63)⟩,⟨⟨Z941,Z4156,Z941,Z941⟩,Z1751,Z2525,Z3613⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,Z1168,Z2000,Z2788⟩,⟨⟨(R u1 Z426 1),Z3987,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z2997⟩,⟨⟨(R Z720 u80 80),Z4078,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1509,Z2331,Z3331⟩,⟨(R u18 Z971 18),(R Z1795 u97 97),Z2632,Z3684⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3903,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,Z2031,(R u127 Z2849 127)⟩,⟨⟨Z516,Z4010,Z516,Z516⟩,Z1370,Z2207,(R Z3096 u59 59)⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4113,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,Z1538,Z2365,Z3496⟩,⟨Z1025,(R u98 Z1841 98),Z2665,Z3739⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z3926 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1231,Z2070,(R Z2907 u128 128)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4038,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1421,Z2233,Z3220⟩,⟨⟨(R u82 (R u65 Z864 65) 82),(R Z4133 u112 112),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 (R u15 Z2401 15) 63),Z3572⟩,⟨Z1069,Z1898,Z2706,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3840,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1126,(R u98 Z1950 98),Z2756⟩,⟨⟨Z395,(R Z3952 u112 112),Z395,Z395⟩,Z1280,(R u34 Z2122 34),Z2965⟩,⟨⟨(R Z665 u79 79),Z4064,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1478,Z2307,(R u63 Z3272 63)⟩,⟨⟨Z951,Z4161,Z951,Z951⟩,Z1764,(R u34 (R u18 Z2551 18) 34),Z3632⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,(R Z1181 u95 95),Z2008,Z2795⟩,⟨⟨(R u65 Z443 65),Z3994,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1325 82),Z2174,Z3007⟩,⟨⟨(R u16 (R u15 Z725 15) 16),Z4093,(R u16 (R u15 Z725 15) 16),(R u16 (R u15 Z725 15) 16)⟩,Z1521,Z2337,Z3339⟩,⟨(R u18 Z985 18),(R u34 Z1801 34),(R Z2642 u123 123),Z3703⟩⟩,⟨⟨⟨Z276,Z3912,Z276,Z276⟩,Z1215,Z2044,Z2859⟩,⟨⟨Z521,Z4015,Z521,Z521⟩,(R (R Z1392 u95 95) u123 123),(R Z2217 u123 123),Z3117⟩,⟨⟨(R u16 Z790 16),Z4118,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1542,(R Z2377 u112 112),Z3536⟩,⟨Z1038,Z1855,Z2680,Z3758⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z3931 u76 76) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1236,Z2083,Z2912⟩,⟨⟨(R u15 Z621 15),Z4042,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1429,Z2242,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u82 Z901 82),(R Z4138 u112 112),(R u82 Z901 82),(R u82 Z901 82)⟩,(R u34 (R u1 Z1663 1) 34),(R u127 Z2425 127),Z3578⟩,⟨Z1074,(R Z1904 u97 97),(R (R Z2722 u55 55) u61 61),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1151 u31 31) u55 55),Z1971,Z2767⟩,⟨⟨(R Z403 u80 80),Z3957,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1286,(R u34 Z2134 34),Z2972⟩,⟨⟨(R Z670 u79 79),Z4069,(R Z670 u79 79),(R Z670 u79 79)⟩,(R (R Z1495 u95 95) u125 125),Z2320,Z3318⟩,⟨⟨Z961,Z4165,Z961,Z961⟩,Z1770,Z2594,Z3641⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1189,Z2014,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z450 65),(R Z3999 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1334 82),(R Z2195 u59 59),(R Z3016 u114 114)⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4104,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,Z1528,Z2345,Z3462⟩,⟨(R u82 Z1007 82),(R u98 Z1826 98),(R Z2646 u123 123),Z3719⟩⟩,⟨⟨⟨Z289,Z3917,Z289,Z289⟩,Z1223,(R Z2058 u112 112),(R Z2881 u55 55)⟩,⟨⟨Z528,Z4023,Z528,Z528⟩,Z1398,(R Z2221 u123 123),(R Z3121 u123 123)⟩,⟨⟨(R u16 Z796 16),Z4123,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1551,(R u63 Z2385 63),Z3542⟩,⟨Z1051,Z1874,Z2691,Z3773⟩⟩,⟨⟨⟨Z330,(R Z3936 u76 76),Z330,Z330⟩,Z1247,Z2091,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u15 Z631 15),Z4048,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1442,(R (R Z2271 u76 76) u112 112),(R Z3229 u128 128)⟩,⟨⟨(R u82 Z910 82),Z4143,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 Z1719 34),(R u16 Z2450 16),Z3591⟩,⟨(R u18 Z1087 18),(R u34 Z1911 34),Z2730,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R u98 Z1937 98),(R Z2747 u125 125)⟩,⟨⟨Z345,Z3942,Z345,Z345⟩,Z1262,Z2106,Z2948⟩,⟨⟨Z650,Z4055,Z650,Z650⟩,Z1447,(R Z2297 u61 61),(R u63 Z3265 63)⟩,⟨⟨Z926,Z4153,Z926,Z926⟩,(R u98 Z1739 98),Z2511,Z3601⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1158,Z1986,Z2782⟩,⟨⟨(R u1 Z421 1),Z3984,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1297 18),(R u98 Z2154 98),Z2992⟩,⟨⟨Z707,Z4075,Z707,Z707⟩,Z1500,(R Z2328 u125 125),Z3325⟩,⟨Z966,Z1790,(R (R Z2620 u55 55) u59 59),Z3670⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3900,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1203,Z2021,(R u127 Z2843 127)⟩,⟨⟨Z512,Z4007,Z512,Z512⟩,(R (R Z1366 u31 31) u59 59),Z2201,(R Z3092 u59 59)⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4110,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,Z1534,Z2362,Z3491⟩,⟨(R u82 Z1012 82),(R u98 Z1838 98),Z2655,Z3735⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z3923 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1228,Z2065,Z2895⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,Z1410,Z2229,(R Z3199 u61 61)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4129,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1643,(R u63 Z2396 63),Z3553⟩,⟨Z1059,Z1892,(R Z2697 u114 114),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3835,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1119 82),(R u98 Z1944 98),(R Z2752 u125 125)⟩,⟨⟨(R Z351 u79 79),Z3947,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1273,(R Z2115 u97 97),(R Z2962 u123 123)⟩,⟨⟨Z654,Z4060,Z654,Z654⟩,(R (R Z1470 u31 31) u61 61),Z2303,(R u63 Z3269 63)⟩,⟨⟨Z948,Z4157,Z948,Z948⟩,Z1752,(R (R Z2537 u97 97) u114 114),Z3614⟩⟩,⟨⟨⟨Z174,Z3876,Z174,Z174⟩,(R Z1177 u95 95),Z2005,Z2789⟩,⟨⟨Z429,Z3988,Z429,Z429⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z2998⟩,⟨⟨(R Z721 u80 80),Z4079,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1510,Z2332,Z3333⟩,⟨(R u18 Z972 18),(R Z1796 u97 97),Z2633,Z3686⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3906,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1212,Z2040,(R u127 Z2850 127)⟩,⟨⟨(R u15 Z518 15),Z4012,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1381,Z2209,Z3111⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4114,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,Z1539,Z2374,Z3498⟩,⟨Z1027,Z1850,Z2673,Z3741⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z3928 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1232,Z2076,(R Z2909 u128 128)⟩,⟨⟨(R u16 Z572 16),Z4039,(R u16 Z572 16),(R u16 Z572 16)⟩,Z1424,Z2235,Z3221⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4135 u112 112),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 (R u15 Z2402 15) 63),Z3574⟩,⟨Z1070,(R Z1900 u97 97),Z2710,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,Z1955,Z2757⟩,⟨⟨(R Z400 u80 80),Z3953,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1282,(R u34 Z2125 34),Z2966⟩,⟨⟨(R Z666 u79 79),Z4065,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1479,Z2309,(R u63 Z3273 63)⟩,⟨⟨Z952,Z4162,Z952,Z952⟩,Z1765,(R u34 (R u18 Z2557 18) 34),Z3633⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3882,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,Z2009,Z2799⟩,⟨⟨(R u65 Z446 65),Z3996,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1328 82),Z2185,Z3010⟩,⟨⟨(R u16 (R u15 Z726 15) 16),Z4095,(R u16 (R u15 Z726 15) 16),(R u16 (R u15 Z726 15) 16)⟩,Z1525,Z2339,Z3341⟩,⟨(R u82 Z997 82),(R u34 Z1802 34),Z2643,Z3704⟩⟩,⟨⟨⟨Z281,Z3913,Z281,Z281⟩,Z1216,Z2047,Z2870⟩,⟨⟨Z522,Z4016,Z522,Z522⟩,(R (R Z1393 u95 95) u123 123),Z2218,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u16 Z793 16),Z4119,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1545,(R Z2378 u112 112),Z3538⟩,⟨Z1039,Z1866,Z2681,Z3762⟩⟩,⟨⟨⟨Z319,(R Z3932 u76 76),Z319,Z319⟩,Z1239,Z2086,Z2922⟩,⟨⟨(R u15 Z622 15),Z4044,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1433,Z2243,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u82 Z902 82),(R Z4139 u112 112),(R u82 Z902 82),(R u82 Z902 82)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2430 u79 79) u112 112),Z3579⟩,⟨Z1076,Z1905,(R (R Z2724 u55 55) u61 61),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z1979 u55 55),Z2768⟩,⟨⟨(R Z404 u80 80),Z3959,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1287,(R u98 Z2145 98),Z2977⟩,⟨⟨Z671,(R Z4070 u112 112),Z671,Z671⟩,(R (R Z1496 u95 95) u125 125),(R Z2323 u125 125),Z3319⟩,⟨⟨Z962,Z4166,Z962,Z962⟩,Z1777,Z2598,Z3644⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3886,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1190,Z2016,(R u127 Z2834 127)⟩,⟨⟨(R u65 Z452 65),(R Z4000 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1337,(R Z2196 u59 59),(R Z3017 u114 114)⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4105 u112 112),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,Z1529,Z2348,Z3464⟩,⟨(R u82 Z1008 82),(R u98 Z1827 98),Z2647,Z3721⟩⟩,⟨⟨⟨Z293,(R Z3918 u76 76),Z293,Z293⟩,Z1224,(R Z2059 u112 112),(R Z2883 u55 55)⟩,⟨⟨(R u15 Z529 15),(R Z4025 u112 112),(R u15 Z529 15),(R u15 Z529 15)⟩,Z1400,(R Z2222 u123 123),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u16 Z797 16),(R Z4124 u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,Z1552,(R u63 Z2388 63),Z3543⟩,⟨Z1052,Z1875,Z2692,Z3774⟩⟩,⟨⟨⟨Z332,(R Z3937 u76 76),Z332,Z332⟩,Z1248,Z2093,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z632 15),Z4049,(R u15 Z632 15),(R u15 Z632 15)⟩,(R Z1443 u76 76),(R (R Z2275 u76 76) u112 112),(R u63 Z3235 63)⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z4145,(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,(R u34 Z1723 34),(R u16 Z2453 16),Z3593⟩,⟨(R u18 Z1089 18),(R u34 Z1916 34),Z2732,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
