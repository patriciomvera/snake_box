import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2546947 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136352327729216) (lf 141838208024582) (lf 141838208024582)) (lf 100617462112403) (lf 52232775721043) (lf 1121530463204868280)) (node (lf 44533509529617) (lf 1414162721943142426) (lf 68725987057693) (lf 3424567)) (node (lf 1261710) (lf 5973286983) (lf 128108608413863) (lf 3211625)) (node (lf 3288702989) (lf 62128917192783) (lf 13577380161132188794928) (lf 1490998))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 12416622771) (lf 118761685827734) (lf 8658067569)) (node (lf 10134659219) (lf 16980123829) (lf 139103053717661) (lf 3522881)) (node (lf 56628540153895) (lf 5302231115) (lf 13282196226605859799080) (lf 3457393)) (node (lf 11142112670088899641358) (lf 123709085524113) (lf 134706483585203) (lf 113260167282716))) (node (node (node (lf 9597722763) (lf 133057014022256) (lf 9597722763) (lf 9597722763)) (lf 101717107957911) (lf 1008925627905638600) (lf 3350935)) (node (lf 118209782145171) (lf 35737953509409) (lf 53332555800609) (lf 3162451)) (node (lf 1384489) (lf 7315529805) (lf 199018852991018) (lf 3449251)) (node (lf 62126769446957) (lf 12470512451469814947858) (lf 13724918087124272185396) (lf 126455514972206))) (node (node (lf 43433863536647) (lf 11511056563710617616424) (lf 120960977617050) (lf 3309863)) (node (lf 12550627475) (lf 56630687948871) (lf 194621209362531) (lf 3539291)) (node (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 1974503) (lf 85771570872336)) (node (lf 132504104607889) (lf 5973385299) (lf 66528306077753) (lf 113262180548666)))) (node (node (node (node (lf 9799024774) (lf 123159127523406) (lf 9799024774) (lf 9799024774)) (lf 133603213631667) (lf 48934106488855) (lf 1711438235534524524)) (node (lf 936828446616682632) (lf 102816351084699) (lf 139103322218715) (lf 3359035)) (node (lf 53328528777233) (lf 7047159881) (lf 15503777959) (lf 3391851)) (node (lf 1450157) (lf 62128917192777) (lf 16175145169) (lf 1753174))) (node (node (node (lf 13356032135) (lf 133055537627226) (lf 13356032135) (lf 13356032135)) (lf 16443187381) (lf 53332287348809) (lf 8658034785)) (node (lf 14161207443) (lf 16980025501) (lf 9298167940976811344028) (lf 3227973)) (node (lf 56628540137479) (lf 12175256455500821782538) (lf 136905372803273) (lf 3359091)) (node (lf 96218744414351) (lf 8265082710607389065360) (lf 134156727763122) (lf 126454307012636))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 101167352135846) (lf 51133398278219) (lf 3514795)) (node (lf 118209782145159) (lf 96718788228421268019740704) (lf 106390194929471084095537184) (lf 3359063)) (node (lf 7046832169) (lf 14832738507) (lf 7584194637) (lf 3391869)) (node (lf 106114751783085) (lf 118211795902611) (lf 136905641320661) (lf 138550143057966))) (node (node (lf 96216999387271) (lf 136902151184567) (lf 1810525) (lf 3408175)) (node (lf 14698373275) (lf 12027664488512367419398) (lf 57731273482311) (lf 3440993)) (node (lf 3959791659) (lf 14027448519) (lf 1892527) (lf 105562780467216)) (node (lf 32439284441139) (lf 5973385237) (lf 13872528070710125199416) (lf 126456320278586)))) (node (node (node (node (lf 4764852231) (lf 136353267253326) (lf 4764852231) (lf 4764852231)) (lf 1089973376620331187) (lf 12617996333166656897046) (lf 16980549853)) (node (lf 936845489248239752) (lf 12953542813) (lf 139103053766861) (lf 3506491)) (node (lf 160532187676712) (lf 14564335817) (lf 62129454243913) (lf 3539307)) (node (lf 1433647) (lf 123709085573321) (lf 64329148555315) (lf 1966192))) (node (node (node (lf 109962438189190) (lf 131956428636256) (lf 109962438189190) (lf 109962438189190)) (lf 31339772796967) (lf 12691900403601495457864) (lf 8657838145)) (node (lf 46731190509587) (lf 1135012671294636188) (lf 6510338139) (lf 3211591)) (node (lf 100616656707719) (lf 113263389532298) (lf 1080992019110232232) (lf 3506547)) (node (lf 1450033) (lf 63227757764691) (lf 68727597867123) (lf 138548935098396))) (node (node (lf 95117487743115) (lf 1515577) (lf 12765570287955624935450) (lf 3162395)) (node (lf 50031738724379) (lf 178126521466952) (lf 123709890961617) (lf 3490135)) (node (lf 11342766217) (lf 14027432077) (lf 68727060930637) (lf 3359103)) (node (lf 106114751783057) (lf 133605092909203) (lf 139104933028053) (lf 117659958689846))) (node (node (lf 13892706443) (lf 864792845495992488) (lf 53332555816989) (lf 3522863)) (node (lf 10478164982626875818004) (lf 118211393151111) (lf 1612345848116297766) (lf 3539297)) (node (lf 3959775243) (lf 13893165199) (lf 70926084186217) (lf 123154966773776)) (node (lf 32439284424723) (lf 14832804051) (lf 136905641238713) (lf 138550948364346)))) (node (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 3825639475) (lf 119311441649815) (lf 1056831)) (node (lf 5570224147) (lf 12550774941) (lf 123709890928797) (lf 3408193)) (node (lf 12081004712) (lf 14564270217) (lf 66528037642313) (lf 3285391)) (node (lf 34637770711055) (lf 132506252353741) (lf 1666395641519685682) (lf 95667980976156))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 11437260579666835947542) (lf 136904298930391) (lf 3260675)) (node (lf 47832446984199) (lf 4228341815) (lf 6376087631) (lf 3440975)) (node (lf 127005875364007) (lf 5436448843) (lf 7315480619) (lf 3342709)) (node (lf 62125695688745) (lf 63228026216531) (lf 68727329415221) (lf 113261375242286))) (node (node (lf 43431850270731) (lf 66524816023607) (lf 121510733373595) (lf 3260709)) (node (lf 10537361555) (lf 14228750536) (lf 15101264080) (lf 3391835)) (node (lf 15637815465) (lf 1695823) (lf 139104396091565) (lf 3473791)) (node (lf 132503030833297) (lf 1089988771796639890) (lf 1135041812513849524) (lf 131953610063926))) (node (node (lf 7600842263877932630150) (lf 32439015923739) (lf 68725987057749) (lf 3309875)) (node (lf 10403111055) (lf 1035941177416278150) (lf 128108608643271) (lf 3408231)) (node (lf 102816082649227) (lf 62127843434573) (lf 62129722499121) (lf 136349106503696)) (node (lf 11289668611578937106450) (lf 16443449557) (lf 136905574121656) (lf 123158187999296))))) (node (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (lf 133602945179827) (lf 48934106587207) (lf 2072701)) (node (lf 114908697059469) (lf 11584834533905444192282) (lf 68725718556701) (lf 3473719)) (node (lf 1228942) (lf 7047028807) (lf 15504007367) (lf 3309929)) (node (lf 7315267629) (lf 53331750412305) (lf 13577380161131920359472) (lf 1523770))) (node (node (node (lf 13355835527) (lf 123159932829786) (lf 13355835527) (lf 13355835527)) (lf 1482931) (lf 118211594469526) (lf 8658067553)) (node (lf 12013707411) (lf 12953428125) (lf 139103053652125) (lf 3547567)) (node (lf 30239724199943) (lf 6107553867) (lf 136905372803303) (lf 3482023)) (node (lf 11142112669538808283150) (lf 132505178546321) (lf 133605898215603) (lf 117658213859356))) (node (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (lf 101717107859607) (lf 1117012018962530504) (lf 3416479)) (node (lf 12282159239) (lf 11806492703664705568816) (lf 53332555735073) (lf 3293523)) (node (lf 3825541159) (lf 5436448781) (lf 199018181902378) (lf 3187075)) (node (lf 62126769446953) (lf 12470512453668838203410) (lf 13724936101522781667380) (lf 131953073193006))) (node (node (lf 9731956875) (lf 106115288719541) (lf 120960977551514) (lf 3326247)) (node (lf 14698111123) (lf 47834057990151) (lf 1884387) (lf 3318163)) (node (lf 1400875) (lf 12322848423588720590862) (lf 1974479) (lf 95667175669776)) (node (lf 8855301943827497320616) (lf 6241820755) (lf 66528305946681) (lf 117660227125306)))) (node (node (node (node (lf 1105927) (lf 126457662455886) (lf 1105927) (lf 1105927)) (lf 133602945163411) (lf 52232641470487) (lf 1711438235534524508)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 123709890977949) (lf 3391803)) (node (lf 53330676293661) (lf 14027399367) (lf 1044962122311188646) (lf 3441003)) (node (lf 11879686285) (lf 62128917192721) (lf 16175145137) (lf 1785946))) (node (node (node (lf 7305658333200028598407) (lf 136354072559706) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482901) (lf 66526963769431) (lf 8658034753)) (node (lf 12013756563) (lf 16979959965) (lf 9298167940976811278492) (lf 3260741)) (node (lf 10847144912192706764806) (lf 120410416455883) (lf 136905372803241) (lf 3391859)) (node (lf 11745452175) (lf 8855378520966094717072) (lf 1099011914909499570) (lf 131951865233436))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 101167352135830) (lf 51133398278171) (lf 3547567)) (node (lf 963870385950048390) (lf 12953526449) (lf 106390194929471084095471648) (lf 3408215)) (node (lf 7046897705) (lf 15906480331) (lf 7584194605) (lf 3416479)) (node (lf 97318524526737) (lf 133605361361107) (lf 136905641320629) (lf 102266795671606))) (node (node (lf 11745239183) (lf 136901614297257) (lf 53332555817045) (lf 3440943)) (node (lf 120409073868947) (lf 118211393167559) (lf 57731273482279) (lf 3473761)) (node (lf 32438747488267) (lf 14027448463) (lf 1695919) (lf 113259361976336)) (node (lf 63225610018867) (lf 7852499029) (lf 13872528070710125068344) (lf 131953878499386)))) (node (node (node (node (lf 4764917767) (lf 138552290541646) (lf 4764917767) (lf 4764917767)) (lf 1089971177462849682) (lf 12617996333166656798742) (lf 16980484317)) (node (lf 1204243) (lf 16980123835) (lf 121510733389981) (lf 3522875)) (node (lf 1417385) (lf 15638077641) (lf 62129454243881) (lf 3178861)) (node (lf 26941189349415) (lf 114912858284177) (lf 64329148424243) (lf 1982578))) (node (node (node (lf 109962438246537) (lf 133055940280416) (lf 109962438246537) (lf 109962438246537)) (lf 31339772796951) (lf 123709622509781) (lf 3162371)) (node (lf 116560313360530) (lf 4362592315) (lf 6510338135) (lf 3342667)) (node (lf 127005875314855) (lf 119860459298954) (lf 1117020816129196200) (lf 3539315)) (node (lf 35737416622125) (lf 47834460741651) (lf 66528306159701) (lf 100067235512366))) (node (node (lf 918828891648401546) (lf 35737953558581) (lf 12765570287405265141786) (lf 3490077)) (node (lf 50031738707987) (lf 1679561) (lf 123709823844560) (lf 3539287)) (node (lf 15637749927) (lf 15906611405) (lf 68727060930605) (lf 3383707)) (node (lf 132504104607919) (lf 133605361344659) (lf 139104933028021) (lf 119858981978166))) (node (node (lf 11745222791) (lf 1116994424628740264) (lf 68725718605909) (lf 3211569)) (node (lf 10478164982626875817996) (lf 127008023044231) (lf 1612345848116068390) (lf 3162467)) (node (lf 102816082665643) (lf 936862535504150670) (lf 62129722695761) (lf 126453501706256)) (node (lf 63225878470707) (lf 16443416787) (lf 136905641107641) (lf 113262583201856)))) (node (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 7852171315) (lf 118211661586583) (lf 778303)) (node (lf 3422773267) (lf 16980074669) (lf 139103322218701) (lf 3440961)) (node (lf 1368103) (lf 15638012041) (lf 66528037642281) (lf 3375473)) (node (lf 11142112670088899674150) (lf 123709085556881) (lf 1666395090623021106) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 11437260579666835849238) (lf 136903762043081) (lf 3285391)) (node (lf 1252030384766599174) (lf 4228341807) (lf 6376054863) (lf 3457359)) (node (lf 127005875298439) (lf 6241755211) (lf 6644391979) (lf 3252619)) (node (lf 35737416622097) (lf 50033618214931) (lf 68727597867093) (lf 117659421818926))) (node (node (lf 43431850270727) (lf 66524279136297) (lf 120410684874907) (lf 3309861)) (node (lf 10537361547) (lf 1630279) (lf 123709823844560) (lf 3440987)) (node (lf 12416524425) (lf 44535523139599) (lf 132507057627309) (lf 3506559)) (node (lf 106114751733905) (lf 1089990970819895442) (lf 1135043461982617780) (lf 136351656640566))) (node (node (lf 1187857) (lf 1414164371814629418) (lf 53332555767837) (lf 3326259)) (node (lf 10335993998) (lf 1035945575462789254) (lf 128108608643239) (lf 3424615)) (node (lf 95669055742090) (lf 44535523155985) (lf 62129454063665) (lf 138548129792016)) (node (lf 11289920813158069854226) (lf 14564368533) (lf 136905573990584) (lf 126456722931776))))) (node (node (node (node (node (lf 1204359) (lf 117661569302606) (lf 1204359) (lf 1204359)) (lf 133603213615283) (lf 48934106587159) (lf 68727329366109)) (node (lf 114910844559503) (lf 12550824091) (lf 123709890978005) (lf 3522871)) (node (lf 10335993998) (lf 5973352521) (lf 15504007335) (lf 3342697)) (node (lf 11068532859376786292748) (lf 62127843434513) (lf 16175177961) (lf 1572928))) (node (node (node (lf 11208417415) (lf 126458467762266) (lf 11208417415) (lf 11208417415)) (lf 16443154611) (lf 1777753) (lf 8658067521)) (node (lf 10403111059) (lf 16980123821) (lf 9298167940976811344076) (lf 3178821)) (node (lf 56628540203047) (lf 50033081278475) (lf 136904835915977) (lf 3506545)) (node (lf 11879702695) (lf 132506252353681) (lf 134156727894226) (lf 119857237147676))) (node (node (node (lf 10403045515) (lf 138554572243056) (lf 10403045515) (lf 10403045515)) (lf 100617327796375) (lf 1117015867454554312) (lf 3449251)) (node (lf 14429642887) (lf 11806492703664705568800) (lf 53332287299617) (lf 3342675)) (node (lf 7046766631) (lf 7315628109) (lf 1941613) (lf 3219847)) (node (lf 62126769446929) (lf 120410953392339) (lf 13724936103172250435636) (lf 133052584837166))) (node (node (lf 113809185431691) (lf 136901614297269) (lf 990912328639266970) (lf 3457325)) (node (lf 12550627467) (lf 56630151012359) (lf 1982691) (lf 3375457)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 1974447) (lf 100065222246416)) (node (lf 8855234388183685070992) (lf 7852433491) (lf 66527500640313) (lf 119859250413626)))) (node (node (node (node (lf 1543626759) (lf 131955220676686) (lf 1543626759) (lf 1543626759)) (lf 133603213598867) (lf 47834326425623) (lf 1711438235534458972)) (node (lf 936845489248256140) (lf 12953542837) (lf 139103053766869) (lf 3440955)) (node (lf 53330676293649) (lf 14564270279) (lf 1908841) (lf 3457387)) (node (lf 1417357) (lf 123709085573325) (lf 1085497268139327664) (lf 1835104))) (node (node (node (lf 92918464454791) (lf 138553095848026) (lf 92918464454791) (lf 92918464454791)) (lf 2007221) (lf 66526963769429) (lf 8657969249)) (node (lf 14161240211) (lf 864793395117523100) (lf 9298154428528259072156) (lf 3293509)) (node (lf 100617059377319) (lf 120410282221707) (lf 132506789159081) (lf 3424627)) (node (lf 11745419407) (lf 1728595) (lf 133605831098546) (lf 133051376877596))) (node (node (lf 13624369291) (lf 101167352037526) (lf 12765570287955625001034) (lf 3383707)) (node (lf 1269787) (lf 12953518256) (lf 106390194929471083827036192) (lf 3424599)) (node (lf 11879653543) (lf 14832771277) (lf 8389501005) (lf 3506557)) (node (lf 106114751783081) (lf 133605361377491) (lf 139104664576213) (lf 105565330604086))) (node (node (lf 13892722831) (lf 136902151184565) (lf 53332555817037) (lf 3457327)) (node (lf 120409073868939) (lf 127008023060679) (lf 57731273252903) (lf 3490145)) (node (lf 3959808043) (lf 113813078204559) (lf 131956832059566) (lf 117657408552976)) (node (lf 63225878454323) (lf 102762974726248130400632852) (lf 13872528070709319761976) (lf 133053390143546)))) (node (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (lf 1089973376486105234) (lf 12617996332616565440534) (lf 139104597410012)) (node (lf 1812127763) (lf 12550840477) (lf 139103053766813) (lf 3350935)) (node (lf 1482921) (lf 14027399305) (lf 66527500755017) (lf 3244397)) (node (lf 26941189349391) (lf 132506252353743) (lf 1666395641519816786) (lf 2031736))) (node (node (node (lf 1138699) (lf 136354475212896) (lf 1138699) (lf 1138699)) (lf 30239992635415) (lf 136903762043093) (lf 3187075)) (node (lf 1237015) (lf 4362592311) (lf 6510338127) (lf 3359055)) (node (lf 127004935774343) (lf 119860593516682) (lf 1117024664621220008) (lf 3277173)) (node (lf 62125695688749) (lf 63228026200147) (lf 66528306159669) (lf 102266258800686))) (node (node (lf 918828892453707914) (lf 66524279136309) (lf 121510733439179) (lf 3178789)) (node (lf 50031738707979) (lf 1745097) (lf 15101296856) (lf 3211609)) (node (lf 12416589993) (lf 14832738445) (lf 13429788193594314162220) (lf 3408255)) (node (lf 106114751766673) (lf 1089990970954121427) (lf 136905641074869) (lf 123157516910646))) (node (node (lf 13892706439) (lf 1116998273120764072) (lf 68725718605901) (lf 3162419)) (node (lf 14832345243) (lf 1035945575865450695) (lf 1612345298024710182) (lf 3342691)) (node (lf 96218878664843) (lf 1712209) (lf 62129722695729) (lf 131951059927056)) (node (lf 63225610002451) (lf 14295916693) (lf 136904835801273) (lf 117660629778496)))) (node (node (node (node (lf 13355786375) (lf 133055269191766) (lf 13355786375) (lf 13355786375)) (lf 3825639445) (lf 118761685926086) (lf 210015311609918)) (node (lf 5570256915) (lf 16980074653) (lf 123709890863261) (lf 3473729)) (node (lf 30239724216359) (lf 1663051) (lf 13282160193960348811304) (lf 3408241)) (node (lf 11142049619144025096206) (lf 132505178579089) (lf 134706483716307) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 11437260579116744491030) (lf 136904298930389) (lf 3293443)) (node (lf 12282159251) (lf 4228309039) (lf 1843297) (lf 3490127)) (node (lf 819750800968704134) (lf 7315497035) (lf 199018853187658) (lf 3375481)) (node (lf 62126769446959) (lf 63227757748243) (lf 68727597867061) (lf 119858445107246))) (node (node (lf 43433863553039) (lf 66524816023605) (lf 120960977617098) (lf 3326245)) (node (lf 12550643867) (lf 47834058006599) (lf 1859683) (lf 3473755)) (node (lf 15637881001) (lf 43435743043599) (lf 131957301805228) (lf 3539327)) (node (lf 132504104607913) (lf 1089990970954113170) (lf 2039929) (lf 138550679928886))) (node (node (lf 44531361898509) (lf 1414164371814629402) (lf 68725987057741) (lf 3359031)) (node (lf 10335993998) (lf 1646665) (lf 15638257863) (lf 3457383)) (node (lf 102266125508746) (lf 53331750412361) (lf 13577380161132188991568) (lf 1277980)) (node (lf 11289920815357093109778) (lf 16443482325) (lf 1121530463204868280) (lf 131954281152576))))) (node (node (node (node (node (lf 1204363) (lf 119860592590926) (lf 1204363) (lf 1204363)) (lf 102816619585683) (lf 52232775720983) (lf 14020102025498824900700)) (node (lf 792713258540826760) (lf 12550758555) (lf 123709890977997) (lf 3309881)) (node (lf 35736342732817) (lf 7047094345) (lf 127008828350631) (lf 3359083)) (node (lf 1417387) (lf 62128917192781) (lf 16175177937) (lf 1687630))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 1515701) (lf 53332287348821) (lf 8658034801)) (node (lf 12013723795) (lf 16980123805) (lf 8265136760400524181660) (lf 3195205)) (node (lf 56628003266567) (lf 5302214667) (lf 136904835915945) (lf 3539313)) (node (lf 11879702671) (lf 8855446076609906966728) (lf 134156727894194) (lf 123155772080156))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 828762948696850582) (lf 1794139) (lf 3482023)) (node (lf 14429905047) (lf 11806492703664705503264) (lf 106390194929471084095537232) (lf 3424597)) (node (lf 3825606697) (lf 14027432139) (lf 8389533805) (lf 3375485)) (node (lf 91882494582086001678942224) (lf 133605092925651) (lf 139104933028083) (lf 136351119769646))) (node (node (lf 9731956871) (lf 106115288719529) (lf 120410617757850) (lf 3359023)) (node (lf 14698111115) (lf 56630687883271) (lf 1892455) (lf 3408225)) (node (lf 3154485291) (lf 14027448523) (lf 1892559) (lf 102264245534736)) (node (lf 1466419) (lf 6241853525) (lf 13872528070710125199448) (lf 123157785346106)))) (node (node (node (node (lf 2617368583) (lf 133054732320846) (lf 2617368583) (lf 2617368583)) (lf 837769598330101906) (lf 12617996333166656897094) (lf 139104664527069)) (node (lf 936845489248256136) (lf 12953542829) (lf 121510733455517) (lf 3473723)) (node (lf 434217) (lf 15638012103) (lf 66528037642343) (lf 3506539)) (node (lf 1941677) (lf 114912858316945) (lf 1990771) (lf 1884262))) (node (node (node (lf 110512261177481) (lf 126458870415456) (lf 110512261177481) (lf 110512261177481)) (lf 1499191) (lf 66526963769417) (lf 8657969217)) (node (lf 14161436819) (lf 1135009372759752860) (lf 9298167940976408625308) (lf 3342661)) (node (lf 96218610196615) (lf 120410416439435) (lf 136904835670185) (lf 3473779)) (node (lf 792729753094504590) (lf 50033618231379) (lf 2007157) (lf 136349911810076))) (node (node (lf 13624500363) (lf 100617260679318) (lf 12765570287955625000986) (lf 3162391)) (node (lf 32437539397651) (lf 630857) (lf 106390194929469984315408416) (lf 3473751)) (node (lf 12416524455) (lf 15906513101) (lf 8389500973) (lf 3539325)) (node (lf 97318524493969) (lf 120410953375891) (lf 139104664576181) (lf 113261912113206))) (node (node (lf 11745222795) (lf 136902151184553) (lf 68725987057755) (lf 3506479)) (node (lf 8043618171440365453450) (lf 127008023109831) (lf 1612345848116297798) (lf 3514795)) (node (lf 3154468875) (lf 13893197967) (lf 1974385) (lf 119856431841296)) (node (lf 63225475784723) (lf 14564368595) (lf 136905641238745) (lf 136351925076026)))) (node (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 1482805) (lf 119311441748119) (lf 1056863)) (node (lf 3422740499) (lf 16980074677) (lf 139103322218709) (lf 3375425)) (node (lf 1482925) (lf 15638143177) (lf 66527500754985) (lf 3342701)) (node (lf 34637770743847) (lf 123709085573265) (lf 1666395641519816754) (lf 2064508))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 11437260579666835947558) (lf 123709622509769) (lf 3195139)) (node (lf 47832446984211) (lf 4362592303) (lf 6376087639) (lf 3408207)) (node (lf 100617059360903) (lf 1679437) (lf 7315677259) (lf 3309941)) (node (lf 35737416622121) (lf 63227623530515) (lf 68727329415253) (lf 105564793733166))) (node (node (lf 1171471) (lf 35737953558569) (lf 121510733439131) (lf 3195173)) (node (lf 10404368996933625331722) (lf 1745101) (lf 15101296848) (lf 3359067)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 139104396091597) (lf 3441023)) (node (lf 132504104607917) (lf 981902380739747986) (lf 1117027414004367540) (lf 126456051843126))) (node (node (lf 13892968591) (lf 1531963) (lf 68725718605853) (lf 3277107)) (node (lf 990878240020267148) (lf 963883583378350214) (lf 15638257891) (lf 3359079)) (node (lf 102815948431499) (lf 53331750412365) (lf 70926084186193) (lf 133050571571216)) (node (lf 63225878437907) (lf 14832836821) (lf 136905574121688) (lf 119859653066816)))) (node (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 7852204085) (lf 118761685926038) (lf 8658067577)) (node (lf 5570453523) (lf 12953493661) (lf 139103322218653) (lf 3506497)) (node (lf 56628003282983) (lf 50033081294923) (lf 13282196222757367775272) (lf 3441009)) (node (lf 11142112670088899674126) (lf 132506252353737) (lf 134706483716275) (lf 105563585773596))) (node (node (node (lf 5033385995) (lf 138553901154406) (lf 5033385995) (lf 5033385995)) (lf 101717107957927) (lf 136904298930377) (lf 3326211)) (node (lf 14429642899) (lf 1581121) (lf 53332555800657) (lf 3539279)) (node (lf 1035923583082487942) (lf 6241787981) (lf 199018853187626) (lf 3424633)) (node (lf 62125695688721) (lf 12470404365078758055954) (lf 66528305913909) (lf 123156980039726))) (node (node (lf 43433863536651) (lf 66524816023593) (lf 990912328639266970) (lf 3211559)) (node (lf 14698127515) (lf 56630151028807) (lf 7718363235) (lf 3490139)) (node (lf 15637749897) (lf 12322848423588720623686) (lf 138554371571884) (lf 1179664)) (node (lf 132503030800529) (lf 1744981) (lf 66528306077785) (lf 105565599039546))) (node (node (lf 44532435656719) (lf 1414164371814563866) (lf 53332555702301) (lf 3408183)) (node (lf 1261718) (lf 5436416071) (lf 15638257831) (lf 3506535)) (node (lf 1417261) (lf 62127843434569) (lf 13577380161132188991536) (lf 1425454)) (node (lf 102816619602099) (lf 1761367) (lf 136904768684216) (lf 133053792796736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21363b881bf0f7d 0x213e0df81c50f6d 0x213c3b181bd0ed1 0xe0425a835e909f) (w 0x214e18882d890a3 0x19aa42ac7530ded 0x20d242bc6fb0e82 0x1a5a42cc82f0a1e)) (q (w 0x192c350485b8ea6 0x21763a0873e8d43 0x1c7e39f87410e3d 0x1eca39fc7530ccd) (w 0x1ba23d9c2b7056a 0x143c2f3485f8e82 0x218e00f800890c3 0x219632687510c39))) (q (q (w 0x1b92433c7530e79 0x1d4c3a848698ea6 0x21b630e86e510d7 0x1d4c344486f899a) (w 0x20e41c5877290e3 0x21d632386fc90e7 0x21ac39e487789ea 0x218443cc61d10d7)) (q (w 0x21f642d866690f7 0x92a433c8670cf9 0x124004487f84a2 0x220e1a388529103) (w 0x1d44442c7530e35 0xe3c1c982d8910f 0x4640bf8110871f 0x4940cd48898cb6)))) (q (q (q (w 0x223639f871a9117 0x1eaa447c1bd0591 0x1872448c82708e2 0xaec3db48938eb6) (w 0x225e0b6819e912b 0x226615b82b30f69 0x160a44dc42b0f11 0x1c6c16484cd0bca)) (q (w 0x2244ec6970dca 0x1d0c33a489f841a 0x19d608881fb0caa 0x8da450c0c70209) (w 0x8a42ed48a384b2 0x187c2de8608914b 0x6e428d857e914f 0x6e00d80309153))) (q (q (w 0x22ae18583110841 0x15fa37bc8850ded 0x151c28785ed0e3e 0x142421048858c3e) (w 0x22be110820e915b 0x442458c8710d2d 0x220a459c63b0cb2 0x118426a84d707de)) (q (w 0x171c2d448b588c6 0x18ec35582d0916f 0x22e60bc80088d57 0x22ee3a4874b0dcd) (w 0x17da45ec39509b1 0x1dc08048bf8a52 0x230e03780089183 0xb1a462c64d0e8d))))) (q (q (q (q (w 0x1bbc37648c78566 0x1aea465c69f1193 0x23363ac86bb8e46 0x1362467c1dd0599) (w 0x18c43c648d1873e 0x1af637786bc91a7 0xa8408c48d58cde 0xb340c481dd11af)) (q (w 0x1916322868091b3 0x1a063a4874b0d31 0x1b9446dc7530dad 0x237e324869091bb) (w 0x1b7a470c74b0d15 0x18c43f348df91be 0x189441b48e38fbe 0x208c31887f691cb))) (q (q (w 0x23a646d874691cf 0xaba475c0db0011 0x23be16688ed8312 0xb44478c6410d5d) (w 0xe4416c48f38cba 0x136424d849711eb 0x121c47a48f789aa 0x1d5e3ab861c91f3)) (q (w 0x23ee24d849705b1 0x23f6248832b08c5 0x205247fc3cd0839 0x22d2480c4b90976) (w 0x191c33649038912 0x241e0388008920b 0x682484c73f0e8d 0x8ea485c64d0cce)))) (q (q (q (w 0x15ac3db490d84a2 0xe3416c490f8fe6 0x244e07380089223 0x12ec40a891581c6) (w 0x1d4c33e49178972 0x24660f3827c8cfb 0x122426b888308b9 0x24763a086cc9237)) (q (w 0x1852364c7530d91 0x247e16c85d7069e 0x187433687230eb1 0x19c2490c1a10cdb) (w 0x247435c46718c96 0xb62492c4131247 0x10ac3ed49278922 0x1b92494c7d50fa2))) (q (q (w 0x1d2c3a4492b8d92 0x1fe412c8834925b 0x1bb4265492f8faa 0x73408c46498c92) (w 0x24ce03881009263 0x72408c493581ca 0x7f431d8676926f 0x1a9416841fd8cb2)) (q (w 0x444320865c8c77 0xb4410e86af0c83 0x19661978462843b 0x17ea32ec06f0201) (w 0x73449b49398b8e 0x195e32b8110926f 0xb1a49dc0470515 0x3a4082493d9196)))))) (q (q (q (q (q (w 0x25061e7841e927f 0x250e038806f0f71 0x3944a2c0e10011 0x25260378104928f) (w 0x241c3f9494b81ca 0x1ede15e87b6929b 0x224a7c0770209 0x3fc12580450156)) (q (w 0x1e4a4a8c0c70206 0x238433f49538412 0x133a4aac23d04fa 0xcbc00444cf9176) (w 0x255e26f878e9177 0x230a4acc5c70b4d 0x230e07f8101017e 0x3fa4adc2070011))) (q (q (w 0x38c004495d81c6 0x1ad63a986b492bf 0x258e1b189618dca 0x1b2c36cc74b0db1) (w 0x189430f880092cb 0xb641cc84d292cf 0x17fc2e8852911f6 0xe5442249698bf6)) (q (w 0x171c2fb496b9026 0x189c317880092db 0x188c30f883492df 0x189c316883492e3) (w 0x1fe4314880092e7 0x18c4315883492eb 0xa9408c497592ea 0x25e643a86ce92ef)))) (q (q (q (w 0x17fc11681590231 0x25da4bdc1890bf6 0x23644bec26704c6 0x1e5c310879091b3) (w 0x2606111824892ff 0x24da4c1c937034a 0x11724c0c1391302 0xee44124985865e)) (q (w 0x1d424c4c83b130f 0x216e30e82c710b6 0x262e3fb83b90ffd 0x107a4c6c50f09e5) (w 0x1bbc3ad43c98792 0x20c431488428eb7 0x191c390497392e6 0x1eec21587c6931f))) (q (q (w 0x20dc23b88229323 0x1d4c38349938f4e 0x26560b6827e8e0f 0x265e089811704e5) (w 0x1cb24ccc1bb0591 0x1d4c394499b8e82 0xd2419847538d2e 0x224cec46108ce)) (q (w 0x2686071899f80ea 0x268e30586810589 0x26963e981251049 0x1ca24d3c7070e8d) (w 0x1d448348c5918a 0x26ae11382ae9353 0x224d6c73d0bd9 0x26c606289af817e))))) (q (q (q (q (w 0x2944d9c0c51225 0x26de0628946936b 0x5ea4dcc1030202 0x18ca4ddc28b030e) (w 0x432a89bd8e86 0x59c0b789bf8222 0x1f8403687669383 0x251c033876e9387)) (q (w 0x12cc3c449c581d2 0x27263a5872a938f 0x19fc2f584070471 0x1cac32686430e7a) (w 0x101e30d86170e52 0x100411c88670bd5 0x185c20385990816 0x5b40d144018c36))) (q (q (w 0x1cac3a586f8880f 0x1ca64e3878c8817 0x219e0cf887d058d 0x271e08d81e7048d) (w 0x18ce31a86330001 0x30c31ac0bd0011 0x2736496871c9397 0x19a24e7c5b10b31)) (q (w 0x274e34589d18e96 0x1f1a4eac2590f29 0x1e0a4ebc7ef02da 0x3a423049d982da) (w 0x2776258878a93b7 0x1e324efc2230425 0x29400449dd93ba 0x186c0f9828293c3)))) (q (q (q (w 0x192e325869293c7 0x182a349c74f13c6 0x49427a474f8b62 0x2796438874693c7) (w 0x1d408149e784fa 0x27ae323868293d3 0x10024f6c5450c11 0x6fc2c144018b62)) (q (w 0x191c34e49ef8716 0x1a762d786148c8f 0x4fa323c6470e41 0x76c08c4721829a) (w 0x27ce039800893e3 0x249a4fac0470201 0x27de22e8927891a 0x3fa4fcc0270011))) (q (q (w 0x274439549fb8152 0xa5c14d81188e57 0x16542a2869c93a3 0x27f6391870c8d3b) (w 0x18524ffc5430d1e 0x27ac37e4a01845a 0x185411685d68dfb 0x280e0f9827c93d7)) (q (w 0x1c22502c16d0a81 0x281e33f87098e96 0xf62504c223041d 0x8941094a0b87e6) (w 0x1cb43a0870a941b 0x283e2ca853d0e5b 0x67a508c64b04f5 0x49411b488d911a))))))) (q (q (q (q (q (q (w 0x1b063a186c09427 0x26843c34a158d4a 0x204a4d0c0450f16 0x121447c4a178b62) (w 0x286626a84d911f3 0x24250dc39509a5 0x6ec3ba4a1d8632 0x6440de8a1f8f86)) (q (w 0x287e4278a1e9443 0x1c6a511c5470c19 0x176c2d34a258d92 0x28a621982d8944f) (w 0x28ae211841f05d6 0x107c516c30d05f1 0x2b40044a2f8846 0x28ce1e684669463))) (q (q (w 0x1bea51ac5470b01 0x85412546fb8e82 0x28e624382d8946f 0x28ee01280290845) (w 0x13d251ec3f705b1 0x1d44a64a3f89be 0x10dc16c494d8fe6 0x6241564a418866)) (q (w 0x291617884229487 0xb62523c30b05b1 0x292e1f78a49887e 0x293630689cd0afd) (w 0x9d2527c1e7049d 0x5b43ef4a518226 0x29561f882d894a7 0x176252bc2e71381)))) (q (q (q (w 0x29662fb85ff0452 0x6ba52dc4851471 0x137c3fd4a5d830e 0x29860aa827094bf) (w 0x8ea34ec69d0a79 0x16bc2fb46fd8dfa 0x94428685fe94c7 0x299e110827094cb)) (q (w 0x17dc2fd815d0a61 0x29ae0ac85fe94d3 0x1572536c9fd0a81 0x29c630a8a6f831e) (w 0xdca539c4eb0afd 0x23d448a80f9004e 0x23d622e848708ce 0x1602488c3911221))) (q (q (w 0x121422e4a75911a 0x242430648f591ea 0x185c0b68547033e 0x1c44af49098c36) (w 0x23d408180ff00ea 0xe5c036837291eb 0x29de0a7813e92bf 0x29ee1278a798496)) (q (w 0x13541c8838d14a9 0x29f620d841706e6 0xda626c83690839 0x1064219891106e5) (w 0x4040268a7d06d2 0x12e43c54a7d80e2 0x2a0611382cc94ff 0x2a0e08a811703ca))))) (q (q (q (q (w 0x183253fca7f0f0d 0x29fa542c64d0e8e 0x2224d7c9af14fa 0x18c04681db0062) (w 0x44de86a494fb 0x15a427146a585a2 0x7a40f889be937b 0x2a2611685da950f)) (q (w 0x12e44154a8b8c22 0x26f42d34a8d9022 0x2a465418223151f 0x26f44a38a090b4d) (w 0xfc426a48c39186 0x290416c841f1527 0x2a5e5188422952b 0xe6c03c856905f2))) (q (q (w 0x1141b588ab152a 0x2b446183da952b 0xbe41668423114a 0x69e07f8569034e) (w 0x5b430589e504f5 0x1f9441685b103e6 0x185c3e988290f7a 0x1a4c30548c38c36)) (q (w 0x204c3f085b102da 0x12e43e7880f0f72 0x2ac54585a91186 0x69c00480ad01c2) (w 0x33430b8a8d11f6 0x135c1fb8469008a 0x3fc54a84d9086e 0x2a5a0d3c9af0206)))) (q (q (q (w 0x3fc02281a706e2 0x4fa0d3c9af0206 0x108c1278509035a 0x254405680ab04ce) (w 0x40c07f80450012 0x230e518841e8d27 0x11434981a70872 0x69e4d7810301fe)) (q (w 0x265c349c1890599 0xe7c16c4951855e 0x2542518ca83135f 0x11c51882130516) (w 0x404004806f00c6 0x296418982d89463 0x122c24484871462 0x31c20b84d909aa))) (q (q (w 0xf141e7891501fe 0x402518c1a7079a 0x291c20e4a8d80c6 0x2904243848509b2) (w 0x291e0d38a31090e 0x13541a383111451 0x28c4523845d09ae 0x85412741a7834e)) (q (w 0xe64541891f12a2 0xf3422b84d71482 0xfbc07f80e901be 0x169a48fc4370872) (w 0x247c53f4a2989ba 0x1cc01080670846 0x1d40118421000a 0x69e0d380c50206)))))) (q (q (q (q (q (w 0x135248fc209049d 0x110c518c4d9069a 0x2012523c2d305ae 0x24064808807096e) (w 0xb641fc855d0c29 0x2a5e0d38788952b 0x2a5c54cc4b70f15 0x40405281029537)) (q (w 0x2a7e1d082d8953b 0x2a863c384bb0f11 0x404054846706de 0x2a6c0d380e301fe) (w 0x135c44184d49547 0x3fa553c2d5154b 0x124553845910c6 0xa2a431caa31536))) (q (q (w 0x4fc1244aa78412 0x1e1a554c11504c6 0x23cc0884aab8976 0x9a44bd82cc91e7) (w 0x24224bdc2d31496 0x15842714909837e 0x169c484881b1497 0xabc2ed86930482)) (q (w 0x242641087e305aa 0x80c54185611551 0x32c553897b1212 0x18c02387bb0eda) (w 0xf64555800900de 0x7c234848b0912 0x2a6c07f88b508ce 0xb540d380571546)))) (q (q (q (w 0xe1453a486390c6 0x206c2a3816d037e 0x242630d86170ac2 0x4940f3824f0fa1) (w 0x199c34481a104fa 0x143c2c1871b0c9a 0x186c30b81bf070a 0x15140d8858c92f7)) (q (w 0x1d1c334860d033e 0x1a24345864d0c86 0x5b4234831704fe 0x185c1cf84d709b2) (w 0x49448546438c36 0x9a430587d10e8e 0x11a42fb85ff0b5e 0x10fc26c84d50626))) (q (q (w 0x206c0df897b103e 0x1db448488190c86 0x1cc01080670f76 0x201400488210fc6) (w 0x2a8c0d3861b0c2e 0x3e407380cd00ae 0x190e54d886301d2 0x12ec54d84471341)) (q (w 0x190e43186430d17 0x218e26b831109a9 0x190e54d86430912 0xb64485c3f90c29) (w 0x7924bdc3990b0e 0x11724d0c69302b2 0x29d616c833107de 0x1a2c54b4aa98732))))) (q (q (q (q (w 0x190c52d8a9b116a 0x190e55189a91536 0x1a2e22c845711e9 0xd9c47a83ef1221) (w 0x40434584d709aa 0x1daa345ca9b0c86 0x15b247ac76d0976 0x17441087e31212)) (q (w 0x2a5e47a87870976 0x2aae3dc84bb0f75 0x2ab640d84bb1019 0xb3254bc191152d) (w 0x169c2e585f3126e 0x30c4de8a09148e 0x3a407381030012 0x2a8c1ec86430202))) (q (q (w 0xc4454d83ef05b2 0x2abe0d384d709aa 0x2a5c558c5c70c29 0x11741ec8aaf1556) (w 0xe6c1a78347148e 0x2aa40748aa305ae 0x1a2c26b84d50622 0x190c0808a9b01ce)) (q (w 0x4944aa4a97834e 0x207406187d103e6 0x12ec48b87e31032 0x255605a80cd0c36) (w 0x13541888a9714e9 0x190c08080e709ae 0x1e1a53ac68b1536 0xc4c26c4a978d16)))) (q (q (q (w 0xb64272850b062e 0x245c4aa8025004e 0x4040748103152e 0x121c24281a70c86) (w 0x20624aaca9b14ea 0x17448481a1024a 0x199c47a8aad037e 0x136432683a1073e)) (q (w 0x2a2c305843f0e8e 0x1f4450485a90b5e 0x20843f180c305b2 0x186c30b84bb122e) (w 0x1a2c07481031546 0x12242428469034e 0x2a6c53a8457090e 0x199e4aa86430202))) (q (q (w 0x1d1c32686891329 0x28242d485af0c16 0x243f088130186 0x186c30b89550cce) (w 0x3a407380cd1546 0x1224234868b0206 0x40454d8a7508ae 0x28242d6464d8c86)) (q (w 0x2406189bd0ccf 0x18340f989e68d13 0x30c2a387d111eb 0x245c41087e3103a) (w 0x33430d86170976 0x151c47a87ce8fa3 0x1f84409880f0186 0x2ab434487d10012)))))))) (q (q (q (q (q (q (q (w 0x115c3268aab0aca 0x1a2c53a84690912 0x40c06680e701d2 0x2a6c55186430202) (w 0x69e30d8617034e 0x1e3a321ca990f11 0x8b4158464d824a 0xbc16c46898c22)) (q (w 0x1a2e05480ca805f 0x1f4631186311005 0x132247ac30d05ed 0xb5c2554909927a) (w 0xe2c26644a98952 0x245e03881028957 0x462392c6ef0e49 0xf3420f4955829e))) (q (q (w 0x29d61fe85a493cf 0x2a5e2fb815d0bf5 0x22a0fec1fd0221 0x118254dc34d06aa) (w 0x16b2551c4670692 0x98c49b4aa98412 0x2ab6100824a9557 0x18ac41884391085)) (q (w 0xe6c26b4aaf8c62 0x187443585ea9567 0x1322435c5b10bd7 0x1b643aa486d90da) (w 0x2ade30e844d156b 0x2ae6258862308de 0xc7e18f83250d49 0xcc255dc439083d)))) (q (q (q (w 0x2af6230845d009a 0x175a55fc18f0231 0x157a2ebc2250b42 0x2a1436b455f86a6) (w 0x151c29e46d7889a 0xeec1d786a4950b 0x292621e8a489583 0x1b724d7c399135d)) (q (w 0x150c226870d0e46 0x5c018470d8646 0x108a00bc091011a 0x3640044ac385de) (w 0x2b1e2378450958b 0x2b2622788dd0991 0x1b7c2ca86ef0e61 0x1bb639286ec9597))) (q (q (w 0x10c2392c2090b4d 0xb4435387450daa 0x14441c4857c8863 0x2b3606f81008dab) (w 0x2b3e266896106bd 0x1322568c26f0231 0x1332366c6cd10be 0x1d6c368485f86fa)) (q (w 0x1d5430e475b8c3a 0x2b56240886c95a7 0x1d5256bc46f10d9 0x18743a4c7490e96) (w 0xb423aac6070e97 0x4c408c46af8d5e 0x2b6e3a3860895b3 0x1d463a88869098d))))) (q (q (q (q (w 0x1832368c6ef0da1 0x1d723a4c61d0e92 0x187414188698c96 0x1a16351868495bb) (w 0x1a8e30e82390eba 0x2b7e20e8027083d 0xb32570c2510599 0xbe420e4ae382ba)) (q (w 0x2b9e2128ae595be 0x134a574c43914d1 0x9409f4aeb8872 0x2bbe124824b15db) (w 0x924125811515d9 0x170a576c8a50bb6 0xd3c26945c3843e 0xfcc5344af186a6))) (q (q (w 0x221e443861c95e7 0x13ba57ac26b0231 0x24742084af78a1e 0x99c1244af98dd2) (w 0x2bf6054824a95f7 0x2bfe2e582030b4d 0x17da354c6a905a1 0xfcc2fb4b018a46)) (q (w 0x2c162f9824a9607 0x182a0a9c1530a61 0x24ac2634b078b5e 0x1ab635682d09613) (w 0x176a585c4dd0b49 0x2c362d285ad044a 0x23c616888f10cc5 0x1482587c7370b81)))) (q (q (q (w 0x51627784f5028a 0x1872588c43915c9 0x14ac08c47518ea2 0xeec1d7831e9627) (w 0x285650a82d08777 0x119a36fc6ef0dbd 0x21a430e4b1581da 0x2c5e28684ee90d3)) (q (w 0x2b923dac2b90f69 0x21a413e4b198866 0x2c6e24b861490d3 0x2c760ef81d90231) (w 0x2ad630e8ab5089d 0x2c7e26b83f709b1 0xd7a590c8fb0c29 0xb844284b2385c2))) (q (q (w 0x2c9e0538008964b 0x13c2594c2ef0839 0x1140814b2b8236 0x1872597c0ff165b) (w 0x29dc12748cd919a 0x2cce16d83629663 0x6a59ac2690bf5 0xafc50f401b82a2)) (q (w 0x287e1fe8a8a82a3 0x2182545c62f155d 0x12c456348618c4e 0x22a631388a8955f) (w 0x228a563c2b30585 0x18b425548a3856a 0x260616589808957 0x25ea59bc49909a9)))))) (q (q (q (q (q (w 0x18c4484497b89a2 0x2b3e25a8ace9213 0x2b2256bc4b115ad 0x18ac44e4ac98962) (w 0x18f631e8000913b 0x231fc63f0001 0x18e400046378c6e 0x18e632a81108003)) (q (w 0x612088c65b0221 0x1a9c16841858cca 0xfb636383ec85a3 0x187232ac75d0c39) (w 0x1d041f6461d8eb2 0x616391818487db 0x1bca329c6ef0ca5 0x1d0c327465b8e86))) (q (q (w 0x19463a186508c9f 0x195a31bc7450c6d 0x1d1416846578e8a 0x199639d86a885a3) (w 0x1b0a000c7190001 0x1b8c31e46a78dc6 0x1aa637186ac8c7b 0x19ea331c6950cc5)) (q (w 0x1a5431f467b8d2a 0x175e1f985d68c7f 0x260a34ac625158d 0xaec4ca46ad8596) (w 0x1b1e1cf897a8d87 0x2a42371c62315ad 0xd2426946ef845a 0x1c662e581188de7)))) (q (q (q (w 0x17da391c3231645 0x1b6435b473b8b12 0x1d0e068827c8e83 0x18223a2c241115d) (w 0x1d765698759925a 0x93a4bdc9e50c11 0x62408c49838042 0x145428b88f2932b)) (q (w 0x2b1e00f80ca9523 0x2b5e00280a914f5 0x2c8e00380ad1375 0x160259cc8650d2d) (w 0x77408c4b3b910e 0x2cfe1968462967b 0x29d25a0c92306c9 0xfcc2d64a7587e2))) (q (q (w 0x25942294b438b4e 0x2c6e5378b1a968b 0x11425a3c0e50011 0x3443068b4991d2) (w 0x17245804b4b88ee 0xb8c16e86a4969b 0x2d4609d8008969f 0x36c080804101ed)) (q (w 0x2d5636c8ad296a7 0xf5a585c3ad1615 0x2bc1eb4b578152 0x2d6e26e85ac96b3) (w 0x3dc050822b0165 0x127455940a181fe 0x2d76023817a8457 0x16a25afcb390591))))) (q (q (q (q (w 0x140774b61875a 0x79c1d68b5a96c7 0x2d960b488f296b7 0x1d22514c1e71451) (w 0x2f412547498a8e 0x30c0044b678416 0x2dae0f3887e96d3 0x104259dc5471675)) (q (w 0xbcc0044b6d875a 0x2dc60a6824896df 0x11725b9c3ad08c1 0x2bac1e68b75868e) (w 0xbcc2114b77890e 0x16544cd86b896f3 0x16c172836296f7 0x1be649686f896fb))) (q (q (w 0x182a474c8e9089d 0x2d420a4b7f8e8e 0x151c19186d69703 0x113436f86fe8daf) (w 0x2e0e19182e109de 0xb12568c26d15a1 0x6c45704b859672 0x344474860a970f)) (q (w 0x1d0c2c9844e9713 0x75408c45938c16 0x2e3605e89a89717 0x2e3e03380630011) (w 0x1c0a5c8c5af0b29 0x18fc38247038d52 0x195c380851c9727 0x14f44fe86ce8a3b)))) (q (q (q (w 0xc8c17084df081e 0x19c08147018772 0x2e2623b8b88972b 0x23ca5cbc29f0231) (w 0x160a2a8c5530aa2 0x9442f082cd0362 0xb340c481e48aa7 0x1cf42a985ec9733)) (q (w 0x154e39e85e70e36 0x15f25cdc8870af9 0x16245814b9d8a8e 0x2e7e2e88a709607) (w 0x107a5d0c5d10c29 0x3442c94ba3875a 0x191c2c1459388ee 0x2bc56b4ba58592))) (q (q (w 0x2b2e565844c95af 0x108a5d3c2db0845 0x28541e04ba98046 0x2ade1918ab68783) (w 0x1d425d5c8c9098d 0x128c16c4bad8702 0xb5c2224baf8942 0x1c5e32087169763)) (q (w 0x27ac485c3f71215 0x2ed62a386069767 0x2ede16d83ad0839 0x108420e80a907b5) (w 0x104c00683649773 0x170c2f64bbb85c6 0x17341e385a48b87 0x170e2e185e6977b))))))) (q (q (q (q (q (q (w 0xd7a2e7c5cf0b4d 0x18fa5dfc33f0676 0xd8c1af803b001a 0x104c04c83c28c7f) (w 0x18fc3624bc1881e 0x103c20980990786 0xf0e10181188133 0x2f0e30a83f313d5)) (q (w 0xefa5e2c0a90011 0x2f1e2cb8595013e 0x11125bcc0c916f1 0x108c1fc8bc9861a) (w 0x14f25e5c0c10b52 0x1c1219dc3450676 0xbb420e43458c82 0x2ed62d88bb4979b))) (q (q (w 0x4625e7c13b049d 0xa6c0bd4bd1844a 0x18442d44bd38516 0x2be657c84c897ab) (w 0xa2a5ebc2f30841 0xb4c5d849df93be 0x2f660f382389763 0xf625edc6970591)) (q (w 0x92a5eec463015a 0x26bc26b4bdf8156 0x16a4066891897c3 0x2ce4463491988c2) (w 0x2f962a2858c97c7 0x182a5f3c2e1081d 0x2bc5914be98bc6 0x97c0e182c29647)))) (q (q (q (w 0x182c2de85bb0aa2 0x10cc26a4beb8c1a 0xc2c5dc4bed97c2 0xcc42314bef85aa) (w 0xf6400380ad17e3 0x89c4aa4bf3957a 0x2fd6104824892ab 0x118407f83ad1701)) (q (w 0x124c24782d89703 0x124e0f082cc891f 0x10825fbc0c517ad 0x19244494bf9818a) (w 0x2fee381851e8c93 0x4021fac3f50141 0x155c30a4bfd80ae 0xeb418e869c97ff))) (q (q (w 0x85234ec46108c6 0x3006127824d0442 0x17ea601c0c30276 0x15c5994c05884a) (w 0xb62599c1050842 0x2f5a603c43b086a 0xff452c4c098192 0xfdc1a688529817)) (q (w 0xb542948a5890a7 0x2f765ee845c981b 0x940a782430279 0x17e209ec4210a16) (w 0x2962607c5d304ca 0x1652608c2d50626 0x93a609c7571336 0x14342794c15840e))))) (q (q (q (q (w 0x306613285fa982f 0x2260dc22d0bb1 0x9ac2ff4c1d808a 0x17fa610c527183f) (w 0x4542ec4c2382aa 0x7fc08c4c258a62 0x30a601388f4984f 0x1d6c5f3c3b917cd)) (q (w 0x2c1658285a68eb7 0x46260cc5cb1831 0xf4c2d64c2b952e 0x156c0ec858c985b) (w 0xd4c1a5845c83b3 0x30be2488ab08ab7 0x30c61e6855b180d 0x2e72619c34d05b1))) (q (q (w 0x8142d44b9d8702 0x30c46174c358b96 0x155c5584c2f980e 0xf2c4938c3185b2) (w 0x16945ac85a6986f 0x30e61048aee96b3 0x14c261dc06d0201 0x17542fd4c3d82b2)) (q (w 0x71c32b86728bab 0xb542e88a68838f 0x14ac291813e8ce7 0x166c10d85c4987f) (w 0x2e7c16c4c418b2a 0x249c5d082d8973f 0xe2c08484ca9743 0x16bc12885fc9887)))) (q (q (q (w 0x311e3768580988b 0x2ee2247c48f08c5 0xba2175c2d505d6 0x13c416880150d62) (w 0xba615288d6802b 0x1902358c2d5094d 0x13c2624c1c10386 0x19d2625c5170242)) (q (w 0x1aa45874c4d8432 0x313e1a48a3c961f 0x11425b6c0b516d9 0x107a628c8930dbe) (w 0x1692629c3d10182 0x107a62ac3c70b92 0xf841e04c5787a2 0x316602681008783))) (q (q (w 0xa2a62dc2231329 0x19dc0fc4c5d841a 0x317e35487368cef 0x150a630c42b0999) (w 0xfbc1ed4c6382e2 0x10840548b2898cb 0x2945614c6785de 0x1b443984ac3815a)) (q (w 0xb5c2ab89ea98d3 0x18541a78a6e98d7 0x17b42bd82c898db 0x232442e8697099a) (w 0x31be449875710ca 0xe2c25586ed0b05 0x31ce1dc841098e3 0x160a63ac3b9081d)))))) (q (q (q (q (q (w 0x2f407f4c778a1e 0x31ee46f827e98f3 0x1aba63ec1e70491 0x17ea0fcc1f90cf6) (w 0xff416c4c7f8ba6 0x135c21f88fa9903 0x1af43874c8389b2 0x321e0eb8b3c990b)) (q (w 0x2af2644c64b04fd 0xe345244c8b87de 0x323e13785fe991b 0x306e2fd83fd1835) (w 0x1762648c28d0231 0x32562fc8c9387f2 0x311e1c58c470955 0x40a64bc1db1715))) (q (q (w 0x16ec2a84c9980da 0x18645da4c9b8b7a 0x113a5dac6e7125a 0xa3c5684c9d81a2) (w 0x328649785e8993f 0x1082651c0251789 0xfa410e4ca585e2 0x3c40a381810686)) (q (w 0xdb423340f181e6 0x131a079c3cf0846 0x146c2a8418192c6 0x191c51a421d8a32) (w 0xdb6009863c8687 0x1aba1f4c09b0ce9 0x97416246478a22 0x6cc0db863892c7)))) (q (q (q (w 0x127424c82d8994f 0x32ae1a085549953 0x32b60d981b70221 0xa2a657c0e908cd) (w 0xfbc2d24cb18446 0xa8c08c4cb387f2 0xf5a65bc29f196b 0x27c33a4cb987de)) (q (w 0x28e61fb8a388ceb 0xbea65dc0dd0201 0x2d5a65ec30d004e 0xe0c5674b5787de) (w 0xb845a08be6959f 0xee45a28be69683 0x114c4b2840e968b 0x170e62f85c292cb))) (q (q (w 0x5a65fc39709ad 0x3306048815f0636 0x330e10285cb0b4d 0x1082303c5df0c0d) (w 0x2a12662c1030046 0xa3c6484b0b9616 0x3dc0c680529923 0x331e06886c280a7)) (q (w 0x13c2664c92708c1 0x133c5114ccb8df6 0x302c2fb44cf8716 0x29646128a689817) (w 0x102e2058594984b 0x328e20e8ca30841 0x223651a816d1119 0xea2666ca85106d))))) (q (q (q (q (w 0x88c1584ccf868e 0x9141454cd18312 0x3356632842099a7 0x119c23183f11865) (w 0x335e2a786089867 0x26ce08189b30201 0x28ba4aec0bf12b9 0xf342d643cf879e)) (q (w 0x169411285ac99b3 0x83c2d64cdb879a 0x277a66ec3cd19b6 0xd0c4634cdf82f2) (w 0x274c13f4343838a 0x338e08388c699c3 0x1082672c8591061 0x339e1788a4507de))) (q (q (w 0x84a674c16d0fcd 0x3fa675c28b051a 0x39c0804ced817e 0x33c617682d899df) (w 0x2774394895d1351 0x26cc3c684b50f0e 0x1ca64ee872912ba 0x4fc08a814f146d)) (q (w 0x47c4df49b39802 0xa142d3411f824e 0x26fe0df8766824f 0x16624eec4250bed) (w 0x19c40cd4a379392 0x33d60f9823699e7 0x27fa43ec87d0335 0x158c3c849ff89be)))) (q (q (q (w 0xc5c187842099ef 0x107c0118a2c99f3 0x846004a2d8846 0x6ec1634cfb9366) (w 0x33fe1ec846699fb 0x340607180a90209 0x340e06f849508c5 0x341600180070195)) (q (w 0x2c541ec83f108c5 0x341e4e58104962b 0x31f2200c1f30801 0x192c0cd827b0236) (w 0x30c5934d098ce2 0xf62685c24d0492 0x4944174d0d87e2 0x344608982ae9a1f))) (q (q (w 0x924061813f022a 0x7a413d4d138496 0x12644884d158572 0x313c26b4d1789b2) (w 0x346664684d6989f 0x182268dc72909aa 0xc3417d4d1d8a8e 0x348626f85969a3f)) (q (w 0x118a691c5c70e49 0xb841b14d25850a 0x34a61c285829a4f 0x1e32336c66d0345) (w 0x1edc3e64d2b8872 0x49449047b38f66 0x248668787d48f6f 0x1dfa687c2bd0f01))))))))) (q (q (q (q (q (q (q (q (w 0x37407f4a139426 0x34be23787969a5b 0x5542fc4d318f16 0x34d61c5875e9a67) (w 0xd8269bc6210af9 0x284432a4d398702 0x13cc0cc88649423 0xb8435a885506c6)) (q (w 0x34ee0c3817c8333 0x40a69ec0e90515 0xaf43da4d3f80e6 0x1d063a083608f6b) (w 0xf6a6a0c28f0231 0x288a6a1c45707e2 0x186c30c83231692 0x35160b981189693))) (q (q (w 0x351e2d38b431149 0x1f7a6a4c06f13e5 0xb843fa4895912a 0xee45c44d4b8ff6) (w 0x353643b86dc9713 0x18526a7c3f107ad 0x2ac1274d51831e 0x5540a781ae9aa7)) (q (w 0xe0c1c5880c9aab 0x11bc23887b09aaf 0x356e4a387e69ab3 0x3ba6aecb791459) (w 0xaec3c14d5f879a 0x98c08c4d618efe 0x4e42b582f89ac7 0x107c18680ab049e)))) (q (q (q (w 0x31c00480ad0846 0x35942848a7a9acb 0x2b421180ab049e 0x1dfa6b2c0c70012) (w 0x226444a4d678576 0x31c5968d64912b 0x2bc0d6824e9133 0x1dc0638569145a)) (q (w 0x228403780091142 0x358244ccd611132 0x31c44c810300e6 0x107c2f985a49133) (w 0x1f9c238879c965b 0xae615c87809ac3 0xd826b2c7831132 0x1bd42704d698d6a))) (q (q (w 0xc8c1af46f58c82 0x35b606c8cec9ad7 0x4046aa804b02f9 0x35c61e88a2e9adf) (w 0x33b26b9c9b91ac9 0x35246b94ced81c2 0x35d66b28d7399da 0x35de06280730209)) (q (w 0x26e26bcc137049d 0x1e124dccced1a92 0x35f63bf8d7b856e 0x35721a5c34b1481) (w 0x2403a802319aa 0x4626bfc0e501d2 0x8c0824d8184da 0x99c6b14d83818a))))) (q (q (q (q (w 0x361e687877e9b0b 0x35643d284811059 0x36262cc87929ab3 0x1dda50bca17101d) (w 0x361a6c5c77b0b62 0x3fc0108285049e 0x35946ba80c50206 0x363e109828a9b1b)) (q (w 0x13546c8ca310959 0x3fc0638d869b27 0x3656676800901ca 0x36526cbccb31619) (w 0x35966b28d751b1a 0x1f5a366c6cd18e5 0xd4402a4d7589be 0x19c6c6c087011e))) (q (q (w 0xa1e14381ae9b2b 0x24da44dc89b0f29 0x941438d99851a 0x1cc08081030f0a) (w 0xa1e3c082b51b0e 0xa2a6cdc0e50201 0x3fa6cec0e10356 0x240708d9d164e)) (q (w 0x361e1438d8700de 0x226cec0e10201 0x36746c382871b36 0x109426c42879b0e) (w 0xdd449287229b0f 0x1fe426a84d7084a 0xb8430d846908e2 0x2d862d78b60924b)))) (q (q (q (w 0x27ee00389fb1339 0x366e16982d50959 0x218a4c9cd591325 0x9bc1664d9d9b36) (w 0x11a421284d49b3f 0x1a603481ae9b43 0x2a7a097c1cf025e 0xc5c0a9439b8736)) (q (w 0x36962fc85fb1b47 0xfe416a81530bfd 0xea20a9cda50bb2 0xe042654da785ae) (w 0x36ae287857e9b53 0xd7a6d6c1df0231 0x14ca6d7c40f1246 0x134a299c58d0ac2))) (q (q (w 0xc8c2284db1935e 0x36d61d182d89b67 0xbe2205c40b09dd 0x2ee61ed8bb9000a) (w 0x2e6e31085471735 0x14d26dbcc071971 0x14d62fa815d062e 0x19e4095810f03f5)) (q (w 0x3c04d863d0cc2 0x66c0cf827b04fe 0xb0c34b873f10e2 0xdc13f410f82da) (w 0x1a5c39f8871033e 0x43e0b682c3021e 0x682330c16d0a7d 0x149416c467991aa)))))) (q (q (q (q (q (w 0x20dc314884a9b73 0x23943fc497192e2 0x21dc30e47d18fa2 0x344628487789be) (w 0x26443df48e58576 0xb3412181ae8f7f 0x74c0e883aa9323 0x272c2b5804b1322)) (q (w 0x28c426c81030202 0x15941d54c51884a 0x1364628807700d6 0x314615c84251462) (w 0x17fa0bac1751321 0x1ab4166499184d2 0x30c09b802a9b77 0xa946ce402b80e6))) (q (q (w 0x31e408c80d901c6 0x40c0e481749b7b 0x36f4004806f0232 0xc546dd82630056) (w 0x109426c8c510616 0x8b44ca41758572 0x314613485fb059a 0x1e546ddc42b0f19)) (q (w 0x36f444c87889b7b 0x9dc212817518a2 0x99c16641758572 0x5d4628c1cd1133) (w 0x354c63c41758572 0xc4c6404d53817a 0x320626c8a3109aa 0x5d615981750f09)))) (q (q (q (w 0x8942d080af0429 0x1ff423b8b489b7f 0x15943fb8803121e 0x41407385c7019a) (w 0x9dc6a48009042a 0x2d2611282b30576 0x370616a82d70755 0x29666058a5909a6)) (q (w 0x1e12605c3ad0b59 0x36f43c44dc38566 0x371611282489b7b 0x18226e3c0ad083d) (w 0xcb422f48c5918a 0xc3c5724dc9890e 0x1be42784dcb883a 0x373627185ac8df3))) (q (q (w 0x93412480a70429 0x37461ba84d29b9f 0x5d615d81750efd 0xee46398c690b35) (w 0x37564a388a09ba7 0xc3e20e830f0bfd 0x375e21285ff1b79 0xc8c26f8d4d08a5)) (q (w 0x251c0824d4d8c36 0x11a423089929bb3 0x377616e8bfa9bb7 0x24426efc48b1169) (w 0x13626f0c4d70866 0xe6c0f24de39482 0x69c3944de5935e 0x2d5e20b8b56834f))))) (q (q (q (q (w 0x1e026a1c0ad1a85 0x36ec3c44de7856a 0x37a631288c69b77 0x28d20ecc39d03b1) (w 0x187c3a74a358c42 0x37ae3108a228e9f 0x35e26f6c4b718e5 0x12e43914d798192)) (q (w 0x2fbe1888bee8e47 0x258a5f3c4b917cd 0x18b46d449638c3e 0xc3e21d830e9b53) (w 0x2e72601c0051805 0x12e43ad4b9d8c5a 0x33f615b8cfc8eb7 0x35721a1c62f0685))) (q (q (w 0x38c4fd4d5d803e 0x37761708ddc93f7 0x29f243dc62710f5 0x187c4354a7d8006) (w 0x1c3625c870c90d7 0x2eb25ddc4bb1775 0x18944d14bad8c5a 0x2d1625c8b449347)) (q (w 0x311a4b2c4b712c9 0xadc4334c478c5a 0x2f8e1598be290cf 0x133a6f7c2b31421) (w 0x12ec6d744cf8c5a 0x2e0e25d8b829b5f 0x1d722a9c6270aa5 0xaec684475d8c3e)))) (q (q (q (w 0x1b5631686d49a13 0xbaa63ac4b718e9 0x12d469c42eb8876 0x36a625a8da89a73) (w 0x337a67ec62519f9 0x12d45d64cdf800e 0x2ade25c8ab6975b 0x2f8a5a0c4bb1681)) (q (w 0x18946f74df18c4a 0x1c0625d87009bdf 0x662446c6211119 0x1741b141998976) (w 0x37ce25982e10706 0x37d602684590665 0x2ea2513cb43144d 0x4dc6004ba9803e))) (q (q (w 0x34ee69d81ae9bef 0x186c02d82e306c5 0x37ee23484609bf3 0x2d8a6fec4df09e1) (w 0xe0c3bd4b638006 0xe0c3d04dff9026 0x292459a4e018ec2 0x38161918b4a9c07)) (q (w 0x2252556c0bd1559 0xc8c5a04e078aca 0x1dc3f9899d0fee 0x92a5a0c10500ae) (w 0x15946b34e098446 0x383605582149c17 0xb34707c2a31b09 0x854002813e9c23))))))) (q (q (q (q (q (q (w 0x204c170883e9c27 0x385e17c84209c2b 0x2bd270cc01f0499 0x36463c4af584ca) (w 0x387609c8da49c37 0x387e05e820b049d 0x41412582251c19 0x388613482cc9c1b)) (q (w 0x6b40814e238572 0x2ac5a087fe9c4b 0x389e70e824c9683 0x1ffc3fb83b91a99) (w 0x4142d380cd122a 0x46c0d68137047e 0x1fd417089bd0572 0x22542b487fb1aca))) (q (q (w 0xacc15d890f04ee 0x82c0578b409a9b 0xa025a0cd4900de 0xeb420786d30c96) (w 0x2ac0b182150b4a 0x2d0408281af019a 0x1fd412782e103ce 0x389c6b282651a9a)) (q (w 0x382c15c81750c36 0x1fec4de82bb121e 0x388c13b88950ad2 0x2d0408142818566) (w 0x5d41278d650fea 0x22542b487fb0572 0x2d061598e2304ee 0x245a480db0f3d)))) (q (q (q (w 0x225415c81370156 0x1ffa5a4c2b304ee 0xb845a289651816 0xc8c5a48d650fea) (w 0x41406689150fee 0xa045a081ad026e 0xaec48782b902ea 0x22542b487fb137a)) (q (w 0xa061598e2304ee 0x1fdc191892508a1 0x33406d80e70f3e 0x1b6408080b50c36) (w 0x2417084130d96 0x31c05e87f51a92 0x1fec14080b50186 0x388c44a890f0ad2))) (q (q (w 0x5d415d82770c36 0x4620bac2b90566 0x30c004806f14ba 0x2a046a982671802) (w 0x370c15c8277059a 0x40c59789f28503 0x9044bb8d468567 0x2a046a982670566)) (q (w 0x5d415c8281059a 0x2bda0bac9bd1b86 0x143c42542818a6e 0x2f7c63c42b3907e) (w 0x36c0804537817a 0x25961668dc2924b 0x27ce07f8c1d0205 0x5d44b282431c49))))) (q (q (q (q (w 0x28f426c41758572 0x1dba4b2ca4709ae 0xeac2694a5d88e2 0x2d0616a82d707e2) (w 0x5d615d81750efd 0x169a15dc3450a3d 0x10c044451f8a0a 0x10c53e4b45951a)) (q (w 0x342c09b80089693 0x307611685f89817 0x35363b883851011 0x211a705c06b0205) (w 0x2f7a711c83b0a1e 0x1bc6774bdf817a 0x38a62a38c469c4b 0x205a715c56b1021))) (q (q (w 0x38b641988231bda 0x114a717c1a50491 0x16c44104e318646 0x1ab40ba4e33903a) (w 0x5d66e182b91ace 0xc215cc3230a85 0x5d43c1431b8636 0x359e1048d468d5b)) (q (w 0x370e513813309c5 0x290271ac20917ea 0x1be43044e37893a 0x1be630c854709be) (w 0x38e661c814d17e9 0xb3471dc28f1b09 0x38fe1f985d89c7b 0x39063bb8385101d)))) (q (q (q (w 0x390e42285b11081 0x39163d784771055 0x1692723c50f0bd1 0xf3456f4e49879a) (w 0x186c30c8c429c97 0xa3c14689f09887 0x4c41234e4d859a 0x2c1e58385fa848f)) (q (w 0x27366f589cd1469 0x393e1458299184d 0x8245fa80250495 0x4c4613824a9ca3) (w 0x1bb451a4e53804a 0x1aba376c38b0996 0xc3451e4e559892 0x386251ec41f0846))) (q (q (w 0xc442ff4e198042 0x31a42cc4e578626 0x8240ff85d898d3 0x11dc474874e8bb3) (w 0x22474c3b90c36 0xe144e64e599c32 0x16c428786f89cb7 0x3976060824a8df3)) (q (w 0x1d3a6fdc3ad1bf5 0x182a72fc61f0e96 0x1d1c5b0c44f16c2 0x398644988650dbe) (w 0x14ac64acc951321 0x26617080989cc7 0x17fa5bfc86516fd 0x17e2732c5f91926)))))) (q (q (q (q (q (w 0x7cc11c4e6784de 0x231646285969cd3 0x36062fc8e671b01 0xd92733c22d0e49) (w 0x28ca735c8930d7a 0x1e0a736c04b009e 0x2932737c175050e 0x1e142878547037a)) (q (w 0x158c0d38791149b 0x159c2b5878f0efe 0x39c630f846914fe 0x69c3c88a4d0efd) (w 0x1e3c30f85630ad6 0x1e2425d878708d2 0x39ce26c8728949b 0x39cc5248a4d0f29))) (q (q (w 0x12243cb84870ace 0x121c6f14a4d8e52 0x1362526ca4d0e52 0x29343218e758872) (w 0x9c42fd4e778e52 0x39dc73887949cf3 0x10dc47b4e71949a 0x1e5c47d87290c86)) (q (w 0x29363948a4d1ce2 0x214c1f883690c85 0x1ca4526891111f2 0x1e24520841c949b) (w 0x41c4ea89a29ce3 0x69c3ca87850b62 0x3fc0638a590f02 0x186c2348e7108ae)))) (q (q (q (w 0x12243cb848b0efa 0xe6c3af839f0626 0xb6418588ff0f26 0x1ca42438a41090a) (w 0x1e1c25d878914fe 0x121c5208e73149a 0x12ec3c4872914fe 0x1dfa4d1ca4d0f0e)) (q (w 0x2c8c2d44a4d937a 0x93c4aa824a94b3 0x202c09287ce9ce3 0x198439685969ce7) (w 0x39de0f9872d89be 0x1cae2cb872b0335 0x17e273dc671112d 0x1c0c2904e7d8b8e))) (q (q (w 0x202419188229cff 0x5d415e87ca9d03 0x3a160ee8d9e9d07 0x281c11b4e8785d2) (w 0xaf426f81250cc2 0xf943814a0783e6 0xc0c0a48521067a 0x13d42a1859b0b2e)) (q (w 0x5b4503819b09e2 0x27f443a890509be 0x8dc33f89c90d06 0x19fe15e812503e6) (w 0x1dfa341ca5515bd 0x5b43e547038aca 0x426084875e940f 0x33d252ac62910dd))))) (q (q (q (q (w 0x23541b04cf582ea 0x33cc32a48d5833e 0x1f6c092883c99e7 0x39ee73d86549d13) (w 0xf345518a3d08c1 0xc2c18888fe9d17 0x5d4310861c9d1b 0x21a60ba88689d1f)) (q (w 0x228c27885af1451 0x217432286fb0bd2 0x3a461fc88a49453 0xb1a749c01f01fd) (w 0x7c411e4e95837a 0x3a6613482489d2f 0x25d274dc527191d 0x1ce274ec7d10ba6))) (q (q (w 0x86c0fd85c10cf6 0x19ee2d78c0483f7 0x2886510884f0ff9 0x210a0f1c15503c5) (w 0x1982602c62f0c56 0x9645af4e9f8a8e 0x3a8610485a896bf 0x2942751c9bd02f5)) (q (w 0xe1459d4a51822e 0x31ec2284ea58c42 0x21e643c85e898f7 0x1ce2753c4790d51) (w 0x73c08c4ea99892 0x11e435741cf8396 0x3aa42e04eab88fa 0x10bc42f4ea9843e)))) (q (q (q (w 0x3a9e23e8ea690bf 0x1bd2756c58f1b9d 0x1aba757c5b10b7a 0x52c15d4eb18a32) (w 0x67c007812a9d67 0x181c2634eb58336 0x96c12a86408c0f 0x3ade6de85ea84ab)) (q (w 0x17862bf85e10c11 0x3ae6287812509e1 0x16b275dc06b0201 0x14fa57ec20b15fa) (w 0x11bc2654ebd93fa 0x1d1c5f4886c9d7f 0x217c3208eab10ca 0x21943728963058a))) (q (q (w 0x3b0606d8a8c97d3 0x2fa6432869717d1 0x3762761cdbd10d9 0x148c2fc4dd98352) (w 0x151c75e8e8e9d8b 0x322664486549d8f 0x1362764ca9109e1 0xfbc2214ecb872e)) (q (w 0x3b3e0e28d289d9b 0x3b462d68b4307ad 0x1e8c24083830c91 0x2d408d823c9da7) (w 0x183429c84509dab 0x3b6605280ca9daf 0x2d8649686d916c1 0x17ea76dcea70221)))))))) (q (q (q (q (q (q (q (w 0x3afa76ec5cb04da 0x192275fc6210716 0x1ca440b838b0902 0xe6c26c4edf8c42) (w 0x3b8e03980ca9dc3 0x2922772c17510c9 0x11c464e4ee78aae 0x3bae1f285c49dd3)) (q (w 0x3bb65f0843d09a9 0x280a75bc7291d6d 0x34140774a0382ea 0x11c43244eef814a) (w 0xc0c2904ef182ea 0x1632779c4f109ea 0x121c5244cc19982 0x48c08e8a869deb))) (q (q (w 0x2842091c16502d6 0x26aa508c17502da 0x29244684997932e 0x3be652484d89def) (w 0x135c26c849d1491 0x165c775859a9df7 0x3bf60b2819a9dd7 0x135a77fc0af041d)) (q (w 0x23ec26a4f01874a 0x3c16272850a9e07 0x32b2783c2a1041d 0x14344ee4f099d4e) (w 0x36d61ce8db493bb 0x2bba785c16d04f5 0x272a786c1190406 0x3c3e07f810100c6)))) (q (q (q (w 0x9fc13d809b1899 0x137c7634c4d82ea 0x3c4626f859a9d8f 0x24e473e83171879) (w 0x14c418b85fa987b 0x173a789cc0f0ba6 0x1c5c2aa4f158406 0x3c5e39c8eea8e2f)) (q (w 0x3ec0668a4f0505 0x225c0cd80570236 0x19c4325816d02ea 0x2b4c384854281f7) (w 0x89c1244a4f89be 0x6f46f84f198446 0x28161918a049e37 0x23ea78ec12d1b9d))) (q (q (w 0x338444b4f1f8742 0x74c5774ce182da 0x20aa790c2690a46 0x2042791c84b08de) (w 0x1324265842b0706 0xa2c0c382b09e4b 0x3ca616d83729e4f 0x278a795c38b1089)) (q (w 0x10ac3bc4f2d85c2 0x3182792cf250992 0x3182797c7af1c02 0x3cbc240884b1bfe) (w 0xe043ba4c619e4a 0x310a6abcd570ed6 0x20c2621c481176a 0xe0c4034f258c42))))) (q (q (q (q (w 0x19241c187869e5f 0xfdc18b84409e63 0x1e02799c5fb0bf2 0x27543c24f3593aa) (w 0x3cde0de885a93ab 0x30aa79cc5c716b1 0x221c2c14c2b8b8e 0x49417088769e77)) (q (w 0x6ec02e88669e7b 0x1fcc02e876890cf 0x1f145f387c09e7f 0x2aba7a0c7bd0f72) (w 0x11bc3b74f438646 0x232c4474f458ef6 0x11ec357488f9b52 0x18c43fa48cb88fe))) (q (q (w 0x2743194f47902e 0x17c1ad8451089a 0x19e4693435b80c2 0x79c4344679824a) (w 0x201c06887a09e93 0x3d360998dce9e97 0x9327a7c2ff1781 0x684164811b04a2)) (q (w 0x3d4e29185fe9ea3 0x192436c833908a1 0x2bba7aac46d15a6 0xa5c08c4c27984e) (w 0x3d662e885fa9eaf 0x2c3a7adc00305f1 0x6f45af4b0f860e 0x8742c14f5d8c56)))) (q (q (q (w 0x3d863178f369ebf 0x21a22ecc5d90bf5 0x2d43514f6383e6 0x2d442714f6583ce) (w 0x96421585ec96a3 0xb8427a4f678c62 0x2c5e58b85fe9ed3 0x3da7b5c5471019)) (q (w 0x42c3d04f6d90a6 0x7cc1dc859a9edf 0x18c4085885a9ee3 0x34c06a863c9ee7) (w 0x3562e585f881a7 0x1a92232c3ad08c9 0x11c43cf4f758762 0x3de60928dfc9eef))) (q (q (w 0x3b4e3b68ed31041 0x1d9a7bdc42b0bd5 0x1fba7bec7e91be6 0x391e3f487eb1c8e) (w 0x169a7bfc16d0fdd 0x331c4154f81845a 0x21127c1c7ef0f5e 0x1faa7c2c62d0c46)) (q (w 0x3b4c4024f8782da 0x353402e888c9da7 0x7927c4c8090ee2 0x1faa0f2c115022e) (w 0x6fc3b549bf937e 0x137c3304f8b901a 0x3e3e1c5886e9f1b 0x1e1c7c8c3830ebd)))))) (q (q (q (q (q (w 0x1d7a7cac4cb1f27 0xa4c3c14f9780ba 0x426084877c9f33 0x1e5c7cdc4810ef9) (w 0x3e7e24087ae9f3b 0x3e863d084811025 0x1334264846f1bfd 0x211424087aa9f47)) (q (w 0x34be6978f949f4b 0x367a7cfcf9f1095 0x2fd464a4fa783b6 0x99c08a814d02b2) (w 0x3eae1c087909f53 0x3ebe2658fad8f0e 0x210a467c267119d 0x1dba267c779099e))) (q (q (w 0x1d427d8c80700ba 0x12f46de8d571a62 0x3ed65d687909f67 0x3c646e74fb78f0e) (w 0x209c5da88289f73 0x18325dac82b105a 0x182a7ddc8131ed6 0x3ef6410881f1c66)) (q (w 0x3efe5258aff0231 0x21743aa85730bcd 0x6fc71445738eae 0x180c2378f45104e) (w 0x3f066598b589c53 0x24e4659852f0881 0xfac2e1452f9cfa 0x30e45258d668b87)))) (q (q (q (w 0xa45174fc38ac2 0x108a7e2c24d0846 0xfe457245098a12 0x21ba452c8a505aa) (w 0xc19a4fc78702 0x12a41268357027e 0x63c20b8db70b12 0x2cd42fc82a3031a)) (q (w 0x15847df8aef1b7e 0x264219ac3d104d2 0x92c74c8b5709fe 0x13fc126435784d2) (w 0x36fc59a85f9082e 0x9a419a856d06ae 0xd5e697878a866b 0x3caa2c4c3f90b55))) (q (q (w 0x13342648f451c52 0x4546e18afa9323 0x36de28284e29a5f 0x92c48f82691ace) (w 0x158c5174dc38412 0x211443588409c53 0x203c43588129e57 0x3f260b687f09f7f)) (q (w 0x20f44eb8ec71085 0x3b1e3f7884b108e 0x2b5c60080291365 0x3d3608a8f4c9f97) (w 0x1dec3b385471f19 0x309a7e6c7750eee 0x2042613c269051e 0x3cac4214fbf9f7e))))) (q (q (q (q (w 0x1dd46c588609f9f 0x398a7e8c77910e6 0x3f3a731c267022a 0x35a27e9cfbf0702) (w 0x10827eac6e50706 0x21944d64fd785de 0x39f429382e8935b 0x140c5de84449fb3)) (q (w 0xc3620f8423061a 0x3f6e40384710f41 0x171c49c8b570b49 0x107c5e484229fbb) (w 0x3f7e28789ac9793 0x131a7f0cd610fc9 0x15ce44988c90ae6 0x1cf41c383890b85))) (q (q (w 0x219452a886d10f6 0x66437245c38a1e 0x23d20ccc381099a 0x142c7f1c0270832) (w 0x3a642fc859f0ace 0x4cc74d8527049a 0x16c423785729fcb 0x1e543c887930f16)) (q (w 0x151c4534fe78f2e 0x146c753868704c2 0x1cf43a385e70a32 0x16c443588650ae6) (w 0x1e5c3c887930f2a 0x15ce7af858084c3 0x1a1e0df88871a51 0x27ba443c1531b9d)))) (q (q (q (w 0x143c79d49ef8a1e 0x2bbc7098dce9e77 0x3d7e50887669c27 0x1fa2786c1911e19) (w 0x28443f74fe99422 0x21047218d209fd7 0x20ec2d88d1c9fdb 0x28d268ec839107e)) (q (w 0x6fc6384fef8716 0x1a7626f869c9fe3 0x3fce5fa81331921 0x1e427fac5470ea9) (w 0x14145134ff78ac2 0x3fe61048bf5051a 0x21943728c611da5 0x3f441c58fa49ff7))) (q (q (w 0x219439e886d10de 0x1e8c76f88209fa3 0x3f44215876d1036 0x2cf276fc5dd097a) (w 0x3f4614f82cd0546 0x31c7e283cd0669 0x1af46f98fa0866b 0x3fa47af8ed31e62)) (q (w 0x12f42b183351126 0x3f4468981e70212 0x341a19ac5610322 0x4fc0018e1901de) (w 0x31c7e2824d079a 0x158c7fd8d0796ce 0x3f440848191066a 0x80c68886ad0ac2))))))) (q (q (q (q (q (q (w 0x6442b08fd11a26 0xb340ee8e12866b 0x12047004d11853e 0x21b44378ed39bfe) (w 0x4247ce8f949e63 0x158c7cec8650dca 0xcd40c88d110d5a 0x22343c843358ac2)) (q (w 0x355c0d887830f2e 0x36c08080570ace 0x2e6409982cd1a16 0x34463568191066a) (w 0x64419a8fe51731 0x1d841c587aa9fa3 0x3ff66f588269fcb 0x36f406388ad0499))) (q (q (w 0x159c79888ad884a 0x344408484bd1fa2 0x6fc24086ec9e63 0x1fc43b3879d0fd6) (w 0x42479886ed82ea 0x24ca688c3351a22 0x15b4685893381b6 0x34441668b99029a)) (q (w 0x1f82798c191066a 0x3f927bec7e31efa 0x21127e8c86f15aa 0x3e3e7e8877b1f1e) (w 0x19225bfc4bf16fd 0x17ec2d78b7f1f36 0x4247c784250f2e 0x3e3a5bfcf31066a)))) (q (q (q (w 0x3e6e08484bd1b7a 0x3f2442281bf19e5 0x237c3a14fff8ef6 0xeb41e6878b1dd2) (w 0x3f44212877d083e 0x93408d8fff0f06 0xcd45bf8f9b018e 0x3cc468981e70212)) (q (w 0x4243768d110322 0x373a376c3351e62 0xb345cc8b7f829a 0x1bb419a8191053e) (w 0x221c1118d129a23 0x3ffe60e8c949e63 0x40063b08ff10f55 0x2b543bd8ff11089))) (q (q (w 0x34d42655001a002 0x1204305874d1192 0x16bc3cb87910efa 0x143480084250bf6) (w 0x344435681091ffe 0x3f4269ac6ed066a 0xe2c52a4fd18212 0x3f443bd884b108a)) (q (w 0x12f469a88ad0212 0x22b619a8d110d5a 0x263c4fe89ef1f99 0x3b1c30e878f0f22) (w 0x344435688ad1e62 0xcd60c883350dda 0x3fc08180db1cb1 0x9866de82608ddb))))) (q (q (q (q (w 0x3b045b38b690dd9 0x12f44c98bac8ddb 0x8b428f8d12915b 0x75415782031e32) (w 0xcd43768191059a 0x34460318cee8ddb 0x34d6004813b1a15 0x1e1a798c0c31729)) (q (w 0x12f46de8791115a 0x3b0400448ad8d5a 0x3f467988e1b1f9b 0x13fc2fc5001866a) (w 0x88c78c822d1a26 0x13fe16681d5055e 0x1f92130c4bd04c1 0x1fbc3f1879d11d2))) (q (q (w 0x9840ba87f10fda 0x18c6888101019a 0xabc70480c70012 0x8bc16681d503c2) (w 0x400427f85371e62 0x64415f83350dda 0xcd6063810284c3 0x383c13044ff971e)) (q (w 0x1e0c0ba8f8e8ddb 0x36f437688e98212 0x344e1308269097a 0x108c5e485070b11) (w 0xf342b188a48b13 0x3a2a452c4e31c92 0x168c2854e0981ce 0x3df44b08c60a003)))) (q (q (q (w 0x25867fd81750fc6 0x22689c5611a25 0x3fee02280791586 0x3fec0028d5f16f1) (w 0x31c07f8103008a 0x344e37681911a26 0x4244b0c56312c1 0x1409f8d52a007)) (q (w 0x401e02280eea00b 0x2294804c0ff0206 0x1bb41349003018e 0x9841338d13200a) (w 0xf345d450038322 0x40c02280ef0012 0x5d47cd80c701fe 0x344c80290030f06))) (q (q (w 0x99c13481910dda 0x38c63c4d1384c2 0x402e68880092007 0x1b4456500d9e62) (w 0x3cc400480bd0206 0x15846898fd1201a 0xc2456c26104d2 0xc56043808d062a)) (q (w 0x4040218d8503aa 0x98413388ad00c6 0x354a456cd131e62 0x82c1e88c530b12) (w 0x12f445680c709fe 0x1626689826104d2 0x4040218b8b0629 0x4014456c00900c6)))))) (q (q (q (q (q (w 0x6446898f310b12 0x1626130826704c6 0x31c07f8ffb0205 0x158465a88e89717) (w 0x6446018b8b1b7a 0x99c1348263097a 0x2584474c58904c2 0x98413486ed0212)) (q (w 0x258667d81028ddb 0x3e6a689c0c7200a 0x1bb43c18175196a 0x98c0c888e91a26) (w 0x1624130826704d2 0x18c80280088ddb 0x3f444d5818d062a 0x99c0c881e10ac2))) (q (q (w 0x23a63768f3104c2 0x40c4c9806d1f6d 0x1ab405e8c7901c6 0x99c37688e9196a) (w 0x9a425e8dbd04c6 0x1bb479888ad04c2 0x22b6130826304ce 0x10947df8fd30301)) (q (w 0x2b0c211841f05b6 0x15c4c98d13015a 0x13fc07f810312ba 0x32d435688ad018e) (w 0x99c2c486ed11d2 0x984128826304d2 0x20420c0c4bd0322 0x412130c77900ba)))) (q (q (q (w 0xd246fa458980e2 0xc6e0af831a8693 0x9f2376c1911441 0x5d413f427d82ea) (w 0xa0e0ba828284ff 0x1d0a13dc17504f5 0x5d444b474382ea 0x22b625d8d26912f)) (q (w 0x3b3a474c4b91ad5 0x12c47744a218c5e 0x12d625a885e9587 0x36aa42fc52b1e41) (w 0x12c475f4d278c4e 0x33860ba8ce09ad7 0x398a4ccc2b71331 0x189c4f74dab9d0e))) (q (q (w 0x2d061f78b4093df 0x39c2446c1751119 0x5d463d4df5830e 0x29661068a5898f7) (w 0x3d723dbc2bd0f6d 0x5d456e4e63857a 0x31c63168c7095bb 0x223a5afc2b516bd)) (q (w 0x5d4644488f8c62 0x12c625886cc9913 0x3252366c4bb1e79 0x5d42c94c9584d2) (w 0x35be0898d6e8b27 0x39aa71ac1151c69 0x12cc6304e6b8972 0x31860ba8f888967))))) (q (q (q (q (w 0x181a48cc1751231 0x12e41ad46078c52 0x15ce30f857286b7 0x2faa087c2b7021d) (w 0x5d47344beb8c5e 0x12d631484b49cd3 0x3c2a25cc4b91b65 0x173458d4db382ea)) (q (w 0x2c6e1888c108b9b 0x2d7a25bc4b71ba5 0x188459d4b5f8c56 0x223e15b888e9677) (w 0x19e2366c2bd0d99 0x12ec04c4679857a 0x12ee1c183608133 0x2c52608c3831159))) (q (q (w 0xb546d34dd38092 0x2cf61468b3c9b4f 0xa3c6c2828f059a 0x40a738c1811b0b) (w 0x35fe67680ff1afe 0x20344058a1710c1 0x18342a38e429d7f 0x20e2267c4cf0c16)) (q (w 0x2fc2767c8431fda 0x26741ec83f105ae 0x3ef4639884897e3 0x2ed4364892d099e) (w 0x3e3c4c886e50dce 0x264c07f80b51b7a 0x27bc42344cf897a 0x26241dc87771082)))) (q (q (q (w 0x264c7c78bb50f12 0x36f44c886eb131e 0x2ed45648d35097a 0x39c46de8f8f1322) (w 0x39407084bd1326 0x39c40c084cf019a 0x1b9e6e98008899f 0x40407f8c79003e)) (q (w 0x424267499181d2 0x133e0c082911322 0x133c7ff89a10599 0x3c3a267ce710322) (w 0x4624d0cf31128e 0x133a564c28d1f52 0xb32267c1811342 0x6442678ff31c72))) (q (q (w 0x133e0c08e3b0302 0x26865d4802319a9 0x133c0638d7f0301 0x60426780c71b86) (w 0x1dbc23887608303 0x3f941c58a5c899f 0x2246436886f1122 0x1d9a52ec2930301)) (q (w 0x2dfa5dac7eb188e 0x143c6384c4783ca 0x1fa43f78767037e 0x5d47a68c718fd6) (w 0x1d9a448c8910232 0x1fac3f487ef13de 0x21b43758175131e 0x15745e146eb8992)))))))))) (q (q (q (q (q (q (w 0x5d44378d5711fa 0x1bac234846118e2 0x15747a681188abb 0x16cc479455d9122) (w 0x85412380088dd7 0x44c44880e701c6 0x27c44484247822a 0xa8416682a714ba)) (q (w 0x12f46de8181054a 0x38c5b482469123 0x29740ed855d01ce 0xa9415082cd054e) (w 0xa8408c81811122 0x422123c181054a 0x46416682a703b6 0xa841528dbd048e))) (q (q (w 0x422123c181097a 0x25f4123455d854e 0x2dfc08c42478302 0x60446c82469123) (w 0xa841528890848f 0x29741238269059a 0x17425d42478302 0x2ed2448c7670fc2)) (q (w 0x23663b387eb037e 0xb340a68c7d1421 0x31c4150897704ce 0xfb247ec1810526) (w 0x232c05883b30b7e 0x1e7416886370cae 0x4ac681865f0cc6 0xc8c193819d0fca)))) (q (q (q (w 0x152c29c805d063a 0x6fc28c851b0a92 0x1f844488df91fe2 0x1d9c3f787eb11b2) (w 0x19c437481750fc6 0x133437286b50de2 0x159c6ab886f1aae 0xa4c11788fd09ce)) (q (w 0x76c44c40b18302 0x6766ab87508257 0x12f46de855d0161 0x233c08c40b18302) (w 0xa8405882a505a3 0x4ac08c40b18302 0xa8405883b3854a 0x344400440b18302))) (q (q (w 0xb347ec8c3c87db 0x91c05882691d0e 0x2d5456140b18302 0x33ec1338536848f) (w 0x16fe06381031a26 0x16fc60183b31ff5 0x3fc08182a10526 0x14dc72c43b3818e)) (q (w 0x3fc0818637808a 0xa9c0774657818e 0x1140048ba9079a 0x197e06380ff0206) (w 0x197c1e8830d2009 0x99c06383b30526 0x2c432b82690cae 0x2c60c884bd0302))))) (q (q (q (q (w 0x1632186c0071ba5 0x2c43c643b38a1a 0x1ba65c4878a8cc7 0x137c29f819709e1) (w 0x1d462348dd0832f 0x2154383819710c9 0x65e2a38d270e36 0x12da42ac5371a69)) (q (w 0x241c2b644b789be 0x93414280c30202 0x65a44cc5370492 0x23663c787910a1e) (w 0x2e640a681911131 0x226671d8191059a 0x259447ec5670755 0x264444c82911b3a))) (q (q (w 0x259244cc663148e 0x397a4f7ca470756 0x2d4c00449f18d5a 0x1354431844307f6) (w 0x27c64f8879694bb 0x22641668c471731 0x23647634b698322 0x368443548d98322)) (q (w 0x23644df81751cbe 0x3b1c3318b6904a2 0x23663cb88990322 0x1e4a5b4c0c313d1) (w 0x3d345cc48d991b2 0xb540248cfe9713 0x4042b389ef00f2 0x64460190031226)))) (q (q (q (w 0x27bc65a8d9c976b 0x98c1338bb50ace 0x1df25c4c1911712 0x1e5c2d887830dd2) (w 0xee40ba8ab48dd3 0x212c4158e450fde 0x11dc72f4bb58dd2 0x311e0ba8b549787)) (q (w 0x2f0a5dac0cd1769 0x32dc5e1c7a302ea 0x208440f87e3102a 0x22645c488d898e3) (w 0x358c72648998cc6 0x236644c828f0256 0xaba5c4c0d10f61 0x4fc78c8c73996e))) (q (q (w 0x23640958f310322 0x335644c82cd0312 0x33fe1578ec110a9 0x344e3f284770f39) (w 0x15ce747898f0ae5 0x27c46898c891f0e 0x210c72289cc93e3 0x3f2464449f193e2)) (q (w 0x32724f8c9f10fe2 0x39143f783b9188e 0x15cc4204c479056 0x27c442387ed1092) (w 0x40406682d907be 0x36744b28375010a 0x335467f8217053e 0x6c444c88d9148e)))))) (q (q (q (q (q (w 0x402c33182cd0312 0x31e2042c8991e62 0xc540318009176a 0x3cc408c82a3031a) (w 0x2141318c710596 0x21644c88d90256 0x1e4a2b9c18d0629 0x21644c900d010a)) (q (w 0x1e244cc0cd01fd 0x62416848d9808a 0x311c42542d1859a 0x40a374c6e90f5e) (w 0x20524f8c0c31c32 0x208440f87e31786 0x3614168829f0dd2 0x1ba2168c793010a))) (q (q (w 0x1e4c63881190546 0x2146c288cf04c6 0x12423342d185a2 0xf6400480e70202) (w 0xfbc22f46e9963e 0x40426a8049103f 0x244d780e7090a 0x404024845e976b)) (q (w 0xfbc004845f81ce 0x26ba5e1c4d50886 0x2ed43744c47890a 0x2592374d00313e2) (w 0x31c626c858d062e 0x300c4b04bb5976a 0x75c0c78bb50186 0x400c37482630232)))) (q (q (q (w 0x2144678d8505a2 0xaca042c1910cc6 0x2f72168c9ad10d6 0x2b22331c4d71106) (w 0x5b468446e98312 0x1f9c0ba86551593 0xb340d880b10dd2 0x32525dac08504d2)) (q (w 0x2a3266ac11502b2 0x14dc004839b1692 0x17ec09d8525087a 0x8b478c8aef0bf2) (w 0x2ed45cc8c730446 0x335437481890322 0x2d260428269059a 0x88c116885f0bf1))) (q (q (w 0x148c709485f84d2 0x33545a4885f192a 0x21413482cd0dd2 0xb8441240858322) (w 0x3fa5a4c4131bda 0xb3246cc10311b2 0x21414982a116fe 0x2144be808505d2)) (q (w 0x3ad419c88f0810b 0x151c0b68a350a82 0x143c28c85bb02ea 0x26b42f582b30a36) (w 0x2b4c38488650e36 0x2cea478c61d120a 0x109426c879706ea 0x29cc74f497d91e2))))) (q (q (q (q (w 0x25f4425883d0a8e 0x219438d816d19e6 0x1bd24becad30e12 0x151c74f88a9114e) (w 0x1d1c38d879714e7 0x139c569870910ca 0x2dfc2b3826096ff 0x25f430e8905112e)) (q (w 0x2ed63c18791045e 0x2044639c3851159 0x32563bc883d04c2 0x93a67fc3851119) (w 0x38e25b6c5ab16da 0x28443f34d099ff2 0x27c42348a5c9aff 0x349c38e892d1bd6))) (q (q (w 0x3fa450887f10a8e 0x62408a82af0362 0x79c6bf8feb0416 0xb2c684814d15f6) (w 0x29760588191010a 0x28443f88e5b0fc1 0x159c4f7886308d2 0x4ac7af81b114ba)) (q (w 0x53457d81e71afe 0x64404282cb1a12 0x28443f54a5d8162 0x53457d81e714ba) (w 0x64404282cb1a12 0x34261ba896494bb 0x8b478c851f15dd 0xb2c0c481190406)))) (q (w 0x3c626e1c191010a 0x3746101822d0a3e 0x370a6fccf0d0232 0x38ec3c14a5d94ba) (w 0x23c26e1ca5d059a 0x2ed441a8dbb16fe 0x478c175045e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,59485062437019035034756677438475403335),(11,7674746351356946292876),(13,13423141001),(21,891813343278465159),(23,954875282531164297),(41,66498447057536491931697290),(52,6494042137350181625991),(66,73147908162443954744967215),(76,56831271426894235342291427456484769871),(80,990908476791406732),(88,7121267441558950232111),(105,1824007880823758854),(106,1121529913448792245),(120,47189460052425859838996917693020610586),(121,66196621656182437750923407),(125,15975704609031612399663),(132,85771571437601),(135,2596430710426377623613719326359599),(136,222104838832168),(143,31131758528153741401669642),(145,2176963526717933445159),(147,1099011914909311131),(149,106115154387089),(151,788223404620783751),(158,574474002033400409435051335854),(162,891425031574052344718489616454),(168,1080959577744744497),(169,623997044361407791257462669479),(186,516155),(192,76169447903163196956721199),(194,15680218877804174196748),(203,21270183533375360719072445136019783727),(204,174243349318586598977738587612151286194208),(206,4868288379698638787930965758640190),(211,1581151),(227,33851841631294956146851856),(231,98967926202513),(236,1085495067303846033),(241,8855301948225745174700),(242,1080963428250927248),(252,207996898847108949220239237138),(253,36272091640008663909163026),(254,34456525915544702910005266),(270,37783396483989687744757812),(277,123708816728209),(291,316941969976580763639286816797),(298,1842038771873669164),(304,9150512881256066572303),(317,172627285393450),(318,172627285393434),(319,172627285327898),(320,108203325476541837037101126),(321,1414162721943142426),(323,12550848575),(345,9298276032309361516649),(348,1630356947285434410),(349,36271648864101102147436584),(360,343045836589446461627332180606259596607544),(372,16980123816),(373,9187568539678377894089),(390,73148092724462484783751307),(391,1121514518809747640),(394,6494010598407284031622),(397,15637487750),(399,27506161805062804009533446),(410,14429905038),(413,199018182058061),(417,37783101187441528345460753),(418,198465338834984),(420,14832722075),(421,1067476821309317323),(427,7140032168159245697032361563897888),(429,963221926042033300959301853199),(436,1013428677844287695),(438,1823996883291488266),(455,116562259992721),(461,123709286916241),(473,1085497266528452713),(477,27506272503543844001349638),(480,34457669766817254566592530),(481,1094475326778867880),(484,972895731307430035),(487,69521315270132641979064454),(500,34456378341592113233592347),(502,120406322323590),(506,8117517738275576651916),(512,309521584070567438007828676663),(515,11142112676136213594126),(517,35063091988392191936053318),(536,4427619445341766123592),(559,120960977617035),(562,990912328102002771),(583,986399382491603098),(585,132504104665233),(596,1135030266232520860),(597,106389641527148872540094481),(600,2596433184796295188168745448374294),(601,58491143595836943550005854831098126368),(602,12987052816778052313120),(603,34760417753075723381653526),(604,1558296054712623130),(605,100948885029553636389298190),(615,8043483056850581823504),(639,118209782104209),(644,1040449725516800150),(654,33853797224871843798024232),(655,1099011915244781735),(663,626472924476808986263375249577),(665,74962293209714411527602344),(666,131957033476281),(667,12349530259),(680,37783101318056363772248104),(681,124526480408516941180502096),(685,130306826453197),(686,1139516818261286945),(687,138554371711148),(697,6494033129050005946502),(708,113809789468811),(713,63145348290971402350547985950191345693),(735,73148498557339006703952046),(737,174245177351909006016041866308099236151328),(742,9335147007962980720844),(743,1139544311555596466),(746,1121515068766748853),(747,136355885244595),(748,623997043402050974995499638963),(752,7708226811946787259666526789640240),(757,38690090862203211029659704),(771,63145469517485573163278127267844948048),(782,233105055793214),(793,213856219643910),(794,100615448510598),(795,101167351947407),(796,213308745809960),(797,213310893555784),(798,222652312666118),(799,1012735900909727103666564030482),(800,224853617901608),(801,14631485535),(802,3449143),(803,15053052128636160344140),(804,38689205319407381120532512),(805,3547451),(806,126447528566823),(807,3186967),(808,3186971),(809,3514653),(810,237503102304318),(811,14429913271),(812,990912328437547147),(813,3187043),(814,11745312907),(815,76473524176625153382736018),(816,1630362445313171503),(817,73148314112430563477078228),(818,218258695880776),(819,8966135548799832473746),(822,38689094494803009225408526),(824,3547439),(825,9335174029561080512725),(826,34457448261756137867935784),(827,14757656497436332810258),(828,2089320948200596116642836349575182),(829,136901546647641),(830,3383607),(831,297140370178339762276472905775),(832,3121473),(833,8154433776310325674119),(834,3547447),(835,316946806048807612779791245329),(836,1103503417626951836),(837,963886330949066886),(841,12953518253),(842,11806479192865622130736),(846,916185046192899940987576410215),(848,3547457),(849,38689094494807957900247062),(850,3099395317538511470598),(851,3318099),(852,222656742391880),(853,220457719136328),(854,1523775),(855,224306009833544),(856,8265136760399987286172),(858,3383631),(861,3481935),(862,3514703),(864,3187027),(865,172627285368858),(867,1139543211977154769),(868,3383639),(870,38689869442723682464489519),(872,3514711),(874,13577312604388663763017),(875,316950433158307857142859317327),(876,3416411),(879,3514715),(881,4612122917624927993888),(883,599229175598796675348692066438),(884,9298280515572252205233),(885,299616854830379204539733868584),(886,1080969473349263407),(887,1094506663799857296),(889,1013428677374484683),(890,4206317070397085155368),(891,3023207),(892,37783396492999085888364582),(893,3449191),(894,13245041498890371907606),(896,34760602274561305340469327),(897,1974318),(899,3383659),(900,3416427),(902,3615976219646072840234),(907,37480832969660159670714408),(908,1121531013698519208),(911,3088753),(912,1035925232752582790),(913,12322888962033217830991),(914,1099011914909311159),(916,1835103),(917,2353044269853599608671035514503206),(918,35063092006406587828027439),(925,1121530463808848081),(927,3383599),(928,12802463769505168965646),(929,1414180314733232157),(930,837771247530205330),(932,4722929494951782481982),(933,209465555796030),(935,1711436585998639196),(936,123709554401361),(937,3039553),(938,38690238436163497690366014),(939,230906032537662),(940,1878071421747232876),(941,316947410474810426097557692478),(942,4612231017761222672446),(985,105565331505215),(986,102266258841655),(987,38689426680315922522431502),(991,9150593984535890436142),(1000,138553499058305),(1039,8117553800061904306330),(1062,8264925050529462878257),(1063,864786795631353905),(1064,12322934001327489499206),(1065,14832836817),(1066,127005942538378),(1067,2941231),(1068,9150621011627119288416),(1069,4722789856972907085856),(1070,3449209),(1071,9187564022332707479729),(1072,13872496542763753201752),(1073,15101296841),(1074,227057741840446),(1075,38688541105991596820922385),(1076,576512433309761562),(1077,37783396492988639521259576),(1078,38689205319407381657403424),(1079,38689205319405182097276960),(1080,3383611),(1081,8855473062466563088465),(1082,3481959),(1083,38689869442727530151264294),(1084,38690090862208708990451768),(1085,36574286196931022201487422),(1086,11843088944889862635558),(1087,100617260548153),(1088,111610229284998),(1089,119311240405195),(1090,37783396483986388068794416),(1091,5111783787408652625982233968566452),(1092,1819553216778895400),(1093,91277699689437103546294314),(1094,37783101187438229072502798),(1095,279803768724178326555694850080),(1096,6774834895136207209545971211386927),(1097,235304079048766),(1098,105565599940671),(1099,1360119526280519694),(1100,1228827),(1101,136353803935833),(1102,68457696234288978104637167672406442016),(1103,1094477525801844870),(1104,118209782169742),(1105,11437526296992653131814),(1106,623996742166850879349564563641),(1107,1711436585998581813),(1108,13577348635934796931113),(1109,118211527385238),(1110,12322888959833724805134),(1111,837771247731761298),(1112,2629947),(1113,220455571390504),(1114,123709823869082),(1115,1139547611231568050),(1116,842269349062525062),(1117,986402131471908998),(1118,132506252411087),(1119,1121530463808848073),(1120,13892968602),(1121,7969961798984629567622),(1122,38690238436167346920636466),(1123,11806492703664504176672),(1124,3514721),(1125,1837521980522823709),(1126,184176788357182),(1127,132504104657065),(1128,132506252411081),(1129,15033442369),(1130,1906744597028558015456429025345550),(1131,139101174333608),(1132,927837190817448070),(1133,3383643),(1134,2892123),(1135,2842939),(1136,3416379),(1137,1008911882130563130),(1138,316941063208429071974319644701),(1139,1008926176184377434),(1140,1504252308690165830),(1141,86322065850502),(1142,1135009372759793820),(1143,9298028310144627409052),(1144,103679242352434857865048133283608896231028370855825441028550549548),(1145,3099395317540793450536),(1146,977398780709625990),(1147,139103322177743),(1148,1013431426891784399),(1149,139103322218696),(1150,8855477601807164309648),(1151,1094495120471548102),(1152,119861130412127),(1153,139103322202266),(1154,3481903),(1155,113809252540550),(1156,240188780772721979184090841120),(1157,139104060383445),(1158,11437814525719537303574),(1159,105558351282222),(1160,123709286916303),(1161,120406926311558),(1162,14698111110),(1163,13892763787),(1164,94909679945352030904270907),(1165,9335065931624279081170),(1166,3449175),(1167,1094477526070509718),(1168,8486511180284925698087),(1169,2810191),(1170,10537255051),(1171,139103053766856),(1172,9150593984536427307062),(1173,2892119),(1174,3416445),(1175,9150593972441799458873),(1176,869293696008708268),(1177,13892821131),(1178,13893066891),(1179,106114953126063),(1180,1139547611231617208),(1181,842270997189091467),(1182,13023977812529535909920),(1183,120409073827982),(1184,986407080079573139),(1185,78624410157102),(1186,102814740201606),(1187,12550627462),(1188,96217603424395),(1189,102816082477195),(1190,864771402401169472),(1191,113811198787734),(1192,76171477090079192823267484),(1193,102816619585650),(1194,12416549031),(1195,15435980899),(1196,1139547611231699122),(1197,842273747645841542),(1198,14698602643),(1199,1013423729169449105),(1200,73148498426729119146492050),(1201,96718677800160054565314592),(1202,1117016417009008840),(1203,136352327803005),(1204,9335174030110500782264),(1205,9298172437973059895374),(1206,1139547611231748312),(1207,136352327802993),(1208,138555109933185),(1209,136355549806721),(1210,136354475802753),(1211,139101174399144),(1212,2941271),(1213,1418704259755442284),(1214,23021416393463503460050655817914057526673739743279),(1215,16913399937),(1216,1040437629077037231),(1217,824256598411174023),(1218,990912328639307915),(1219,8486484121853924925523),(1220,8929260079443331440723),(1221,8929206021953145167936),(1222,13208413754460270542886),(1223,3481969),(1224,1089991520709730487),(1225,1135030266030686301),(1226,12081045672),(1227,9298276008124199911580),(1228,96718788228417968880746513),(1229,3449203),(1230,986403780940742794),(1231,113809252540554),(1232,73148055835457595490033799),(1233,1810527),(1234,8486484158686758821927),(1235,3121515),(1236,13892731023),(1237,1135009373095297180),(1238,38690090808160015501213752),(1239,132506252378321),(1240,14429642890),(1241,599232499111764944048062873734),(1242,120410952917143),(1243,118210050613399),(1244,14429937839),(1245,842270998531358858),(1246,1859759),(1247,8855274904080005603375),(1248,1918673076490464280582),(1249,837748151007264784),(1250,842258352066740240),(1251,828762946816860199),(1252,3416435),(1253,12282159242),(1254,563012082002952240),(1255,13651153631026661179442),(1256,16980074664),(1257,2580783),(1258,136352327213111),(1259,1116994973847191595),(1260,12482633771),(1261,120960977617083),(1262,136905573081177),(1263,8929066404872709161106),(1264,85222285721734),(1265,13208332681418425950255),(1266,3121467),(1267,1094495120471548054),(1268,13892763783),(1269,9335169527061367455956),(1270,1711498159119638644),(1271,74962256266689967145156752),(1272,12349530247),(1273,10067525766),(1274,11476877451),(1275,1139531116342493384),(1276,109411541598346),(1277,14698528915),(1278,3481963),(1279,1418697111453122602),(1280,139104060407989),(1281,1414193508872806426),(1282,13355929148158552530991),(1283,837769589873303595),(1284,102266796662930),(1285,1103514963975757970),(1286,1103514961828012178),(1287,4280162598437968822346),(1288,576512433309761583),(1289,93698170950976262201860146),(1290,186372858675272),(1291,9298248997517256466510),(1292,123709756735695),(1293,1085491220020134095),(1294,8006823787225169404044),(1295,16645005533),(1296,13577312602188029632529),(1297,1711438235534499932),(1298,3023191),(1299,9298276039463032750258),(1300,69955552220664109067963232467118645286),(1301,8302003222551797006486),(1302,8486470663288824971407),(1303,8486470663288824971398),(1304,15101264077),(1305,1094495120404332698),(1306,1657393389933035568),(1307,1878064824006098994),(1308,1013431426891849928),(1309,118211594215559),(1310,995413729243398294),(1311,1612351895430021158),(1312,123709622509772),(1313,864793395117564060),(1314,968389382498336903),(1315,136354543091917),(1316,136904298930380),(1317,1974499),(1318,1859630),(1319,38689869442727530419699754),(1320,136352328261805),(1321,864793387331870763),(1322,36573585135079581041541152),(1323,255041944849036826302558306322),(1324,1099011912291958931),(1325,123709890977992),(1326,41875712499082459120334444428641681455),(1327,1035933475129811008),(1328,864792845495992497),(1329,136904768684149),(1330,136903694032953),(1331,864792845495984296),(1332,9187577558973267247304),(1333,1121515066820534441),(1334,233653469265962),(1335,16108069068),(1336,1139544862251253964),(1337,517290349550174368700421426912865582178348),(1338,133605831188693),(1339,1035929630799093894),(1340,69519986937908557633470598),(1341,8486326530506415587462),(1342,7674746360701251584139),(1343,14631419999),(1344,12953493680),(1345,1080970025589129360),(1346,1630371792168960074),(1347,17833685210871661313736710),(1348,138555110105300),(1349,1080983222009995329),(1350,10335953035),(1351,134156727500975),(1352,36573880323514957748928556),(1353,123709555384531),(1354,76473413518691904609910956),(1355,136905573990569),(1356,14630510679),(1357,8154384215269987958920),(1358,1204366),(1359,1013426478418329745),(1360,14362984543),(1361,120410617782426),(1362,123709823811787),(1363,1094477526070542490),(1364,1094498968359362743),(1365,869296445190447279),(1366,101167352160403),(1367,12765709902292852490266),(1368,1139547611231781084),(1369,123709823754385),(1370,38689094629935189986885658),(1371,4722780864068645937214),(1372,4612122917624525439038),(1373,1121520016703504534),(1374,990912328639299788),(1375,15906275496),(1376,27506272503542194532073478),(1377,12765583798204147130397),(1378,86322065784966),(1379,963870385950048399),(1380,15975709130773181628463),(1381,287236849347507371761057022026),(1382,14698127502),(1383,316941969755165787161733890065),(1384,136902151184556),(1385,228707009282110),(1386,316950432568012044583183843357),(1387,1035943925054292115),(1388,824257699399393415),(1389,1855553423610380396),(1390,4722789853673566847002),(1391,118761685926023),(1392,12953452601),(1393,128106058088617),(1394,8486475169637500305608),(1395,8486470663288825380953),(1396,75264635363109005894017224),(1397,1121520017039089872),(1398,623996742240588306150480822446),(1399,8486331036855090659496),(1400,130307229155533),(1401,75264487744112722557165768),(1402,136901614297260),(1403,13208413754460270772294),(1404,2596388618048186536256528225402902),(1405,869295345343209638),(1406,1094498966614499475),(1407,1121529913046130869),(1408,1121530463808970968),(1409,9187564034979104710865),(1410,75264598406563314047271062),(1411,114857140314817162126532700),(1412,103670111835338168452448336),(1413,109416789780675347083845706),(1414,9298276039463033012434),(1415,297140974715045566830726447156),(1416,75264118786712700272099528),(1417,1121528814004240556),(1418,599229175598864247485581377675),(1419,108208048306936699987705926),(1420,69521536631065378811396296),(1421,1135044011537080521),(1422,132503232192657),(1423,15101239504),(1424,1139544861982859464),(1425,116011027513491),(1426,100949475365906288218857546),(1427,98416425255046),(1428,1040450275608510671),(1429,1612380482799722594),(1430,75264598406562216347639958),(1431,1228939),(1432,69520060747405050101547142),(1433,827009236169686802115452338255),(1434,1121530462130938039),(1435,123709555384477),(1436,176480206962750),(1437,4612194976867696492592),(1438,1085473625619177644),(1439,990912328303329419),(1440,8855450582408893153424),(1441,133605831123122),(1442,936828446616674440),(1443,102814740267142),(1444,6937153602757642903437406078885910),(1445,316950432973840415854866948125),(1446,9187573055923462799573),(1447,26297235985448724523532298),(1448,1022417731935420554),(1449,120956816359563),(1450,190773858123838),(1451,119861331779735),(1452,9003105606939157643476),(1453,133597307232307),(1454,95669055742095),(1455,4464535439940503601184),(1456,8458366497383761163935109322858522),(1457,981886983818403975),(1458,25390246441298028774383656),(1459,133603012305043),(1460,13893034119),(1461,100615380738099),(1462,56829446329455614728034298082785689687),(1463,1040449724778430602),(1464,828762948696940713),(1465,120960977158227),(1466,990912328639324365),(1467,9187573047126564462797),(1468,1040449725516931207),(1469,1508769654561849426),(1470,100949106390483070995275783),(1472,103371275130816213738512454),(1473,257522661627190393526674931791),(1474,4722789856972907151392),(1475,12952477745),(1476,9297861642867312123931),(1477,8523364136590689566854),(1478,113811735634063),(1479,9799082127),(1480,1666466560019808338),(1481,198463056855046),(1482,10067517575),(1483,106114416181405),(1484,8855306451275415355536),(1485,4612194982366194303038),(1486,13577366650333038387279),(1487,9335174029560409325768),(1488,9335174027361318961352),(1489,118761685434451),(1490,2596428235151315392007591835336736),(1491,118211594076231),(1492,118211594018951),(1493,129662016957052695708631120),(1494,4169401060405654708286),(1495,139103053611165),(1496,136354476007629),(1497,9335169527061367455961),(1499,118761684885575),(1500,4908912642396202648349303235002568),(1501,103375480398456633684475911),(1502,1139544311555875029),(1503,12322848430735546228806),(1504,6937420966373282454330931436748870),(1505,614086269680455737652806828166),(1506,116008611299462),(1507,916177787583101432530488442964),(1508,9150593985088197378198),(1509,5030639288272559713689123910205587),(1510,1040450275608510665),(1511,1040432131183132807),(1512,134702188298408),(1513,9334894772295564476554),(1514,1139544311220289714),(1515,1040450275608019079),(1516,11437787504121840328726),(1517,124524082079557739037982752),(1518,8929215044004330766538),(1519,101167351947411),(1520,132506252443860),(1521,4722789856972705759264),(1522,1085495067505197165),(1523,103367400792108542938767439),(1524,174245343505366383425907045336825347768352),(1525,7708107968796173888456230609363006),(1526,132506252443863),(1527,1089990971021205705),(1528,73148092724472930144239754),(1529,73148129640483477639512268),(1530,1094477526137757862),(1531,127008090284167),(1532,118761685827719),(1533,36271648864107700828045352),(1534,1261583),(1535,1139544862318362829),(1536,8929061901822569136274),(1537,1089998115900416135),(1538,136355549028417),(1539,136903762043084),(1540,1040450275608289415),(1541,828762948495360138),(1542,9298280542513911234761),(1543,1139547610493149365),(1544,100949106403997718168084494),(1545,38689906390261073732845630),(1546,842273746773524627),(1547,1612416766616059942),(1548,1121529912375042229),(1549,9298280542512569057464),(1550,136904768422069),(1551,1121523865061089449),(1552,1121523315305275561),(1553,1121523865061040297),(1554,623997044361407791259610415304),(1555,75264118642582117221253288),(1556,977398780709626007),(1557,9335174031209408135340),(1558,1094498968963268755),(1559,9335174031209609765079),(1560,76473745663681218024734920),(1561,986403230916870298),(1562,1121529911972421813),(1563,76473745663681217957617864),(1564,73450729886136926427529384),(1565,13892796561),(1566,76473745663680668939780273),(1567,9187564044322335940742),(1568,921139219441970303187357958226),(1569,309521584070648508298947698705),(1570,1121523865060548665),(1571,1085491220087267537),(1572,1842034374364004401),(1573,13208413748962376736809),(1574,777460801234050365134383431720),(1575,1013429227130282184),(1576,106115154436265),(1577,1094493471136735379),(1578,1121529913046393045),(1579,1094493471136465043),(1580,13624262795),(1581,12013936808),(1582,1094477525197996179),(1583,205064556347464),(1584,4543769826040101452742058815389743),(1585,1630356946144419851),(1586,1089990971155439762),(1587,1040450275608486035),(1588,1544798451580682290),(1589,9335169527061703000269),(1590,1139544862251253969),(1591,21270102383924464616588045829473239072),(1592,74962293209723758316224688),(1593,100949475365900790123339790),(1594,12618090910408166268998),(1595,111225898316026437949849648),(1596,12282183827),(1597,28413151371721600143802394),(1598,101167352037427),(1599,1139547609419415733),(1600,134705812611288),(1601,139104932864208),(1602,2974031),(1603,132504104632497),(1604,576512433309696026),(1605,8117553800061904339148),(1606,1121520016837714127),(1607,1121523865061171369),(1608,12953542824),(1609,1135041812513890484),(1610,6774938895399978805198602399047727),(1611,106114953126033),(1612,13892763793),(1613,37783396502006285545832488),(1614,104575551798932480008347677),(1615,136902151200953),(1616,62478746394127924395127306217507848288),(1617,972895730300936330),(1618,972895730904776839),(1619,1747432393037717551),(1620,123709890822301),(1621,13429788193594314203180),(1622,1819489987075645487),(1623,120410617757883),(1624,102816485294234),(1625,133605831155925),(1626,106114953052317),(1627,12953387165),(1628,981904030141407378),(1629,12550643854),(1630,1035947225669755031),(1631,123709823770769),(1632,8892393607401084952716),(1633,1121529913046163637),(1634,118761685434503),(1635,1414180314733207581),(1636,1139531116342476954),(1637,1896072624640639014),(1638,109417084843005535440339018),(1639,8265082710607321956496),(1640,1135012671227568284),(1641,6899906535768877908119),(1642,76171514204247570341306537),(1643,1711438235534524461),(1644,1094498968963571890),(1645,1094498968963571893),(1646,73450582456316567458594962),(1647,8929066404873044705419),(1648,265738769448255502),(1649,96718788228419618215272465),(1650,9150666050929376960608),(1651,968391031765778567),(1652,1008908577555210283),(1653,73147133372170714242826386),(1654,14429937811),(1655,14698004619),(1656,1040449725651321031),(1657,38689094494803559316799526),(1658,11437499272096421175334),(1659,1695856),(1660,128107534688406),(1661,599232499111764944048062873743),(1662,11806479192864816627729),(1663,309519164890600484414523842574),(1664,120410684416142),(1665,139102919409821),(1666,117659959222411),(1667,40379965858552142959091877301313667228),(1668,1117016417008943185),(1669,101167352037514),(1670,1089992620221554834),(1671,12214329391),(1672,14698029195),(1673,8043618171438351753274),(1674,1414162722278776874),(1675,1013431426690441373),(1676,1121520017039106255),(1677,136903963304031),(1678,940910601112829852599760920678),(1679,1035947225669755014),(1680,1666395641519857714),(1681,9335174031210079281335),(1682,990912328102273203),(1683,13577348635934797389872),(1684,111225898279992691517685777),(1685,136903762042976),(1686,12550643862),(1687,76171477315263022549581993),(1688,138553095626845),(1689,1121530463204548777),(1690,1040432681274458250),(1691,13577366650333306880080),(1692,12322934001327489499150),(1693,6862981525172779073674),(1694,120409074057386),(1695,11745280135),(1696,106115422912680),(1697,133055739748507),(1698,842272098110234792),(1699,9298276039463032791218),(1700,11745247375),(1701,8486466149785069477952),(1702,8265069165717538734161),(1703,995415378779332754),(1704,139104597278893),(1705,12282282131),(1706,833262149740863630),(1707,1080977169931051089),(1708,1135026963334570077),(1709,1008891537675518010),(1710,7933045820878834753671),(1711,601703846640862854327546560650),(1712,8264979100320718872634),(1713,869296445190406312),(1714,1761343),(1715,76171477315281164759933111),(1716,15237433987234829778958),(1717,106390084321065885076029457),(1718,14429692051),(1719,837771247261917326),(1720,73450730012249808406995078),(1721,118210050777151),(1722,1035927977571672118),(1723,118209245298823),(1724,968374537145409671),(1725,12885418031),(1726,12886327359),(1727,67706708663728188906946607),(1728,1121530463204679852),(1729,118210855911559),(1730,132504104689847),(1731,15101198425),(1732,1666464910819344434),(1733,9298248963432396005392),(1734,53199082445646305766228104),(1735,73146911988722732079726738),(1736,76170628665970186218274972),(1737,9298172442927037055132),(1738,53199082445646305497776263),(1739,9298276039463033053394),(1740,106115422888111),(1741,1135028616763613340),(1742,1135030815786868892),(1743,136902151110825),(1744,15100256345),(1745,1080992019110371495),(1746,9187577558973266985127),(1747,1008923428546789520),(1748,12987016787981905813536),(1749,9187568552321285021865),(1750,1085466478122467473),(1751,26599578134329822517215302),(1752,1085491220020134100),(1753,172627285393455),(1754,132505379938449),(1755,1859751),(1756,1121524415823773900),(1757,123159664599129),(1758,136354475982937),(1759,134704335896755),(1760,1080981022584717456),(1761,41875712499082459120334417488324804655),(1762,1103483076057931942),(1763,972895727415115923),(1764,8302021236950171861131),(1765,8597218685024632193230),(1766,133606099534002),(1767,8929061902373466046630),(1768,133606166421685),(1769,599229175598796675348692066443),(1770,968376736503939206),(1771,1044958273215070297),(1772,6899870507521614725254),(1773,9298167934925336166493),(1774,297137346941367964621597106216),(1775,123709756252314),(1776,1013430877001801935),(1777,123709488234700),(1778,68009899714159784504950952),(1779,12214345791),(1780,11806479192865622065184),(1781,208915598811228),(1782,12618090910408166268950),(1783,4612109392530448465962),(1784,4612109392530448449568),(1785,100949106403997718168330257),(1786,100617260720278),(1787,73146875099735434166681735),(1788,8965946382771136299055),(1789,120406858768467),(1790,1612351895497400358),(1791,9298086833846011830353),(1792,7600761199081552486428),(1793,9187577550725185020087),(1794,316950432973840415855202492445),(1795,132504037572671),(1796,1094495120403906699),(1797,11745280145),(1798,74055635513298410416554126),(1799,106115288719517),(1800,106115154444445),(1801,599232499111769452597506064552),(1802,9298194954321929101383),(1803,69521204589668203077222534),(1804,101167351849095),(1805,12282208403),(1806,75264635363083714307678375),(1807,133602945056915),(1808,136902151168176),(1809,9150675058121249792105),(1810,14698274955),(1811,75264635363083714307678358),(1812,8892366589653893169286),(1813,136351186878542),(1814,846824135148410040490903928854),(1815,828762948696940719),(1816,12765570287405265182746),(1817,9298249001915302977622),(1818,76171477315259724081848489),(1819,1013431426757615773),(1821,106115422953655),(1822,106115422937264),(1823,1135041812513841332),(1824,8929151952371149840465),(1825,9298249016208954138736),(1826,9150566931049000927325),(1827,7626800101776549144912080545464376),(1828,1099011914909573335),(1829,1094495120471548039),(1831,6899906535768945041562),(1832,1094477526137757831),(1833,6899911046515666509959),(1834,34155253799430815851380785),(1835,136903225057464),(1838,968375087236792467),(1839,4612231017210527318078),(1840,4929066279031579845472555744346138),(1841,36574175430877293685628960),(1842,9298280542513306992820),(1843,1094498966815826101),(1844,11437499272096421175318),(1845,38688983890914605919617038),(1846,1094495120404078731),(1847,1491007),(1849,8486430115490425069607),(1850,136904298914000),(1851,35063092006406587828068399),(1852,75264635255001721230229672),(1853,38689094494809606697902094),(1854,1139547611231748280),(1855,36271907132035531643879464),(1856,1008926177123631179),(1857,102266795712559),(1858,136905372475561),(1859,139104932995265),(1860,9150620988537844391975),(1861,1094495120403939478),(1862,1094495120404390089),(1863,1909594969065898043),(1864,1135043461982658745),(1865,10335936647),(1866,96718788444595699803611168),(1867,93694038682141518159069203),(1868,1121502422369714342),(1869,1121523315305357481),(1870,1103505066894467201),(1871,13356005721448120803375),(1872,1099011913835569335),(1873,124806113878154),(1874,37783101250499619911499793),(1875,1824026575072108616),(1876,297140974715081595626671513649),(1877,1837537373954220104),(1878,6863017558368784269427),(1879,37783396502000237560561704),(1880,15053088161831360036940),(1881,36271648864101102483046444),(1883,614085967227230026411979292728),(1884,108203325476538538166509615),(1885,11745312913),(1886,233653469462570),(1887,7626810005901695470844333410418766),(1888,10537279627),(1889,5030592243525468268268450694545440),(1890,1121530463808970936),(1892,7261402250730260869058943500255270),(1893,123709555335313),(1894,1117012018962522312),(1895,916151800548492188689950965810),(1896,8966135553199758000274),(1897,76169927396920719559073873),(1898,11437733509854981972018),(1899,7708172342585058581325695276113946),(1900,963870386218524806),(1901,37782510950181812616658984),(1902,1121529912375124149),(1903,23021349504840035056909839193144982567691475206176),(1904,123709555376273),(1905,7896026214897271586959),(1906,227057741840443),(1907,9335174030111306162393),(1909,921139219441970303187357696050),(1910,136905372737756),(1911,65894353213230434428870807),(1912,316941969976580762539573641245),(1913,891425031574052344718489354278),(1914,1121520017106231513),(1915,1121528813467566281),(1916,136904298856652),(1917,136904298856605),(1918,91276187042908412123127846),(1919,950361788171845811),(1920,132506252443793),(1921,139103322177736),(1922,1089998668676251814),(1923,9334921798291912286354),(1924,309514329703889416103032922159),(1928,1666395090958565426),(1929,626472924366146514227314466984),(1930,1139544311555612853),(1931,1010270902270517682980094640178),(1932,12282405030),(1933,37783101250491923128770592),(1934,73146875104243433854066857),(1935,1139534415615631505),(1937,9298276025712023183453),(1938,1080987064529297504),(1939,76169411027718040785748122),(1940,936862535503691847),(1941,5111766455639248864286187912151096),(1942,108202661326189092844003375),(1943,8043708210992957235217),(1944,12282110087),(1945,9187577550176570228920),(1946,136351656190009),(1947,38689795615202895211126816),(1948,76473745663672971553325268),(1949,316949224232528776009104212016),(1951,7600923328665922953231),(1952,6937183316949163745137512682283054),(1953,12765709902292852531226),(1954,9298140877039728304144),(1955,1008923977161121878),(1956,806214708352213018),(1957,8043708243427744768027),(1958,8929264565456276480169),(1959,56831352556529929865878990329846833225),(1960,435611611727694491975387501541289779003406),(1961,1121528813870317752),(1962,316941969976580760890507526170),(1963,139100771680424),(1964,1139547609419653304),(1965,1035941177416278155),(1968,4169387534761620529184),(1969,4722884448507799199770),(1970,54105001920977349363826743),(1971,113643491624268673533354039),(1972,13208332681419566997542),(1973,1080977168656080974),(1974,8006828266634064593036),(1975,7600761173241754034209),(1976,111829881506892948957519927),(1977,3579091724402914885661),(1978,284752506234715910802440798214),(1979,7084252339178893434944),(1980,13208386727914703872047),(1981,316949224343182218854067060792),(1982,6774894324722861442214566746865711),(1983,1116994970222714923),(1984,133605830860978),(1985,94909827406695933970153519),(1986,138554572284001),(1987,1080966172666880043),(1989,8855364976073895190575),(1990,13355960682703403573295),(1992,79171347423311),(1993,113259362132049),(1994,871572052649856674244758044704),(1995,79170139185167),(1996,16980123706),(1998,623984045235574551670631940158),(1999,9298275991627162722397),(2000,9298086840441269624910),(2001,58491143491831240866600528985042124832),(2002,9298239962829606887517),(2003,136902151053457),(2005,131947905556559),(2006,131955220553809),(2007,871582330806719663732727447584),(2008,8043708236831480209423),(2009,343045836792493414981803006387038152540222),(2010,8854874055127880818750),(2011,8855364950236311781438),(2012,1089973376754573478),(2013,114857251103380090068369486),(2014,940910601334199779887437021270),(2016,9003105606939157668054),(2017,623996742166850855707648311464),(2018,69521167673662056447795350),(2019,316946805790553200696800821280),(2020,1135009369000632363),(2021,599232500034174211926862971030),(2022,86321461862534),(2023,5111781311528573523746344162279480),(2024,12282208401),(2026,106691282672723124969152526),(2027,1040450275608486038),(2029,8043708243429020115022),(2030,76473745663672971553079447),(2031,316949224232528776009641082936),(2032,8265123232005697019962),(2033,119310837670039),(2035,41875712504042078217392922341099110462),(2039,13577366650332568223761),(2040,2596428235151942711924780200886289),(2042,38690238436166246469435454),(2043,1892464),(2045,69823398966408086924943494),(2046,14020606479784984936538),(2048,73450803871286449283686566),(2049,14698340499),(2050,1035928531287474323),(2051,8043618171440365453455),(2052,981886983818363026),(2053,120408805351558),(2054,14698340497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546947,get4 s2546947 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546947 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc41a8dbb1109 0x29ca442c17512fa 0x1c2443287470e36 0x3e0a4bec17515a6) (w 0x139c4be4b7fa01a 0x8bc4788b7f110a 0x5fc128858f0162 0x99c6b182a30f2e)) (q (w 0x370c0ba8ad311c2 0x297416680851c76 0x23c60668bfc910b 0x22147c3827f112e) (w 0x18744828ad311c2 0xb3471d8dc302ea 0x229c1f4488594ba 0x151c508816d04fe))) (q (q (w 0x2b4c47088650e8e 0xa8c5bf48a782ea 0x38ec13381190ef2 0x25f4453879692fb) (w 0x8bc0df81b9036a 0x2b4c4708a810b1e 0x1e4404282cd02ea 0x221652e8dc3110a)) (q (w 0x229e6dd88591359 0x25f626c8a1d002d 0x22144678fc30f05 0x135250ec191010a) (w 0x29762718cb314ea 0xb340c48df90109 0x2db25bfc885119e 0x79c2d78cf30236)))) (q (q (q (w 0x36ec6bf8eb702da 0x1d5c48e8835102e 0x29744d74b6d82ea 0x2146b1818f18e2) (w 0x2dfc1658885119e 0x16f41f48c8894bb 0x5b40bf89ad0292 0x36ec6bf8b6d1d6e)) (q (w 0x297441a88370232 0x163c058822f09c6 0x22140c888cf1f86 0x94450e8175010a) (w 0x22142b08b7f04c6 0x79c5088f99010b 0x99c166814d15f6 0x21604282a112ee))) (q (q (w 0xfa63d480d11049 0x2312442c48909ad 0x151c26f811b18fa 0x1dfa37cc6f90b62) (w 0x1c7c43048c58ad2 0x20bc2a385b11a4e 0x1c7e41b88331062 0x28763c982d11e55)) (q (w 0x29763f1842b0fcd 0x388a000c0010ced 0x1e4a168c9ad05a2 0x17a433bc7970b62) (w 0x19dc43d4afb8a1e 0x1e5a33bc7910f1e 0x2dfe3c98b6d8e9e 0x160c1ba84d308d2))))) (q (q (q (q (w 0x143c432871b0e8e 0x1e725dac42502ea 0x1fac3f387671886 0x2ff60ba87f10fda) (w 0x32445fe8edf0f19 0x310e042870297fb 0x2143bf8d991c79 0x2ff4084871e98e3)) (q (w 0x7340d887951b7a 0x288a38fc98103a2 0xb4441a884b1f3e 0x1ab44328fcf0e8e) (w 0xb3412885691b7a 0x7345cb82d18e3e 0x31c41688e110392 0x3afa168c0850efe))) (q (q (w 0x1c6c2878d290ad6 0x11a43a7471f8e7a 0x2ed426a8841108a 0x1c7c6c54a23884a) (w 0x2f0a38fc86510f6 0x11a441388632006 0x1eac3f5874f0b26 0x1b6438f8841108a)) (q (w 0x2194569874711c2 0x27c40d886ad03a2 0x2143bf89811556 0x26043c78c7105a2) (w 0x1e0a38fc0850efe 0x1c7c3c7874b1446 0x26040d882d10d5a 0x1e540428c710efe)))) (q (q (q (w 0x2143bf81cd196e 0x11a43a58b7e8e3f 0x1ab450e842509aa 0x94463882d10f2a) (w 0x1dfc2b4871f059a 0xb460428703010a 0x26f438fc28d144d 0x1dfa4c0c2090efe)) (q (w 0x21b43c64a23926e 0x288c1018e2e9557 0x288e04282d10efe 0x10945cd87511bd5) (w 0x1d467ef850f0f2e 0xb4404289810d59 0x20dc215882096ff 0x288e51182cc976b))) (q (q (w 0x3f7c4538ad50f51 0x36f45bf8a2304a2 0x20d47cf886c9447 0x288e6de8b7f1446) (w 0xb340e681c9172d 0x21b47538888972f 0x229c2de851b0a32 0x98c1338eb70bda)) (q (w 0x219439e8b9704a2 0xe04715451b9b7a 0x288c28d883510de 0x36f45bf80850efe) (w 0x20dc2e1883e8a37 0xb442c7851b1096 0x146e3c88dbd16fe 0x3cc454085730231)))))) (q (q (q (q (q (w 0x4240e8812b00d6 0x20d412888a68ae7 0x151c2bf81b1059a 0x17b6432871b10b2) (w 0x15cc444ce0f172d 0x1e5c042877f0bda 0x146e3c8851b16fe 0x13544318ecd1231)) (q (w 0x18242348e450b5e 0x15ce3f785470c1a 0xaba2f6c7510f1d 0xb340e881c90dde) (w 0xb4404289810efe 0x1d1c2f685728393 0x2dfc56988e110ca 0x146c16880851302))) (q (q (w 0x20fa168c1c904a2 0x1d1c168884b0ea2 0x94428d8b7f10ca 0x1dfc44487910392) (w 0x2143bf8569010a 0x15946978aee8393 0xb4627182091ace 0x65a0e4cc430391)) (q (w 0x20bc41a883710b2 0x9220cbc8331062 0x195c0e4451b9656 0x28c434184d48ae7) (w 0x3942128d9d0012 0x359407f8a1d01d2 0x7241289005018e 0x99c0d880b1032e)))) (q (q (q (w 0x1c720cbc5730f2a 0x151c2d8857f0eb2 0x1f243e087c50a1e 0x65a2b9c7c30f8e) (w 0x65e0d885730522 0x38f22b9c84d1061 0x216443c4197832e 0x20c441a88370b62)) (q (w 0x290426a45ed9066 0x3a45a083da8d07 0x3fc6768b8f145a 0x31c6b285ed0206) (w 0x1c7a2f6c2510392 0x1dca377c20909c6 0x65a38ec839037e 0x3e742f641978dde))) (q (q (w 0x3fc27f807701ba 0x359432b8ced0206 0x65e0cb81c9018e 0x138c0cb82090e3d) (w 0x373c0a68e12832f 0x1bbe063824a8bdb 0x1fb43f586f90fd1 0x2e9c27946f982ea)) (q (w 0x85408d8245015e 0x1bbc10ac2231b9e 0x1be43ab86fb0a1e 0xf8c08d8ec88e3f) (w 0x79c0f68c130492 0x18242a6854f09be 0x390c76787eb1cbe 0x1bec68e871f1082))))) (q (q (q (q (w 0x2b4c3ab87471392 0x146a2a6c6f910ca 0x5d43ab86fb042a 0x20fc15987f109be) (w 0x23ca10ac849108a 0x46c27885130a22 0x16dc19d81691f72 0x1824306853f0b72)) (q (w 0x137c3a3887513fa 0x1fbc7728e8f0a8e 0x15344238843107a 0x8560e48197042a) (w 0x1d1c68e8afb0f21 0x7246b288650e7a 0x23ca10ac21504a2 0x182419d83eb0b72))) (q (q (w 0x8543ca42b38c1a 0x146e0cb86ac842b 0x349c2a6c1b10599 0x219438d87970a8e) (w 0x146e3c8878f0a36 0x264a0cbc1970f05 0x392426c8deb196a 0x10941ba85e90b5e)) (q (w 0x3f7c5cd873d0e8e 0x7240cb817510ca 0x98c128821509c6 0x1e5c287851b04ce) (w 0x65e3ca87910f1e 0x3c7210ac1e70e85 0x6fc67f4263822a 0x16de1338f4c8a37)))) (q (q (q (w 0x1be61048d2f1921 0x2f5a38fc3cd08b9 0x3a47fd8d5d18ca 0x33b407f810309fe) (w 0x7240cb8567018e 0x354c05685088ea3 0x31c07f8b8b09fe 0x1d440e481971806)) (q (w 0x6246e882ae8ea3 0x357c5d44759859a 0x16aa3e1c045000a 0x82c21185071d22) (w 0x241e88d5318a6 0x3fc08180450f86 0x1d4437c8759018e 0x65c2b481970392))) (q (q (w 0x1d6633888968a0f 0x93a3e1c1bf1cf5 0x4ec17985352002 0x40c0048ba917ae) (w 0x195c70d80ff01b6 0x31843f347c7818e 0x211e5e682d88fdb 0x1d440cb87c70391)) (q (w 0x65e0cb85690a0e 0x65a283c4251745 0x16fc0e447519b0a 0x11dc3a747518ea2) (w 0x65c2b087508f8f 0x21e653a8b0c8ea3 0x40c80288a5200d 0x233c063865701fe))))))) (q (q (q (q (q (q (w 0x7243a8819705a2 0x15840cb88cf196e 0x65e0cb8565032e 0x65a0e4c26704c5) (w 0x5b456e42d18526 0x1dfc2df80848ea3 0x2dc457745bf85a2 0x2296802865e9113)) (q (w 0x229e3bf86570109 0x16fc45382671149 0x65c168877f010a 0x206c215883085a3) (w 0x29743f745bf9086 0xa846288118914b 0x11c441548a7854a 0xb6c08d898c9303))) (q (q (w 0x36a446e84b8943b 0x27aa46ec0d108e2 0x34425c4a238a8a 0x65c45382d094bb) (w 0x16dc174819685a3 0x229e0cb829305a2 0x197c1e885091aa5 0xa4c3bf8085018e)) (q (w 0x15a40cb88a705a2 0x81c72e408585a2 0x82c5e542d18012 0x2502284c3d118a6) (w 0xe04456465f8182 0x36f44c88fe6914f 0x25060428d7d097a 0x31e24c8c0851af9)))) (q (q (q (w 0x3c6c3c24afb81c2 0x19da595c7910f2e 0x36f40428941112a 0x251c0804677897a) (w 0x21824a0cafb1a92 0x1e5c3c787930b62 0x36f4432873d0f22 0x250433b4afb897a)) (q (w 0x1e0c0ba8afa8cef 0x8b451346778cee 0x2bee10489bd151e 0x8242718e67144d) (w 0x82453c891e96e3 0x2dfe5b8867694f3 0x1e0a5cbc32f0ad9 0x2145bf877f1656))) (q (q (w 0x2e8e2b587869657 0x2cac5bf86ad1f8e 0x2cae3c884bd1b7a 0x2dfe03180711f65) (w 0x131c20983751e51 0x356402680b51f6e 0x2dfc49281010206 0x219444986e50da2)) (q (w 0x10425bfc4bd1b7a 0xeb42348d571612 0x119c23180b500e2 0x34445cb8b2f0202) (w 0x12f46de8b7f01ce 0x29dc6a94b098f12 0x2c240048a778a6e 0x19dc5b8878302ea))))) (q (q (q (q (w 0x1bc6778b7e9613 0x40c0358108965f 0x2405e8b7f9c36 0x1e0c0ba8b09165e) (w 0x19dc5958b710f12 0x81c0608a7a8cef 0x29dc06389f29613 0xff42d449f38cee)) (q (w 0x35240568a2c9657 0x31c08180ff00ee 0x216a03bc67713e6 0x21b433bcea7195a) (w 0x93c0578c0093e7 0x1dcc53b8fcc965f 0x42c0868f3b0f52 0x3dda5cbc1bd098a))) (q (q (w 0x1fd400484b11d82 0x2e9e05a80c7017a 0x1c94768861108c5 0x2f0e14584e3009e) (w 0x3512258c4710961 0x1e125e5c28b052e 0x39432e4bcd810a 0x226e6b2889a97af)) (q (w 0x250635689411321 0x4125e1c2091785 0x310e4a38bfd80c6 0x1dfa5e1c0071785) (w 0x31865e689411e6e 0x3184085829d0ef9 0x31c63c88bcd00ee 0x170a43ec87d058d)))) (q (q (q (w 0x143c7f88769174e 0x19625d3c77f0ff6 0x66443687f308d2 0x1fec2878ba70fee) (w 0x31c3c4877f0c06 0x2140638dbd1ec2 0x25043bf8077097a 0xeb42348af88333)) (q (w 0x1a1a57cc46708c6 0x1fec4a687690a1e 0x2e9c432889c974f 0x1c46ab884f0efe) (w 0x1c042810500c6 0x2e9e2c789b2913b 0x6664a081991139 0x1e140868a8d0ebd))) (q (q (w 0x6660428199113b 0x6660cc8c790011 0x1094215841f0f11 0x42c06d877c98fb) (w 0x2143c28c6119ff 0x2e5c3bf4d1d8332 0x6844e3827c972f 0xe04338864b1386)) (q (w 0x3f7c79d865504a2 0x270e02b810d037a 0x270c00480d90f51 0x278408580cd0206) (w 0x31843bf8b971a3a 0x250463881990f0a 0x10443c44199810a 0x6643c849c3816a)))))) (q (q (q (q (q (w 0x271e2b5880a8333 0x3f1c3688ded0b86 0x2dcc20845c39126 0x170c36884690f16) (w 0x1e24301889310da 0x41445080b51b7a 0x250403b84bd00de 0x3f6c43645c38332)) (q (w 0x11c46d449e19f8e 0x27862b589e0972f 0xfac3578c4910b5 0x31867ef887b04ba) (w 0x46c12682510589 0x91c3fb498d931a 0x2632123c7df0f3e 0x21943ab86970df6))) (q (q (w 0xeb416d82470f1e 0x1e240638c7d0842 0x39c4f084250856 0x91e04280e501b6) (w 0x21b41c3838918c1 0x2504123438794aa 0x3052123c5c30332 0x170e21587f50182)) (q (w 0x170c487cfc7121d 0x241038bcb025a 0x94416845c38322 0xe1c2158789058a) (w 0x21443286970b86 0x64448742d18f1e 0x108450e8b2e8b87 0x243e0608c5318fa)))) (q (q (q (w 0x170c212842b0f12 0x170e3ab86fb0012 0x10ac3c4890f0011 0x1bec2e18387084a) (w 0xb443c783878eae 0x6644a08077010a 0x3ddc3fb4077848e 0x25122e1c86d05a3)) (q (w 0x271a487c077048e 0x2b40528c7d1f8e 0x243c1c380770012 0x2144a08199048e) (w 0x31e432e800880ef 0x33fc3c242478332 0x1fdc71887f2870f 0x240528b7e921f))) (q (q (w 0x1dc1238941870e 0x1e543c880850332 0xf8410c8e5480ef 0x21b47aa88690712) (w 0x3447788ac3058a 0x219434b84711ee6 0x6660ba88930dbe 0x30b210cc06f1141)) (q (w 0x141c22742478416 0xf8644986df10da 0x3d02283cbc316e1 0x1da4038894d1be6) (w 0x4144a586b50d92 0x132405a86e51886 0x1fec00384710962 0x36ba258c7f70ffe))))) (q (q (q (q (w 0x1fcc6a583830646 0x1da43fa83b90ac6 0x10ac258879f1d82 0x12c63ff87f70fea) (w 0x1eec264892b1e81 0x3b0a364c4bd0f7e 0x12f42b186c9056e 0x1d6c2b187a08d93)) (q (w 0x1e8c3d682b70856 0x1eb623887990f52 0x159428386c90f16 0xb841918ace8d93) (w 0x1efc3dd87b90ec6 0x1efe25e82b70f82 0x2194372829d1f45 0x25362b180769257))) (q (q (w 0x25342b287bf1255 0x12c43648dbd1d82 0x12f403b80850a0e 0x141e170880e8963) (w 0x1b2615b8b391331 0x385a258c4b10f15 0x1efe1ed82d507de 0x31c0388a79145a)) (q (w 0x12c400388a10432 0x21943a38fbc8963 0x264c436842b1257 0x241038bd3097a) (w 0x26365848008929b 0x166c17f85b503f1 0xee420780931826 0x212441f800909be)))) (q (q (q (w 0x1b8c235846d1042 0x224c368886d14aa 0x24aa0fcc7571336 0x7e42158bb508de) (w 0x3c420fcc4bd045e 0xa740fc492b8772 0x26444c68277129a 0x7e603b85650962)) (q (w 0xa2c0c3856502f5 0x12c403b81f90412 0x179c28a89f283f3 0x1d5c42e85b112c6) (w 0x1e2a258c8650d2e 0x141c41d41f983f2 0x26ca283cded0826 0xbfc560494d818e))) (q (q (w 0x20ec209841105ce 0x1c4d942e79bda 0x1b4423682e7016a 0xd4449886d14aa) (w 0x28ba4c8c7890856 0x1c4a647bf8f7e 0x26460fc86ad1322 0x11b417380b51291)) (q (w 0x224c4368a550da2 0x8643c4842b006a 0xb9e4c881f90d5a 0x3df24c8c1bb112d) (w 0x284425e8fe11d82 0x1c768856303ce 0x224c35e886d09c6 0x1dfc3c4842b112a)))))))) (q (q (q (q (q (q (q (w 0x97465649c7810a 0x12d43548b8510b6 0x1dc3ef85630fc2 0x11ac44988c90efe) (w 0x21444a886d08da 0x29ec0f38a1093c3 0x7e43bf89e1018e 0x2adc25f88e893c3)) (q (w 0x224c35e85630fc2 0x295655b8786943b 0x79c16d8a111439 0x31f453d8421075a) (w 0xb9c4e38425018e 0x7e444a877f00ee 0xb9c4e389e1010a 0x1dc2b281f900ee))) (q (q (w 0x18ec32780ba85cf 0x37b463a801305fe 0x18d44d980930f26 0x11ac44986d1045e) (w 0x1b9426684c908da 0xb9c3c4889510ca 0x1d7a009c08503f2 0x2b5c71440bb9322)) (q (w 0xb9c00980090182 0x3f2c63e401380ee 0x10ac3c480c70842 0x4e0fc8013084a) (w 0x241058ad70b59 0xb9c00984e303f3 0xb9e2b280768027 0x3c22009c78b0026)))) (q (q (q (w 0x37c44b18e5f085e 0x5d443286970962 0x27cc3538f4e8963 0x37c423c8963195a) (w 0x1a5c215886f10da 0x5d444986d110ca 0x2142b28d7c8c6b 0x2fa450b464f80ee)) (q (w 0x179c18389f28d4f 0x6cc39e886f0d4e 0xb1412e885b036e 0x103a353c8650d2e) (w 0xcbc35388211c2a 0x2c8c00488930da2 0x11a42308463075a 0x193c173877f10da))) (q (q (w 0x3594327cbcd0026 0x20fc78888489323 0x13c14581e70d4e 0x118423183ad065e) (w 0x21b43ab84691336 0x2f34009898d0efe 0x1dc2b289910c9e 0x258c33b860a8c9f)) (q (w 0x10ac25e8bb51c66 0x21943a38697085e 0x1a9e4e787968cef 0x79c2cc8be9101d) (w 0xeb445d804f0516 0x182c234846108c6 0x21943ab899b0e8e 0x6cc0db85e30f2e))))) (q (q (q (q (w 0x2c244c6885b058a 0x1dfc43286970cee 0x2f3400980851afa 0x2dcc60946778c9e) (w 0x38cc72f84df08d2 0x21265da8819103a 0x212432f82190011 0x4c25e86771136)) (q (w 0x193e327842b084a 0x11a44cd87090d39 0x1ffc436875715a6 0x270c08246778ff6) (w 0x21261d686d10092 0xbf43c986eb0b31 0x6cc42483c505b2 0x13c14581e710b6))) (q (q (w 0x2c8c12e825f0012 0x118c6358b85075a 0x11a419f899b08c2 0x21b443788930eae) (w 0x193c6be877f0cee 0x19de04280770026 0x329c36084df178d 0x266c16285e304ba)) (q (w 0x216c43287570d2e 0x10ac2238819103a 0x137c60946eb885a 0x219434b82c50bc6) (w 0x119c1d687930f1e 0x11841d68d88903b 0x372c1ba858c9093 0x11a422a86130c92)))) (q (q (q (w 0xb140d885e31092 0x13c14581e710b6 0x1d5c34b899b103a 0x1bac4c6856310ca) (w 0x10946be877f0f0a 0x193c00980850cee 0x193e03b856500ee 0x1e5c3c784b10f25)) (q (w 0x193c3bf87850f06 0x258c78444b1810a 0x19de3f4883f1bd2 0x12c603b85650961) (w 0x11a43c7869d0f25 0x1d5c4cd801310da 0x22542588ad30e12 0x2532258c0850c9e))) (q (q (w 0x10ac3c484250cbe 0x1594009864f0962 0x19dc6a544b180ee 0x1f82327c78905c2) (w 0x22ec70a87f30c6a 0x1b4420782ff0c9e 0x224c436886f0d2e 0x1e24215844710ca)) (q (w 0x1fca31ac8950efe 0x2524004464f9a96 0x2dc417386348cbf 0x118c1d683d3079a) (w 0x12c42c7808508c2 0x31c20f42e78026 0x10942158789079a 0x4c258863590da)))))) (q (q (q (q (q (w 0x1ab2173c2e708d2 0xb9e25882e716e2 0x2a9c5e98e6d1785 0x12408246778412) (w 0x1e2420880b508c6 0x22541e688930da2 0x11841d680850cee 0xf343c4842b0012)) (q (w 0x12c4173846107a6 0x11a431a469d8026 0xb9c33b88950d3a 0x159404280130962) (w 0x3944a2801380ee 0x15943d642e78026 0x1efa258c0770f16 0x21b425880c70ac6))) (q (q (w 0xb9c03b8e070b86 0x12c600988eb010a 0x26ca2e1c3231015 0x10ac3c480c70aca) (w 0x12c617380770962 0x2ac2b28b3117bd 0x3cbc3b74635814a 0x12c431a80768cef)) (q (w 0x3e343ff44b18026 0x4a31ac7fb0fbe 0x3f82258c4b1122a 0x1a760f380db0ea2) (w 0x138c25e80091da2 0x22543bf886d019a 0x3dea375c7890856 0x2b42d585af10fe)))) (q (q (q (w 0x225437580ab014a 0x2142b2878909c6 0xb9c258801300ee 0x7e434e8a7a8dd7) (w 0x1dfc27180cd018e 0x4c06680c707c2 0x21444a84bd0dd6 0x159417384b10f16)) (q (w 0x2b42d641f980ee 0x244c0fc42e78156 0x12c427182e70026 0x4343af40138026) (w 0x31e444e800883f3 0x29ea1f0c013010a 0xe1c4e580090156 0xe1e1f08013010a))) (q (q (w 0x1fcc258c4df0571 0xf8234ec7ff0fee 0xe1c00980851282 0x3dd21c3c7950027) (w 0x7b408f43e1877a 0xb145b5827c823f 0xab2375c69f0d22 0x2da455047519aa2)) (q (w 0x207650c87288f5b 0x93a424c0051801 0x10840148849050a 0x1eb406484391c96) (w 0x3312424c6430e52 0x1ca442480c90872 0x212406180fe9093 0x10cc48d85da9093))))) (q (q (q (q (w 0xf347258cdb1c92 0x21263d688490e52 0x21fe3d680c913d1 0x1cc60080e91141) (w 0x15b40648005026e 0x138c42487ad10fe 0x32400289609137 0x226c2b284e31092)) (q (w 0x3a407f48498f5a 0x21263d680c91092 0x142c2b085350499 0x302417983cd09ca) (w 0x324424813b16f2 0x14d643f8a7f0f5a 0x1467383db1489 0x212600289a08f5b))) (q (q (w 0x118a3a9c753139d 0x24073832f1346 0x14d4004487f8a6a 0x138c123887e9137) (w 0xc3c16c487f9542 0x12242438485161a 0x1ca412088bb08ba 0xf342d682470a6a)) (q (w 0x242438984913b 0x14d4394889d1456 0x28ba44ec3cd048e 0xf3429a889d018e) (w 0x2c3243fc87f09c6 0x227621c843316ae 0x190a475c5c915d1 0x16b248dc87f018e)))) (q (q (q (w 0x224a0c20b07a2 0x246c29a8941122e 0x29fc271887f0c86 0x81c5e9487f90fe) (w 0x1c0768b14922f 0x25362b589b29237 0x27aa4c2c56b15ad 0x122455e83c514de)) (q (w 0x39c32c498d8e52 0x38c4c284608cb3 0x2a844d186591136 0x31c48a80fe8cb3) (w 0x196629a86591137 0x190a4c8cb1b0755 0x2ac45046438cb2 0x15ac2118a7b06e2))) (q (q (w 0x240638535130a 0x25321b8c6430a6a 0xdc400380711baa 0x21fc29a8643018e) (w 0x93c0d688a086e3 0x1efc0578ad7015a 0xdc448080c7145e 0x6b629a887f0cb2)) (q (w 0xf3a1b8c0e7167d 0x3b423143cf8182 0x6843bf432d865a 0x6b62b381ac8c87) (w 0x6f42bf46599542 0x196429a889a90ff 0x1aa40b381108a6b 0x6b429a8a7e8cb3))))))) (q (q (q (q (q (q (w 0x824072893a835b 0xd3c5d945359baa 0x2e2a44dc4391482 0x2dd455e490189fe) (w 0x27ac578898c9277 0x1d4c34a494d8e52 0x25323a9c25903e6 0xcbc48d494d935e)) (q (w 0xe342e68910865f 0x23e4394491b872a 0x146e02e851a930b 0x2e524c6c1070ebd) (w 0xf2c55e49a1818a 0x33b400449b385ae 0x271e4d184d69387 0x1df24f0c0bf18ad))) (q (q (w 0x159c271498d931a 0x27ce7a5827e93d7 0x224047818b00a9 0x23fe67888fe8317) (w 0x169a50ec2f117f1 0x28ae2fd8a9714ce 0x1f3c3b28a210fb1 0x299e6f587f0948b)) (q (w 0x271c3944acf8fd6 0x2d341e38b10938f 0xe343414af18872 0x268c3948a7f138e) (w 0x1e42341ca990f12 0x241c0804a7f872a 0xff45948ae89533 0xb1a574c43907e2)))) (q (q (q (w 0x185c51a87270d42 0x7144e383750c36 0x2a7406581028c2f 0xf3452d893a8c37) (w 0x1a0c4e387291d1a 0xe7c52d8bec8e4f 0x1a0c3c889c70e52 0x2c56185841c9623)) (q (w 0x1d7c0e287530f05 0x1ca23a9c1ad0f02 0xd0a45ac683116a 0x1de43f787af020e) (w 0x22d407480df0ea6 0xeb41e2839b0f26 0xdd439489a31276 0x2c443938683138e))) (q (q (w 0xd0c0d387848687 0x265c16643438f2e 0xf1444d894c8e4f 0xd0c244893b079a) (w 0xd0e34189c70e52 0x1ca23a9c985138d 0x207245ac9c714fe 0x271c394838d1482)) (q (w 0x2c6a1a1c6830686 0x271c2448a5b1d1a 0xd0c21c84d50e52 0x2a841a1c6830e52) (w 0x185a45ac8b5103b 0x37c3af877d020e 0x1ca41cb83cb08c2 0xe441c682d9138e))))) (q (q (q (q (w 0x207445a89c70e52 0x69c3c289a30d06 0x1e0c20087928c2f 0x6b41a187891e6a) (w 0x6b40d387850f02 0x69e3cb87950c2e 0x69c074836708c5 0x271c40e89a30d06)) (q (w 0x24441fc84d4834f 0xe341ca81a714e2 0x271c39489a3103a 0x20743a98d1a834f) (w 0x2a1a0d3c1a70d06 0x2a320b2c16b02ca 0xfc457241ad81ca 0xd9e03a81048687))) (q (q (w 0x27543e64395818a 0x189c30f88448803 0x204c25c882c8c2f 0x1ca65c4882c8d07) (w 0x10823a9c1070ef9 0x381240ec023003e 0x1fcc40185470c42 0x69c3fe879f0fee)) (q (w 0x187c3108842916b 0x25364d784d89277 0xbe24c2c175156d 0x31c4508421103a) (w 0x26147d88e7a932f 0x268e0d381750f0e 0x200c3e8810d0995 0xb12086c1a7106e)))) (q (q (q (w 0x1d1c6f549c782ea 0x2a860d38df094ff 0x1e42588c1a716a9 0x2ce63a38b319bd6) (w 0x69c59fc0d118f5 0x1d225aac323169b 0x2dc60d3862102ea 0x3ff41c08bab0e99)) (q (w 0x32223a6c1a7104e 0x23446544b7382da 0x15841a184ac96eb 0x39821a1cd9b1462) (w 0x2dfe0d381751e92 0x2e265258a751b25 0x2e225c5c16d0e05 0x20740044b8996ea))) (q (q (w 0xb4c16a84a4972b 0x150c5ad844c9757 0x21c4191816d1b66 0x21c60d3870711b6) (w 0x158457283ad1309 0x2e243e88bab08d2 0x132a5adc78b0f0e 0x69c1c1805d1faa)) (q (w 0x7e60fc878c9787 0x2a025e5c32318f5 0x28244d18a270362 0x9dc3bf8971010a) (w 0x4624d1c1a709c6 0x268c14f8bcd9d0a 0x15842b282a313c2 0x2fa60f08cc09347)))))) (q (q (q (q (q (w 0x12941a683551346 0x138c5728a75075a 0x2d6c15185610abe 0x2e245d584a908d2) (w 0x37fc086877a9347 0x494336410d906e 0x944583466d834e 0x2d6e26e8878960f)) (q (w 0x2fa25c4ce85196d 0x2fa61aa8353069a 0x1e425fcc52b183d 0x268e23489a316e2) (w 0x23a236bc1a70dad 0x1d1c20e86b505b6 0xe0436b8deb075a 0xbe666282f896e3))) (q (q (w 0x13625bfc0d116fd 0xf441074c2d8742 0x12746dc85f69887 0x21c43a34c578932) (w 0x15a409e4c619bd6 0x1494176859d0bfe 0x4f662b8ca9108e 0x69c13b8f871795)) (q (w 0x2f2e05387448b3b 0xbe606382f90841 0x2b4262bc1a71dc9 0x13e42d24c718546) (w 0x29ac6cf44f98bee 0x13e420e4a6b84de 0x1e5a63ac3f107fa 0x35e43bf49a39346)))) (q (q (q (w 0x185e30b884a98f7 0x20443d0861f16fd 0x2dfc3be4c7d900e 0x275c5aa87ae998b) (w 0x331449d861f0aca 0x38dc3c58c7d04ee 0x31f64d184690872 0x268c1fb8bab0889)) (q (w 0x151c4184cc598fa 0x24b43068fb519cf 0x20c2678c1a715a6 0x21c459c4c6198c2) (w 0x1d363a688229673 0x1e1c3a68b391189 0x268c21284690ac2 0x36ca3a6cc7d0fa2))) (q (q (w 0xeb40f3844d11be 0x182c2d785a50b4e 0x69c19188710e8e 0x1f442b2877f09c6) (w 0x11a46784b398f0e 0x1f4459c842502ea 0x268c63e874d0f0e 0x20223a6c78b08d2)) (q (w 0x367a59ccb8918c2 0xa8c08c81cd839a 0x111414f8b390efe 0x12a441183f708d2) (w 0xeb45d44b399756 0x31860d3844f0012 0x355c64b8fa7002d 0x69c44988c9098e))))) (q (q (q (q (w 0x33c62a38a04802f 0x11a414f8b89002d 0x188c1aa834d02ea 0x12945d584a9084a) (w 0x31f46628b3907ee 0x209a00bc74d1346 0x32d23a6c8070702 0x2ce614f89a39f4e)) (q (w 0x1e5a63ec3231509 0x31c3334017802e 0x1632662c9e1083e 0x125c4a64a439486) (w 0x288268dc01719ff 0x2094413876f0a1e 0x261438d882b0fee 0x34760d3817510ca))) (q (q (w 0x1fdc3d28ce30edd 0x5d432a89850d42 0x3472671c6ed034e 0x1e1c671877f0ad2) (w 0xe6c185841d075a 0x125c2348d1b09b2 0x338e00b849f11f6 0x346e415862b0fed)) (q (w 0x25be4b78c050ff9 0x301600b8ce319fe 0x31c0778f5b0841 0x11a455b4997932e) (w 0x1e1c4ba878b19c7 0x138c66283ad1a3b 0x301413b81750ac2 0x3ebc52e87a69a4f)))) (q (q (q (w 0x2b4c44986d91192 0x29764ba81a702ea 0x1e9c740816d167d 0x29743c34b3f834e) (w 0x21443d34a5d8f16 0x107406882db0f56 0x1b6435e83ad0972 0x5d45698893130a)) (q (w 0x208a428c1a70646 0x34be3fb87a50216 0x25d43c38a5d10a2 0x201c56187a094bb) (w 0x11a452e4d459012 0x338a52ecd27180a 0x128442383ad12ea 0x1e2c0ba87870946))) (q (q (w 0x128600b8a5d180a 0x347252ec1a71f5d 0x33141d68c0502ea 0x128613b84a109c6) (w 0x301633380a70b59 0x1ac2671c49f0f19 0x7e43c246b185a6 0x349e0de82c29a3b)) (q (w 0x138c2d382411455 0x24e447d852519f2 0x10826a5c5c70bee 0x9c227ec0c709fa) (w 0x17dc49c84fd044e 0x169a27ec5c7152e 0x13f42718997115e 0x1ac449c85c713c2))))))))) (q (q (q (q (q (q (q (q (w 0x5c2508d4b04ee 0x169c1e8874489fb 0x149467c84e31b96 0x24e413b84fd175e) (w 0x5c25085c70bee 0x18b431887fc8943 0xa844cb820e89fb 0x138c2d283d10b4e)) (q (w 0x5c25082770ac2 0x1d1446886b08e8b 0x25cc42888088e8b 0x10742818cc490a3) (w 0x355c0848648932f 0x69c0ba897310a2 0xd540048a7d0f16 0x265c1f884a7069a))) (q (q (w 0x278413b846917ee 0x138c78385a690a3 0x21413b89e110a2 0x1d1447d81a712e6) (w 0x2dca428c0170942 0x1c324cbc1a71e96 0x3ec43e1470d82da 0x265c4c288270ede)) (q (w 0x20323e1c1a702ea 0x209a4c2c8110c4e 0x1c344cbc82b0c4e 0x13743bf87c3130a) (w 0x83c1d685a7151e 0xe6c18580c7083a 0x9dc4f084d92012 0x1692386c2d50542)))) (q (q (q (w 0x15a42718a8f1886 0x214438686b08f87 0x128400b84690e8a 0x5c15384a08e1b) (w 0x2adc3c5470d8e1a 0x21460b6877e8e8b 0x20e2386ca1f0e19 0xba25b9c83d0c4e)) (q (w 0x128438685c7152e 0x10dc47d44a1802e 0x310e7b787f28e1b 0x1c341fb86b10889) (w 0x338c662c0170942 0x301451e4ce3802e 0x2adc2a183ad09ba 0x9dc0b687870646))) (q (q (w 0x5d4569870908d2 0x2043b44c05834e 0x31c27f80fb03f2 0x23242638c050a12) (w 0x1dfc32a889310da 0x5d44ba84250aca 0x127c25181a708d2 0x3314250801719c6)) (q (w 0x10947db40fb8f16 0x3ec250817508d2 0xac3bf40fb99c6 0x5c1538cc48057) (w 0x159468340fb81f6 0x290c10785f50a56 0x25642d2822307a2 0x171c13b856109c6))))) (q (q (q (q (w 0x129c1a9834d002e 0x128407d843907ee 0x192c43889f2841f 0x13fe0b686f10dca) (w 0x13242638fab1885 0x3512438c1a709fa 0x16941d6844d0646 0x13fc3bf856909c6)) (q (w 0x83c43886e511b6 0x10e42e38d2b084a 0x11a400b84a101f6 0x3eac263420f834e) (w 0x1672438c1a70f0e 0x18b440687ab01a2 0x389a27fc4ff10e2 0x15a413484e31fba))) (q (q (w 0x171c74382a10f86 0x138c2938d808b3b 0x16743bf47c38232 0x34ac1078e8709fe) (w 0x5c212827708d2 0x2ebc3c584a101f6 0x128407d843b002e 0x46464b8d9e802f)) (q (w 0x83e316879081f7 0x259c425862b1005 0x13fe44a8ab68943 0x1676392820915d9) (w 0x2b92438cd930951 0x366c43883f10ac2 0x225644c844e90e3 0x16743d98ad30db2)))) (q (q (q (w 0x2c3444e8565075a 0xfdc3c1856109c6 0x12a400b846910e2 0x31f2438c1a70942) (w 0xeb43838b0d09ba 0x1fac56786d70e8e 0x259e25087e10fe2 0x27ce0d38f351709)) (q (w 0x1d2640187490ff9 0x27ce0d384a113e6 0x3024521c5350011 0x1ecc4f94acf98a6) (w 0x31c5e749f388d2 0x24061048ced1202 0x5c4b3856913e6 0x1d7a4f9c87108d2))) (q (q (w 0x1df40838009035a 0x1e4436b8796835b 0xbcc0628423075a 0x1d22576cced035a) (w 0x128457681a70942 0x40c033898c8e93 0x6b667681ad018a 0x1e1c48087b30e91)) (q (w 0x21c44b3856913e6 0x16723a4c469002e 0x334630490195f6 0x252c07f81030db2) (w 0x364c143889d15a6 0x27ce0d38b0d07a2 0x1d2427189010ada 0x21c44b384a10952)))))) (q (q (q (q (q (w 0x3eea3a4c469002e 0x2c2a3a5c1a70e96 0x3fd455b87090b5e 0x2b92438c32315a6) (w 0x29d4219841d0a06 0x12a46cd874907e2 0x240600b87828e93 0x2e924b3c3f11631)) (q (w 0x1d243c54aed870a 0x2bee15b8e948e93 0x3fc2b084e31139 0x1b6425c80cd0686) (w 0x11a42b287b515a6 0x12a400b87e10fca 0x69c4384343834e 0xd0c3f58d650f6b))) (q (q (w 0x1fbc30f81970f96 0x11a43f287e10fe2 0xd0e0d38749002e 0x21c62998ae30b19) (w 0x21c244ec61f0f29 0xd341a9828f167a 0x366c2b08967095a 0x21c625487490686)) (q (w 0x21e620e850310f1 0x8742a8837f0aa5 0x182c2de85bb0f22 0x69c43287470c1a) (w 0x8743da8842843b 0xa3c08c874b0282 0x3140048a7d1506 0x11a458685030846)))) (q (q (q (w 0x33b414385691b36 0x10942568355069a 0x1e5c25486f91b26 0xfc42198878843b) (w 0x876254821d095b 0x8741d68b571129 0xa1c2348ad30db2 0x12a437c84ad1b26)) (q (w 0x24ec30b421d834e 0x27ca10ec21d095b 0x259c2b681a7032e 0x21c4256821d09c6) (w 0x1d241a18d9b08d2 0xd920cbc78b0952 0x1fcc3b4832300ba 0x2bc46c9421d834e))) (q (q (w 0x65c2548d9b0872 0x1746b486968687 0x15463408afa8a07 0x364c21c8c7511d5) (w 0x65c21c8d9b0686 0x4943b241978952 0xc8c5e143438ee6 0x16ee1f88b2a8953)) (q (w 0x12a63f984a90ed1 0x247a30bc89f1375 0x1f82340c13b0192 0x1ecc52a44ff89fe) (w 0xeb425084e30b3a 0x159427f84e3161a 0x11a42508b0d075a 0x15842718a75002e))))) (q (q (q (q (w 0x167621c8b7489ff 0x2aaa37cc7d1156d 0x1be41d68ae5084a 0x1ecc3c381a70fa2) (w 0x16745d5856508d2 0x1be627f81970ac2 0xbe410480c71609 0x2c9c7608d1c85f3)) (q (w 0xa640628b5d0516 0xbe437c810101fe 0x16745d5856501ba 0x158427184ff1202) (w 0x2d5c58242f9832e 0xbe617c878a89ff 0x2c341d68d65156d 0x187c2b084e314ea))) (q (q (w 0x11a43f087f10fde 0x65c17c8291002e 0x1be621c894c8b3b 0x2fa474188cd1121) (w 0x1f9c25286230302 0x1fc43bf83230df2 0x29d414881a70fc2 0x5c2b2856109c6)) (q (w 0x60617c81970b3a 0xbe40c082910fc9 0x211a0c0c197002e 0xbe624c849d1c6e) (w 0x1c6c3a386071739 0x151c38787071192 0x31f2252c1a70702 0xbe43f384a516b6)))) (q (q (q (w 0x1fac3f786d7075a 0x128423487e10fe2 0x11a455b874a894b 0x31c3d983ad0942) (w 0x32a417c82ed0842 0x1c92176c5691c6e 0x2d7408042f9943e 0x168c07a82990516)) (q (w 0x604252856910f2 0x11122cec017032e 0xbb45d5859d07ee 0x2952176c1970302) (w 0xeb417c87b30942 0x15a41768a75161a 0x65c00b8469094a 0x10e409e42ed8302))) (q (q (w 0x37aa09ec499093a 0x20dc4188c7d134e 0x6f41c089cc888b 0x1f7c3f587e70efe) (w 0xd92250c7e10fe2 0x20da252c1a70646 0x3b044d8459d99ce 0x6f44e68d5701fe)) (q (w 0x204c3f9880d0f72 0x2dc43fe46079012 0x1a8437282c3021a 0x94425286bf0d6a) (w 0x167c20e85fd05b6 0x3b0414586ed0b46 0x404004805716ba 0x137422287d113c2))))))) (q (q (q (q (q (q (w 0x181c29387b30efe 0x17f623480170942 0x82457a81330491 0x5c25085fd0c0f) (w 0x3b040ce45fd88d2 0x11140d38ced0012 0x1f442fe84250f0e 0x46430387b301ea)) (q (w 0x13742508299052a 0x5c0c08197027a 0x6762b482ed08d2 0x26ec2d18ba90201) (w 0x128407a819d0006 0x4f40c0801708d2 0x6762b4819705da 0x20c40fc85511bd5))) (q (q (w 0xa563e888370ff2 0x69c265893d0951 0x1e445b88802888b 0xa546ab844503f2) (w 0xa2c44f8ec10dda 0x1dfc3e8810116ba 0x46214ac2990f66 0xa6466182951842)) (q (w 0x328c293850a852b 0xa5400182f30232 0x330c3c380f50532 0xa56234813d0f06) (w 0x24b4464860b0219 0x46c0d086690cde 0x1bb429385af0a16 0x2d5c76081190b4a)))) (q (q (q (w 0x3fc30b80570832 0x1dfc66187d10202 0x13fc554410d8f66 0x4d428544a18412) (w 0x43417981190a4e 0xa5407a82990942 0x15a40ce87831986 0x5c23482ed027a)) (q (w 0x3d63c58181032e 0x5c07a82910f05 0x227c14540f5832e 0x197403981ab021b) (w 0x1e0c2b680dd1976 0x65c0c080f5002e 0xfc41fb8ae481eb 0x4f612c8a28826b))) (q (q (w 0x60641c81250fb1 0x65e7c28f25106d 0xff461a8a971cf1 0xff4534419d87e2) (w 0xa560d387568357 0xbb607a870d19fd 0x15a43d9896f0e89 0x11a43868847075a)) (q (w 0xbb43c384970936 0x2d45ec42f381ea 0x195451e85ad0d0a 0x69c2348ab7075a) (w 0x128650f85a487fb 0x143c08381c515d9 0x1e9441288270ede 0xff441544a9956e))))) (q (q (q (q (w 0x12a41fe87f689ff 0x12841d68c2d09fe 0x138c4b7849b13aa 0x3d4234870d11f6) (w 0xff6179878705da 0x18744c78c2d1489 0x1f5c3e687d90a1e 0x23ec38683fd0fb6)) (q (w 0xbcc176896f01ea 0xad43c242ed834e 0x240414382ec85e7 0x2f547b280fe85db) (w 0x2b4c36c84b9019a 0x69c2348ab7075a 0x12864ba825907fb 0x12a61c0810b0c91))) (q (q (w 0x69c3d78843106a 0x223c2b487bc89ff 0x1e9441388230216 0x11a427f82590942) (w 0x1e1c3c2897501ea 0x12863c0856105da 0x1d5c0d883b30279 0x202c7398c4316be)) (q (w 0x20243f988110f9e 0x2b9a27fc1a712ea 0x69c55b886d075a 0x25c21686a48aa3) (w 0x1454264806100be 0x23240d088a30476 0x1a7c39f867d027a 0x49416486970d36)))) (q (q (q (w 0x43209ec1a704b2 0xff2086c06700c6 0x4321fec97513aa 0x44c54d89c516ba) (w 0x1634299876f02be 0x42c09e81b10376 0x20ac3fb88251046 0xcdc48083fd0f4a)) (q (w 0x1ac42b2877f09fe 0x2ef4253834d06a6 0x25d423480f509c6 0x1542086c4a105da) (w 0x1e6c3ea87cd0216 0x1dfc27f810d0fa6 0x11a435889750aca 0x2ef42538353069a))) (q (q (w 0xbb407a84a109c6 0xeb45738fde821b 0x20bc4978831156e 0x15440d38975106a) (w 0x1a84162413d92ea 0x208c12c8da90de2 0x4f441587f7104e 0xff4697413d92ea)) (q (w 0x1e1c07a86b1027a 0x11a417684a1021a 0x1f3425487d8827b 0x1e1c09e879b0faa) (w 0xbb44ba8469021a 0x4364808287034e 0x3d4086829d1201 0x4f60d38864821b)))))) (q (q (q (q (q (w 0x3d408682931201 0x57e0d38ab4821b 0x30f2176c4391a95 0x2d5c07f43fd82aa) (w 0x16940938a69085b 0x24042b2856909c6 0x43417686b10b8e 0x10b451544a181ea)) (q (w 0x292c093c5a5024e 0x3d408689010b8e 0x6761fb819c885b 0x78c0ad8b8f0115) (w 0x56e27b81191cfa 0x355c48484450fed 0x69c37684fd0212 0x7e4281899883c7))) (q (q (w 0x1dc46a68e811516 0x1e1c0f187f91062 0x39f42fb8251084a 0x1dfc2e384f702b6) (w 0x10b409381a70ada 0xa5c250846914b2 0xd541a685c70536 0xbb4480819d094e)) (q (w 0xa4c6b280f5021a 0x240414e80f51202 0x1d04226410d81ea 0x2b3a093c1a70646) (w 0x3d417c84e30e1a 0x290a0adc901021a 0x67608689010d02 0x24040ce84e305f1)))) (q (q (q (w 0x4340ad8509021a 0xa6c303811882b7 0x2d5c125419d852e 0x348c0ce84e283c7) (w 0x3d4086815b1202 0x2b9409a8bb881eb 0x285c408410d81ea 0x1f1c4f28742826b)) (q (w 0x6760d3840e82b7 0x1322176c1a70999 0x69c22842f9834e 0x10b60d3844e881f) (w 0x132a222c1a70899 0x69c263444d834e 0x104e0d38412889f 0x104220ac1a70829))) (q (q (w 0x69c2294411834e 0xd860d3836088a3 0xd7a1b1c1a706c5 0x69c1b2435f834e) (w 0x114e0d3886c86cb 0x21aa250c1a70955 0x69c35144a7834e 0x12ae0d385ea8953)) (q (w 0x1952263c1a70eb9 0x69c56944c9834e 0x13360d388928997 0x2b2a27fc1a70c39) (w 0x69c31f4503834e 0x14ce0d38adc8a13 0x164a2a8c1a71781 0x69c5a54593834e))))) (q (q (q (q (w 0x17f60d38b7c8bd7 0x2cca303c1a7177d 0x69c5c0461d834e 0x19560d3886e8c7f) (w 0x239233ec1a71bdd 0x69c64e4681834e 0x1a7e0d38b9a8d37 0x304a351c1a710ed)) (q (w 0x69c5f146b1834e 0x19260d386488daf 0x2352378c1a710f5 0x69c3aa46f9834e) (w 0x1cfe0d38e5e8e0f 0x2d7a3a0c1a710d1 0x69c7524745834e 0x1d2e0d38e8e8e93))) (q (q (w 0x28423aac1a71dad 0x69c59d4757834e 0x1ece0d38f1a8ebb 0x2d823dac1a710b5) (w 0x69c52747b9834e 0x1f460d38cf28f8f 0x19e23dbc1a70f6d 0x69c6444679834e)) (q (w 0x216e0d38f94908f 0x398a432c1a71ee5 0x69c7b04869834e 0x21b60d38f6290d7) (w 0x3f7a058c1a70161 0x69c7fa486f834e 0x1a1e0d3868690e3 0x12ea43bc1a71691)))) (q (q (q (w 0x69c1ab44bb834e 0x21e60d389ac86af 0x21243dc1a715a9 0x69c0094085834e) (w 0x1b260d386c88027 0x141a448c1a7121d 0x69c03b4507834e 0x224e0d38fc680ef)) (q (w 0x3cea44ac1a718dd 0x69c57c48cd834e 0x6660d3819891ab 0xe1a472c1a71709) (w 0x16c56041a7834e 0x1c8c1b2837b00b2 0x43202cc2e10646 0x14ac647405b94b6))) (q (q (w 0xdee13685d4821b 0x1e5a1c3cee70b19 0x104a2eac7850c4a 0xb843c748eb8da2) (w 0x242607484629203 0x2d620f1c1e30b55 0x22fc61845ab8e32 0x89c61547198b8e)) (q (w 0x2f8421e84d2917f 0x2f8421e85c90e76 0x29842c6473b8f26 0x24f66d987de921f) (w 0x44c0aa855f0b19 0x12245258b5882ab 0x23ea4a6c5c7092e 0x253421c85f70a52)))))))) (q (q (q (q (q (q (w 0xa8c6c8494d8b8e 0x29d452d80f50b56 0x43446885631496 0x1e4c39d894d0baa) (w 0x16ae3498118821b 0x3a145ac85cb0be6 0x1e4c4a685d51496 0x1cec0868439087a)) (q (w 0x1cec086843f1472 0x9fc46f869a821b 0x10541dc878a8e77 0x1bfe37f86d111bf) (w 0xc8c41288ad1029 0x7c424494d86c2 0x259e2448bee9093 0x1be24b7c063010d))) (q (q (w 0x24424ccc32302da 0x17ea4d3c39115d2 0x1ba24d6c2651b8a 0x23d428549c58526) (w 0x397247ac5271842 0x3041e442018402 0x27560648ca48793 0x27861bb846d0899)) (q (w 0x14c24f2c4691bd5 0x27435249f399f2 0x2b5c5174a1187c6 0x19c47a84a17800a) (w 0x23242274a298d42 0x28ae314842b099a 0x4f4350874717d5 0x28e631281750992)))) (q (q (q (w 0x21aa51ec92d0995 0x5b4299486b856e 0x260e4c18a7a8a67 0x290e10380a50515) (w 0x3ac522c0a91339 0x273623b89cc949f 0x934125813712b5 0x296666881ae94ab)) (q (w 0x61c14582070dcd 0x9ac12546e781d2 0x22b44918be694c3 0x92c0c389549517) (w 0x2556104891f154e 0x57a1a4c34906e5 0xe745d04a9b8772 0xee4228439d8746))) (q (q (w 0x1e1431787908747 0x2ad631587949557 0x134a565c4df1705 0x2b9402d8db11606) (w 0x1fe2567c5630ac2 0x13f627e88310c5e 0x1fec3ff867f0f99 0x20cc33f87d495a7)) (q (w 0x18c4569467f905e 0x27442ea467f8cfe 0x2ad655a878495a7 0x1e9c1dc80d10e75) (w 0x2b4a39dc6311066 0x3342164ad58a56 0x20bc31887fa95bb 0x1cec5a6879e95c7))))) (q (q (q (q (w 0x137c31888328e77 0x5b4571853f0c6a 0x18c43e6463591c6 0x7cc3f54ae78faa) (w 0x20cc31887fe95d3 0x2bc657a867e95db 0x12e257ac5631555 0x3443878af98dbe)) (q (w 0x18c43cf87f30d3a 0x301c00b84a3167e 0x239c4ba8af50baa 0x202200bc16d08d2) (w 0x1a7657a87f30c62 0x17c00783bd1725 0x225c0cd819d028a 0x1c2c338891d0df6))) (q (q (w 0x18640b686350e22 0x13f42b789750bba 0xb8457684df04ee 0x3f020a2c69d15c6) (w 0x239c3808aed0b8e 0x1a744ba84250baa 0x183c5f946359e8e 0x9ac45747018b8e)) (q (w 0x169411080af0232 0x2c0e4ba85d512b2 0x17742fc825115e2 0x292c2b0856f12ea) (w 0x238c27e85650efe 0x2bd43098bf295e3 0x284c5734b058baa 0xeb40ce86d30d0a)))) (q (q (q (w 0x25642d2872503ce 0x17e45788251160a 0x175430c85590e02 0x292c4ba842515ea) (w 0x2b8c7a382e10aca 0x1c0634e84fd0ac2 0x284e4ba8d3315a5 0x284c2e3861117e5)) (q (w 0x2b4e4ba8af50baa 0x171c582c18915e1 0x6c456988e3028a 0x3d1c31a87010b1a) (w 0xb5417e83170876 0x25d421285d505a6 0x1dfc2b08ae31496 0x2bc20a2c4fd0aca))) (q (q (w 0x249c30a8d510b0a 0x2ffa380c4fd0baa 0x1c0431a8c07002e 0x2b8c52589750baa) (w 0x13f42b2877f0ac2 0x2224573470191c6 0x39dc396858d03ce 0x17cc16c8aed0aae)) (q (w 0x16bc2e885c70bde 0x25d42ea88e30e02 0x15943bf856115c6 0x1a92380c14509fa) (w 0x13d40b7806105be 0x19c437d819b0342 0x283c388870b076a 0x137c30c83230a7a)))))) (q (q (q (q (q (w 0xcb407489ba876b 0x7d41da88e7124e 0x6c42ea83370d3a 0x1dfc2b08ae3024a) (w 0x14f21dac4fd0aca 0x27f40d084f506ba 0x1ccc397867110ea 0x2b9c09283b50b2e)) (q (w 0x15943bf869d1112 0x158457184df0c32 0x34921aec1b109fa 0xc7419188e7124e) (w 0x165c39789fd0a7a 0x137c2c6835d03ce 0x17cc16c8aed0aae 0x16bc2e885c70bde))) (q (q (w 0x2b8c34e89750baa 0x1c040a284fd0ac2 0x13f42c58a1286bb 0x25d456a858c876b) (w 0xfdc645471189fa 0x155c60382d90c6a 0x1c041ae83b50e22 0x25d457a85d5028a)) (q (w 0x13f42b08ae31496 0x3d1c79c873a828b 0x239c0b680170646 0x11a4251849111c6) (w 0xc5c30a871105b2 0x1a744ba858d0bde 0x1dfc2b08ae31496 0x151448584fd0aca)))) (q (q (q (w 0x2c1200bc5d5028a 0xd7627e858b076a 0x186409281f30e55 0xed42f68ae6876b) (w 0x6c43bf88e302da 0xed65718aed09be 0x17479f86310ee1 0x1ccc338819f0947)) (q (w 0x18640f38b1d0b2e 0x6c434e84fd15ea 0x3d1c21d89f68b17 0x3cb418e88e7075a) (w 0x1bec2a182b90b2a 0x19a433587091392 0x222457381250336 0x15943bf869d0b16))) (q (q (w 0x174c2d781b10c32 0x171c57684df0be6 0x25d42ea801706ba 0x162e27e856115c6) (w 0x18460386791e8d 0x1c5c4e083370682 0x16542cb809f03d6 0x6c434e856f0c06)) (q (w 0x59c5718aed09be 0x4640a08ae70efe 0x17cc1da858b0536 0x15842b285af0b8e) (w 0x5c1ae85d309fa 0x27e2ea8975028a 0x1ccc33884a30341 0x49408c81df013e))))) (q (q (q (q (w 0x1a7457a8ae70536 0x6c430c877f15c6 0x174c2e385f3076a 0xd742d785d512ea) (w 0x13f42b08565002e 0x1a7457a84a2813f 0x9340638f46876b 0x6841b2811b05c2)) (q (w 0x1cbc33886bb076a 0x79c58e85970e66 0x162c29c809f1112 0x171c2f98aed09be) (w 0x6c41ae85af0ba6 0x2b8c3bf8145002e 0x175430c85610aca 0x5e34e84fd12ea))) (q (q (w 0x2b8c5768a8b11cd 0x17542b08ab1073a 0xdd434e84fd12ea 0x36d421a8f470b0e) (w 0x13f4212885312ea 0x1b0c471409f802e 0x1ccc3258909028b 0x3342d784df0b2a)) (q (w 0x11746198615075a 0x2bb41d4834f199e 0x13f457a8da71862 0x150a1aec9750baa) (w 0xc8c0b68361190a 0xe7634e88e309be 0x1c5c0f5865715cd 0x150c29e859702ce)))) (q (q (w 0xd8435b87091392 0x17cc0a084df0646 0xa6c30a81190b5e 0x2a2c7a3839d052e) (w 0x1584571835d11ce 0x30c419b834f15da 0x180c04f8da70752 0x25d42128af50baa)) (w 0xdd434e84fd0ade 0x27e00b831110a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,74961887142613322904313953),(10,59485062437019035034756677438475403335),(11,1008925627502821505),(13,13423141001),(21,891813340661211182),(23,954875282531164297),(41,66498447057536491931697290),(44,826975079440188380551618035729),(45,69521536658088626178605256),(52,6494042137350181625991),(59,74962256289190918019350625),(66,136352395354240),(76,56831271426894235342291427456484769871),(79,8265118731702792216590),(80,990908476791406732),(88,869295341987176495),(93,11142481974604998238222),(105,1824007880823758854),(106,1121529913448792245),(120,47189460052425859838996917693020610586),(121,66196621656182437750923407),(122,1094496220117393614),(125,1121502422168338577),(132,85771571437601),(134,1121528813466951794),(135,2596430710426377623613719326359599),(136,222104838832168),(143,2332732137901572505995236178280458),(145,2176963526717933445159),(147,3394610782213994307598),(149,106115154387089),(151,788223404620783751),(154,9298276038911934242894),(158,27717009470),(162,94908941845886803787505690),(168,1080959577744744497),(169,623997044361407791257462669479),(170,76171219011321789555351721),(173,37783396492986988307562525),(175,4722780864068645797914),(178,17833685210873310782750726),(186,516155),(192,8855473083357954695207),(194,15680218877804174196748),(197,62871669594184056575180936),(203,138554573062273),(204,316946805790539677252192567325),(206,1540279456911474758),(211,9150620989088540393569),(213,75264487744115471537578184),(214,968376734691368993),(227,33851841631294956146851856),(228,8929093428670369226921),(230,136902151102633),(231,98967926202513),(236,1085495067303846033),(241,604188189753717388217981264050),(242,1080963428250927248),(252,123154966519841),(253,36272091640008663909163026),(254,34456525915544702910005266),(256,968375087236817043),(263,16107184225),(266,1414228695392411677),(268,968374536943911051),(270,827006213006542469718398730287),(277,123708816728209),(291,1094498968963309715),(298,1842038771873669164),(304,9150512881256066572303),(305,8929061902373466005673),(317,172627285393450),(318,172627285393434),(319,172627285327898),(320,108203325476541837037101126),(321,1414162721943142426),(323,12550848575),(330,28186771518),(345,63145672349010459099782191398022119464),(348,1630356947285434410),(349,36271648864101102147436584),(360,8043645193034236928064),(371,133605830647955),(372,16980123816),(373,9187568539678377894089),(374,12987084341976047943712),(377,12885418039),(380,12987084341976316444704),(390,73148092724462484783751307),(391,1121514518809747640),(394,6494010598407284031622),(397,15637487750),(399,27506161805062804009533446),(406,990912328303599755),(407,8929210537655454359691),(410,14429905038),(413,199018182058061),(417,8486322008206566809616),(418,198465338834984),(420,8154397743114857177230),(421,1067476821309317323),(427,871585958027251672001020698656),(429,963221926042033300959301853199),(430,37222846554371358769433690649098248239),(431,1504246261309063238),(432,1504246261309063182),(433,1504246261309030414),(434,1504245711217672206),(435,113809789468807),(436,1013428677844287695),(438,1823996883291488266),(440,120960977576075),(445,1121515068766822581),(451,626472924403049032116258603184),(455,116562259992721),(458,118211392782471),(461,123709286916241),(465,12765664862997775466522),(473,1085497266528452713),(474,8265006115323828887567),(477,27506272503543844001349638),(480,34457669766817254566592530),(481,1094475326778867880),(484,972895731307700371),(487,69521315270132644193656966),(496,34759827421229969580310534),(500,8486484144393913065499),(502,120406322323590),(506,8117517738275576651916),(510,76473745663680668939722921),(512,1116998272918487097),(515,11142112676136213594126),(517,35063091988392191936053318),(519,1558296054712582170),(520,1540279456911474710),(521,1540279456911376406),(522,1540278906820018198),(534,1558296054712647706),(536,4427619445341766123592),(546,1558296054712647754),(550,12987084341976316379168),(551,12987084341976316444752),(552,1558295504352788506),(553,4722803382616941117472),(559,120960977617035),(562,990912328102002771),(583,986399382491603098),(585,132504104665233),(592,12987016787981636993041),(594,1504252308622983182),(595,4612231017210124419128),(596,4722645736836559159318),(597,4722911482202137542712),(598,138555110064257),(600,13355960679953819361322),(601,58491143595836943550005854831098126368),(602,12987052816778052313120),(603,34760417753075723381653526),(604,1558296054712623130),(605,12322861933837510909966),(611,563016481660305470),(612,28992077886),(613,27918336062),(614,28723642430),(615,8043483056850581823504),(636,75264635376620353927921863),(638,131956429291649),(639,28455206974),(641,35063091961364546388115530),(643,846824135369716858559388114966),(644,123624987840968476690931730),(653,4612194968619949875217),(654,33853797224871843798024232),(655,1099011915244781735),(663,626472924476808986263375249577),(665,576493191252271130),(666,8966085996559346000006),(667,12349530259),(678,12953518129),(680,846853145309220565352855535686),(681,124526480408516941180502096),(685,130306826453197),(686,1139516818261286945),(687,138554371711148),(697,8855446057364291846193),(708,113809789468811),(713,7708172398800220013494626989596701),(718,1135039062525976672),(725,106115221586088),(731,8929264569304701395113),(733,133605495578802),(735,9150666047630171045977),(737,1035941170838724683),(742,9335147007962980720844),(743,1139544311555596466),(746,16913006721),(747,136355885244595),(748,623997043402050974995499638963),(752,7708226811946787259666526789640240),(757,38690238400125353480118301),(766,12322888955985366491143),(771,1504253408134668358),(779,8965959888621007880326),(781,117659959148678),(782,100953275899619970961244239),(793,213856219643910),(795,101167351947407),(796,213308745809960),(797,213310893555784),(798,222652312666118),(799,12618563858742213533766),(800,224853617901608),(801,11142617080943813640206),(802,3449143),(803,15053052128636160344140),(804,4722803382616404246560),(805,3547451),(806,126447528566823),(807,8486466157489234174016),(808,3186971),(809,3514653),(810,4722803380417380991008),(811,14429913271),(812,25390246441294180148142120),(813,3187043),(814,11745312907),(815,788214607252701318),(816,1630362445313171503),(817,73148314112430563477078228),(818,218258695880776),(819,8966135548799832473746),(822,38689426536200734379425806),(824,3547439),(825,9335174029561080512725),(826,34457448261756137867935784),(827,8043708236831950323793),(829,136901546647641),(830,562985691509047338),(831,329431551028082424167836958366856649310255),(832,38689020838445948128845853),(833,104581381537576550012780570),(834,3547447),(835,38689795660246588066226193),(836,1103503417626951836),(837,963886330949066886),(841,12953518253),(842,11806479192865622130736),(845,12765561280206010277917),(847,563012082808258622),(848,3547457),(849,4722884453456339779622),(850,3099395317538511470598),(851,13651725588179337232434),(852,222656742391880),(853,220457719136328),(854,1523775),(855,224306009833544),(856,4722888963654916128830),(858,3383631),(861,3481935),(862,3514703),(864,3187027),(865,172627285368858),(867,1139543211977154769),(868,4722659247634904252433),(870,38689869442723682464489519),(872,3514711),(874,13577312604388663763017),(875,576496490391142432),(876,3416411),(879,3514715),(881,4612122917624927993888),(883,599229175598796691293422608518),(884,9298280515572252205233),(885,8681324441756734285429564925804570),(886,1080969473349263407),(887,118209849516210),(888,4464634545523806371902),(889,1013428677374484683),(890,4206317070397085155368),(891,3023207),(892,198094285300995605387404460046),(893,3449191),(894,13245041498890371907606),(895,13245744092869982470166),(897,1974318),(899,4722929496601989447742),(900,3416427),(902,1139534415615697111),(907,37480832969660159670714408),(908,76473745663681218024767700),(910,8855473062466562695215),(911,1094495670428688586),(912,1035925232752582790),(913,12322888962033217830991),(914,1099011914909311159),(915,76171477090079192823234716),(916,9298140883638609731611),(927,563016481593065534),(928,70372704010266),(929,1414180314733232157),(930,544971292731113504),(932,4612194968620151210001),(933,233104854622267),(934,8855419053355559501905),(935,1711436585998639196),(936,76473561092630749182853276),(937,85766269313041),(938,940939006663215157753655156762),(939,70372704010287),(940,1950091077466054670),(941,316947410474810426097557692478),(942,563012081197498416),(982,8929206034605582499975),(985,4612194960923368480800),(986,576496490592469024),(987,4722830383871055749134),(988,1032515441575166157706788298778),(991,599232500292500697545736077446),(993,9187577551823958343852),(995,4722884453456608215082),(1000,4722645732437975711782),(1014,4543769838734523589023009973076015),(1038,118761685377159),(1039,8117553800061904306330),(1059,70372703944730),(1060,1089990971020664967),(1062,8264925050529462878257),(1063,864786795631353905),(1064,11677425707),(1065,14832836817),(1066,127005942538378),(1067,2941231),(1068,9150621011627119288416),(1069,106393072833234457305251872),(1070,3449209),(1071,9187564022332707479729),(1072,13872496542763753201752),(1073,15101296841),(1074,436884902143983645),(1075,38688541105991596820922385),(1076,4464621008333423632416),(1077,62126769430560),(1078,576523978181894170),(1079,38690090848697359949873208),(1080,4722929496602324992062),(1081,8855473062466563088465),(1082,3481959),(1083,846820508149126327687409426454),(1084,4722911475605067776056),(1085,38690238350584107506073629),(1086,316932297389238551861705097248),(1087,111225898279994892218802223),(1088,111610229284998),(1089,119311240405195),(1090,139103322202320),(1091,5111783787408652625982233968566452),(1092,8486331036855090684078),(1093,91277699689437103546294314),(1094,37783101187438229072502798),(1095,279803768724178326555694850080),(1096,104580127104928642834628634),(1097,38689795628726339617931296),(1098,2596448044912654345107853088849952),(1099,1360119526280519694),(1100,1228827),(1101,76473487328187847724949713),(1102,16644055165),(1103,1094477525801844870),(1104,118209782169742),(1105,11437526296992653131814),(1106,9150593984536695742522),(1107,100949475365906288218857486),(1108,13577348635934796931113),(1109,118211527385238),(1110,12322888959833724805134),(1111,837771247731761298),(1112,2629947),(1113,220455571390504),(1114,623994323392716799523829579835),(1115,1139547611231568050),(1116,842269349062525062),(1117,986402131471908998),(1118,132506252411087),(1119,9335174031209408176300),(1120,13892968602),(1121,7969961798984629567622),(1122,1892398),(1123,11806492703664504176672),(1124,3514721),(1125,1837521980522823709),(1126,38690090848697359413002288),(1127,132504104657065),(1128,132506252411081),(1129,15033442369),(1130,4442347877523953975019148354519062),(1131,139101174333608),(1132,927837190817448070),(1133,3383643),(1134,34155733482334574598160413),(1135,12618554794363857715222),(1136,3416379),(1137,1008911882130563130),(1138,576496490592534560),(1139,1008926176184377434),(1140,1504252308690165830),(1141,1932092624492609558),(1142,1135009372759793820),(1143,9298028310144627409052),(1144,221199),(1145,3099395317540793450536),(1146,5050891987919620723782104919621766),(1147,139103322177743),(1148,1013431426891784399),(1149,139103322218696),(1150,8855477601807164309648),(1151,73450766923757856256327884),(1152,126449676312647),(1153,139103322202266),(1154,3481903),(1155,113809252540550),(1156,120960977551547),(1157,139104060383445),(1158,11437814525719537303574),(1159,596758434119136660111943450804),(1160,123709286916303),(1161,120406926311558),(1162,14698111110),(1163,76471457997163262328856714),(1164,94909679945352030904270907),(1165,1139544311488717007),(1166,3449175),(1167,1094477526070509718),(1168,8486511180284925698087),(1169,2810191),(1170,10537255051),(1171,139103053766856),(1172,9150593984536427307062),(1173,13651108585133172252722),(1174,3416445),(1175,9150593972441799458873),(1176,869293696008708268),(1177,13892821131),(1178,13893066891),(1179,106114953126063),(1180,1139547611231617208),(1181,136355549028477),(1182,11585420071676930310191),(1183,120409073827982),(1184,1094498968694874259),(1185,78624410157102),(1186,102814740201606),(1187,12550627462),(1188,96217603424395),(1189,102816082477195),(1190,100953792421997814362005518),(1191,113811198787734),(1192,76171477090079192823267484),(1193,102816619585650),(1194,1094477526070411414),(1195,15435980899),(1196,1139547611231699122),(1197,842273747645841542),(1198,14698602643),(1199,1013423729169449105),(1200,73148498426729119146492050),(1201,96718677800160054565314592),(1202,1117016417009008840),(1203,76473487328188397346496713),(1204,9335174030110500782264),(1205,9298172437973059895374),(1206,1139547611231748312),(1207,792713258406600840),(1208,138555109933185),(1209,136355549806721),(1210,136354475802753),(1211,139101174399144),(1212,2941271),(1213,1418704259755442284),(1214,8301971678660090011788),(1215,16913399937),(1216,9150566911255912357917),(1217,8486326530506415587471),(1218,1117024662808698958),(1219,8486484121853924925523),(1220,8929260079443331440723),(1221,8929206021953145167936),(1222,85771571175457),(1223,3481969),(1224,623997044361407779714067169424),(1225,1135030266030686301),(1226,12081045672),(1227,1117024663614005338),(1228,225329268581196321876955488270),(1229,3449203),(1230,986403780940742794),(1231,113809252540554),(1232,14429593735),(1233,1121502422168215697),(1234,8486484158686758821927),(1235,75264487721597473333584079),(1236,13892731023),(1237,1135009373095297180),(1238,1121515066753458342),(1239,132506252378321),(1240,14429642890),(1241,1094495670428672206),(1242,120410952917143),(1243,118210050613399),(1244,14429937839),(1245,842270998531358858),(1246,1859759),(1247,8855274904080005603375),(1248,1918673076490464280582),(1249,118210050474118),(1250,1121502422638190769),(1251,11806492703664504242208),(1252,3416435),(1253,12282159242),(1254,4612194975218428936221),(1255,13651153631026661179442),(1256,16980074664),(1257,2580783),(1258,972895730905047175),(1259,1116994973847191595),(1260,12482633771),(1261,120960977617083),(1262,136905573081177),(1263,8929066404872709161106),(1264,106390194929469433955590176),(1265,13208332681418425950255),(1266,208922041360497),(1267,1094495120471548054),(1268,13892763783),(1269,1859791),(1270,1711498159119638644),(1271,74962256266689967145156752),(1272,12349530247),(1273,8855486620552029077654),(1274,11476877451),(1276,109411541598346),(1277,14698528915),(1278,3481963),(1279,1418697111453122602),(1280,139104060407989),(1281,1414193508872806426),(1282,13355929148158552530991),(1283,837769589873303595),(1284,102266796662930),(1285,1103514963975757970),(1286,1103514961828012178),(1287,4280162598437968822346),(1288,28110587807869520008265734),(1290,186372858675272),(1291,69521167655635012883234963),(1292,123709756735695),(1293,1085491220020134095),(1294,118761685901447),(1295,16645005533),(1296,13577312602188029632529),(1297,9335169527060293648493),(1298,3023191),(1299,9298276039463032750258),(1300,71948177324236739686803869238558982158),(1301,4464548965584940433470),(1302,8486470663288824971407),(1303,8486470663288824971398),(1304,15101264077),(1305,1094495120404332698),(1306,1657393389933035568),(1307,1878064824006098994),(1308,37783396483980339681173563),(1309,118211594215559),(1310,25569525822),(1311,1612351895430021158),(1312,123709622509772),(1313,842273747041968275),(1314,8080601730480551911562),(1315,136354543091917),(1316,136904298930380),(1317,1974499),(1318,1859630),(1319,8080601748622493769866),(1320,136352328261805),(1321,864793387331870763),(1322,6899911046515867697290),(1323,255041944849036826302558306322),(1324,623979814843895762541983531150),(1325,123709890977992),(1326,106394327491054646451732512),(1327,1035933475129811008),(1328,1121496924475957398),(1329,136904768684149),(1330,136903694032953),(1331,14020660505387522031674),(1332,9187577558973267247304),(1333,136903694753961),(1334,233653469265962),(1335,16108069068),(1336,1139544862251253964),(1337,517290349550174368700421426912865582178348),(1338,133605831188693),(1339,1035928531287302278),(1340,73450729886136376067539078),(1341,8486326530506415587462),(1342,7674746360701251584139),(1343,226507784855644),(1344,12953493680),(1345,1080970025589129360),(1346,1630371792168960074),(1347,17833685210871661313736710),(1348,138555110105300),(1349,284757342233196325944519417870),(1350,10335953035),(1351,134156727500975),(1352,36573880323514957748928556),(1353,123709555384531),(1354,76473413518691904609910956),(1355,136905573990569),(1356,113809789436038),(1357,38689869393186286123597850),(1358,1204366),(1359,1013426478418329745),(1360,562985691509030944),(1361,120410617782426),(1362,123709823811787),(1363,1094477526070542490),(1364,1094498968359362743),(1365,16107700353),(1366,101167352160403),(1367,12765709902292852490266),(1368,1139547611231781084),(1369,123709823754385),(1370,16644571265),(1371,4722780864068645937214),(1372,4612122917624525439038),(1373,1121520016703504534),(1374,990912328639299788),(1375,15906275496),(1376,27506272503542194532073478),(1377,12765583798204147130397),(1378,86322065784966),(1379,963870385950048399),(1380,15975709130773181628463),(1381,284757644907391103968844857423),(1382,14698127502),(1383,9187564039927108395208),(1384,136902151184556),(1387,1035943925054292115),(1388,824257699399393415),(1389,1855553423610380396),(1390,1558330689396105298),(1391,118761685926023),(1392,12953452601),(1393,1035951072483483750),(1394,8486475169637500305608),(1395,1008911881862127670),(1396,8855274888140710928435),(1397,1121520017039089872),(1398,1089994268011929714),(1399,8486331036855090659496),(1401,75264487744112722557165768),(1402,13893107841),(1403,13208413754460270772294),(1404,1932094823784374298),(1405,11806492730053185888288),(1406,1094498966614499475),(1407,1121529913046130869),(1408,1121530463808970968),(1409,4949509650462674092621695991251073),(1411,114857140314786375599358009),(1412,69521167570066619963170950),(1415,297140974715045566830726447156),(1416,23287824446),(1417,1121528814004240556),(1418,972895731106586825),(1419,108208048306936699987705926),(1421,1135044011537080521),(1422,132503232192657),(1423,15101239504),(1424,1139544861982859464),(1425,116011027513491),(1426,100949475365906288218857546),(1427,98416425255046),(1428,1040450275608510671),(1430,75264598406562216347639958),(1431,8929174493463661822102),(1432,208923316428892),(1434,1121530462130938039),(1435,123709555384477),(1436,136902150955153),(1440,8855450582408893153424),(1441,133605831123122),(1442,936828446616674440),(1443,102814740267142),(1446,3394610777814538207261),(1447,26297235985448724523532298),(1448,1022417731935420554),(1449,120956816359563),(1450,3394610780563317276701),(1451,119861331779735),(1452,9003105606939157643476),(1454,95669055742095),(1457,981886983818403975),(1458,25390246441298028774383656),(1459,133603012305043),(1460,13893034119),(1461,100615380738099),(1462,1711506404987002972),(1463,1040449724778430602),(1465,1117024664419311718),(1467,9187573047126564462797),(1468,1040449725516931207),(1469,1508769654561849426),(1471,73446966471072129072193565),(1475,12952477745),(1476,136905372475549),(1477,16173719595),(1478,113811735634063),(1479,9799082127),(1480,1666466560019808338),(1482,972895726811078794),(1483,106389641527147222668673053),(1484,8855306451275415355536),(1486,13577366650333038387279),(1487,9335174029560409325768),(1488,9335174027361318961352),(1489,1433678),(1491,569508639874179046496250413171),(1492,118211594018951),(1494,4169401060405654708286),(1496,136354476007629),(1497,9335169527061367455961),(1498,9298167937122211668057),(1499,118761684885575),(1500,4908912642396202648349303235002568),(1501,103375480398456633684475911),(1502,1139544311555875029),(1505,316941969902739739749866799121),(1506,116008611299462),(1507,916177787583101432530488442964),(1508,9150593985088197378198),(1509,102266997989527),(1510,1121528811319885996),(1512,134702188298408),(1513,9334894772295564476554),(1515,12550791307),(1517,124524082079557739037982752),(1518,8929215044004330766538),(1519,101167351947411),(1520,132506252443860),(1522,1085495067505197165),(1526,132506252443863),(1527,1089990971021205705),(1528,73148092724472930144239754),(1529,73148129640483477639512268),(1530,1094477526137757862),(1531,127008090284167),(1532,1121528812863414441),(1533,36271648864107700828045352),(1534,84672462856331),(1535,1139544862318362829),(1536,8929061901822569136274),(1537,1089998115900416135),(1539,136903762043084),(1541,828762948495360138),(1542,9298280542513911234761),(1543,1139547610493149365),(1544,100949106403997718168084494),(1546,842273746773524627),(1547,1612416766616059942),(1548,1121529912375042229),(1549,9298280542512569057464),(1550,136904768422069),(1551,1121523865061089449),(1553,1121523865061040297),(1554,623997044361407791259610415304),(1555,75264118642582117221253288),(1556,977398780709626007),(1558,123709555286161),(1559,9335174031209609765079),(1561,986403230916870298),(1563,76473745663681217957617864),(1564,73450729886136926427529384),(1565,13892796561),(1567,9187564044322335940742),(1568,921139219441970303187357958226),(1570,1121523865060548665),(1571,1085491220087267537),(1572,1842034374364004401),(1573,13208413748962376736809),(1574,777460801234050365134383431720),(1575,1013429227130282184),(1576,106115154436265),(1578,1121529913046393045),(1579,27717009467),(1580,13624262795),(1581,12013936808),(1582,1094477525197996179),(1583,205064556347464),(1585,1630356946144419851),(1586,1089990971155439762),(1587,1040450275608486035),(1588,1544798451580682290),(1589,9335169527061703000269),(1590,1139544862251253969),(1592,136902151184541),(1593,100949475365900790123339790),(1595,111225898316026437949849648),(1596,12282183827),(1597,968374537145081902),(1598,13356005721448121065551),(1599,1139547609419415733),(1600,134705812611288),(1601,139104932864208),(1603,132504104632497),(1605,8117553800061904339148),(1606,1121520016837714127),(1608,12953542824),(1609,1135041812513890484),(1610,6774938895399978805198602399047727),(1612,13892763793),(1613,37783396502006285545832488),(1615,136902151200953),(1616,62478746394127924395127306217507848288),(1617,972895730300936330),(1619,1747432393037717551),(1620,123709890822301),(1621,13429788193594314203180),(1622,1819489987075645487),(1623,120410617757883),(1624,102816485294234),(1625,133605831155925),(1626,106114953052317),(1627,12953387165),(1628,981904030141407378),(1629,12550643854),(1630,1035947225669755031),(1631,123709823770769),(1632,8892393607401084952716),(1633,1121529913046163637),(1635,1414180314733207581),(1636,1139531116342476954),(1637,1896072624640639014),(1638,109417084843005535440339018),(1641,6899906535768877908119),(1642,76171514204247570341306537),(1643,1711438235534524461),(1644,1094498968963571890),(1645,1094498968963571893),(1646,73450582456316567458594962),(1647,8929066404873044705419),(1648,265738769448255502),(1650,9150666050929376960608),(1651,1080987064260730976),(1652,1008908577555210283),(1653,73147133372170714242826386),(1654,14429937811),(1655,14698004619),(1656,109412398870099158672826415),(1658,11437499272096421175334),(1659,1695856),(1661,599232499111764944048062873743),(1662,11806479192864816627729),(1664,120410684416142),(1665,139102919409821),(1666,117659959222411),(1668,1117016417008943185),(1669,101167352037514),(1670,1089992620221554834),(1671,12214329391),(1672,14698029195),(1673,8043618171438351753274),(1674,1414162722278776874),(1675,1013431426690441373),(1676,1121520017039106255),(1677,1117012567241269338),(1678,123158188392481),(1679,1035947225669755014),(1680,1666395641519857714),(1681,9335174031210079281335),(1683,96718788444595699803684911),(1684,111225898279992691517685777),(1686,12550643862),(1688,138553095626845),(1690,1040432681274458250),(1691,13577366650333306880080),(1692,12322934001327489499150),(1693,6862981525172779073674),(1694,120409074057386),(1695,11745280135),(1696,106115422912680),(1697,133055739748507),(1699,9298276039463032791218),(1700,11745247375),(1702,8265069165717538734161),(1703,995415378779332754),(1706,833262149740863630),(1707,1080977169931051089),(1708,1135026963334570077),(1709,1008891537675518010),(1712,8264979100320718872634),(1714,1761343),(1717,106390084321065885076029457),(1718,14429692051),(1719,837771247261917326),(1720,73450730012249808406995078),(1721,118210050777151),(1722,1035927977571672118),(1723,118209245298823),(1725,12885418031),(1726,12886327359),(1728,1121530463204679852),(1729,118210855911559),(1730,132504104689847),(1731,15101198425),(1734,53199082445646305766228104),(1735,73146911988722732079726738),(1737,9298172442927037055132),(1738,53199082445646305497776263),(1739,9298276039463033053394),(1741,1135028616763613340),(1742,1135030815786868892),(1743,136902151110825),(1744,15100256345),(1745,1080992019110371495),(1746,9187577558973266985127),(1748,12987016787981905813536),(1749,9187568552321285021865),(1750,1085466478122467473),(1752,1085491220020134100),(1753,172627285393455),(1754,132505379938449),(1755,1859751),(1756,1121524415823773900),(1758,136354475982937),(1759,134704335896755),(1760,1080981022584717456),(1763,972895727415115923),(1764,8302021236950171861131),(1765,8597218685024632193230),(1766,133606099534002),(1767,8929061902373466046630),(1769,599229175598796675348692066443),(1771,1044958273215070297),(1772,6899870507521614725254),(1773,9298167934925336166493),(1774,297137346941367964621597106216),(1775,123709756252314),(1776,1013430877001801935),(1777,123709488234700),(1778,68009899714159784504950952),(1779,12214345791),(1781,208915598811228),(1782,12618090910408166268950),(1786,100617260720278),(1787,73146875099735434166681735),(1789,120406858768467),(1790,1612351895497400358),(1791,9298086833846011830353),(1792,7600761199081552486428),(1793,9187577550725185020087),(1796,1094495120403906699),(1797,11745280145),(1798,74055635513298410416554126),(1801,599232499111769452597506064552),(1802,9298194954321929101383),(1804,101167351849095),(1805,12282208403),(1806,75264635363083714307678375),(1807,133602945056915),(1808,136902151168176),(1810,14698274955),(1811,75264635363083714307678358),(1813,136351186878542),(1814,846824135148410040490903928854),(1818,76171477315259724081848489),(1823,1135041812513841332),(1824,8929151952371149840465),(1827,7626800101776549144912080545464376),(1828,1099011914909573335),(1831,6899906535768945041562),(1832,1094477526137757831),(1833,6899911046515666509959),(1835,136903225057464),(1842,9298280542513306992820),(1844,11437499272096421175318),(1845,38688983890914605919617038),(1847,1491007),(1849,8486430115490425069607),(1850,136904298914000),(1851,35063092006406587828068399),(1854,1139547611231748280),(1855,36271907132035531643879464),(1856,1008926177123631179),(1858,136905372475561),(1859,139104932995265),(1860,9150620988537844391975),(1861,1094495120403939478),(1862,1094495120404390089),(1865,10335936647),(1867,93694038682141518159069203),(1868,1121502422369714342),(1869,1121523315305357481),(1870,1103505066894467201),(1871,13356005721448120803375),(1872,1099011913835569335),(1873,124806113878154),(1876,297140974715081595626671513649),(1877,1837537373954220104),(1878,6863017558368784269427),(1879,37783396502000237560561704),(1880,15053088161831360036940),(1881,36271648864101102483046444),(1884,108203325476538538166509615),(1885,11745312913),(1886,233653469462570),(1888,10537279627),(1890,1121530463808970936),(1893,123709555335313),(1895,916151800548492188689950965810),(1896,8966135553199758000274),(1897,76169927396920719559073873),(1898,11437733509854981972018),(1900,963870386218524806),(1901,37782510950181812616658984),(1902,1121529912375124149),(1904,123709555376273),(1905,7896026214897271586959),(1909,921139219441970303187357696050),(1910,136905372737756),(1911,65894353213230434428870807),(1913,891425031574052344718489354278),(1914,1121520017106231513),(1915,1121528813467566281),(1916,136904298856652),(1917,136904298856605),(1918,91276187042908412123127846),(1919,950361788171845811),(1920,132506252443793),(1921,139103322177736),(1922,1089998668676251814),(1924,309514329703889416103032922159),(1929,626472924366146514227314466984),(1930,1139544311555612853),(1931,1010270902270517682980094640178),(1932,12282405030),(1935,1139534415615631505),(1937,9298276025712023183453),(1939,76169411027718040785748122),(1942,108202661326189092844003375),(1944,12282110087),(1945,9187577550176570228920),(1946,136351656190009),(1948,76473745663672971553325268),(1951,7600923328665922953231),(1953,12765709902292852531226),(1954,9298140877039728304144),(1955,1008923977161121878),(1957,8043708243427744768027),(1961,1121528813870317752),(1963,139100771680424),(1964,1139547609419653304),(1971,113643491624268673533354039),(1972,13208332681419566997542),(1973,1080977168656080974),(1974,8006828266634064593036),(1976,111829881506892948957519927),(1980,13208386727914703872047),(1983,1116994970222714923),(1984,133605830860978),(1987,1080966172666880043),(1989,8855364976073895190575),(1992,79171347423311),(1993,113259362132049),(1995,79170139185167),(1996,16980123706),(1999,9298275991627162722397),(2000,9298086840441269624910),(2002,9298239962829606887517),(2006,131955220553809),(2011,8855364950236311781438),(2012,1089973376754573478),(2013,114857251103380090068369486),(2018,69521167673662056447795350),(2020,1135009369000632363),(2022,86321461862534),(2024,12282208401),(2027,1040450275608486038),(2032,8265123232005697019962),(2033,119310837670039),(2039,13577366650332568223761),(2043,1892464),(2053,120408805351558),(2054,14698340497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546947 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242c27e8587002d 0x13f42ea80171b6a 0x13f4381809f076a 0x5c36385d4802f) (w 0x50679a8400813f 0x31aa188c48917e5 0x292455a434f8936 0x27c26b439d802e)) (q (w 0x5c1ce85d50936 0x27e57a8786802f 0x138a1cec39b09ad 0x5c55543a989ee) (w 0xed624f84d4802f 0xee439184df16f5 0x128e6168f028803 0x243a27ec05d0df1))) (q (q (w 0x2344469458b8c1e 0x158400b8af515ca 0xee41d687891556 0x1bec0928a3e8bdb) (w 0x8742b086b90ff6 0x5c57a85d50946 0x1bf210ec5650efe 0x137c18784f504a2)) (q (w 0x15843fd8ae5024a 0xb6c30c877f15ea 0x5c20f80b5083a 0x1f3410e8975061f) (w 0x107420f82db018e 0x5c2b285ed0fea 0x8761dc83ad1556 0x2c042f6cdcb0bed)))) (q (q (q (w 0x19e64688f028c6b 0x26bc6d885f10b15 0x17442e9801712d2 0x234c187458b8baa) (w 0x18d42c58ae70aca 0x5c20f80c715ea 0x171c52585a4861f 0x162e2ea810d15da)) (q (w 0x2aac1d6821d156a 0x134c1a38abc843b 0x25d468d848908ba 0x17c600b8af50baa) (w 0x2aac2ea80170cf1 0x2bb44ff81448d3b 0x2b8c16b816d0e32 0x5c57a8561157a))) (q (q (w 0x1184066845d063a 0x15943bf88e30baa 0x12408046b793b6 0x1be622c83310d73) (w 0x39c00480c312c1 0x19fc37c846701c6 0x15942ff877f04a2 0x17742b78af50ac2)) (q (w 0x249c294896d0922 0x238c2ea80170d6e 0x3a7411386008df3 0x1be44734601802e) (w 0xeb410e85f10d3a 0x13c6c746fd9556 0x2fe44ce8701800e 0x3a4233829b0232))))) (q (q (q (q (w 0x25b457a86010dfa 0x239c35b89270a52 0x8742f880170d3a 0x8762ea8aab075a) (w 0x3a44ba86f91555 0x2fe408c45f188ce 0x14a44b6829b0e02 0x11642ea8017124e)) (q (w 0x180437c89750d6e 0x124419889270a52 0x175455589750d6e 0x283a198c5f115ea) (w 0x17dc57185af09be 0x25b457685450ac2 0x175418e8975002e 0x25d400b85f688b3))) (q (q (w 0x2b9c73b877e8be3 0x2fe4471856515c6 0x183c08c89090ac2 0x11642f885af0ba6) (w 0x25d400b896d15da 0x16142ea85590a8a 0x47a22cc21d1556 0x13c42a1809b007e)) (q (w 0x21d44fe814504f6 0x5b4399872f0c96 0x5fc471877f0b2a 0x46414d856509be) (w 0x2ffc5008aed0b5e 0x2e844938c3715c6 0x1434294852b0a46 0x1dfa04dc5d512ea)))) (q (q (q (w 0x2b8c2c6856506ba 0x12440ec85610312 0x9c208fc5d505a6 0x2fcc21085ff018e) (w 0x2bd40c4858d0616 0x44c300801712da 0x175408f8ba105aa 0x18442fb411f92ea)) (q (w 0x22840638982828b 0x94433f8ad707b2 0x15842b285ff0efe 0x5c4b685dd0ade) (w 0x47a0bfc5d512ea 0x17544ba8017028a 0x12346a1817e86bb 0x4645fc821111c6))) (q (q (w 0x180400b896d06ba 0x5fa2c2c9750baa 0x18542e882ad01be 0x4645fc82110b0a) (w 0x25b430088e306ba 0x87419884590136 0x17544ba80171556 0x2c8c50689ba86bb)) (q (w 0x4645fc87010aca 0x25b430a811f1212 0xcc404d8601002e 0x175422c8aab043a) (w 0x5141ae80e912ea 0x175419884590136 0x25d410e8aab002e 0x5fc4dd88e28137)))))) (q (q (q (q (q (w 0xf6c00380af0aca 0x5c4b683f11a86 0x238a08fc5d512ea 0x2bc0568b2302fe) (w 0x159430a85d107b6 0x17544ba801712da 0x47e04d8aab023e 0x17440a2cbb907a9)) (q (w 0x2bd42ea8ab10c2a 0x148c294809b002e 0x5fe4ba8aab023e 0x51407a8a4b1e71) (w 0x14a4291817f07e2 0x5c57a85d5023e 0x47e04d89751556 0x5c2ea8b031271))) (q (q (w 0xb94069414592ea 0x1b7c39b84ef08a2 0x1c2c38785c50df6 0x2bb426f853d141e) (w 0x85c14b88e3028a 0x2b8c27183df0ba2 0x14ac29182d90232 0x1754301850d0a52)) (q (w 0xc8c4ba85dd1556 0x137c5318a0e81a7 0x5c4b68aed0646 0x2b8a0a2c5d512ea) (w 0x155c06981450ac2 0x175408f85450ab2 0x26c473821d1556 0x47e2b08aaa81a7)))) (q (q (q (w 0xb840c483b30815 0x28047a385af0232 0x8742ea830f0c2a 0x162c08f8ae309be) (w 0x5fe555897501a6 0x18547a385af0801 0x5fc1ba8217861e 0x47c57188e70baa)) (q (w 0x26c4ba80d30b16 0x85c2ea417f9556 0x162c08f8ae311ce 0x2aac04d897501a6) (w 0xdd4611858c842f 0x5c0bf852b042e 0x17da0bfcaab12ea 0x3d1c2d78acb0a1a))) (q (q (w 0x5fc234830f0a06 0x87400b832309be 0x162c08f8ae311ce 0x2aac04d897501a6) (w 0xb8431a8f4682ff 0x16bc38586fb09de 0x514507853d0a1a 0x5fc2a2832309be)) (q (w 0x34c2c5811f15c6 0x2bd44ba809b11ce 0x19e410e8aab002e 0x27c2ea80171556) (w 0x26e09e8bda802f 0x225c3f487b70f95 0x34e1dc842c813f 0x1fe208fc3b90829))))) (q (q (q (q (w 0x30020a2c017058a 0x1e1a0bfc0050186 0x263c27f42178ac6 0xa5e0e28580843b) (w 0x1d12172c47716fd 0x1884409430f838a 0xd7623b87b88663 0x26a1d9c6d10829)) (q (w 0x28dc26543d5837a 0x100609582e887bf 0x102e1268c290bfd 0x13fa22cc0e51395) (w 0x11bc17c450394da 0x20e0418f6c8aaf 0x3522acc2271839 0x27f427f40d584da))) (q (q (w 0x188409e8ada8b0b 0x2bc109458b8a8e 0x17461c5844c8b8b 0xb622e9c38105d9) (w 0x32fc55989b310c6 0x17c60e28fee8bab 0x3bca28ec1490a39 0x1af426646018462)) (q (w 0x3b146498f528c1f 0x1a767428c908cff 0xf5a281c3230a05 0x1ade1f88457015a) (w 0x8161028a4b1f01 0x114237cc98b1121 0x1c061dc86fd8646 0x26fa385ca3d0c19)))) (q (q (q (w 0x1c3e0d081a302da 0x1c4621384290d5d 0x1c8a38cc70d1765 0xde4357472b8c1e) (w 0x1204324437986fe 0x5c3da472d8c46 0x1332397c2bf020e 0x2a82399c2e111d6)) (q (w 0xd4407b473b838a 0x1c1e2d887068f73 0x402448cac10339 0x32f4469c4d70692) (w 0x238e2b3810309b2 0x40c471841911a5 0x3bec25648d389b2 0x5a471c4d7093e))) (q (q (w 0x109458b46938d26 0x137c14a87330df6 0x16142a148e785c2 0x63c309855e8b0b) (w 0x184e0de819a8abf 0x1ba613486e90599 0x1702475c3170a61 0x1d1c385860907d6)) (q (w 0x10402a45c1827a 0x2672048c08f0122 0x3ae00380eb1646 0xa521d3cb37074d) (w 0xc5c2ec49099996 0x824732853105aa 0x9042b2856903fe 0x17661c0875c8a63))))))) (q (q (q (q (q (q (w 0x309a485c2850201 0x18843cb490f9b56 0x202c495880492c3 0x20ba4bac807101e) (w 0xfbc2fd498389be 0x10424c5ce3f07b2 0xa5448e84531bf6 0x1e3410780b0937f)) (q (w 0xb8408f420f8efe 0x23dc6468c82823f 0x27fe10e858293ef 0x20a2500c0c312b5) (w 0xa6408c4a0d9a42 0x9041048e650a56 0x4242294a0f83fe 0x35f414a891d1c5a))) (q (q (w 0x25bc00b84611bb6 0x2d421e83f70312 0xc6c103898b01ca 0x31c0018565121e) (w 0x399429581191402 0x82412081ff0cfe 0x1ef24b7ca0f084a 0x1f143dd87c1096e)) (q (w 0x1ccc4c484108f83 0x24744cd89750f12 0x1f063e08d7b052a 0xb642208dc90ac6) (w 0x25ba220c425002e 0x2d40f38441031a 0x14a4103898b01ca 0x28040638565121e)))) (q (q (q (w 0x19fc732852b0232 0x1106104824103fe 0x1e4c47389890b31 0xa544cd89750f12) (w 0x2d40f38d7d002e 0x1b9c2d78565121e 0x46422085fb0202 0x19fc2b180e50a56)) (q (w 0x9041048e650006 0x110650080c703fe 0x3c144ed80170f81 0xa7434485631fc6) (w 0x109474380c7016a 0x14ac5fc85f91416 0x31c22089d10226 0x81c10481e70aca))) (q (q (w 0x2802220c2450482 0x35ec2664529926a 0x167443f467f802e 0x1a2600b87f91062) (w 0x1a22373c2930dd1 0x1e1c3c88797173a 0x5c6be877f043a 0x23d44e88e650a1a)) (q (w 0x139406380030ada 0x280422085290dce 0x8240ff8241048a 0x87650080e50cba) (w 0x37b4344ca251441 0x20ec412880b0ee6 0x137c27746e98ff6 0x21dc17086cf10ea))))) (q (q (q (q (w 0x1b3c25b88068d9f 0x1ddc3448506896f 0x12dc40788290ffe 0xee450644b78dd2) (w 0x21dc40345998b32 0x1cc436885070d13 0x248c39146cf8b32 0x203c4148e410a0e)) (q (w 0x31a46f645078d9e 0x141c41d88251312 0x16bc78287910f12 0x17fc2fc840b084a) (w 0x14c2205c0e5151a 0x5e40d7815913a2 0x3202283ca01048a 0x14a410e840b0bde))) (q (q (w 0x9145008441018e 0x8240f380b50482 0x17ec21284b6843b 0x31c205850d043a) (w 0x39454686e7048a 0x90422085291402 0x1e440f38209016a 0x34a43af421d8882)) (q (w 0x5c6bd813d0e36 0x1e641c289cc896f 0x12dc3b187bd0f92 0x393c3c88787109e) (w 0x15a44e8811902ee 0x1394001821d11ea 0x102c28680e5151a 0x110406385290dce)))) (q (q (q (w 0x2d412082451402 0x8760f3820903fe 0x15c02e85070f75 0xe1438d86b506c2) (w 0x20543b683231442 0x87440d87f5100a 0x2a34373840b0a1a 0x2d410481e70a52)) (q (w 0x31c22082450482 0x1e1210eca0101ca 0x374c080440b90d6 0x82406380e5043a) (w 0xf6a10eca01040e 0x10f47ac444187e6 0x355c6a68830896f 0xc02883148a0f))) (q (q (w 0x14a6556800880a3 0xff60a683fd1b9d 0x275c42886290fcd 0x12641cd8efa8a63) (w 0x135c21e8a9e8d6b 0x1ad611586b509aa 0x3b12367c38506c5 0x3062374c2650b96)) (q (w 0x99410185cb03c6 0x1c8e0e882cc83c7 0x1cc617f83030af9 0x1d8e15e8ba30efd) (w 0x21408182690c6d 0x14044af46378c32 0x217c2ac813f03ca 0x13447781151e32)))))) (q (q (q (q (q (w 0x1f8400489f701b6 0x30c6ad82cd138a 0x9a40ba8bdf0c6e 0x1f82280c619010a) (w 0x30c05e86e71532 0x140430c808502ea 0x1864058850101fe 0x1d8c3bf87811af6)) (q (w 0x1dfa280c7870ad6 0x106468f46378272 0x159c39082cc8833 0x1d8e012808504d2) (w 0x3ee22d5c12b0b55 0xb340ed81d50786 0x1f9a1e1ce9904d2 0xf0c04247779b66))) (q (q (w 0x20dc2ce897a8f33 0x3a640f380b10eee 0x11a468c4777810a 0x1fc23ddca3d0c16) (w 0x16bc3bb87bb0eae 0x3ee40ac85f91cfa 0x1e641668b9914d6 0x9a43b18e9903ce)) (q (w 0x26523b1c77f010a 0x93411182cd029a 0x1d8c04282690496 0xb340a68b988ec7) (w 0xb340958c5a8eef 0x33407b479984d2 0x32a477d83510e82 0x10fc52480b3055e)))) (q (q (q (w 0x29ac1058e7d087a 0x1ddc7dc818902b2 0x20243f082691732 0x2e8c3bf80b10ec6) (w 0x7940f380850a02 0x3de5d180851c42 0x9a407b87771d31 0x2a6a07bcba3010a)) (q (w 0x11a424388071e96 0x10e4559880f100a 0x2cd470184fb15fe 0x46414f822d0ab2) (w 0x4ac3cc81891112 0x202407b82cd0786 0x1dfc05887630fc2 0x140404282691746))) (q (q (w 0x204c15085aa81ef 0x13ee134880d0c42 0x1c8c16685671111 0x13ee07b84fb04d2) (w 0x13ea200c4010959 0x100607b84010f32 0x99c200812d0eed 0x13ee0ac82cc8803)) (q (w 0x4542008dcf1cfa 0xcc4406440184ce 0xcc448888e28663 0x65c53588ef087a) (w 0x99c08a80f70802 0x1e44313879484cf 0xba407b82670803 0x3546d18e9884cf))))) (q (q (q (q (w 0x1e5a06ac2031dba 0x3dc3c8862104ce 0x204207bc7870ac6 0x100404242678c3e) (w 0x16ae10e824c8803 0x10023b1c2691d32 0x1e5a3bbc0f70dce 0x2160428799913a)) (q (w 0x3de3bb8d8501ed 0xbbc1e880c10845 0xa4013891e85df 0x1eee0c38a428eef) (w 0x2a43dd8ea31551 0x29e23ddc0071486 0x255417389bd0a0a 0x82400287bb049e))) (q (q (w 0x8246db824e8f77 0x8240748ed08f7b 0x27542f982748f83 0x1eec09d856d0f82) (w 0x8a4127814f12aa 0x2d1c104824b0b4e 0x25543dd821701ee 0x4dc5a347bd8f7a)) (q (w 0x82412789550f7a 0x27d455347bd8f76 0x1eec0618b470012 0x24ac3fb47bd8f7a) (w 0x1f063fd87f50ffe 0xa2a3e2c42b10c1 0xcb40278a710bae 0x3b4244846108c6)))) (q (q (q (w 0x1f2621582f88baf 0x4122d5c5ab0491 0x3a43ffc0730186 0x4c413585aa901f) (w 0xfe444d86629053 0x249a1fcc4d5110a 0x171c2d246638a4a 0x173616b85cc9077)) (q (w 0xdc2428c0051611 0x141e74371890e 0x218631289c6879f 0x5a317c62f15f5) (w 0x127c26b487f95a2 0x222e15e888a9113 0x155a2e8c62d0ba1 0x18b42e945578c46))) (q (q (w 0x4e31480128ba7 0x2d5229ac0030a69 0x1c527489d88ee 0x239e003891691c7) (w 0x142309c2b70c25 0x1b9c1e140518226 0x21960ba88648787 0x55247ac00514ed)) (q (w 0x5d44cc415582ba 0x1cbe0ba872e921f 0x3eea385c1750e15 0x188443849178662) (w 0x21ee311887a90e3 0x21f2466c6271199 0xb541d3487d856e 0x22563188894874f)))))))) (q (q (q (q (q (q (q (w 0x28a2375c1750dd5 0x42c0cc42b7856e 0x18ae31588e48333 0x159c01384191d95) (w 0xe5c03683730206 0xafc00b82c6924f 0x142c7f18c1e92bf 0x4cc2b3826b049a)) (q (w 0x9c20c496f8a4e 0x21fe43f84ac8833 0x21ba009c5dd0025 0xaf4336486f8c4e) (w 0x1c1e30f87068cdb 0x3c4a312c6250e15 0x3b4186470b84ca 0xc36316889281db))) (q (q (w 0xe9a060c0c1142d 0x134444d43a785ae 0x66631881989127 0x104244dc52709c5) (w 0x38c5b7497b816a 0xf347048e8b0846 0x1c641a584629317 0x3443d3434b8912)) (q (w 0x1de431387748e33 0x2666480819c932b 0x22145f083991915 0x20ac30f882c8733) (w 0x1dec30f8778938b 0x27561528084939b 0x275446788d70109 0x209c6398824810b)))) (q (q (q (w 0x1eaa467c8150ede 0x1fba4eac7af0c4e 0x10024ebc7eb0c4e 0x9a41fe4085810a) (w 0x1dfa1fec115010a 0x39f42db4401825a 0x149e04282690a4e 0xa8408c83fd87fa)) (q (w 0x9a44b086e7059a 0x2141348693010a 0x248c20945b78f22 0xd5453e469398e6) (w 0xe7442a8de51492 0x2cd421e8559062e 0xb340c48119045a 0x38745cc808504d2))) (q (q (w 0x46478c822d1b4a 0x21413482cd0312 0xd560ba8732862f 0x15663f5881b1072) (w 0x3dc21287330f1d 0x17e42cf896f0f12 0x2d466a8e9902b2 0x9a4166814d049a)) (q (w 0x21418b8a6b0872 0xb8434949238b6e 0x1d9c3f487e300ba 0x1a4c0ba89228d27) (w 0x2d42cf896f0ab2 0x10e474c824d0bf2 0x33540ac877f084a 0x4ac6288a6b029a))))) (q (q (q (q (w 0x3dc37382cd062e 0x4ae2db808504d2 0x25da18bce210109 0x1b9c04283fd0e16) (w 0x1566042812b062e 0x4622cfc6e70109 0xa8414982a50a4e 0xba2095c12b0ab2)) (q (w 0xff6149831707fa 0x17e2107c12b041d 0x72411289ad11d6 0x15a41fe8269110e) (w 0x2143b18e99041e 0x386449b8d3a8393 0x72406a876304d2 0x24042820f0ad2))) (q (q (w 0x9a474c824d014e 0x9a457e40d5810a 0x35409b8009010a 0x726107856909c6) (w 0xff40e4852902a5 0x4dc042856904d2 0x369206ac20f01aa 0x92c1268a2f1b7e)) (q (w 0x9a407b8359018e 0x54e06a8003010a 0x20bc40b8dd706a9 0x2d405881590fce) (w 0x197407f877f1732 0x9a407b80db059a 0x35409585b7010a 0x1cb43be415382a6)))) (q (q (q (w 0x183c63941c98f2e 0xd564568788841f 0x69600181a50e41 0xf0c78c8153055d) (w 0x1b9c1668189034a 0x3541fe808504d2 0x54e1e1808481ab 0x20dc0a9884d0fd9)) (q (w 0xd643bf80b11062 0xff409585b701ee 0x3542b480850ec6 0x120c2c881fa81ef) (w 0x3a7c6f58609019e 0x1c2449686c31b66 0x15340cd40cf91c2 0x339c0b680cf0cd2))) (q (q (w 0x1f9c0ba8cb70f4e 0x21413485dd045e 0x20dc41881330236 0x3dc09c877f0162) (w 0xff409585b701aa 0x217c08c40b18b3e 0x21405881d703ba 0x6ec3af4085862e)) (q (w 0x33e0dd87708163 0x20bc41989831211 0x1954769845281ab 0x27242cc898881ef) (w 0x2f2c2d4412b87be 0x54e04287848273 0x13e20d2cd310899 0x20a408c41fb8b92)))))) (q (q (q (q (q (w 0xf4410685ac84d3 0xc5e191882c855f 0x2ac21e0c09d0781 0x216465043c3957e) (w 0xff64b98831106a 0x1f643fe82591085 0x149e186884289f3 0x1ed2294c18f1561)) (q (w 0x11bc4094559838a 0xb840ce4599900e 0x36c45ff8a408b3f 0x18262b5877e8b6f) (w 0x1a4e2318d0d08cd 0xe5c4938c4f1d95 0xeb420846c39b3a 0x1ff41c087f28dcf))) (q (q (w 0x1d8e52485fe8e43 0x1faa0d5c3f70355 0x5443da47e38702 0xbb41be8eaa82a3) (w 0x94437747ed85f2 0x3c618280f08ddf 0xe9a414ce5114f1 0x29041cb839b074a)) (q (w 0x37321d3c22b1bc6 0xbbe10583d105de 0x16a0adc1f302b5 0x17ea419c439117a) (w 0x2143c0485984a2 0x1fec63b880090bf 0x36e2443c0170ffa 0x12e2475c49b092e)))) (q (q (q (w 0xc8c1b049099622 0xb8426f8af69247 0x25862a38d36926f 0xbe0ed802f0121) (w 0x1be2048c5c7152d 0x211a37cc0171622 0x31cc3c8496f82da 0x26b64708a029313)) (q (w 0x5c162862f09f1 0xa5e1c2829693b7 0x2104413892b1071 0x6f42c0481b9036) (w 0x205449b88249083 0x15c0814a019056 0xa1e0428286941b 0x34d200ac01509dd))) (q (q (w 0x20d2507c0050006 0x211a293c8110a4e 0x146b84a1381a2 0x38042388676942f) (w 0x1aba33bc4530caa 0x163c6064a258602 0x329c77e86389453 0x19b251bc25304ae)) (q (w 0x3a5a0b5c16b00be 0xd0429e4a3d816e 0x50c27843398672 0x22fc49c41438296) (w 0x1a5c11886948683 0x5b409e87570fa2 0x1e34085878489e3 0x348c156453d8efa))))) (q (q (q (q (w 0x1fa2156cf150a52 0x10ac32a48bf89be 0x290e0b6888a947f 0x3cb2527c6bd06c9) (w 0x19b414a853b0df6 0x298e170860f06ca 0x211a1a0c5290681 0x3cca091c7410246)) (q (w 0x14a62e389391492 0x28aa49cc8730c91 0x3a4c5664a6d88de 0x260c6664a7781be) (w 0x25c0004a7d9062 0x4ac26540018436 0x2a5e49587728257 0x1ecc41b4a998ede))) (q (q (w 0x1e5a54fc7e71062 0x146fb47b38f66 0x2ab60e2872e9557 0x3b4405680a912a9) (w 0x189255ac2091552 0x15e655086490af2 0x290a55fcd9715bd 0x36c5fe4acb8362)) (q (w 0x107c09c85fa95a3 0x2b9209cc3c70b92 0xf445044ad3962a 0x2b562378dea87a3) (w 0xf344c589b51545 0x26d60e2875e9317 0x1072028c06300a1 0x7ee60382d903f6)))) (q (q (q (w 0x32ea56dcde70f09 0x34b43564ae380de 0x2b8e3568ae31396 0x2b6a573cdd90515) (w 0x4dc4a34ae395c6 0x91452c4aed849e 0x1bc0bc80e50516 0x296657186031396)) (q (w 0x25144ad8df50515 0x252c52c8d3f14b2 0x1e224a2cadb14b2 0x25143564a599362) (w 0x21468749459afa 0x2b8e062810295b7 0x2a7408180850195 0x2bd60428e6e95e3))) (q (q (w 0x15943c84945928a 0x2bf6484880895f7 0x2c06311846f0c91 0x16442e0c7390b81) (w 0x345429f867d1892 0x192c3a589fd0a8e 0x1ce60ba858b0992 0x17060ba8c490b81)) (q (w 0x1ce42c88b0f0afd 0x263c68a853f0cfa 0x1324325874b13fa 0xcfc0ba858b07d6) (w 0x2d922c8c5470c4a 0x95c19f8591060e 0x263c34a875d0afe 0xfac26486a10e96))))))) (q (q (q (q (q (q (w 0x151c31281750b16 0xd7c2b38810860f 0x104a29dc6bd0a76 0xefc31e8363001a) (w 0x2a14224809d0652 0x144441e853b0b36 0x1af435783030612 0x1d2c4fe84cd0da2)) (q (w 0x15bc49d84cb1392 0x18940ba858b07d6 0x1acc3f781710a8e 0x137c15d400d8d8a) (w 0x15ec00682cf0676 0x3124312874b13fa 0x15bc49d85470b82 0x70c0e081110fde))) (q (q (w 0x1a7c1bc8e2a801b 0x1dfc0f98a03001a 0x6f439c8c490b82 0x24ec264864b060e) (w 0x5d42c583eb0ade 0x363f785470c4a 0x8e43a080b51131 0x1a14006825303d2)) (q (w 0x5d42b7893b0992 0x35b4004400d8fde 0x5c64d08ec10223 0x8e626a8ab31491) (w 0xb3412881230475 0x3302091c4c90d0a 0x4640c7c18f031a 0x121c77b8a5a8577)))) (q (q (q (w 0x10ac20942cf9dda 0x194c078432985c2 0x133443d872d11ca 0x179473f40f18902) (w 0x19721bcc14b0612 0x11241af43bf81b6 0x142430387108893 0x87c47244098812)) (q (w 0x378a29dcc490b16 0x3443cf459191fa 0x194e37688968c7b 0x2a1418e89e508c5) (w 0x7bc1db859a8d67 0x1c4c38a86330cca 0x5242ba85550e2e 0xc0c01d80110306))) (q (q (w 0x19c46fe81a30fa2 0x272427f88750992 0x137c2c2833d0996 0x36cc7cc87848077) (w 0x15fc2b5877f037a 0x2c842d3854503ce 0x13242d7871b0c96 0x140421286f1027a)) (q (w 0x143c313843709c6 0x1e543c385630f22 0x1e120f7c78f0872 0x15ac3bf81bd059a) (w 0x21bc2bf82510362 0x85c3c8850f0a8e 0x1e5c30f813d0e36 0x1e1c280842503de))))) (q (q (q (q (w 0x7be21c87950f1e 0x2bdc47d8a230e61 0x1c6c43a8797002a 0x4f427f85b10b66) (w 0xffc313850f0de2 0x290419b8437084a 0x10e43ca84330a02 0x137c2b187910f26)) (q (w 0x1e1c3c781ef0f26 0x35f20f7c7870ace 0x15a41dbc77f15b6 0x11cc12a8eb08aab) (w 0x3abc43884ab0bce 0x1cf463e850302ce 0x4f438d85471152 0x95631384ff13fa))) (q (q (w 0x2acc3af81bf0e91 0xcdc12a878b14b6 0x1e5a332c0850f02 0x1e443bf86650526) (w 0x1d4c16346658f2a 0xd8435f86a1053a 0xb1e0de838500ba 0xc8c163839d0ebd)) (q (w 0xd2a163c7850c4e 0x175c07489b11d16 0x10cc47d82c70f16 0x19943c8877f0f2a) (w 0x139c2aa85690ac2 0x10e421b8a4103de 0x2a9438f42c7884a 0x175e21b8a5b0866)))) (q (q (q (w 0x129c1288a0f1e69 0xcb400485d70f26 0x10dc2128a5b01d6 0xd6421c87951482) (w 0x1962196c55503de 0x97412f847306fe 0x129c383875d0a06 0x97e2a381bd0c4e)) (q (w 0x3a8428f8417123d 0x97c3c982091512 0xcb43c582550f02 0x19943c282c70f2e) (w 0x15a42b0877f0f22 0x1e542198437084a 0x7bc52083370872 0x2462104c55509ce))) (q (q (w 0x162c7fb4255879a 0x16c412a879284bf 0x10e43ca825f0b5e 0x192c21b8a5b0f06) (w 0x9562aa82090992 0x10e41a583cd1991 0x25bc462425f886e 0x97c06682090f06)) (q (w 0x3fda12ac2550f2e 0x10e43ca82550c4e 0xe140df890e84ab 0x1dfc02e85610f22) (w 0x8243c181ef0ad2 0x2acc3af82550f16 0x97e21b88fb1482 0xe9c3af851b1189)))))) (q (q (q (q (q (w 0x1e442a385eb0efa 0x97c3cb861f0ac2 0x1e0c12a878b0646 0x7bc21c87950412) (w 0x392407a8ab28413 0x1bc41c285af0ebe 0xd6452084250d3e 0x1e5428784e303de)) (q (w 0x956104878f0872 0x16942d3829307a1 0x16bc378425f810a 0x10e43ca842504be) (w 0x1e5c10484e30f1e 0x1d4212fc79104aa 0x1c9478a875f0456 0x1c6c0a085af1442))) (q (q (w 0x1e1409e88790de2 0x9543cb88fb04be 0x7bc5208437084a 0x1e44287862709c6) (w 0x8243c784390f2a 0xad414387848457 0x15b212ac1750f06 0x5d43c1825f9ae6)) (q (w 0x8240f783590456 0x7bc1ac825e8457 0x224c26b425f8412 0x1bc42d8879711f6) (w 0x1e4421b842504be 0x8ac3c984390f2a 0x14fa12fc2090f1e 0x1abc320854b02d2)))) (q (q (q (w 0x16cc4fe8af705be 0x13fc37d821f0286 0x5d414a88790de2 0x1e4c26f825f0f06) (w 0x1e44313850f0456 0x7bc5208337084a 0x10e43ca82090f1e 0x8ae47d8c6a8287)) (q (w 0x7b454883e30c15 0x266c2f38cd70b2e 0xa54358873d0e8e 0x1e5c30f85b1027a) (w 0xcdc3c984df0456 0x97e0ba87950f1e 0x182a163c46917d9 0x50c16387950c3e))) (q (q (w 0x5d430f813d0e8e 0xb1e21c87950f06 0x3924196c0f517d9 0x1e5c16385af0697) (w 0x1e0c12f84e306b2 0x29040f782090286 0x97e2128439086e 0x10dc12f88fb17d9)) (q (w 0x105c414425f8286 0x12ac79a82511552 0x16bc00b87851afa 0x8ac2b285b70526) (w 0x290421b842511f6 0x10e43ca820909c6 0x8ae12f84330286 0x1bba163ce351871))))) (q (q (q (q (w 0x1e4c26f859703ce 0x12ac4cd8251058e 0x187c3c78d7d052a 0xb1e2b287950f2e) (w 0x1e040a082b50955 0x1e5c30f8785058e 0x1743db42b58f2a 0x6c40e9877f058f)) (q (w 0x16320e9c0850f02 0x14343af81d313da 0x1d1c12885e70926 0xa1c09e84ab0e7a) (w 0x1e3c0f78425056a 0x10cc0a189af0412 0x8ac3cb861f04be 0x1e4a0e9c4390f2a))) (q (q (w 0x74c2d785b10696 0x138c0a1822b0f2e 0x1e540f783590412 0x158c07a41438872) (w 0x16941e38db103a7 0x16bc2d887931c92 0x7be27187950286 0x36c43c583c515a5)) (q (w 0x11a423b856309a6 0x1d1c148860b0efa 0x2143c08255027a 0x7bc3ca861f0286) (w 0x11a426a42098f2e 0x4f43a381430c16 0x8242b28d7d0457 0x1e5c3ca861f03de)))) (q (q (q (w 0x1e5c30f822a83df 0x7bc3c181750f2a 0x36c41e38ad283df 0x3922104ca1b09a6) (w 0x1e4c10481d31496 0x50c0f785af0b62 0x16a0e9c7950f2e 0xe7c56741ef91a2)) (q (w 0x7bc0e9814315d6 0x23a20e9c5630286 0x15840e941ef8c1e 0x3aea0e9c1430cf2) (w 0x1872115ce0b136e 0xe1400b84cd0d7a 0x26c40a1894f0f0e 0x1e44115875f17ae))) (q (q (w 0x7ba12fcd6503a6 0x10843c382db070a 0x97c074878b0ad6 0x8ac3af8bd71362) (w 0x35940e987910286 0xb1c3c3422b802e 0x1e140de801705e2 0x74c3c887810842)) (q (w 0x97e0a18bf70f1e 0x97c32b825107a9 0x5c6b281d30f22 0x3740d6822b0efe) (w 0x26c407080090f0a 0x1e46338850835b 0x1e3a12fc81d0012 0x1e463382878f6e))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc0de8017000a 0x15c0e987910f0a 0x6b4082825f0f02 0x50c11589b100f6) (w 0x50c0d68105172a 0x26844e1407b9362 0x1e0203dc07b0ebe 0x14e414b41ad850e)) (q (w 0x1af438d819f06c2 0x1324266813d0ce2 0x15c0388787070a 0x6f400b8d650202) (w 0x1e443c2822b0efe 0x394546875f03a6 0x23ac4b6407b80f6 0x3a3452d422b8682))) (q (q (w 0x15ac07a84d484bf 0xb943cb42878286 0x5c397875f0946 0xa1c3bf81bd0f0a) (w 0x1e2c3be886d0f26 0x40406680e701b6 0x1e0c3c280170f02 0x50c0e9879100f6)) (q (w 0x31c07f4287866a 0x13fc48280ba856b 0x1dfc00b8d650f0a 0xa1c02b806300de) (w 0x3fa03dc07b0f06 0x40a05dc07b1362 0x230a143c07b1362 0x26c405d8287103a)))) (q (q (q (w 0x218203dc14300f6 0x137c63e40bb960e 0x1e4c2d88870850f 0xda2163c7970f22) (w 0xa4407a8d9307e2 0x35940e982c704be 0x1e5426c84d508d2 0x1ec149807b0286)) (q (w 0xbc6149807a858f 0x350212fc25f01e9 0x269c12f8c1b04da 0x74c0a184d914d6) (w 0x135417882c700f6 0x97c26a42c78286 0x135219ac14305e3 0x259c1d5434b8286))) (q (q (w 0x21b21a6c34d1322 0x1e2c3cb862101a2 0xe9c52d88fb0efa 0x1e4c1a5834d185a) (w 0x2143c08143066a 0x1e44163878300f6 0xcd60a184d903a6 0x13521a5c14309b1)) (q (w 0x50c19a834b134e 0xe5c2c8433583a6 0xd2e0e98391071a 0x23ec3c5815b0f2d) (w 0x2cdc3be84d514b6 0x2143c0814305aa 0x1e54163878300f6 0x3b547824369866a))))) (q (q (q (q (w 0xc2e18583131156 0xe6c1858a310755 0x7cc264868506d2 0x1e0c6b281430f26) (w 0xcd43ca8627058e 0xd2c03d80850f02 0xd2c17881d30f22 0x8543be42f18286)) (q (w 0x24443c58ca90b76 0x135412f88f90722 0x35940a184c90c96 0x1e5431382c70f06) (w 0x8560e98791066a 0x1e5c3c5815b0ef9 0xe4447b88f91952 0xb1c3c180850f02))) (q (q (w 0x8543c983350f2a 0x56e03d814309aa 0x2fbc1d684890d4d 0x1e4c0f9805b15a6) (w 0x85414a899b0f06 0x189c0428781058e 0xbc46b283350f2a 0x50c26a81d30f22)) (q (w 0x50c26c815b00f6 0x192c5c5827e82b7 0x1df406884b90dc2 0x1e2c26b8469093e) (w 0x74e3c388850f22 0x10a426283bb06bd 0x1af41708733082a 0x10b210ac4cd0da2)))) (q (q (q (w 0xd8a163c4c1080a 0x111418f806105c6 0x10a426284270982 0x105404a82c685e3) (w 0x256170859f05e2 0x101445680610429 0x1b4436f8095098a 0x113a04ac4cd0d7a)) (q (w 0xd6c25242c78892 0xdf41bb84c30c76 0x19fc36f88c9058e 0x852163c2e1075e) (w 0x2405a81750016 0x37406c81030f06 0x18c41df8ebb00d6 0x7e43c682bf0a7a))) (q (q (w 0x19fc35e82c6842b 0xafc31882150efe 0x5c43c442c78f1a 0xafc29e82c70617) (w 0x296408142c783f2 0x7e41df806b042a 0xc2a10ac2bf0a7a 0x8543bf8d7d012a)) (q (w 0xafc29e8631058e 0x14f204ac1f90f1a 0x8560fc82bf02e2 0x113a163cd0515a1) (w 0x3fda185c46d06ee 0x2b04462805f1a72 0xb8c20183bb0616 0x103a171c63105ba)))))) (q (q (q (q (q (w 0xd7c1b284c3006e 0x2eec448430b864a 0xd7c1be8377098a 0x1b7c171830b0646) (w 0x133437286bd0da2 0x1e343188e6f027a 0x8543c480950f1e 0x1b7c1788410812b)) (q (w 0x133404986bd0da2 0x1e2405a80670012 0x39bc0b880ff0202 0x18c475d877f1fa2) (w 0x25ec3c442159d82 0x1b4426081710206 0x39bc31884cd02be 0x36400480671fa2))) (q (q (w 0x36610a80cd01b6 0x362097c12f0efd 0xafc29e8fd1012a 0x290a04ac1f90f1a) (w 0x1e443bf878f037a 0x1e0c2b1856b0ace 0x13243388c3b01ba 0x1e0431880950f0e)) (q (w 0xafc29e8fd11cde 0x30ea04ac1f90f1a 0x14f404a878b01be 0x2206cc1f9057e) (w 0xb1c53b80d9148a 0x37c07f81f91fa2 0x2543c582bf0a7a 0xafc0fc853d02e2)))) (q (q (q (w 0x36666c8792812b 0x18b43ca8e870f21 0x273c3ca41f98c52 0x119c24783ad0a4a) (w 0x49416d878f1e0a 0x266c11e83630236 0xa540f986850d7a 0x188c3c184c9099a)) (q (w 0xe0c3cb879319d6 0x2d43bf82a71466 0x3fc32e80490f0e 0x2402b8071008e) (w 0x29dc4ae8acd01be 0x1e043c681710ebe 0x2543c280851cde 0x26844ae8008842b))) (q (q (w 0x1e3410a81091a22 0x7e60fc8796842b 0x12e4370864b0e85 0x2143c081f308e2) (w 0x1dfc3168532858f 0x1e1c2b1856b0f22 0x1e0c0f980cd058e 0x2143c0879301ca)) (q (w 0xb1e3c680630202 0x1e520fcc62303f1 0x22dc3c8877f1d72 0x282426e8a4b137a) (w 0x1bec3cb83ad0cce 0x1e0414a82e502be 0x2143c787831cde 0x2408080e5019a))))) (q (q (q (q (w 0x159c484878685c7 0x21473782c705c6 0x1e343c5847103f2 0x240318101019a) (w 0xc8c34042c79342 0x1ac036877f0f0e 0x33b405f87830206 0x7e43be8471058e)) (q (w 0x1e2c3c680950f0a 0x189c57d42c7842a 0x18b432442e38f2a 0x1e32172cfad0f22) (w 0x3a0427e41f983f2 0x1dc44188809109a 0xbe2178c77f0a0e 0x33a217cc4a1099e))) (q (q (w 0x14c47438f870c5a 0x26bc77d430b8efe 0xe6433c43258932 0x3f2219ac4890ac6) (w 0x5c18587e70c46 0x1e2185c16d0322 0x3fc0808d05003e 0x3b6446c434b810a)) (q (w 0xd6e042834b16c6 0xda600b829313b1 0xb321bfc28d002d 0xdfc08c81dd02aa) (w 0x134400b84ad051e 0x25fc64380168733 0xda400b82cd073f 0xe7e1b4839e875f)))) (q (q (q (w 0xa3c2af858d10fd 0x5c1d785f5073e 0xa341b4839909a2 0x1745454399802e) (w 0xe7e1ba896b107e 0x20441308a8b1079 0x1e4c4e2839f0c3e 0xfbc65989cd157a)) (q (w 0x2f845238375074a 0x1584271856309ae 0x1e2421284ad0ade 0x9bc6a08016873f) (w 0x50c1cc837f073e 0x25fa0a1c369002e 0xb341b4837f190e 0x204a0a1c0170286))) (q (q (w 0x174093426784ce 0x29d43c983b904ce 0x26bc23489cd138a 0x13541ba83a5188e) (w 0x3a142b084e309b2 0x462093c8bd002e 0x49c00b828f06fe 0x16a093c14306d2)) (q (w 0x1e2426a88d10ac2 0x49e0a188bd024e 0x50e3bd86210ee9 0x27641b4812712fd) (w 0xda634e8016824f 0x5c1b4829312e1 0xda4149819686d3 0x49e00b81270616))))))) (q (q (q (q (q (q (w 0x2143ec86270fb5 0x28b40824197802e 0x7e60fc80168617 0xda644588571ef1) (w 0xdfe3ee861f0fb5 0x22bc1ccc0ab01fd 0x1e421d7c0851796 0xb621ddc995037e)) (q (w 0x3bec72b8ca90f72 0xf1e1cd897c878b 0xe6c26b849b005d 0x7417b43d1802e) (w 0xa3c1d7401d82c2 0x5c6cf82cd0232 0xe620b0c4ad0446 0xbde1498a09014e))) (q (q (w 0x58600b808502c2 0xe6600b808505ed 0x28c1e282d70ec5 0x21450488ef0156) (w 0x32a051c223002e 0x3fc485834b00ea 0x2141068a6b0872 0x2ae2568191002e)) (q (w 0x2ac10980a701fd 0x76c0ac80a3050a 0x6241cc84ad0232 0x5c04281610596) (w 0x1a7410840a38446 0x5c042810d0b1e 0xdfa051c0a30446 0x1e62055c017010a)))) (q (q (q (w 0x122423040a38146 0x21417b80a282c3 0x33d2051c1f9002e 0x2414322888b170e) (w 0x7cc13d868f0d1a 0x1e4a0c4c125002e 0x2ac0c482119a8e 0x139c27180a3024e)) (q (w 0xbde2b187ce8597 0x1e6c3e9837f913a 0x6243ee8cb7059e 0x214165810d04de) (w 0x1e0c00b81f9024e 0xb32165c017059a 0xe6600b82cb193e 0x21246ce8d091299))) (q (q (w 0x236407f810301d2 0x1af411d80b504ce 0x68c335866f0c8a 0x158c133805d1a8e) (w 0xe6405589cd024a 0xb2c14882cd04a2 0x5c30c84e709c6 0x7e405181270322)) (q (w 0x20fc30f883c8597 0xa345e685610733 0x5a1e2c017051e 0x2c4c2c644039502) (w 0x1ea42a283750546 0x17444e8a051246 0x27f420185631016 0x209413d868f0d76))))) (q (q (q (q (w 0x1fa43eb82cf03e6 0x4342b0883f0ee6 0xf140938017010a 0xa8e3cc81f90596) (w 0x5545f6839f09b5 0x5c042827303f2 0x55474282ba82ab 0xe9400b8a81059a)) (q (w 0x202a0aac1f90546 0xa7c3d4889d0ac6 0x77408c883f0fd2 0x1584093815503ae) (w 0x269414682a3802e 0x75c0ee8119059e 0x55404281f90ac2 0xdfc3cd42bb802e))) (q (q (w 0x2694146829f0f96 0x49464387dd059e 0x158409381550576 0xaee00b808503f2) (w 0x150c3e9832305ed 0x5c0428d75059e 0x9b460e42cb821a 0xda42868119002e)) (q (w 0xf14151410d821a 0xb2c08682cf104a 0xaec0cd86690e12 0x75c0ee86190ac2) (w 0x5c0aa81f90362 0xcb43c4410d824e 0xd9426f82e10f26 0x66e22383230572)))) (q (q (q (w 0x135c5f6837506a9 0xa8e2d6879283af 0x167c79683ad09be 0x13646f184250f12) (w 0x27140eb8c47090e 0x158c133805d0336 0x1c2448e86fb0d7a 0x222c334866b0cde)) (q (w 0x6c405184e30732 0x2734055812703f2 0x43400b815503c2 0x2fb41ad40ab8ac2) (w 0x5c17480aa821b 0x26bc296858c82ab 0x7e424b855f11f6 0x5c055815503ba))) (q (q (w 0x5c780810c82ab 0x7e410b83590322 0x55400b82a70526 0x2ac0fc83350156) (w 0x1e42086c97f0157 0x5561b085410aee 0x66e4ac83a91cf9 0x7478241d78f26)) (q (w 0x68c0cf811b0362 0xfe43e9401d8c32 0x1e6c00b808501a2 0x21413f827b03e6) (w 0x1e0c0eec793002e 0x184400e866911c2 0x66c2fc8439087e 0x28c093826f1d36)))))) (q (q (q (q (q (w 0x5c08682a70526 0xa9408c81f90ace 0x7600b810d0542 0x67c1a181bf0301) (w 0x5c04286190346 0x3de210bc0ab024e 0x22fc3f4853f0ae2 0x1bec0ee87eb0f96)) (q (w 0x19a433588e10e12 0x17e43088cbf042e 0x25643c9811904de 0x21400e84e30ada) (w 0x2ac05181270322 0xa8415282a70526 0x760fc8017021a 0xa9408c826f09f5))) (q (q (w 0x7400b810d0542 0x3444818996803b 0x33820eec973019a 0xa9c4ea81dd0776) (w 0x5c086829313ae 0xf4210bc0ab003a 0x122422e84d507de 0x55418e8323132e)) (q (w 0x85c5b98567130a 0x1aec4fe81a3024a 0x77413f868f120a 0x65c4eb811913aa) (w 0xa94150801d12e6 0x18640868293054e 0x760558127002e 0xe344ca805d1309)))) (q (q (q (w 0x135c54a89731566 0x5c43182a509aa 0x2ac4b984ad003a 0xeb40c482a2821b) (w 0x159c21684e316e6 0xc8c34889850dbe 0x265c0688b4d04fe 0x275c08684690912)) (q (w 0x27540cb80a3024e 0x5c2568973054e 0xa4c00b410d8156 0x43605584ad021a) (w 0xa4c30883f901dd 0x49e00b82a70336 0x1741988c8d11a5 0x40c68281270286))) (q (q (w 0x17e421c8a9d0202 0x2140ac81db14d6 0x7402b80ab0146 0xb34086801704de) (w 0x28e086801704de 0x10fc30d8a5b16c5 0xa3411c85fb0872 0x4645cc829f045a)) (q (w 0x5c080808510fe 0x64400b80a311ae 0x43400e80570156 0x49e15280168147) (w 0x244464681ab09a9 0x5562b388d30722 0x6340778485078d 0x1ad414781d500a2))))) (q (q (q (q (w 0xcc402e81430472 0x2a74080812702aa 0x7402b80ab002e 0x7e40518113021a) (w 0x320c78f8238803b 0x25642e387c280a3 0x3bc08040a38f26 0x7438140ab953a)) (q (w 0x49e1368c7e821b 0xa9400e89310efd 0x5a0a1c0170542 0x50c6cf415585d2) (w 0x1dfc171801702aa 0x5e086897f003a 0x1e4a00ec06b0209 0x285c3c9410d98ba))) (q (q (w 0x25604a87848287 0x1faa0aacdeb0f2d 0x5663f887e10bb2 0x349a0c4c8b50fbd) (w 0x5c266418d802e 0x66e00b89fe832f 0x12a20d5cf970f0d 0x17fa0eec017016a)) (q (w 0xf343c941f9982e 0x80e1018792842f 0x1e4a133c5cb0f25 0x16943c9426d8b4e) (w 0xaee2d4879284df 0x1392165c89f0f25 0x168c3c942e38b1e 0xb2600b82c885ef)))) (q (q (q (w 0x84a161c0170585 0x163c1ed42138b1e 0xbb600b82ec865b 0x179a198c5c70f25) (w 0x5c2f44355802e 0xda61e5879286b7 0xf721bfc58f07b1 0xf4c3c9438d8b1e)) (q (w 0xe7e2d087928733 0x15f21d4c0170b01 0x5c30643bb802e 0xf1e00b857e878b) (w 0x113a1e5c0170899 0x5c30543cd802e 0xf4e2e4879287a3 0x1e4a106c20d0f25))) (q (q (w 0x5c162420b8416 0xf6600b8582858b 0x1e4a1edc017118d 0x163c50543dd9466) (w 0x103e00b84528807 0x12a220acaa90f25 0x2ac43c94437802e 0x113648f87928893)) (q (w 0x1e4a227c5cd0f25 0x2ef43c9445396ee 0x4f600b813c890b 0x1322247c0170955) (w 0x5c14a4493802e 0x126600b84ca852b 0x2ada250c01709fd 0x2d9c3c944a5802e)))))))) (q (q (q (q (q (q (q (w 0x12ae53a87928953 0x164a256cb430f25 0x31543c944c1802e 0x13262c78c02898b) (w 0x2f72265cc2f0f25 0x163c58d44cd8b1e 0x136e5ac8792899f 0x2eca272c0170eb5)) (q (w 0x5c62b44fb8b1e 0x13fe2c78c6a89fb 0x1e4a175c58f05d5 0x336c3c9450399ba) (w 0x14962c78c008a3f 0x1952296cd230f25 0x163c6124531802e 0x150666187928a7b))) (q (q (w 0x337a2a5c58f19d5 0x163c67d455f8b1e 0x15de59687928ae3 0x1ac22bec0170d45) (w 0x5c694457f802e 0x160e4ac87928b03 0x1e4a087c017021d 0x289c3c94591951e)) (q (w 0x168600b86d68b27 0x19222d1ce490f25 0x1c943c945a5802e 0x16a65fa87928b4f) (w 0x1e4a2d6c58f1c19 0x39f43c945b78b9e 0x171e33387928b77 0x1e4a2e4c0170e81)))) (q (q (q (w 0x5c73545cb9d16 0x173e00b87548b9b 0x1ed22ebc0170ead 0x3c543c945e7802e) (w 0x17ae57f87928bd3 0x1f1a2faced10f25 0x5c3e8460b802e 0x183e00b87b68c1b)) (q (w 0x219a30cc017108d 0x5c259461b802e 0x187600b86cc8967 0x297230fc01710b5) (w 0x5c7234621802e 0x189e00b886c8c47 0x384a159c0170565 0x5c34346298b1e))) (q (q (w 0x18c62c78fb88c5b 0x3b3a1abc01706ad 0x14bc3c946498b1e 0x195600b88788a5f) (w 0x98a32bce090f25 0x163c07642638b1e 0x196600b86c881db 0x1da332ca790f25)) (q (w 0x25043c94077802e 0x91e12387928ccf 0x21f2334c0170dd5 0x5c46a466b802e) (w 0x1a062c788488cdf 0x1eb2343c58f165d 0x163c3df468d8b1e 0x69e00b81a68d1f))))) (q (q (q (q (w 0xcba29ac5350f25 0xb9c3c9432f8b1e 0x1a4600b8bc285cf 0x19b207ac0f50f25) (w 0x26cc3c9466d802e 0x1a8e47f87928d3b 0x1e4a0afc01702bd 0x163c09a46178c2e)) (q (w 0x5fe2c7817e826b 0x27821a7c58f069d 0x5c54d46a7802e 0x1ac655387928d5f) (w 0xc4235fc58f17e1 0x5c04d43118b1e 0xade00b82b68137 0x1e4a04fc017013d))) (q (q (w 0x20ec3c946c59e72 0x1b364b687928d93 0x1e4a36bc58f1c7d 0x5c4e345d58baa) (w 0x1bae00b87328dc3 0x1e4a2c2c0170b09 0x5c3954205840a 0x1c1e00b87c88de3)) (q (w 0x69238ac017137d 0x1ef43c941a5802e 0x1ba637487928e3f 0x3992392c58f0f81) (w 0x163c4ba472b8b1e 0x1e4c00b835c8e5b 0x1cbe4aa879286bb 0x3192398c58f13bd)))) (q (q (q (w 0x163c1fc47338b1e 0x5c2c780d487f3 0x3de00b80f681ab 0xf7a39cc7bb0f25) (w 0x5c10743df802e 0x11062c78440841f 0x1e4a3a0c01719ad 0x1ddc3c941e383c6)) (q (w 0x1a4e2c786928e87 0x19da3a5c58f1035 0x163c37c4677802e 0xf0e1e187928df3) (w 0x284a0a8c01702a1 0x5c2ac4753802e 0x1d5600b88e48ab3 0x14ca14bc017052d))) (q (q (w 0x2443c94533802e 0x1d5e00b87ec8123 0x1e4a177c2ef0f25 0x5c0b542af855e) (w 0x14a6294879282d7 0x25ba091c0170245 0x5c57e475b802e 0x1dde00b89388eeb)) (q (w 0x15e21eac01707a9 0x7ec3c94579802e 0x1e6600b8a6283f7 0x4aa183c017060d) (w 0x2aaa095c58f002e 0xd043c947ad8b1e 0x4e609c87928683 0x21023dac9e70f25)))))) (q (q (q (q (q (w 0x163c2e247b7802e 0x1ee655f87928b8b 0x13c23ddc91b0f25 0xab43c944f1802e) (w 0x170600b85c0855b 0x1e4a078c01701e1 0x2ad43c947bd9316 0x1f0670f87928f7f)) (q (w 0x28fa29dc0170a75 0x5c01d47c3802e 0x82610487928077 0x6b20f7c01703dd) (w 0x5c2f041ad802e 0x8ae11587928bc3 0x1e4a05dc0170175 0x163c1a6425f84be))) (q (q (w 0x5e00b82f8869b 0x1fe217cc84f0c85 0x1cc571458f953e 0x1e4e4c088348c87) (w 0x1f723e3c2d10971 0x3a0453e47c9928a 0x1fb609e87468fa3 0x251423b8af9032d)) (q (w 0x20a632180089037 0x20da41dc2171339 0x204c18b877b0976 0x11dc2e7827e862f) (w 0x36c4a444bb81a2 0x197e6bb865e8b9f 0x3af2420cf350135 0x20aa423c4a109be)))) (q (q (q (w 0x78a424c8230856 0x1ea20f1c6e909c6 0x15f43f446e98afa 0x192c0f68db2909b) (w 0x2b0c3d748578926 0x143c6fe485b906a 0x21b66248f1690cf 0x1f2a385c1150e15)) (q (w 0x1f32437c7e91ef2 0x3f8420748799ef2 0x1cd4775487d8fce 0x21e643c87fa90ff) (w 0x1fac3f3830d0fc1 0x14ce0f985329123 0x224e15d85af091d 0x3e41a485670831))) (q (q (w 0x226606886ae8693 0x227622e83ef0999 0x227e16c83510141 0xfec682808300a5) (w 0x3fc44f82d70866 0x122c43184d70202 0x247414a405381be 0x79c15d40839bda)) (q (w 0x22a606f8dde8867 0x378a455cde109a9 0x22ac654849d0722 0x127602e890e8723) (w 0x3bec6468d1709a9 0x22be09e86969157 0x189a45ac05d0c1d 0x7cc2eb48b7819a))))) (q (q (q (q (w 0x230e1dc83de917b 0x231e3f78a431079 0x1eba42dc85b1055 0x1e4e2d287c30f26) (w 0x1cd438286011dd5 0x94c12b88b30c82 0x1c1649781448c03 0x208a31ec63d0fed)) (q (w 0x34441547198e32 0x2d407f48d18f5e 0x1fe03f889691a7 0x235624f82a70129) (w 0x16cc222831f0f0d 0x123c36f80b70172 0x16ce1dc81970106 0x224682804301f9))) (q (q (w 0x1b42d948d78316 0xbf4179822f11ae 0x136421285dd12ca 0x3be479a87950632) (w 0x1e244c6809509b2 0x33435745b3845e 0x23665a2818a91af 0x246be88d718f1)) (q (w 0x3cc446c806300d6 0xe6c3c485b30f02 0x263404a84a30632 0x23ec3c584a31482) (w 0x122424d8785131a 0x23542348095092e 0xa4c44c87828b67 0x9540ad877d0f12)))) (q (q (q (w 0x1e0446a84690f16 0x95624485b3010a 0x22660428e6f1131 0xbc3ca83751455) (w 0xa8408c81db1b3e 0x22643c5848d0922 0xb1c3c482930f06 0xa943c6877d1cde)) (q (w 0x235412a808508d2 0x4243c642558b66 0x1fec08587a89133 0x29c2e548d5905e) (w 0x140e28180d905ce 0x1f22219c5af0865 0x8cc1ef42bd857a 0xee404185b1094e))) (q (q (w 0x1e043c587970f2a 0x129e234861e87bf 0x20d23e4c0e50abd 0x96416248d79e46) (w 0x22be45782c291b3 0x34a116c22d11dd 0x1fb46f5447788ee 0x23962a388468fdb)) (q (w 0x1722475c42506a9 0x10ac44a48ef83ce 0x3243d6489584b2 0x23e605489a88193) (w 0xd6438f832f0719 0x1941c78372865f 0xece1d9819680cb 0x26ec0bd81170425))))))) (q (q (q (q (w 0x2ed442548fd8e62 0x3a24215892091ff 0x1a142088929047a 0x65c24981e70da2) (w 0x29a43bf84e3095a 0xd64280856b0ace 0xcca481c2d50f12 0x2a4a379c3730de6)) (q (w 0x1362484c91107de 0x1bca485c909082e 0x1bce1b984d308aa 0x32e41f784551549) (w 0x1d401383730de6 0x2a4485868b0006 0x2e341b944559212 0x32e42b384191176))) (q (q (w 0x31c06180a909b2 0x163a20cc90908aa 0x29a45388077012a 0x353c16a82d707e6) (w 0x159c6778b5707ae 0x21420c80a9065e 0x15ac3bf80c70186 0x2bca197c9cb00e2)) (q (w 0x2a45ab83d705aa 0xcbe2b1832e88ab 0xf5a2c7c0c51789 0x402195c2d70656) (w 0x1d4199845b88b6 0x2a40658d050656 0x216c3f74075865e 0x1e6c23885d08de7)))) (q (q (w 0x1f543ec87650fa6 0x163c0388c588ecb 0x6fc521407580ea 0x1dc441787e71062) (w 0x124c2d286710faa 0xdcc1ba838f0b1f 0xcbc20c8bc5004e 0x159c23183f108d2)) (q (w 0xd64280877f0ac6 0x1e3242dc0750ad6 0xc4c2fb8dbd0cde 0x9c1b98c3310a6) (w 0x85c30b839f0f12 0x2d442d88fd1376 0x15ac23184190152 0x189c32f00ea)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,35363220289262872636243974),(6,74960263567918360487796791),(9,1035928528602734689),(10,7261360160768925175141195976376392),(11,871575679870109442291643645984),(13,13423141001),(14,96217603424401),(21,891813340661211182),(23,524949448326762068645235622033),(29,2515303550008871703600176694640678),(40,139104932864145),(41,1013430327245717661),(44,826975079440188380551618035729),(45,69521536658088626178605256),(50,7822351843439678726283),(52,6494042137350181625991),(58,116012369928343),(59,9150666050926625734753),(61,15101255872),(63,91276888019183213085990929),(65,4243161012903638188054),(66,1581239),(72,1139547609419292786),(74,15033958433),(76,56831271426894235342291427456484769871),(77,292768064398032928),(79,91282385720947998554710030),(80,990908476791406732),(81,76473745438467698732662898),(85,981886983818297482),(88,79169199677487),(93,7708108006276379231926934898696224),(96,8486470661088258408595),(100,7932937721842857205875),(103,8264789916149141086255),(105,12765664863547799822362),(106,69521499287157337619939366),(108,1017933926738837618),(117,986401580642582675),(118,8080637777418975797363),(120,309514328670826703181588963354),(121,66196621656182437750923407),(122,995415378846400626),(123,623984045235574534627597467680),(125,1121502422168338577),(132,85771571437601),(134,842266599142613106),(135,282281158963809348471161749551),(136,118208037208198),(143,103367400792108542871592982),(145,477898050187881837552472375318),(147,1139547609419489461),(149,69521277930738099442663474),(151,765704855117422638),(154,9298276019114752237646),(156,9187451444438664429682),(158,3383358),(160,136352328237113),(161,8486470661086043594866),(162,96722330575259265030094880),(168,8855220860884947025952),(169,1499200),(170,208924121636956),(172,623994322949904817529142329392),(173,1843415),(175,414381199000584218),(176,1139534415481421978),(178,17833685210873310782750726),(181,3800385095994014294027),(184,14429692049),(186,516155),(191,837770147146031219),(192,8855473083357954695207),(194,15680218877804174196748),(196,623994323392716799525843599424),(197,62871669594184056575180936),(198,11806425149670295011375),(199,1085481871218155665),(203,3506238),(204,4169401059854355226653),(205,508963937866727472),(206,1540279456911474758),(210,12987642854850899345440),(211,1117019163707097185),(213,113259361722383),(214,1035927973074952206),(227,33851841631294956146851856),(228,9297861628023166976032),(230,136902151102633),(231,98967926202513),(233,9335065925576226111547),(235,1139547607271882866),(236,1085495067303846033),(238,680077632351952946),(241,9187564036076602826866),(242,1080963428250927248),(247,409871551857999934),(252,108208048306936699987476518),(253,75264155635162102235725938),(254,34456525915544702910005266),(256,968375087236817043),(257,100617462112370),(258,132503701987442),(260,72846267147486191104483442),(261,100617327632498),(262,102816350888050),(263,34155954825249060804501518),(264,9298276030114432434290),(265,819754100241612915),(266,123160000913441),(267,120410953375858),(268,968374536943911051),(270,1121499123834839191),(277,9335174024612942643314),(278,9298262501173675622556),(284,136904298954897),(291,1017933924591100018),(298,1139532211491332129),(303,8302030246898474532978),(304,9150512881256066572303),(305,6863017558368448749683),(307,136905640812658),(308,9187320822455069933703),(310,134155586650226),(311,134155586912370),(317,172627285393450),(318,172627285393434),(319,172627285327898),(320,108203325476541837037101126),(321,1414162721943142426),(323,109412398879118454166347855),(330,3440702),(331,13577312604387052888081),(337,124258908258418),(342,626472923849592648565219623026),(343,1017931725836279922),(345,7708211955759252476955738019037224),(346,14429905050),(347,1072111387911702669827462397966),(348,1630356947285434410),(349,134154512908402),(350,138550679429167),(353,1441187619047669808),(354,1441187619047669792),(355,1008924524501147681),(356,11806208975238511067168),(357,842271545871089778),(359,136905372737755),(360,8043645193034236928064),(369,1859699),(370,8855364950236311568416),(371,124255217016946),(372,16980123816),(373,9187460451637516640371),(374,1585320401054597152),(375,968387731620257906),(376,4868332967908058763371659915673642),(377,12885418039),(379,124808731189362),(380,747773818587826706363290271758),(387,309521281765190434673444421680),(389,8486470663288825004182),(390,4169401058206027333664),(391,4464621008333423509521),(392,626465670036393533157133615219),(393,542281515681626915975810072608),(394,6494010598407284031622),(395,827020116834392988270629715982),(397,15637487750),(399,27506161805062804009533446),(402,1121528813467705501),(404,103367622153040725921095702),(405,7896156836882275721362),(406,981901281160478835),(407,116012369764503),(408,139104933027954),(410,139104395993307),(412,199018181959757),(413,199018182058061),(416,1139547609688113266),(417,8486322008206566809616),(418,198465338834984),(420,8154438276061863305367),(421,7896134311185476698256),(422,5050914270538354700687120524247155),(423,9335169526510873321587),(426,1693419988130267224),(427,106394770266998495117058080),(429,1693419988130267192),(430,126037084298727963754733594),(431,1504246261309063238),(432,1504246261309063182),(433,1504246261309030414),(434,1504245711217672206),(435,113809789468807),(436,120410819158130),(438,1823996883291488266),(440,123709756645515),(444,4132543599405718667321),(445,1121515068766822581),(447,963886882650996851),(451,626472924403049032116258603184),(454,981902380672106611),(455,116562259992721),(456,123709488226461),(458,118211392782471),(460,120410684416114),(461,123709286916241),(462,123709823811729),(463,134704335839346),(465,12765664862997775466522),(467,123709487816849),(468,1657386792527724592),(471,106115355844787),(473,391858252256100374),(474,139103322177693),(475,1425471),(477,1657386792527921232),(479,11745337483),(480,34457669766817254566592539),(481,9335174018562608398450),(482,208915598770268),(483,1657386792527921200),(484,972895731307700371),(485,1585320401323032608),(486,1585320401323098192),(487,8486488680436113793171),(488,208915598835804),(489,136905641074802),(490,4169256928722756689952),(492,1657386792259289136),(493,1441187618846277664),(494,986406529451376754),(495,623996741244247900055361216574),(496,34759827421229969580310534),(500,8486484144393913065499),(502,120406322323590),(506,8117517738275576651916),(508,9335156006915562758259),(510,7626800101776549316084055187292256),(512,100616656707630),(513,1103499570611110003),(515,11142112676136213594126),(516,6774564996098088503714114319867922),(517,105560699953184),(519,436899747295903776),(520,1540279456911474710),(521,1540279456911376406),(522,1017928977057505394),(524,123709219790999),(534,1558296054712647706),(536,4427619445341766123592),(537,115456573587507),(539,279253966913945622),(544,1103501769634365555),(546,1558296054712647754),(548,1139547610761887858),(550,842273746773524594),(551,1139542662221308018),(552,1558295504352788506),(553,9187491979034468393074),(554,75264487744113822135902359),(556,102816619389079),(557,120410684874894),(559,120960977617035),(562,990912328102002771),(571,104576695600647841765367834),(578,1139534964968824946),(583,544999332492329016),(585,3539006),(588,3407934),(590,27506014231101416629723153),(592,3473470),(593,139103322177681),(594,414381199000723518),(595,12987503236668535349280),(596,101167351881842),(597,124259646742642),(598,124259109585010),(600,13355960679953819361322),(601,7140032177226189398194071995605024),(602,12987052816778052313120),(603,1139547610023633080),(604,1558296054712623130),(605,114860719424487787185266717),(608,940939013525403965817992208413),(610,1121520566459342962),(611,563016481660305470),(612,1040433780785995891),(613,9335174018015335997554),(614,8117553798412569755763),(615,1135044009322422387),(621,9003029041347177382002),(626,34760417753075723381891134),(632,37781330218942360132649007),(636,9150666030035837517881),(637,9335169523761758806131),(638,3383355),(639,9335169526510537777267),(640,639039),(641,8338914727845095194738),(643,1080987069696835665),(644,123624987840968476690931730),(653,4612194968619949875217),(654,33853797224871843798065196),(655,1017933926738862194),(658,6863013045421294633075),(659,614090803299794646622169186336),(660,76473745564587181741637746),(662,9335174021861613166706),(663,626472923849610675058424225906),(664,436897547735777312),(665,517946396431999002),(666,968376736503914610),(667,12349530259),(669,123617277250556756683530272),(670,623997044287575771271648575603),(672,1121520564580032626),(677,58337570698438026057629811),(678,12953518129),(680,846853145309220565352855535686),(681,124526480408516941180502096),(682,1892415),(683,12987070831177367224352),(684,508942496181780497),(685,130306826453197),(686,1139516818261286945),(687,6899902034917157068915),(696,569508639874179046496250486899),(697,8855446057364291846193),(699,75263971167721363864731762),(700,309519165554831899202626740256),(702,517970586694565926),(703,522480785270915134),(704,13577312602188029493265),(705,1139547610090455154),(706,53881036324906),(708,113809789468811),(709,68727262289982),(711,326709292092700061180211813147933449510944),(712,134152365400178),(713,9298276030114096889970),(716,9298140911124588765262),(718,1135039062525976672),(719,12618036865563303231567),(720,35738087718944),(721,1099002568590942322),(722,436899746759032864),(723,1099002566443196530),(724,842274297670320242),(725,1121499123901980838),(726,74053569468954403721560179),(729,1139532214645448737),(731,1139534962686836850),(733,1139547610493157490),(735,9150666047630171045977),(736,2535598340524442603861469882122289),(737,1035941170838724683),(738,950359589014364275),(739,8338874179505261527154),(740,3959832602),(741,986406526230118514),(742,3357663246472329019406),(743,96217804750987),(744,12987016787981905428497),(745,12987016787981637378080),(746,1013430877135446130),(747,3959832623),(748,4612194978516896825392),(752,940945655644524570919362306096),(755,35738289045536),(756,1139534962821079154),(757,1121520564311597170),(758,75264635318065312367788238),(760,13577366650332568363025),(762,8338910223695174844530),(766,12322888955985366491143),(768,4126125166683064173642484422395012804478689324),(771,1504253408134668358),(772,1695790),(773,517970586963001386),(774,279249568330498086),(775,463901001410535438),(777,11142342363015744405542),(779,6899865994574192230514),(780,3959767066),(781,2914878323463230324753),(782,4243215055548873891887),(783,12987435648586110173216),(784,12987588805058301231136),(785,931005871798895159290219675704),(786,563009333223759931),(787,63225878470682),(788,569508639911113083534869594227),(789,544971293200941088),(790,4169432578454475628561),(791,1441214007527989280),(792,837770698042949747),(793,213856219643910),(794,75264635367604908268863694),(795,127005875298350),(796,213308745809960),(797,213310893555784),(798,8043645193032022056987),(799,12618563858742213533766),(800,224853617901608),(801,14429839495),(802,3449143),(803,15053052128636160344140),(804,916151800548483175985420566578),(805,3547451),(806,126447528566823),(807,8486466157489234174016),(808,3186971),(809,91282754682830180527235086),(810,544992735422562360),(811,986406525961592946),(812,292764765259038737),(813,3187043),(814,11745312907),(815,968370137488081042),(816,1630362445313171503),(817,9335174025712856965339),(818,69520134534379144305754226),(819,1017931725567844466),(820,129361814882671981582614554),(821,2398292928205697630240),(822,463901001343385614),(824,3547439),(825,9335174029561080512725),(826,34457448261756137867935784),(827,539804122564168675934457020448),(828,139104395993304),(829,136901546647641),(830,562985691509047338),(831,28724166703),(832,981902925864427635),(833,104581381537576550012780570),(834,3547447),(835,7785363769252576936051),(836,6937153602761000305435512970862614),(837,963886330949066886),(838,8043748803866770071667),(839,569518312461471699435135221875),(840,29319845682389375690997777),(841,8080637785666051260531),(842,11806479192865622130736),(845,12765561280206010277917),(846,990912328840626290),(847,563012082808258622),(848,3547457),(849,69823546729544850863652978),(850,3099395317538511470598),(851,12986944727088460570656),(852,222656742391880),(853,220457719136328),(854,1523775),(855,4243165518152533000218),(856,842273747041992818),(857,114861309292472126491467874),(858,136904298438801),(859,121510397894811),(860,13624361099),(861,3481935),(862,3514703),(863,66196584758190690435940467),(864,3187027),(865,9298172442926432616593),(866,76473745587107379573063794),(867,1139543211977154769),(868,1139547610090717298),(870,1139547610493419634),(871,12322933991431280402446),(872,3514711),(874,13577312604388663763017),(875,1135041810433212531),(876,3416411),(879,3514715),(880,1441187618846343200),(881,4612122917624927993888),(883,1540347076943732758),(884,69518990529944619141349404),(885,3800425643785434152982),(886,1080969473349263407),(887,118209782366265),(888,3800439154584383512638),(889,856729468851422489244722987090),(890,4206317070397085155368),(891,3023207),(892,539804123892203639353182240794),(893,3449191),(894,1558295504352829466),(895,13245744092869982470166),(896,12765664862997775507482),(897,1974318),(898,792356586808465619156606631968),(899,12987052816778924843040),(900,3416427),(901,9335174029561080242357),(902,1139534415615697111),(903,747788326140383911643862843406),(904,1837521980254511180),(906,542264284430116438528821035030),(907,37480832969660159670714408),(908,8265123215508995792923),(910,8855473062466562695215),(911,102816619053134),(912,8855365002463449587776),(913,106115221545105),(914,916145150349553536621353631794),(915,76171477090079192823234716),(916,9298140883638609731611),(917,9298280537012527595635),(918,916145150349553544317935140914),(919,842273745968218226),(920,6899902032168378056819),(921,981904029939548275),(924,102816619323506),(925,4612194960923368357905),(927,563016481593065534),(928,208915598835757),(929,896319142465953906),(930,544971292731113504),(932,4612194968620151210001),(933,916148173106842457456457416754),(934,8855419053355559501905),(935,1711436585998639196),(936,76473561092630749182853276),(937,50031738830877),(938,35738289111072),(939,123323420671523352985853984),(940,1950091077466054670),(941,3959808026),(942,563012081197498416),(945,1121523865665241272),(946,7140002459412134470337658932871200),(954,67707446389373749988671514),(955,594280737404732086851956359200),(969,5030592244735427105547358508138528),(972,31133049944363985824768014),(982,6863013050369096867955),(985,9297667955645594591264),(986,986407080079573106),(987,13577312604387119996975),(988,76171477238713925323776114),(989,1139534414810308722),(990,1040451924875911282),(991,8338910223695779127410),(992,100616455217266),(993,4464548962835691454496),(994,113643491678320666228826199),(995,7018253522754801555037999665250330),(996,842273197621600371),(1000,7342856270845740213205288124047456),(1009,8855274878243026100282),(1014,68727060791358),(1023,100617059254407),(1031,986391135013691527),(1037,562999986502213658),(1038,118761685377159),(1039,8117553800061904306330),(1044,118209245233290),(1049,75264524637605818315497672),(1053,8080642291464701821042),(1056,9150404751430408077344),(1059,517973337688227882),(1060,9150593986729276547159),(1062,69520097334589041714610214),(1063,864786795631353905),(1064,8486470650642897944723),(1065,14832836817),(1066,127005942538378),(1067,517948045967925295),(1068,136905573990457),(1070,3449209),(1071,1581110),(1072,11806479192865622130720),(1073,15101296841),(1074,436884901942657053),(1075,13208413755560453529638),(1076,4464621008333423632416),(1077,62126769430560),(1078,61479310120983582144144381721146966065),(1079,886434588225968631786351575087),(1080,563013732679778366),(1081,8855473062466563088465),(1082,3481959),(1083,846820508149126327687409426454),(1084,886434588447329560670866243631),(1085,4612122915973915475997),(1086,554663030919910765789324984352),(1087,990463861641951598581708652594),(1088,111610229284998),(1089,119311240405195),(1090,139103322202320),(1091,911198831170329078187952701488),(1092,139103322112157),(1093,11142297321521979711530),(1094,37783101187438229072502798),(1095,279803768724178326555694850080),(1096,594278926303777227467062198304),(1097,63475173115656505253150776),(1098,299615645240526339005296861216),(1099,1360119526280519694),(1100,123155772473377),(1101,136904835883177),(1102,8117553800061971415155),(1103,8117522270465593417882),(1104,118209782169742),(1105,11437526296992653131814),(1106,9150593984536695742522),(1107,100949475365906288218857486),(1108,15101288605),(1109,136904298848413),(1110,12322888959833724805134),(1111,35738289111088),(1112,2629947),(1113,220455571390504),(1114,3800385093794521276433),(1115,85219869155383),(1116,842269349062525062),(1118,63225878470703),(1119,1035930176594927674),(1120,13892968602),(1121,4280162589091381624882),(1122,1892398),(1123,747790745615525802459376517167),(1124,3514721),(1125,1837521980522823709),(1126,4464621029225822404656),(1127,6774919088359793276237139554197518),(1128,9150566931048664883227),(1129,1261591),(1130,8486511185786510819361),(1131,9298276029017134923869),(1132,11806461178467313967136),(1133,3383643),(1134,34155733482334574598160413),(1135,12618554794363857715222),(1136,3416379),(1137,986401580642394259),(1138,4612203994513855201322),(1139,9334894775044343546003),(1140,1504252308690165830),(1141,1693472765024043112),(1142,1135009372759793820),(1143,12012970010),(1144,221199),(1145,3099395317540793450536),(1146,126456119541907),(1147,139103322177743),(1148,116012369502351),(1149,139103322218696),(1151,9298276029016866521177),(1152,126449676312647),(1153,332155471498504093816776785011402085122070),(1154,3481903),(1155,113809252540550),(1158,11437814525719537303574),(1160,123709286916303),(1161,120406926311558),(1162,14698111110),(1163,14020660535080577105998),(1166,3449175),(1168,8486511180284925698087),(1169,1504252308690165774),(1170,10537255051),(1171,123708951314577),(1173,13651108585133172252722),(1174,3416445),(1175,9150593972441799458873),(1177,13892821131),(1178,13893066891),(1179,108203325485551235315195983),(1182,11585420071676930310191),(1183,120409073827982),(1185,78624410157102),(1186,1024063),(1187,12550627462),(1189,102816082477195),(1190,100953792421997814362005518),(1192,76171477090079192823267484),(1193,102816619585650),(1195,15435980899),(1197,842273747645841542),(1198,14698602643),(1199,1441187619047604256),(1200,1657393389933232208),(1201,96718677800160054565314592),(1202,1117016417009008840),(1204,9335174030110500782264),(1211,139101174399144),(1212,2941271),(1217,1035951067315855456),(1219,8486484121853924925523),(1220,100954160838895512349450254),(1222,85771571175457),(1223,3481969),(1225,1135030266030686301),(1228,12618608822715979284559),(1229,3449203),(1230,986403780940742794),(1231,113809252540554),(1232,14429593735),(1233,1121502422168215697),(1234,8486484158686758821927),(1236,13892731023),(1237,1135009373095297180),(1238,1878064270491967514),(1239,132506252378321),(1240,14429642890),(1242,79172421034033),(1244,14429937839),(1245,842270998531358858),(1248,1918673076490464280582),(1252,3416435),(1253,12282159242),(1255,13651153631026661179442),(1256,16980074664),(1257,2580783),(1261,6490985163970653630572395797798944),(1262,136905573081177),(1265,13208332681418425950255),(1268,13892763783),(1269,1859791),(1271,74962256266689967145156752),(1272,12349530247),(1273,8855486620552029077654),(1274,11476877451),(1275,139104932864207),(1276,109411541598346),(1277,14698528915),(1278,3481963),(1280,7261716725888061932480330596040783),(1282,13355929148158552530991),(1283,837769589873303595),(1284,102266796662930),(1286,1228815),(1288,28110587807869520008265734),(1290,186372858675272),(1292,123709756735695),(1294,118761685901447),(1295,16645005533),(1296,13577312602188029632529),(1298,1837517581872365639),(1300,9298280541962477576307),(1301,4464548965584940433470),(1302,8486470663288824971407),(1303,8486470663288824971398),(1306,1657393389933035568),(1307,7870322661647908724924154431004710),(1308,37783396483980339681173563),(1309,118211594215559),(1310,93694961032858202682998803),(1312,123709622509772),(1313,11142297323721472737327),(1315,136354543091917),(1317,1974499),(1318,1859630),(1319,1932087675817869326),(1320,136352328261805),(1321,864793387331870763),(1322,6899911046515867697290),(1323,255041944849036826302558306322),(1325,123709890977992),(1327,1035933475129811008),(1328,1121496924475957398),(1330,136903694032953),(1331,14020660505387522031674),(1332,9187577558973267247304),(1333,136903694753961),(1334,37783396411922196894187582),(1335,16108069068),(1336,1139544862251253964),(1337,517290349550174368700421426912865582178348),(1339,14698127495),(1341,8486326530506415587462),(1342,896344759624724147112873033802),(1343,226507784855644),(1344,12953493680),(1345,1080970025589129360),(1346,1630371792168960074),(1347,17833685210871661313736710),(1350,10335953035),(1355,916145147618989501822013947920),(1356,916145150349238242314360864784),(1360,562985691509030944),(1361,120410617782426),(1366,508942495980429329),(1367,12765709902292852490266),(1369,123709823754385),(1372,4612122917624525439038),(1373,1121520016703504534),(1374,990912328639299788),(1378,86322065784966),(1379,963870385950048399),(1380,15975709130773181628463),(1381,11142630614283422457903),(1382,14698127502),(1385,8486475169637500330190),(1386,1711436585461620827),(1387,1035943925054292115),(1388,824257699399393415),(1390,1558330689396105298),(1391,118761685926023),(1392,12953452601),(1394,8486475169637500305608),(1395,56523849896095908864639110),(1396,8855274888140710928435),(1397,1121520017039089872),(1398,6899906540167461298326),(1399,8486331036855090659496),(1400,117660697346182),(1401,75264487744112722557165768),(1402,1581119),(1408,4612122917624391122976),(1422,132503232192657),(1423,15101239504),(1424,1139544861982859464),(1425,116011027513491),(1426,100949475365906288218857546),(1427,98416425255046),(1428,1040450275608510671),(1432,208923316428892),(1436,136902150955153),(1440,8855450582408893153424),(1447,26297235985448724523532298),(1448,1022417731935420554),(1449,120956816359563),(1451,119861331779735),(1454,95669055742095),(1457,981886983818403975),(1460,13893034119),(1461,100615380738099),(1462,1711506404987002972),(1468,1040449725516931207),(1476,136905372475549),(1479,9799082127),(1480,1666466560019808338),(1483,106389641527147222668673053),(1486,13577366650333038387279),(1487,9335174029560409325768),(1491,569508639874179046496250413171),(1492,118211594018951),(1494,4169401060405654708286),(1496,136354476007629),(1499,118761684885575),(1501,103375480398456633684475911),(1506,116008611299462),(1507,916177787583101432530488442964),(1508,9150593985088197378198),(1512,134702188298408),(1513,9334894772295564476554),(1520,132506252443860),(1522,1085495067505197165),(1526,132506252443863),(1532,1121528812863414441),(1533,36271648864107700828045352),(1535,1139544862318362829),(1539,136903762043084),(1541,828762948495360138),(1543,1139547610493149365),(1544,100949106403997718168084494),(1546,842273746773524627),(1558,123709555286161),(1565,13892796561),(1567,9187564044322335940742),(1568,921139219441970303187357958226),(1570,1121523865060548665),(1572,1842034374364004401),(1573,13208413748962376736809),(1574,777460801234050365134383431720),(1583,205064556347464),(1585,1630356946144419851),(1590,1139544862251253969),(1592,136902151184541),(1596,12282183827),(1597,968374537145081902),(1598,13356005721448121065551),(1601,139104932864208),(1610,6774938895399978805198602399047727),(1612,13892763793),(1613,37783396502006285545832488),(1617,972895730300936330),(1619,1747432393037717551),(1620,123709890822301),(1621,13429788193594314203180),(1622,1819489987075645487),(1623,120410617757883),(1624,102816485294234),(1626,106114953052317),(1627,12953387165),(1628,981904030141407378),(1629,12550643854),(1631,123709823770769),(1635,1414180314733207581),(1641,6899906535768877908119),(1650,9150666050929376960608),(1654,14429937811),(1655,14698004619),(1656,109412398870099158672826415),(1658,11437499272096421175334),(1659,1695856),(1662,11806479192864816627729),(1664,120410684416142),(1665,139102919409821),(1666,117659959222411),(1669,101167352037514),(1672,14698029195),(1673,8043618171438351753274),(1674,1414162722278776874),(1676,1121520017039106255),(1678,123158188392481),(1686,12550643862),(1688,138553095626845),(1694,120409074057386),(1695,11745280135),(1700,11745247375),(1703,995415378779332754),(1706,833262149740863630),(1708,1135026963334570077),(1709,1008891537675518010),(1712,8264979100320718872634),(1714,1761343),(1717,106390084321065885076029457),(1718,14429692051),(1719,837771247261917326),(1722,1035927977571672118),(1723,118209245298823),(1725,12885418031),(1728,1121530463204679852),(1729,118210855911559),(1731,15101198425),(1734,53199082445646305766228104),(1738,53199082445646305497776263),(1741,1135028616763613340),(1742,1135030815786868892),(1744,15100256345),(1748,12987016787981905813536),(1750,1085466478122467473),(1752,1085491220020134100),(1753,172627285393455),(1754,132505379938449),(1758,136354475982937),(1760,1080981022584717456),(1763,972895727415115923),(1765,8597218685024632193230),(1773,9298167934925336166493),(1774,297137346941367964621597106216),(1777,123709488234700),(1781,208915598811228),(1791,9298086833846011830353),(1797,11745280145),(1802,9298194954321929101383),(1805,12282208403),(1810,14698274955),(1811,75264635363083714307678358),(1833,6899911046515666509959),(1835,136903225057464),(1844,11437499272096421175318),(1847,1491007),(1849,8486430115490425069607),(1850,136904298914000),(1856,1008926177123631179),(1858,136905372475561),(1859,139104932995265),(1871,13356005721448120803375),(1876,297140974715081595626671513649),(1877,1837537373954220104),(1878,6863017558368784269427),(1881,36271648864101102483046444),(1885,11745312913),(1888,10537279627),(1893,123709555335313),(1901,37782510950181812616658984),(1904,123709555376273),(1905,7896026214897271586959),(1909,921139219441970303187357696050),(1910,136905372737756),(1911,65894353213230434428870807),(1914,1121520017106231513),(1916,136904298856652),(1917,136904298856605),(1919,950361788171845811),(1920,132506252443793),(1924,309514329703889416103032922159),(1932,12282405030),(1939,76169411027718040785748122),(1942,108202661326189092844003375),(1944,12282110087),(1945,9187577550176570228920),(1951,7600923328665922953231),(1953,12765709902292852531226),(1954,9298140877039728304144),(1957,8043708243427744768027),(1963,139100771680424),(1971,113643491624268673533354039),(1972,13208332681419566997542),(1973,1080977168656080974),(1976,111829881506892948957519927),(1980,13208386727914703872047),(1983,1116994970222714923),(1989,8855364976073895190575),(1992,79171347423311),(1993,113259362132049),(1999,9298275991627162722397),(2000,9298086840441269624910),(2002,9298239962829606887517),(2006,131955220553809),(2011,8855364950236311781438),(2018,69521167673662056447795350),(2020,1135009369000632363),(2022,86321461862534),(2024,12282208401),(2027,1040450275608486038),(2032,8265123232005697019962),(2053,120408805351558),(2054,14698340497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546947 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c001832f0d15 0x13d401d853e8cdf 0x20bc49088310d66 0x1bec3a387091306) (w 0x4f424c81630b4a 0xdcc3988375052a 0x2a4337841b042e 0x158c23184690832)) (q (w 0xd64280856b0efe 0x19be19780750ace 0xdcc03283750b1d 0x10641ac85010836) (w 0xcbc1f8846900ea 0xc4c001866f0196 0x15ac2b385630efe 0x1d4231832f0152))) (q (q (w 0x273a032c0a91352 0x39c5e2431383e6 0x28d441b458f80ca 0x1d7c1a081bf0392) (w 0x10442128dbd0f22 0x65c09e86d10e36 0xd642808369071e 0x29a21b4c375075a)) (q (w 0xda41bf840305aa 0x1b4420884251b7a 0x163c0628789032e 0x158c1b985670efe) (w 0x2d41ac85010ad6 0x1d420c80a9075a 0x19406f845701f2 0x2a403280e713f2)))) (q (q (q (w 0x9c20d868a80cb 0x24944c940f9865e 0x1c41ac85010b4a 0x153448687d486d3) (w 0x16743db83a90ff2 0x1c6c1b489211062 0x1dfc14a813d0c8a 0x23321b4c3590a02)) (q (w 0x75c41a892f0a9a 0x8ec11e825103ce 0x1f5441789211062 0x75e14a86450efe) (w 0x79c1a184ad071d 0x6fc57084370476 0xa5432284e30362 0x1d6a0dfc3590a02))) (q (q (w 0x23342f2862307d2 0xa4c46385af054e 0xea40cd85450c2a 0xa5442e8375037e) (w 0x124c338813d0e36 0x221a0cdc3590a02 0x3b0416841bf90d6 0x66c0df81bd109e)) (q (w 0x14c409e871b0efe 0x14041ba85a508d2 0xd043c0879106b2 0x14040eb85a508d2) (w 0xdd41b48b5706b2 0x159c038856306e6 0x19403a80f90ad6 0x66e05a8419065e))))) (q (q (q (q (w 0x6fe1eb83f31205 0x66c5e280c50ac6 0x106405483ad016a 0x66e0328b57065e) (w 0x106405a83691361 0xcbc2b3838d0ad6 0xb5c220856314e2 0x1940cd832d07e2)) (q (w 0x241c1b941d78152 0x1d407c81d706ea 0x1940cd838d018a 0x1c467740658152) (w 0xccc4d8832a80eb 0x2a41b78101009a 0xbec16a83d6809b 0x9e054841b004e))) (q (q (w 0x13401388f906e5 0xecc3c440278ace 0x23e41b982db0836 0xeb405a83590a02) (w 0x1341b7845a809b 0x1d40044027804e 0x2bcc1c7404d8152 0x10946de88990726)) (q (w 0x3141d687890822 0x2b340cb86d1009a 0x106405a83590a02 0x9c1b585630ace) (w 0x2b2c091404d80ca 0x19c4066882f1ab6 0xb1c08440f98926 0xd6428080f90247)))) (q (q (q (w 0x106405a80c5012a 0x1dfc2b3832f0f02 0x9c1b581010ad6 0xe340df406580ca) (w 0x26c207cc563075a 0x2d5c07c806501b6 0x9c1b58101009a 0x2d40548419065e)) (q (w 0x13619680f4804f 0xf7a032c3570f19 0x3343ad40f9857a 0xb340d885e08337) (w 0xfac75441bf84a2 0x162c3f687550bce 0x99472985aa83af 0x9c7eb42bd822e))) (q (q (w 0x12345cf42c79652 0xd045ff8c0685f7 0x109405d432b8662 0x9a615e8268865b) (w 0x3f3215ec4af1579 0x3d4195432f9e62 0xda637c87f48657 0x412034c1cb00d1)) (q (w 0xc640c541cb80ce 0x107c1fb8bc88317 0x14bc44d85ba86d7 0x6f40db871686e7) (w 0x2acc520438d8306 0x4f434b89da871f 0x17c31943939af6 0xafc1c943d780c2)))))) (q (q (q (q (q (w 0x13bc1808354857f 0x26e43bf43018a2a 0xedc4a58a5487bf 0x25e408f43f18d5a) (w 0x272c1f843f389ea 0x20fc26f83f287ef 0xd644a288211c2a 0x1bfc27a43f38a02)) (q (w 0x209440a84df05c2 0x274469e86b107e6 0x1ab428083f702f2 0x46c05a8d650aaa) (w 0xfc412283b7025a 0xfc406186ad128e 0x288437b8936848b 0x1e14280850f0ebe))) (q (q (w 0x1e443c4878f15ea 0x6bc2b28795039e 0x7fc1fb817900de 0x9142d585a90492) (w 0xedc6b285550d5a 0x91622c86ac83ff 0x21f8c9470d59 0x24ac1b285950072)) (q (w 0x5d419184df0572 0x14041708af505e6 0x1aec4fe899b0772 0xc8c1d186dd0db6) (w 0xfc400580cd0a02 0x1b2c36c86fc8003 0x3341dc8001023e 0x1ab4074878b0a02)))) (q (q (q (w 0x44a98aec8003 0x35ec3bf86ad048a 0x15a43c7400195ea 0x35943c48001076e) (w 0x3052005c7ff0003 0x2c00486ad017a 0xe61db86ad02f2 0xa2c120894b12b5)) (q (w 0x4356803903fe 0x2b9a01cc3b70016 0xe4121823f0016 0xedc00086ad03fe) (w 0x16bc13640019cde 0x3e440e4400b83ce 0x40cb40398002 0x65e000849282eb))) (q (q (w 0x1ff20ffc427063d 0x313211fc0010eaa 0x192c1ed82c5028e 0x9d2121c0010d42) (w 0x135a122c5830b6e 0x682179cde30936 0x40cf41a18002 0x68e00081a2833f)) (q (w 0x257a164c0010591 0x4161431f8002 0x8ee000823a8587 0x8da162c0010589) (w 0x411e42378002 0xd96000840e847b 0x1b8a1dbc0011571 0x421b43f18002))))) (q (q (q (q (w 0x4f6000813c87e7 0x131a1fbc001091d 0x45d6440f8002 0xa5600082948823) (w 0x128220cc0010931 0x4252441b8002 0x110600084e4886f 0x14c222cc00112c5)) (q (w 0x434f445b8002 0x123e000857c891b 0x1692249c0010afd 0x439f44998002) (w 0x128600087488937 0x1d72252c0010b99 0x42f344af8002 0x1396000860a898f))) (q (q (w 0x21c227ac0010c19 0x431645018002 0x14c600086548a2b 0x3eda2a6c00110f5) (w 0x418645558002 0x15f6000862a861b 0x1aba0afc00102bd 0x4515457f8002)) (q (w 0x26e000809a8b1f 0x1c3a0a2c0010289 0x437545a58002 0x162e000858a8b6f) (w 0x1bc22c2c0010b09 0x438a45bb8002 0x72600081c88b9b 0x3da06ac00101a9)))) (q (q (q (w 0x410740f78002 0x17860008676841f 0xb92293c0010a4d 0x40a842e58002) (w 0x1566000855882a3 0x28f22f2c0010ea9 0x451b45e78002 0x183600087748c17)) (q (w 0xf52311c0010eed 0x42bc43d58002 0x18ae00087988af3 0x29b2095c0010255) (w 0x4278462d8002 0x3c600080f089e3 0xbc22ecc0010bb1 0x401d42f18002))) (q (q (w 0x56600081588077 0x77229dc0010a75 0x40f741dd8002 0xbe600082f883df) (w 0x63232ac0010f85 0x4374418d8002 0x19de00087928cdf 0x2252345c0011081)) (q (w 0x446c469f8002 0x1abe00088e48d5b 0x20a1d9c0010765 0x443e40838002) (w 0x1b2e00088908d67 0x1fb236dc0011601 0x442346dd8002 0x1ba600088928dc7))))))) (q (q (q (q (q (q (w 0x2132203c001080d 0x442b46eb8002 0x1bde00088ae8de3 0xda20ebc00103ad) (w 0x438243698002 0x600088c28df3 0x10ce1fb843307e5 0x353a37ec0851411)) (q (w 0x2142a5404d809a 0xab604282ac8a97 0x2542192c3251dd9 0x44c01746ff810a) (w 0x44e0428726805f 0x140a382c853103d 0xbdc5bc470f855e 0x1740cf42f789c6))) (q (q (w 0x2dc20447158376 0x52c2a48bfa8813 0x50a1d4c3d90752 0x1d7a0a1c0bd05de) (w 0x2d041bf42ef8cb2 0x926108824886ff 0x318a1ecc6d102e9 0x5745f24549864e)) (q (w 0xb345408273078a 0xdd41c1875f03c2 0x4f44648747079a 0x254208879102ea) (w 0x1e5c3c5846f097a 0xee01d86e282bb 0x5d2078c0f1098d 0x1f6232cc2e1149e)))) (q (q (q (w 0xc2475946e395d2 0xc7e34b831e8613 0x164a38bc4eb0b2d 0x78408945939496) (w 0x29dc44084668e4f 0x257410b80df159a 0x4e621a81388e7f 0x26c23a4c7230efd)) (q (w 0x8f23aac103124a 0x88415d475d8d0a 0x12f409142218452 0x1e5c698849a8247) (w 0xf32114c795054e 0x32dc6988a6b084a 0x24cc3c38383054e 0x1b9411486810012))) (q (q (w 0x35b425e8215027a 0x48c0b887550ebe 0xa7c5358cb48453 0x24cc4cf47758246) (w 0x1b9446d842c8eef 0xa9c3c58d31079a 0x2ea407f83ad019a 0x2cc5a980091362)) (q (w 0xa7c3ba8425086a 0x12f410a822901ea 0x1d543bb87870706 0x48c0b8875f1ada) (w 0x2d4c1fa841c879b 0x2416d8041008a 0x109435e881d06c6 0xf34153815d02ea))))) (q (q (q (q (w 0x1ddc3c380f50706 0x1d7c3aa80570452 0x8540918d6d02e2 0x1e32020c085097a) (w 0x2a34004412382b6 0x268413b8ced1ab6 0x128c386838e842b 0x1694092871c8453)) (q (w 0x44c0f288ec84ef 0x9f40b2861883cb 0x16a0b2c1970c96 0x8e47658c2d0ad2) (w 0xe9c0e881130872 0x24843ae819680b7 0x106020812286c7 0x65a091c0b50475))) (q (q (w 0x108a1c7c7e70eb2 0x2521e6c4210e66 0xc2020c04102b6 0xc6044808d02ae) (w 0x1dfa006c00d1095 0x73c3bf408d835e 0xeec26183c482af 0x18141dd41af9936)) (q (w 0xd540d783890b1e 0x24b438d873d04b6 0x10ac20c813d0a62 0x73e2de8eda835f) (w 0x1c4420982ff05d9 0x7e212dc47d1d56 0x8ec20e825105b6 0x1a8a0fcc0b5004e)))) (q (q (q (w 0xbfe60381fb05aa 0x3e0078011091d 0x4601e803f0b09 0x179201ec1730efd) (w 0x198c366403f84a2 0x16dc3c741738682 0xdf450a855087eb 0x247435d860708f2)) (q (w 0xa5420d836508b6 0x107604186888827 0x108e405830d1071 0x212440883231649) (w 0x1d2a21ac42b0b7e 0x11e620c89c90dc6 0x191a25ec38908b5 0xef41d883210a12))) (q (q (w 0x21dc592838109de 0x1b4435e82e10b3e 0x137c14a86fb02ea 0x130e45286ca8763) (w 0x6ba1f0c3e10765 0xe042dd41af8a1e 0x20444158843107a 0x1f340eb87d88a13)) (q (w 0x36a438388108aa3 0x16de0d982428ad3 0x16f6550816d032e 0x155a302cf430fcd) (w 0x2a82323c7e7114a 0x23a2331c1970b6e 0x11f41e54689976e 0x15a4421437786ee)))))) (q (q (q (q (q (w 0x137413643cb8e0e 0x153c2d7853f08fb 0x22122b4c1690e82 0x122419a83f918da) (w 0x1b363dd888487f3 0x13e627c82590019 0xe8a306c60d1045 0x1dfa371c8231d02)) (q (w 0x32403b470d8f5a 0x1a5c35687d68e23 0x153c29f4733827a 0x60c29f474182d2) (w 0x1434475418382d2 0x259229fc58d09a6 0x127c1d3839b10c6 0x1d2e1918658874f))) (q (q (w 0x1f823aac1c30591 0x95c3aa47598fc6 0x80613282008eab 0x162c430850d1889) (w 0x105c126475d891a 0xf0c364826b025a 0x10ec351412d8682 0x28a2351c2d305aa)) (q (w 0x9ac131443b8876 0x1dd627186c884c7 0x85c19884cb0c69 0x17940c186008997) (w 0xeb45c8460189be 0x1dde5728a690c6b 0x1852300c601098d 0x16bc1d68a710ab6)))) (q (q (q (w 0x296a2adc5970b36 0x1e823c9c4d5185a 0x114c17f47998976 0x155c3a642ff842e) (w 0x16c441542ed85da 0x1e623d6c597105a 0x1e6649686d911c2 0x1f0e50c8a5b1a31)) (q (w 0x1f663c98ef50471 0x1f8e26b88630755 0x107c33986d714d1 0x12f21bdc2d506f6) (w 0x6bc3c4442f885e 0x1abc01d41af8082 0x144c0fa81eb14ae 0x494437823d0dd6))) (q (q (w 0x1bec32287cb0fd2 0x7e41bd44bd852a 0x1f9408f87e083f3 0x296a1bdc3d90fd2) (w 0x204a0c5c4870316 0x9ca1ecc8070f32 0x33461d4227844e 0x1e0c29985c68d5f)) (q (w 0x15ac3bf808509c6 0x30ec0718c99004e 0x299a299c6af0ace 0x46414f82a11ac2) (w 0x7840ed81d50fd6 0x159c3f441d5859a 0x754128823b024a 0x1d1c0cb86850fca))))) (q (q (q (q (w 0x326405a8609027a 0x1abc29986090eb6 0x14ce0f98db283ab 0x65c32586af8f06) (w 0x1e662b5877f0daf 0x20fa3f6cdc701fd 0x4941a181811ad6 0x2d445b80fe8303)) (q (w 0x1fd60f9823d0687 0x191e3f286470fe1 0x40c17380270b8d 0x9dc04f42e78202) (w 0x1dfc2b182e700ae 0x19c404284e30ad6 0x7563cc81d5032e 0x160c36480af0df9))) (q (q (w 0x7562b381d484ef 0x12ec3118b890f51 0x1fa441f882508de 0x169402b82e68c47) (w 0xb9e3bf84e3010a 0x15c2d2c19b0201 0x65c33884070fff 0x1f603e8184903f)) (q (w 0x20720c2c1d510bd 0x268408180f7084a 0x3de0048a77018a 0x1e1c40ecdbd0619) (w 0x22420c7911043 0x4446ac484794ee 0x212609283e88223 0x12ca07bc95d01ed)))) (q (q (q (w 0x2112426ca770e4e 0x235c21582ed061a 0x1eb2176c3cb0b32 0x20a23d6c1f31ee2) (w 0x1e0c299877f1c4a 0x1afa414c1970c96 0x15b4712884f916e 0x6144fd88290986)) (q (w 0x11ac21780149053 0x204426f850f08da 0x1bec4058807101a 0x2fc3f64015852a) (w 0x190c18684250012 0x22dc32e442f8f22 0x1dfc1728015085e 0x192c1ff87830a66))) (q (q (w 0xec4211442f832e 0x14240f9842b0e5a 0x10bc3c484790986 0xa544cd80851052) (w 0x4450843b1830a 0xd9419b86270712 0x17b42128c0708b6 0x165c2cd85af075a)) (q (w 0x7cc3fa84df0252 0x1a143f0880b101a 0x4a614a899b032e 0xeb4286848d1881) (w 0xcde2ee85ed0bee 0x16bc2498689178d 0x1aac3608735066e 0xcec3bb82fd0c76)))))))) (q (q (q (q (q (q (q (w 0x1d646d4842507ce 0x1af43f588bf0d96 0xa544cd81751192 0xcde1ff84190e12) (w 0x190c4ae8e250011 0x49e09389768713 0x49c6ac83bf0221 0x36a42128a6b0712)) (q (w 0x190c0ba88c9061a 0xcdc299877f0f22 0xec40cb864b0252 0x27ec4274111830a) (w 0x14cc396877f1c4a 0x65c32587e103e6 0xf82093c2951336 0x10243038327001e))) (q (q (w 0x2c944538da90852 0x1fac365875905c2 0x5d446486bd0fd2 0x15c45683a88253) (w 0x33416681010362 0x1024734862704a2 0xe046d483e70852 0x5d446486bd061a)) (q (w 0x4f438d81970d0a 0x1e2409381290f22 0x6141d885dd0222 0x14cc46241118f1a) (w 0x1e0c094c1970c96 0x14cc38141118222 0x4440cb864b0f06 0xcde27182768223)))) (q (q (q (w 0xe2640885990e0d 0x1ef455e84690c41 0x2104281821709c6 0xea604281751192) (w 0x1bf41d482a50145 0x444150818513f6 0x1e0c46e877c8147 0x1e443c382a70f16)) (q (w 0x13dc1528d808753 0x9de13b8331066e 0x28e0c280a30751 0x1e3219bc02d1b29) (w 0x3e841e240a38146 0x344428343a99026 0x29dc3c480090caa 0x204c7b583a90e7e))) (q (q (w 0xec60c289fb1022 0x3dc22f8d11094d 0x3de0ba88c9042e 0x37c0a48ddd0c7d) (w 0x3e7c5ce85d906ee 0x19542df842711fe 0x5d446486d108b6 0xf86234813d0e36)) (q (w 0xe0468888471f49 0x1e241e583e10a0e 0x1d1c4fd83b101ee 0x6140ba813d1192) (w 0x225a07bc1110146 0x2468889431f16 0xea45668a7700ae 0x19c43f088131ed6))))) (q (q (q (q (w 0xea609e8747032e 0x85c27187bd0579 0x21409c873f0a06 0x37c06580fe8273) (w 0x2141d8ca77057b 0xf2c7d681c88797 0x61407b813913f6 0x141a07bc0a30222)) (q (w 0x72636d813982e2 0x1f84409880707b2 0x5c41ab43e18832 0x23246d4899307cf) (w 0x1e241f0879102ea 0xf860ba88c905da 0x4f43a38599122d 0x211425d87aa885f))) (q (q (w 0x36a43ac874d08db 0x232436f8d590932 0x1d1c0cb864b02ea 0x268c28344a7827a) (w 0x10bc253829f034a 0x3dc1f081751192 0x1692051c0a3030a 0x3de688800900ce)) (q (w 0x207a051c0a30f19 0x10be3bf83e1824a 0x36f44cc83ad0b8d 0x27ec0ba86d10f0e) (w 0x3a1c04285030f12 0x207a261c56109c6 0x13de04287e11ce6 0x1e0c40f88490eb5)))) (q (q (q (w 0x15842b282a70efe 0x21415e44c38986 0xaf41f684b2857b 0xaf63c48185109a) (w 0x4640f08db5031d 0x99c27b8cb70072 0x1594256826d0efe 0x36446482bd1d0a)) (q (w 0x158437e84e302ea 0x28c3c684c313f6 0x1f820c7c1850222 0x1c9c1ab41e187b2) (w 0x99e0ba88c907ce 0x1d6c4cc844b1349 0x15943bf8561103e 0x191c1c48dbd06ca))) (q (q (w 0x2140ba86d11192 0x130c13387890f1a 0x2ce43d442678f1a 0x4944d28623198e) (w 0x1e0c3258747103e 0x65c09e86df0efe 0x99c2b081750aca 0x28c3c684c3031e)) (q (w 0x1e040888185010a 0xfc420940a3810a 0x5e00b87908223 0x61621282c70f1d) (w 0x63e2a384810789 0xf42133ca1d0011 0x1d1c240854d0cf6 0x3bfc36442bd827a)))))) (q (q (q (q (q (w 0x13043c542c78b06 0x1e1a1c4c7970efa 0x12ec3b740398072 0xd6a1e2c77b0ec2) (w 0x7cc2d88cf50e2e 0xf661fc86cc86b7 0x135c179861109b5 0xf643cc844f0f76)) (q (w 0x143c43742f389c6 0x22f43f587e90fde 0xf6614a86fb010a 0x109426a8469086d) (w 0x1e1c50083b91332 0xfe40ad878908f2 0xa5437d81750da2 0x110a1f3c2f3010a))) (q (q (w 0x122428184d510c6 0xfb6227808509c6 0x1a6a209c3850b75 0x1df43c5875f00b2) (w 0x20941f484b880b3 0xbe01781188897 0x11a422580590742 0x1e0c16c82fd10c6)) (q (w 0x1665238787054a 0xa9c1f6815b0f12 0xbcc1f3844f0542 0x28c0ba86bd0dbe) (w 0x1e2c06889ac8743 0x1064153877d0f06 0xe84240c27707f2 0x16043af43a18146)))) (q (q (q (w 0x20aa259c7910a1e 0x130e3f7884b0982 0x20f44c38313107d 0x1ffc04f43138fd2) (w 0x1dfc3c181130362 0x65c338856b1152 0x1b0c0f2409f810a 0x12bc03e889683cb)) (q (w 0x1dcc2a3816d14e6 0x20e441e883f0e3a 0x291c199892707c2 0x7941c889330f06) (w 0x27c2b5877f07b2 0x1c6c0cb86710836 0x1064384813d0e8e 0x27e1c2848c80fb))) (q (q (w 0x210c42584a10ef1 0x7443bf41e58966 0x6c40f283e103a3 0x1e0c3c388a90226) (w 0x1e3c03e813d0e36 0x24dc3d687ee8667 0x21423c812709be 0x27c3b343918f12)) (q (w 0x7ba04fc7f10fc2 0x204c70a882d070a 0xe4418943d98ef6 0x266c37d815b0f12) (w 0xc4e199807d052a 0x1c8c0358d6f044d 0xebc2c84227810a 0x7940d882cd143e))))) (q (q (q (q (w 0xc4c38d82270fc6 0x4f403e8787148e 0x1e3c3c1842f02b6 0x7961d080a300fb) (w 0x2ae35a806b0155 0x10e473a834d09a9 0x10e407a84d4844f 0x286421f87c28627)) (q (w 0x122c02984d48667 0x220c44e4053810a 0xd3626a84d7087a 0x296c24384cf1df1) (w 0x1f641998227069a 0x3fc7718100869b 0x8b42f984d50d6e 0x27ec37e85c704da))) (q (q (w 0x138c04285030ada 0x14e1998053069a 0x1fac3f88d131bd5 0x1a1433882e70fea) (w 0x15ac09e8747032e 0x20fc25d87a8845b 0x8b409289a50fd2 0x22ac2b586c30efe)) (q (w 0x192c0ba86df010a 0x14c09e8747032e 0x382c02d8d04845b 0x1e0c21780850156) (w 0xe141af405b80a6 0x1d9c1918c7d09d2 0x1fc43f287e1013e 0x73465b409f8fd6)))) (q (q (q (w 0x151c28882b28157 0x137c1ec874109de 0x11e4093812105c2 0x21411387f50f12) (w 0x4f43a381970d0a 0x16c04f82950df6 0x10643848053045a 0x2112090c1750d7a)) (q (w 0x2d8c578412787b2 0x15c4c442278202 0x2ac0f083c5044e 0xc4c3c483e10efe) (w 0x1af402d809f0242 0x65c32581750dbe 0x1064384813d0e8e 0x1dfa02dc22d00a6))) (q (q (w 0x33c43d4809f8156 0x2094405883f0976 0x8b402d87e91072 0x192c0ba86df00a6) (w 0x1c2409e8747032e 0xe840f280538832 0xf843c1405b8146 0x18aa055c5650efe)) (q (w 0x4863f284b911e2 0x16c055c0ab0f1d 0x48609087e880b7 0x78409083e10895) (w 0x106436f877f0f12 0x366c0ba85651066 0x3bb42b182cf08d2 0x10ca090ce87064a))))))) (q (q (q (q (q (q (w 0x4dc3bf41e58dce 0x1ce039877e826f 0x5ea03cc19100f1 0x5e43bf417b8322) (w 0x1be037877e82f3 0x1dfa035c06b0efd 0x6442b641a98352 0x4fe0c8813e845b)) (q (w 0x2c8a173c1911505 0x64456b43338322 0xe460c88ba6869b 0x1dfa1d0c19114f5) (w 0x6445e943af8abe 0x10be0c8857087b3 0x1dfa219cd6f0efd 0x35543bf444b9a92))) (q (q (w 0x1236605877e890f 0x1dfa250c191187d 0x382c3bf44af9c4e 0x12ee0c88aee8967) (w 0x2d72274c1910c51 0x64433244f78322 0x15960c888508abf 0x1dfa2b5c19111e9)) (q (w 0x252c3bf42198432 0x15c60c889ba8adb 0x1dfa2c0c1910c2d 0x64406045919d76) (w 0x16960c888e68183 0x3aa2dfc8c10efd 0x203c3bf40eb8322 0x5460c881508b8f)))) (q (q (q (w 0x1dfa1dfc3bf0efd 0x64417845f79aee 0x7600e877e85e3 0xbe21a5c1910695) (w 0x22e43bf42f98322 0x184632f877e8c0f 0x1dfa30bc7c90efd 0x1a43bf45cf8b9e)) (q (w 0x6460c8857280d3 0x1dfa2b9cd3f0efd 0x98c3bf46238e22 0x4b6096877e84c7) (w 0x1dfa064c0c90efd 0x7343bf46299c4a 0x18ee0208788839b 0x42231fc2a71131))) (q (q (w 0x190e4568057159a 0x1ac3a4848704e5 0x5f4150863f010a 0x191e0518629054a) (w 0x1d24540843304e5 0x9ce04281d100d6 0x18ec0ba86bd0c85 0xea413985070f1e)) (q (w 0x1e34323870313f6 0xba21d4c0a30c12 0x9403442e9839a 0x40c4d58009030e) (w 0x1ac3a480e301be 0x422071c6290b22 0xba407189fb0796 0x18243c680410752))))) (q (q (q (q (w 0x10cc08c40e38146 0xa9403587490542 0xba6051878d0aba 0x18b441281af104d) (w 0x142413981270a0e 0x18ec30480e30f1a 0x6be05182e90e06 0x2946828c7101dd)) (q (w 0x164403587490206 0x422139c041010a 0x6bc0e68273196e 0x38e05180e30f1a) (w 0x1e0c07183e10f1d 0x5760ae878681c7 0x231407141af9b7a 0x15a40f385d684e7))) (q (q (w 0x1fe040807e85d3 0x22040c6d704e5 0xa9408c81db066e 0x27ec31f82a71a22) (w 0x38c15085670146 0x163c1538fe0866f 0x18ec3f387ef0eb2 0x234411a81e48753)) (q (w 0xb34128875b0bae 0xa9408c81db1b7a 0x79640f8295123a 0xa9c0f2810905e1) (w 0xa8419b83a902da 0x18ec02085670ac2 0x38c04080a304e6 0x6fc0e783f683cb)))) (q (q (q (w 0x151c0da81b90a32 0x1d640ac858f0aa6 0x1f9c3f787eb0fe2 0x1d1c38d8041114a) (w 0x18ec13981e5027a 0x38c2b085670146 0x27ec02083b082b3 0x21407180a30ace)) (q (w 0x56407b8272836b 0x424071856713f6 0x29ca07bc1b50146 0x20d441b883105d2) (w 0x139c2b0815901ee 0x1d1c38d80e30102 0x79420c8709027a 0x2b1c080408184e6))) (q (q (w 0x6ba07bc04101fe 0x104042878d03aa 0x20605181e50102 0x65c32586af04ed) (w 0x1e720acc2730102 0x1f9c3f887eb031e 0x2140cd80f6831f 0x7540ac818f13f6)) (q (w 0x1d1c0718561036a 0x28e0518273027a 0x1f943f88ad50fd5 0x146c3c8418f8fce) (w 0x268c3c3875f0f2e 0xa7c0ac81d5031e 0x4f43a380e30ac2 0x56605182730102)))))) (q (q (q (q (q (w 0x9dc3c8899302a9 0x28c0ac87830a66 0x4f40cb87470c96 0x38c13980810ac2) (w 0x28e6de85548103 0x20604280810f01 0x2042b1856705e5 0x158c029807c81c7)) (q (w 0x38e07185670102 0x113c1f682a700b1 0x1af407183e70542 0x10404081750dbe) (w 0x166055805b0c76 0x16404080ab00f9 0xe1402e892280b3 0xe6c523802e80b7))) (q (q (w 0x162017c229054a 0x192c299807d918a 0xd2a055c783032e 0xbc0ad81598336) (w 0x2314150844f054e 0x20407187830156 0xbe02c856100b2 0x344402b84d10315)) (q (w 0xb9c0cf87930baa 0x5b408986ff0362 0x65c33888a9118a 0x1e0c0408059005e) (w 0x153c37a41138156 0x34543c58a050572 0x65c32587870f2e 0x4740b684190e12)))) (q (q (q (w 0x2ac089807d103e 0x16427380e30f06 0x3d45f6402f805e 0x1642b0802e80fb) (w 0xbc2408080805f 0x231417f815880b3 0x14c07187d90252 0x1e0c040802f00b2)) (q (w 0x1d6c59887288157 0x2314234813d0e8e 0x16402982390d6a 0x2ac3c18081005e) (w 0x24c2418b4e8227 0x24190832714fe 0x248c1b0882d0f4a 0x1bc3c883850d9e))) (q (q (w 0x7841e2805700e6 0x10643c4809f044e 0x1b7c35e813d0e8e 0x5640cb864b02ea) (w 0x2ac08981290626 0x38c02c80530f06 0x482029c02f0102 0xbc04080530ac2)) (q (w 0x14e3c2802f90be 0x25202cc2590bc9 0x15c3364081805e 0x27e066827901fa) (w 0x2d405c80ab82ca 0x1a1409288a30476 0x96437b81b7032e 0x2e40db80aa81c7))))) (q (q (q (q (w 0x8ec37b8237016a 0x1172055c1970d0a 0xbc03d40fd875a 0x476326823c8227) (w 0x200c39086db0fed 0x208c15e80d68243 0x11bc19683f08253 0x56609e87470d2e)) (q (w 0x1f82094c1290f1a 0x2b120b2c7e91e5a 0x3342c8418b8ae6 0x12cc7778590831f) (w 0xd5a0cdc041131a 0x62c07f41af9192 0x17220c5c3bf016a 0xfcc05a80ff019a))) (q (q (w 0x4843fc41b583e6 0x6e61df80088243 0x3b6a0dfc2d505f5 0x11a42ad41cf8daa) (w 0x1fe43908a5f0932 0x11820eac2951336 0x266c2cd83ad116e 0x20f20f0c1f3052a)) (q (w 0xb9437c41e58e66 0x79426f81e108d2 0x75409e8697045e 0xbc3c181f30c12) (w 0x101410f8e68844f 0x17b439b87891dd6 0xce418284250d52 0x16bc234849906ca)))) (q (q (q (w 0x165c0f083ad07ca 0x1c240cb86850b36 0xa544cd81f30832 0x7864ab85dd0c06) (w 0x5142d0825310d9 0x17740f088311306 0x1a5c01781d5044e 0xa544cd81f3027a)) (q (w 0x7563c186090c06 0x78621882df03dd 0xe042f285e31056 0x4f437280150ba6) (w 0x266c2cb859b07ca 0x1c2419d81f3052a 0x8bc0f284df0832 0x5434f8508802b))) (q (q (w 0x12d40c188f2802b 0x131c4068c4b0b6a 0xb9419d80151086 0x1c2437d813d0dca) (w 0x165c2cd83e50832 0x266c11781e509be 0x179200ac1f3052a 0x561178015125e)) (q (w 0x10943d0813908b5 0x1cb440385ed0332 0x317a09cc2951336 0x94c3c48eeb0852) (w 0x109419d85e50bda 0x16bc09c85d31b52 0x166c2cb83ad07ca 0x1c2409e86e509be))))))))) (q (q (q (q (q (q (q (q (w 0xa544cd81f30832 0x11ac51241398bba 0x36a462486a703de 0xc7c41282530702) (w 0x4e42f284231016 0x20e209cc13d0dca 0x106438486fb0c02 0x1e320ccc2951336)) (q (w 0x542ee81990272 0x180c30481d50f0a 0x119200ac783005e 0x4e62cd831d08d2) (w 0x1fcc52f8a851b52 0x1b943fc88030ffa 0x1c2414a899b027a 0xd6c00641998832))) (q (q (w 0x192427c879703ca 0x4f439e822f005e 0xa544cd81970d0a 0x21642f241d583e6) (w 0x4f437285d3084a 0x266c26f85970b5e 0x73a0f2c1f3052a 0x1d042a385790b72)) (q (w 0x137c2cb81e51026 0x7cc20c87090e36 0x1a5c3aa82951336 0x70418441cf827a) (w 0x20fc18f8253173a 0x73c2f284231016 0x73e2ee813d0e36 0x18cc3ab83050bf9)))) (q (q (q (w 0xf9404e88f3038e 0x94c12b86390c82 0x166c2cb85490c4e 0x137c430818306ee) (w 0x20e442284c7101a 0x1b9434b81d5039e 0x1c240ba86bd027a 0x66414a899b0832)) (q (w 0xbc0f988b70c12 0x189204ec783002a 0x20dc4c18a7d0272 0x18240cc809d0b3a) (w 0xa544cd802f116e 0x1e0c0f984190e12 0x63c313409d802a 0x1e5c2f885791e8a))) (q (q (w 0x1824090813d0e36 0x1e0c00a802f013a 0x209c0e484a68243 0x48423c8845101a) (w 0x5404e8609045e 0x5404e86090fa2 0x40200ac4190e12 0x25400a409d916e)) (q (w 0x255c2ad4015805e 0x5414a899b0912 0x1dca090c78303e6 0x179209cc83f0e76) (w 0x60e117802f09f2 0x1e143cb89b51541 0x48401788b70b22 0x17b2090c7910f06))))) (q (q (q (q (w 0x1ab43ca418f8872 0x1e2a0ccc13d0d2e 0x16bc0c787891256 0x137c2cd8597075a) (w 0x1e3c0f982951336 0x1e0c30487850332 0x48601780150242 0x1ff43f982870fed)) (q (w 0x1baa0c7c7fb1006 0x1f84170892b046a 0x6663f487e506f6 0x25344678385152d) (w 0x1cb404e805700d6 0x11e4304819903e6 0x5d435e822f07f2 0x10400a82951336))) (q (q (w 0x39a200ac1210c76 0x1a1411784f90686 0x543c18785032e 0x83c3bd4199805e) (w 0x94c183883f1026 0x2d43c88e690582 0x2742c880ff00ae 0x1a140cc85dd116e)) (q (w 0x1e0c3048785032e 0xbc090863b002a 0x22cc0fa887e802b 0x18bc3f5409d9382) (w 0x4f434b802f0fbe 0x15d43304121802a 0x1ff452f88791486 0x4820ccc22f0ff6)))) (q (q (q (w 0x1f7a090c015117a 0x65c338802f0332 0x106438482950df6 0x86c2494199802a) (w 0x184c20689c10b36 0x278c28980b9016e 0x21bc3f584bd024a 0x19c411787e9117e)) (q (w 0xa544cd86fb032e 0x18ec45e8199002a 0xda200ac0150242 0x231400a40b78c7a) (w 0x486510875e802b 0x520ccc06b1a39 0xb1a00ac783117a 0x8bc0e3c5830446))) (q (q (w 0x14e41b041c9802a 0x1c5414b805d070a 0x1a9c23581e0839f 0x20ac40882e50702) (w 0x16441e88350a4e 0x1b943c485030c12 0x8bc2718053027a 0x3f41d941d5802a)) (q (w 0x2c942348409063a 0x10d4172838105c2 0x20f441a85271022 0x7541ff860900b2) (w 0x1660ba86bd00a6 0x1643fe86ad1085 0x166017813d0d2e 0x1e1443481bd118d)))))) (q (q (q (q (q (w 0xbc02c81970ce2 0x3f415f87fc81fb 0x166017822f00b2 0x40c3f980b50651) (w 0x1fe440081990c12 0x3f631d802f0ff6 0x16bc46a87c507f9 0x79c2fa826d159a)) (q (w 0x138c00a825907e6 0x18ec020813d0e7a 0x2d40ba86d101fa 0x6640808103014a) (w 0x1643ca802f045e 0x9640c640fd8f22 0x1e140de88c703ab 0x65c338813d0d2e))) (q (q (w 0x210a0f0c0fd005e 0x78441c87fd01c6 0x1e0c02c863b01fa 0x14a02cc8c5005e) (w 0x7543c240fd90d6 0x1643ca813d0d2e 0xb740ce4059805e 0x7a4374851d075a)) (q (w 0x18ec0d98db303ce 0x6760cb864b0a62 0x72202cc0590f21 0x78602c81d5949a) (w 0x79602c89eb0391 0xc8c21281730fed 0x1ff43fc87f30822 0xb0c11884f482e7)))) (q (q (q (w 0x7a40f28173071a 0xcf422484691b66 0x192c38486610a8a 0x65c20c85850d2e) (w 0x138c0f0816d027a 0x180c02c81c909ba 0x1e5c3c18015005e 0x1e442ee81d682e7)) (q (w 0x14c0b98059002a 0x5042f240598102 0x8bc029802f02e7 0x60c0f2c1d503c3) (w 0x75c3c8418380a6 0x60c2ee879703df 0x60e00a805303ca 0x8bc017839300a5))) (q (q (w 0x151433041e58306 0x138c115843f1642 0x1e0c0e4833109ba 0x10643848059002a) (w 0x162a0f9c18303ca 0x3a7c26e893d0016 0x1e0c01787fd1006 0x1c240cb864b002a)) (q (w 0x2e0f981830832 0x7cc0c187b30f05 0x7bc42241838016 0x79400a85dd0306) (w 0x1dea005c00b03e6 0x22140cd4183839e 0x218a0cdc3a70736 0x1044c689ef093e))))) (q (q (q (q (w 0x14c227819b039f 0x5402c860903aa 0xe720cdc22f0016 0x12b415185f508ae) (w 0x2941f981e7149a 0x542598591016a 0x296005804100b2 0x1f8c17e84691471)) (q (w 0x18243cb8a4713de 0x13e40208059014a 0x343c1802f045e 0x1e440cd800b00a6) (w 0x94c1838796801b 0x342ee80a50582 0x66c005878300a6 0x151c0f485c0814b))) (q (q (w 0x4f434b869507e6 0x7541608a3483ab 0x1e5c0c58efb06ea 0x1643c180a5131a) (w 0x14c00a800d0bba 0x66c005813d0e36 0x5040c6400b8f22 0xbc09e8697045e)) (q (w 0x2c82006c00b00a6 0x8ac3db843f0a8a 0xcc464184e306ea 0x14c00a800d0392) (w 0x2c02c813d0e36 0x13c43cb400d8f22 0x2c0068783037a 0x1c0c005c79100a6)))) (q (q (q (w 0x562b1800a801b 0x7c411883d7080d 0x19c426385d7194e 0x59202cc253032e) (w 0x2c0da88bf0ac6 0x6cc27a40a58c76 0x25c05c81fd1382 0x145c451823b0436)) (q (w 0x22947b3812507ee 0x1cf412c87e70fd2 0x25e0cb8685027a 0x18ec071819d1015) (w 0x20ba0b2c2590dee 0x18ec0b2842b01c6 0x1bec0528097002a 0xbc33f82950da2))) (q (q (w 0x18ec020800b0ade 0x14c12c800d03c2 0x19840f3847c802b 0x25e30a85450bae) (w 0x1e5400585610029 0x2962c38614802b 0xed421283f70b5e 0x38e12c849f1112)) (q (w 0xfa40928123013d 0x1e0c07185d70eb6 0x14c12c8335001a 0x2c00a81970d0a) (w 0x563ca800b0ac2 0x222a04fc3450a41 0xcaa071c1670366 0x1b5c00641238996))))))) (q (q (q (q (q (q (w 0x8bc27181c70317 0x560058561002a 0x8da0cdc63d0eb5 0x1841eb8a870c16) (w 0x158c2f3881302d6 0x138c11785030f12 0x49400586850316 0x1e0c52181b701c6)) (q (w 0x19b402981970ce2 0x3400a8fc9107e 0xf5c3898caa80c3 0x204c2f38a050b76) (w 0x1ec40b885630f12 0x1dec030882d0ea6 0x494071866d0376 0x15bc7e4883f1486))) (q (q (w 0x1c240cb86850ce2 0x343c180150832 0xf42030c00b00a6 0x9b440485af04b6) (w 0x79c119864100b2 0x140c3c485630bae 0x1b4437284e3045e 0x1d1c0c5800b02ea)) (q (w 0x3455081b70366 0x1a5c030886104a6 0x38e0298783027a 0x101c32880370251) (w 0x175c0f88231194e 0x2a840cb86710eb6 0x1a5c430825304a2 0x5644034037827a)))) (q (q (q (w 0x38c01b41299012 0x343c181e100c2 0xb3c005403780a6 0xf143618f4a81c7) (w 0x38c3ad8059064a 0x784030886119fa 0x1e0c0068053006e 0x4f43a386970016)) (q (w 0x5d436f81970c96 0x4940554037802a 0xb0405540598c76 0x20fc030ca43024a) (w 0x170c06b40ab8c76 0x42c2b180110b0a 0x196c328882f09c2 0xb040f88ca700b2))) (q (q (w 0x13c433e8d150eb6 0x1e0c006816d0156 0x19c40c5800b00a6 0xdc00a81970c96) (w 0x186030863a8023 0x158c1d28d8702c9 0x20f427881bb0ee6 0x19c42b78061107e)) (q (w 0x1e0c0ba86d1032e 0x62c00a800b00a6 0x1860068011006e 0x1f7c19282cf0335) (w 0x16206bc00b005e 0x1d6c27883e90582 0xc9416787830156 0x540cb86710016))))) (q (q (q (q (w 0x44006806101ae 0x1584005400d806e 0x363c0800b801a 0x6fa008c0770f19) (w 0xf2416c401585ae 0x1e4201bc43b180e 0xbc529405990d6 0x15c036865280c3)) (q (w 0x182402c80528157 0x3343ad878281af 0x1e72071c6090202 0x1d9c00481071c36) (w 0x38c03680710156 0x3406b81970ce2 0x2da4029802f0c12 0xe3a038c563001a))) (q (q (w 0x6ec0cf40ab819e 0xd02067cf7f0ef2 0x16b206bccb91a9e 0x1f72071c009017a) (w 0x6ec15b4107838e 0x59646286228217 0x20740b5c0710f0d 0x5963c8800d02ca)) (q (w 0x3e820c5c31d0999 0x15e40358599159a 0xe043ac85071026 0xfc2ff419b80e2) (w 0x18420cec45b084a 0x6d606383cf122a 0x228403585070339 0x27cc0da868f015a)))) (q (q (q (w 0x5941318053145e 0x3406380c900e2 0x62c3c540ad918a 0x19cc3c785bb164a) (w 0x1e240ba86bd118a 0x3aaa0c5c4250702 0x62c3cb85d90a76 0xc346d4842908d2)) (q (w 0x1e2409e86e502d6 0x2b60b28053015a 0x149431b81b50d1d 0x32603880c9018e) (w 0x2b63c680ad0f21 0x596038816d0fc1 0x2b63c880fd0159 0x62e23f847b11e5))) (q (q (w 0x294413a817d090d 0x31ec246820302fb 0x50c03b800300e6 0x4b203bc8c5005e) (w 0x31ea096c70b09c6 0x3f14517857705ee 0x2b7410c419d842e 0x31c5178009075a)) (q (w 0x17dc0668604836b 0x36a437288db036a 0x1f843f887e508de 0x201a0dfc14300e2) (w 0x1b7c46481b51b52 0x173c06689930cd2 0x31c03880090432 0x9f445882c4836b)))))) (q (q (q (q (q (w 0x123406681e704a2 0x6d400185f718f6 0x67407a812d037e 0x31c02980710286) (w 0x2314056800d00ee 0x4b6038882100ef 0x9ac1e1845701fd 0xf0a0a1c331095e)) (q (w 0x9040dac3731e66 0x9b405780d70286 0xcc4385877509c6 0x1e5c3ae8782815f) (w 0x66c34b845b084a 0x4b40578053027a 0x23140568077001a 0x2b6038822c80ef))) (q (q (w 0x1e343c880fd00ed 0x1c41e780c880ef 0x106c43a8936815f 0xbc3f987fb1002) (w 0x482064c78900e2 0x7142d041218a1e 0x3dac207412d8ef2 0x21d449b81351026)) (q (w 0x1cec42541358836 0xfe409c81350ef2 0x1c403b80c90f06 0x4d600680af0f12) (w 0x12cc2c880c31229 0x4d600681350273 0x1daa089c11300ed 0x24dc0a1c0710ab2)))) (q (q (q (w 0x83a0cdc41b10ea 0x66c4088779141a 0x66e3c784b300e2 0x237c0dfc9010f0d) (w 0x66c0e4c0b5038f 0x1b4408987890192 0x1e44038813502ea 0x2b4c31a8a708193)) (q (w 0x1ddc16984d3099e 0x4d614a899b0872 0x11a424480bb0fb9 0x13f409a86970e8e) (w 0x2bc3e687cb1aea 0x1c4005802f0872 0x204a057c0770192 0x1dac0e28aa107f2))) (q (q (w 0xb5c44f40bb80e2 0x37c3f1886309ae 0xac07141358916 0xbd401980570be6) (w 0xb4c1b8865909a6 0x1334188831d068e 0x1c2c2448751002a 0x4d43c48263005e)) (q (w 0x15d4159401580e2 0x714277877b0a22 0x131c26f81c30382 0x4e405d82e1002a) (w 0x1dc3c1800d00a6 0x106c4fe88750f12 0x324057813d0e8e 0xae2ac8772802b))))) (q (q (q (q (w 0x543eb87fb0272 0x1fda00ac00b005e 0x1c401787f3023e 0x2a8438587968067) (w 0x10c18a81b102ae 0x1e241bd80330012 0x2d406180bd018e 0x1b44259859100d6)) (q (w 0x324131807102ea 0xb6c08d848e8067 0x31c55d84210d0e 0x299404d40af8872) (w 0x11040e28a21084a 0x1f7c3f087e50ece 0x4f438d8071005e 0x1fdc20987688177))) (q (q (w 0x38e038802f0fe6 0x6e209ac0c30e19 0x2dac2e4419b9c36 0x1dbc3b080d10dc2) (w 0x9442d685f88373 0x288404d80570a1a 0x1a5c0dc81c5041e 0x2ec0a1813d0e36)) (q (w 0x1e94556876e8373 0x50c0dc80b5023e 0x2ec07181350336 0x3401980af0f12) (w 0x1dc06481750da2 0x563c8878f002a 0x3646e582410ec5 0x10e40ce821708a6)))) (q (q (q (w 0x12241564033949a 0x2ee22786c4815f 0x28b432b822102f9 0x1e0410b80c71f8a) (w 0x326038800b005e 0x21d41dd828106bd 0xe1420d898f0d76 0x193c28781390ed2)) (q (w 0xbc3f987fb1002 0x244a064c0c900e2 0x38e25985910186 0x50c4c781210259) (w 0x3243c1811f8836 0x34271824701c6 0x324071802b002a 0x5400684e3048e))) (q (q (w 0x1544083402b8f22 0x3262ee800b005e 0xfac4b089dd0131 0x162c36e83850b5e) (w 0x1fec09c88030ed2 0xcc3c484470fe6 0x22a452680af00e2 0x75c3bd4033805e)) (q (w 0x94424680e70b22 0xcc26385e5038a 0x91c2ee88a9015e 0x106c35d898f149a) (w 0x3243c881750da2 0x5403b802b149a 0x2406181028057 0x386c019c3bf0896)))))))) (q (q (q (q (q (q (w 0x2be06185728133 0x17d2047c319011d 0x3342e480c983ce 0x12cc2c880bd018e) (w 0x79c1f485c881c7 0x138c08985f5023e 0xac00a80530f06 0xf6c0e283c481cf)) (q (w 0x1d1c0cb864b0d42 0x41e0ba86df027a 0x82c089c14f0489 0x41c07384a90f82) (w 0x264271802f01c6 0xac00a80530f06 0x5a433a40e3801a 0x1d4c12e84510b92))) (q (q (w 0xf6c0a3832301a2 0x1fac40688271086 0x26407187ab047e 0x65c350800b005e) (w 0x1c402981750dbe 0x34600a802b001a 0xab405d86670099 0x38e2718775089e)) (q (w 0x3674043801b0119 0x1bc2c880430096 0x71408387668037 0x1fac23688268097) (w 0x12a4246801b0096 0x131c2f281b104a2 0xbc04c80e30312 0x34015801500ee)))) (q (q (q (w 0x4f43a381970c96 0x34403881750dbe 0xbe427686ce802b 0x118c02480788037) (w 0x122c06f8acd14ee 0x3cfc00d85148057 0xa4292401b8ed2 0x31c06083cd0d1e)) (q (w 0x2b400a402980e2 0x1fcc00d87fa802b 0x6e038802f0ffa 0xda200ac8c50029) (w 0x52025c8030452 0x12a00ac79101fa 0x1e7c31e87f70982 0x1f7c03886b5201a))) (q (q (w 0x3cc4008404b805e 0x540178d1c80ef 0x1de005878100ee 0x128c1fc84250839) (w 0xe243c140878c76 0x1b7c470892d010e 0x1c40ba84190da2 0x12cc8068099016a)) (q (w 0x1dc00580150f02 0x2384064827c80ef 0x403403b84190f06 0x164405e80cd09c6) (w 0x543c080410966 0x1de038822d0016 0x1e0404c898d00a5 0x21e03b80150016))))) (q (q (q (q (w 0x1d7c3c3850f0a29 0x106c35d8c950f1e 0x1dc00a80710c76 0x9445644077810e) (w 0x1e0c043c1970dee 0x1dc4628053037a 0x1de3c8800b0f02 0x20e0418da10afd)) (q (w 0x40c06680b50f16 0x14dc0048063151a 0x3cc404087d90c76 0x54005878100ee) (w 0x1a5c0c68052811b 0x55c18a40ad827a 0x1ac05e80ef0086 0x99405684b30b22))) (q (q (w 0x1f64046825104d6 0x1dc79880810d6a 0x23600a800b0f02 0xc6c21e839b0111) (w 0xc2044c5f90bf6 0xf4c198839b1b3a 0x18c54680430112 0x1ad43ec85370012)) (q (w 0x17cc77040319e62 0x90415d404387a6 0x15ac077408988aa 0x12cc07f8103008a) (w 0x23401880430112 0x1e043c887d90082 0x1dc04086b50016 0x2d40414045802a)))) (q (q (q (w 0x18c5468103019a 0x6343c5825110aa 0x238449686970096 0x5d420c813d0dbe) (w 0x1e0446287d90c76 0x43a025c0810016 0x6241288783037a 0x2314028804b0062)) (q (w 0x1ad43c8804509ce 0x1e04038802f0fb2 0x5403b80810016 0x36c4f88008808b) (w 0xeac65483510142 0x3bec6e08e1b1cae 0x2c04c87808097 0x1bb4161801a8107))) (q (q (w 0x1e040258251005e 0x241402280810016 0x4f434b841b0d76 0x20c0388077002a) (w 0x127c44687968037 0x20e4928b5300ae 0x79c44b89d30505 0x40c12780cd00ae)) (q (w 0x24061813b01fe 0xcc376816d0106 0x12c13280b30036 0x386c77d83751b82) (w 0x1e0c017879100e2 0x2c3c080770102 0x1e1200dc015008a 0x11400d8033931a)))))) (q (q (q (q (q (w 0x1d3a00ac015005e 0x6e55084591e12 0x1e2a022c7030029 0x234c2e640778afe) (w 0x192044c0df0107 0x4f4032c0710dca 0x28612e838c811b 0x340c3cd86e110ca)) (q (w 0x12c419e831d0fa6 0x35d450386610a86 0x27f425a801b0fba 0x106c34b86e50e8e) (w 0x1f3c3eb87db09fa 0xbc3e687cb0faa 0x4a00dc0710016 0x1682056c7951e62))) (q (q (w 0x1f9c30181450142 0x1aa2050c02f0ff2 0x16541808cad07c6 0x1bc42d88aa107a2) (w 0x150c19080a1106e 0x20bc4c1866102da 0x1f9c3fc8809106a 0x1d1c39e8697005e)) (q (w 0x106c4fe8875027a 0x28603882951336 0x5b43708b6b04f5 0x65c325813d0d2e) (w 0x98406740b38f06 0x2f6038802f1002 0x33e06180b300a5 0x28405680bd0026)))) (q (q (q (w 0x11400d81970ce2 0x5200dc0150ac2 0x3d2c30c40a18ac2 0x2aa068c07102ca) (w 0x10da055c77100ba 0x11a411487890772 0x1fc2071c0151e02 0x1f843f280e30e9e)) (q (w 0x54780846900e2 0x15bc03881d281c7 0x4f43a380e3074a 0x1d1c2348b6d002a) (w 0x1e04780900d027a 0x38e00d800b002a 0x34c26182290f11 0x1fbc41588d10f5e))) (q (q (w 0x192c36f8fd101c6 0x4f40cb81750e8e 0x2c3c0900d08d2 0x6e00d80151e02) (w 0x29dc00480490e09 0x2b3426b8be109aa 0x5424580df1c36 0x1d7c0b6861a8093)) (q (w 0x6c02987870f06 0x1d7a00dc071008a 0x4f434b879719fa 0x1fa402e874a81a7) (w 0x1c43f087670fca 0x5b438a875e81c7 0x2f841fd8b5281cf 0x1d4c3b040ef876a))))) (q (w 0x65c33887150ede 0x20400d40fd82da 0x2d42178102820f 0xbc33f86d1038e) (w 0x1240388e1b0c76 0x2c00d8781020e 0x10f808a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,522480784801194034),(5,1523767),(6,1523894),(7,63228830932999),(8,9150666050929377599622),(9,1035928528602734689),(10,1966266),(11,871582331249567648130047606816),(13,136351925035040),(14,84672462856238),(19,14161666199),(20,69521278376633501658013743),(21,8302021234747927298095),(23,1581242),(24,9187491959790866931826),(25,105563586428961),(27,623997044324401698825640763507),(28,9298086840444423774240),(29,37480943623100255049170982),(30,102815948431406),(31,12415672352),(32,1761313),(33,9187582054323536928882),(34,1523758),(36,1013430325165351069),(37,616566683415258930510134747280),(38,8154442781860782784658),(40,139104932864145),(41,1523776),(44,131945757794336),(45,12322933998028954394641),(48,102258876735531),(50,124528657588246130390597664),(52,6383339152709354840110),(53,9731956782),(55,9597706286),(56,1695930),(57,9597673518),(58,14698537099),(59,981847946860093466),(60,7600707155339020124207),(61,15101255872),(62,8892344073305359761522),(63,11142198244529133592593),(64,15033909281),(65,8080367511959618904096),(66,1581239),(67,824194469896519727),(68,8080381022758501015584),(70,9298167939325395861536),(71,8006823787225169404046),(72,1139547609419292786),(74,15033958433),(75,109417121826624500352376879),(76,12282208302),(77,35737886392352),(78,4125806661722910723193016098528404945544478726),(79,36271907132028932963270696),(80,1892538),(81,74962256262186367516942428),(82,1139544862318362833),(85,67706708735785781938364463),(86,1117019163707187297),(87,12282028078),(88,79169199677487),(89,6863013036619496546336),(91,539806542260698517783280353339),(93,626472924366128522371142434930),(94,11142950415492403101743),(96,8486470661088258187311),(100,8338910223693027098675),(103,837770145064935456),(104,8043618171435197358127),(105,1134986275297026080),(106,8486511143451823439910),(107,76473745551076383328977010),(108,1017933926738837618),(113,69521278246006016277168175),(115,11142481982301982384175),(117,986401580642361391),(118,8080637777418975797363),(119,9335137992517052768395),(120,4612122903327518466074),(121,66196621656182437750923407),(122,995415378846400626),(123,100065894088737),(124,623996741244247900055361216559),(125,1121502422168338577),(126,65892213201710068814798895),(131,136354475753587),(132,85771571437601),(133,1072111387911702669276699828238),(134,842266599142613106),(135,1117019163908612211),(136,309519467786268800557179781152),(137,76472896883739457244946546),(142,11438017183854142808086),(145,9335174030109829611634),(147,623994323835492708184163844183),(148,5050874654340923576474517471977504),(149,8486484122404553154610),(151,765704855117422638),(155,100616522227758),(158,413),(159,1035920284480225327),(160,136352328237113),(162,11806925119050203201568),(168,1080943079768580128),(169,1499200),(170,208924121636956),(172,75260244393928289509924896),(173,1843415),(174,623996741244356023280661626913),(175,50583642456090),(176,1139534415481421978),(178,102259816259627),(181,1523790),(184,14429692049),(185,1116998272918495264),(186,428),(188,102815813951534),(189,94569476735023),(191,837770147146031219),(192,3925274199448751257291472777364877342654390304),(193,61151262878705701179722932541756809263),(194,118211392356441),(197,29319882544340230889340957),(198,1441214007528063023),(199,7342856270845740186177092350533696),(200,8855446040868395819055),(203,432),(204,1008911879244202017),(207,1360113478899417102),(208,1360113478899384334),(209,1360112928808026126),(210,12987642854850899345440),(211,1117019163707097185),(212,94019452526638),(213,113259361722383),(214,1035927973074952206),(215,129666592294580106730151968),(218,626472924513693461711968174194),(223,126457662332999),(227,103371644061222677013782550),(228,103371644061222679429931095),(229,84672462856327),(230,136902151053358),(231,626472622134669104663893647393),(232,106114751537198),(236,1085495067303846033),(238,83016886444082),(241,9187564036076602826866),(252,267915723487197954048095905206639392147542422250250278),(253,75264155635162102235725938),(255,1967619063543171546052846694842374),(256,1121514516997644435),(258,132503701987442),(260,72846267147486191104483442),(262,102816350888050),(264,9298276030114432434290),(265,819754100241612915),(266,1008924526581522528),(267,120410953375858),(270,1121499123834839191),(276,139103322169489),(278,131956832059439),(283,1396146674501828646),(284,136904298954897),(285,1396146674501730326),(289,1072090530805340806644144357408),(292,76171477238696330990502002),(298,1139532211491332129),(303,8302030246898474532978),(307,972895730904744074),(308,1121499123834781831),(310,134155586650226),(311,134155586912370),(319,172627285327898),(330,420),(337,124258908258418),(342,76473745587108477003858034),(343,1017931725836279922),(346,14429905050),(347,1072111387911702669827462397966),(349,134154512908402),(354,175926222979104),(356,1441187618644951072),(357,842271545871089778),(359,136905372737755),(360,8043645193034236928064),(369,1859699),(370,1080977166776893472),(373,9187460451637516640371),(374,58491143595847221928563082456961048608),(375,648554084227735584),(380,91280983579209279060885518),(389,8486470663288825004182),(391,4464621008333423509521),(392,626465670036393533157133615219),(393,9187491978484712587378),(395,827020116834392988270629715982),(402,136905372737693),(407,100615851229329),(408,139104933027954),(409,116011027292207),(420,8154438276061863305367),(421,7896134311184134438959),(422,1035943925054070831),(423,9335169526510873321587),(426,1693419988130267224),(430,126037084298727963754733594),(433,569520124632220564321810636822),(434,53332488683552),(435,113809789468807),(436,65894353303307921782210586),(437,9150593988386933588118),(438,1823996883291488266),(443,12987070831176561827872),(444,4132543599405718667321),(447,594279228830492691171216851059),(451,626472924403049032116258603184),(454,37480722140570882396266543),(456,569508639874070957905364803631),(458,118211392782471),(460,120410684416114),(463,134704335839346),(464,8486326530504804843567),(465,12765664862997775466522),(471,6899902023371278147630),(473,47834259308566),(474,139103322177693),(475,563003285842837578),(480,34457669766817254566592539),(481,9335174018562608398450),(483,1657386792527921200),(486,8043748798918967836787),(488,208915598835804),(490,508942495779250208),(492,9334894772294222168111),(494,986406529451376754),(495,14429937710),(506,1035876298645954582),(507,66528238829624),(512,100616656707630),(513,1103499570611110003),(517,105560699953184),(521,4169428081453596008465),(522,1017928977057505394),(524,416),(525,424),(526,846820508149536170096974290966),(534,1558296054712647706),(535,569508639874070957905968783407),(539,50583642456143),(544,4243215057748501389391),(546,1558296054712647754),(549,9799065646),(550,842273746773524594),(556,11806479223652350337056),(557,53332220182560),(559,120960977617035),(571,104576695600647841765367834),(578,1139534964968824946),(582,828762946549137454),(583,63228831383590),(585,63779392733266),(588,53332488618016),(589,68727597850716),(590,27506014231101416629723153),(592,9187564044321865908271),(593,139103322177681),(594,409871001766641678),(597,124259646742642),(598,124259109585010),(601,10067517486),(602,12987052816778052313120),(603,1139547610023633080),(604,1558296054712623130),(605,8486331036855090610223),(610,1121520566459342962),(611,4362469408),(612,1040433780785995891),(621,9003029041347177382002),(626,63228831416362),(628,569508639911113083534466506799),(635,94569476775983),(637,9335169523761758806131),(639,9335169526510537777267),(640,68727262290012),(655,1017933926738862194),(658,6863013045421294633075),(660,76473745564587181741637746),(662,9335174021861613166706),(663,626472923849610675058424225906),(666,968376736503914610),(667,12349530259),(670,623997044287575771271648575603),(671,7626782769406889015699237510258804),(672,1121520564580032626),(677,7121285479051029528691),(678,563003285641101341),(683,12987070831177367224352),(687,69520134534365949092315183),(690,8486470650642897723439),(693,126456119320623),(694,102814404665390),(696,842270997189050415),(697,10067435566),(699,75263971167721363864731762),(702,66524816015392),(703,517964540790104090),(704,6899775913785283199023),(705,1139547610090455154),(708,113809789468811),(709,8389558385),(712,10335952942),(713,9298276038360434098290),(719,12618036865563303231567),(720,35738087718944),(721,1099002568590942322),(722,9334894775043001311279),(723,1099002566443196530),(724,842274297670320242),(725,1121499123901980838),(729,1139532214645448737),(731,8782565628357351888031579690582048),(734,37783138013372382483701792),(735,13892796462),(738,950359589014364275),(739,986391135013363758),(740,3959832602),(741,986406526230118514),(742,66194370657973198062354454),(744,12987016787981905428497),(747,3959832623),(752,65894057930196371574030368),(754,4362534944),(756,1139534962821079154),(757,1121520564311597170),(762,8338910223695174844530),(771,842267148361449518),(772,1695790),(774,8265123242996786757658),(775,463901001410535438),(779,842273195205484590),(782,4243215055548873891887),(783,12987435648586110173216),(784,12987588805058301231136),(789,3800421135786149535758),(791,1441214007527989280),(792,837770698042949747),(797,704545),(800,224853617901608),(802,3449143),(805,3547451),(812,463918595677175822),(816,1630362445313171503),(817,309519466605546557306485162016),(821,2398292928205697630240),(822,463901001343385614),(823,8486204898674880069660),(824,3547439),(827,614085967374930066595136536608),(828,139104395993304),(831,28724166703),(832,981902925864427635),(833,104581381537576550012780570),(834,3547447),(837,1116992767508480032),(838,8043748803866770071667),(839,569518312461471699435135221875),(840,29319845682389375690997777),(841,8080637785666051260531),(846,990912328840626290),(848,3547457),(849,9187519000632232583282),(850,3099395317538511470598),(854,1441218405574565920),(856,842273747041992818),(857,67707889516590669651984416),(860,13624361099),(861,3481935),(862,3514703),(863,66196584758190690435940467),(865,9298172442926432616593),(866,76473745587107379573063794),(867,1139543211977154769),(868,1139547610090717298),(872,3514711),(876,3416411),(877,563003285842821152),(879,3514715),(880,1441187618846343200),(881,856722215075089790352942096410),(885,8486340006663701348390),(886,1080969473349263407),(887,118209782366265),(889,856729468851422489244722987090),(891,4362534960),(893,3449191),(896,12765664862997775507482),(897,1974318),(899,12987052816778924843040),(903,8338914727844826472562),(906,11142189240628413808657),(908,8265123215508995792923),(910,8855473062466562695215),(911,102816619053134),(914,916145150349553536621353631794),(916,9298140883638609731611),(917,9298280537012527595635),(918,916145150349553544317935140914),(919,842273745968218226),(920,6899902032168378056819),(924,102816619323506),(929,896319142465953906),(930,544971292731113504),(936,76473561092630749182853276),(946,7140002459412134470337658932871200),(986,986407080079573106),(988,76171477238713925323776114),(991,8338910223695779127410),(995,7018253522754801555037999665250330),(1004,136904298946705),(1037,562999986502213658),(1053,8080642291464701821042),(1073,15101296841),(1074,436884901942657053),(1075,13208413755560453529638),(1081,8855473062466563088465),(1082,3481959),(1092,139103322112157),(1095,279803768724178326555694850080),(1100,123155772473377),(1102,8117553800061971415155),(1104,118209782169742),(1105,11437526296992653131814),(1108,15101288605),(1109,136904298848413),(1114,3800385093794521276433),(1119,1035930176594927674),(1122,1892398),(1124,3514721),(1125,1837521980522823709),(1135,12618554794363857715222),(1137,986401580642394259),(1143,12012970010),(1147,139103322177743),(1149,139103322218696),(1160,123709286916303),(1162,14698111110),(1168,8486511180284925698087),(1169,1504252308690165774),(1173,13651108585133172252722),(1177,13892821131),(1178,13893066891),(1182,11585420071676930310191),(1183,120409073827982),(1187,12550627462),(1190,100953792421997814362005518),(1193,102816619585650),(1197,842273747645841542),(1202,1117016417009008840),(1204,9335174030110500782264),(1217,1035951067315855456),(1222,85771571175457),(1225,1135030266030686301),(1228,12618608822715979284559),(1229,3449203),(1230,986403780940742794),(1232,14429593735),(1234,8486484158686758821927),(1239,132506252378321),(1253,12282159242),(1256,16980074664),(1268,13892763783),(1271,74962256266689967145156752),(1274,11476877451),(1275,139104932864207),(1277,14698528915),(1278,3481963),(1280,7261716725888061932480330596040783),(1295,16645005533),(1309,118211594215559),(1315,136354543091917),(1317,1974499),(1318,1859630),(1328,1121496924475957398),(1335,16108069068),(1350,10335953035),(1356,916145150349238242314360864784),(1361,120410617782426),(1367,12765709902292852490266),(1374,990912328639299788),(1388,824257699399393415),(1391,118761685926023),(1397,1121520017039089872),(1400,117660697346182),(1422,132503232192657),(1423,15101239504),(1427,98416425255046),(1447,26297235985448724523532298),(1448,1022417731935420554),(1457,981886983818403975),(1460,13893034119),(1479,9799082127),(1483,106389641527147222668673053),(1496,136354476007629),(1501,103375480398456633684475911),(1508,9150593985088197378198),(1512,134702188298408),(1532,1121528812863414441),(1543,1139547610493149365),(1544,100949106403997718168084494),(1565,13892796561),(1574,777460801234050365134383431720),(1596,12282183827),(1612,13892763793),(1617,972895730300936330),(1622,1819489987075645487),(1623,120410617757883),(1624,102816485294234),(1629,12550643854),(1631,123709823770769),(1641,6899906535768877908119),(1650,9150666050929376960608),(1654,14429937811),(1659,1695856),(1664,120410684416142),(1666,117659959222411),(1669,101167352037514),(1686,12550643862),(1694,120409074057386),(1708,1135026963334570077),(1717,106390084321065885076029457),(1718,14429692051),(1729,118210855911559),(1734,53199082445646305766228104),(1741,1135028616763613340),(1742,1135030815786868892),(1750,1085466478122467473),(1752,1085491220020134100),(1753,172627285393455),(1758,136354475982937),(1773,9298167934925336166493),(1781,208915598811228),(1791,9298086833846011830353),(1802,9298194954321929101383),(1805,12282208403),(1850,136904298914000),(1856,1008926177123631179),(1878,6863017558368784269427),(1888,10537279627),(1893,123709555335313),(1916,136904298856652),(1920,132506252443793),(1924,309514329703889416103032922159),(1932,12282405030),(1939,76169411027718040785748122),(1944,12282110087),(1951,7600923328665922953231),(1963,139100771680424),(1972,13208332681419566997542),(1980,13208386727914703872047),(1992,79171347423311),(1993,113259362132049),(2006,131955220553809),(2018,69521167673662056447795350),(2020,1135009369000632363),(2024,12282208401),(2053,120408805351558),(2054,14698340497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546947 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x11d42398b4f0f0d 0x1e2c00083d103ee 0x646f80710b62 0x5401785b301dd) (w 0x1b443a3800081df 0x1e5c017867f027a 0x36c07f80b501de 0x13240048783006a)) (q (w 0x12470d863b021e 0x2c00d8781020e 0x3672000c795008a 0xe9412a89652016) (w 0x2c3c080411e02 0x6c0178033002a 0xca01ac1070002 0x2c3c0802f1e62))) (q (q (w 0x6c00080350093 0x1d7c608878e8003 0xd602b801b8f0e 0x36e0ba86d10839) (w 0x5406385610721 0x17400d40ef9c36 0x24760816b0ebe 0x1e24038841b0d76)) (q (w 0x2476080aa820f 0xbc08387f91012 0x158407780711c36 0x340008015064a) (w 0x17408540ab808a 0x33c05540ef8ebe 0xc940408045001a 0x1f7a055c001002a)))) (q (q (q (w 0x2de038802f016e 0x17ec25d822509d1 0x1a4a067c01517f2 0x166a083c467069a) (w 0x92c0f385c9117e 0x3341d685e504a2 0xe4429288a11476 0x3406380c1085e)) (q (w 0x1c402282951336 0xcf40f6838c8183 0x137c33085d709ca 0x202c3d0816510ca) (w 0x106c4fe87e11012 0x64c272410b80e2 0x41c128831d0136 0x5fc60789151d5a))) (q (q (w 0x1bac277811b0a1a 0x21d43f488bf05c2 0x1a92083c7890836 0x19641de83e300be) (w 0x7b4320405f8b3e 0x131c2eb81b70366 0x2eec02f87a91196 0xcfc1be889d063a)) (q (w 0x1aec1b2845b08d2 0x1e2420d81750da2 0x260c7b4405f884a 0x46c02f810f905e) (w 0x179412880cf0c62 0x21d4301810b020e 0x17e3c480530836 0x20243d0854d1025))))) (q (q (q (q (w 0x93405a83f4820f 0x3854247410b84a2 0xb84337411f907e 0x153408741218f52) (w 0x42c08d811f0242 0x9440678425020e 0x3043c4805f0bca 0x14c038841b10ea)) (q (w 0x40558045001a 0x92c0f38db280bf 0x109435980db016a 0x1c40cb864b019e) (w 0x17c0148789007e 0x402280ab00a6 0xb3c00a405f801a 0x1f8202fc05f0002))) (q (q (w 0x2ca060c07101a2 0x1e2421280db016a 0x17c0068029016e 0x2ce055804500e2) (w 0x2dc059803f019d 0x11402f800d0052 0x722014c0010156 0x1240ba83910da2)) (q (w 0x18ec04082cf0ad6 0x4038800d0052 0x158402280ab002a 0x9740c54001802a) (w 0x17941b281b70366 0x31c2e5402990ca 0x17e044878c8093 0x1e22041c0830f11)))) (q (q (q (w 0x40248dbd00be 0x2af2024c00d01be 0x1ed410b836b1762 0x4038800d018e) (w 0x1e0c014877c80bf 0x116c3c3837d0f2a 0x5438180531b7a 0xa6038804900be)) (q (w 0x1f9c0b685b70b41 0x2c38180530052 0xa60008197002a 0x2f24127839f012d) (w 0x121400981190262 0xaac52580bd0f06 0x19c400a82a90e06 0x3d420d89fd032e))) (q (q (w 0x31c03880010052 0x232024c171001a 0x5b438a405f82e2 0x1c0c3f388090ee2) (w 0x540b8805f0092 0x1c40cb86710052 0x2d8c6c1404980a6 0x10841d686f30026)) (q (w 0x2b42f08425083e 0x31c0ba86df00e2 0x1c6447786ee80bf 0x12402f87e7028a) (w 0x4f434b8029005e 0x4c45e84049801a 0x38c1558d0b012e 0xc798846904a2)))))) (q (q (q (q (q (w 0x1b9400987070afa 0x1e2420d89fd027a 0x386c52585f500a6 0x3401480150e06) (w 0x2f2009c0490002 0x543818013015a 0x4e00681970ce2 0x4c0d38f3100c9)) (q (w 0x4e006813d0052 0x178421580bd0e05 0xa400a8013015a 0x1c400681970ce2) (w 0x4e3c680490f12 0xd542a284eb0cc1 0x36c42d7853f084a 0x122434e8097135e))) (q (q (w 0xa600a800100e2 0xa449e81e70491 0x68c0cf811b0362 0x1f7c3fd8f3f00c2) (w 0x1cf45258071005e 0x106c4fe864b027a 0x40340cb8671017a 0xa600080150e06)) (q (w 0xa43c180e702d5 0x1c0c80681970ce2 0xa600a8013001a 0x34c44486c70769) (w 0x4c04c8fd100a6 0x23a024c00d002a 0x2447d8063163a 0x3cc478083a50946)))) (q (q (q (w 0x17e00085e9002a 0x18606080fd0f05 0x2c7c02f8d9b0885 0xe9407a856b09b2) (w 0x14c02280611e02 0x138c03880290092 0x54000800d0026 0xa60dd849c8027)) (q (w 0x1a42009c0a10025 0x1fc43b3832308de 0x37fc01440498fca 0x9fa014c82d0ef6) (w 0x4a030c7291f92 0x403401940658102 0x1e0401780651152 0x248a044c00b0026))) (q (q (w 0x65c35e867100fe 0x1fdc3b48f3f0cfe 0x1fe038802f0fe6 0x2c3c080b1010d) (w 0x3f443c1807f0f06 0x4c3c080890132 0x17c4c6407f8016 0x14c2b08a4b0ad6)) (q (w 0x1e04032807f008a 0x17e00a800b0026 0x104043c3a512c9 0x4c03f805f1b3a) (w 0x263400a80650112 0x4e009807f00a6 0x31c10b85771f89 0xf0c135852e80bf))))) (q (q (q (q (w 0x1e5a032c5eb092a 0x1c0c040800b0b7a 0x17c03280530f06 0x5452580710ac2) (w 0x1960008013001a 0x124429482510dc1 0x17c0298081055a 0x1a5c03885611496)) (q (w 0x54000800d027a 0x17e3c180650026 0x40058fc90485 0x6cc2de80530102) (w 0x65c3c1805f098e 0x1c0c02980810016 0x204a02fc0150002 0x5c402440658252))) (q (q (w 0x4c02f80810246 0x1f843f38001002a 0xcbc071404980e2 0x386c02f80490f12) (w 0x5643bd4049801a 0x5b438a876f0ee2 0x204091817100ca 0x65c338805f00a6)) (q (w 0x40388015008a 0x35c364407f8026 0x14c19780288113 0x340388e1b00be) (w 0x1940b68663106e 0x138c024807f0112 0x17c02980810016 0x11470d80010026)))) (q (q (q (w 0x542b0800d00e2 0x292c25586c48053 0xbc09183310ea2 0x4c00081e300e2) (w 0x182017c00d002a 0x192c3c1802f0b7a 0x2c0148045032e 0x17c02980810002)) (q (w 0x192c0b68c4c8053 0x131c0cb81470366 0xb3c014402f8bca 0x136a024c0150026) (w 0xe940188b1f0086 0x1e0c0178041131a 0x34029800b09c6 0xc940248001008a))) (q (q (w 0x158400a80130052 0x17144ce4001802a 0x4658828b075e 0x3614680008017) (w 0x2009c2cb0001 0x394000401581d2 0xbe14480008053 0x2018c2850001)) (q (w 0x384000404381ba 0x1261488000808b 0x2029c29d0001 0x254c000405f8516) (w 0xf601e800080c3 0x2032c1790001 0xa3c00040718526 0x206106800080ff))))))) (q (q (q (q (q (q (w 0x2046c2070001 0xa6c000408f82ee 0x26614c8000812f 0x2050c9470001) (w 0x113400040ab882a 0x2c61998000815b 0x2059ccbb0001 0x14b400040b7821a)) (q (w 0x3062a08000817b 0x2067c54b0001 0x33b400040d187b2 0x3762d3800081af) (w 0x206fc5a90001 0x3b400040e193a2 0x3962af800081c7 0x2073c5650001))) (q (q (w 0x3c9c00040e98ada 0x3d62b8800081db 0x207ec5810001 0x238c00041078d62) (w 0x4362d280008217 0x2075c0eb0001 0x32bc000410f840a 0x48638f8000823f)) (q (w 0x2094c5c70001 0x874000412d8b56 0x4d639780008263 0x209cc7310001) (w 0x1d0c000413b8e72 0x51615780008287 0x20a3c7bf0001 0x34f4000414f8a6a)))) (q (q (q (w 0x566303800082af 0x20b2c3df0001 0x24d400041698c2e 0x5b6696800082d7) (w 0x20b8c95b0001 0x334c000417784d2 0x5f649f800082f3 0x20bfcf570001)) (q (w 0x1ee40044001842a 0x117a0c4c2170e1e 0x85c0c485db0956 0x4b20c4c51f0b46) (w 0x1e120c5c26b0802 0x280441341938d16 0x994096419b900e 0x62c01e81a90232))) (q (q (w 0xf40bb8158833b 0x16fc4fd86be807b 0x67e0b2801502d2 0xbb20d1c4710afd) (w 0x27ec22541a98e06 0x6c600a85bf0202 0x1e5438386ad05a1 0x1c40d8878900a6)) (q (w 0x1e0409e86e50d2e 0x11c425c41b382ca 0x6ce0d9878c836f 0x4f437281a90f11) (w 0x6c430481650366 0x1c404a41a98f1a 0x66402481088367 0x6e60d485910202))))) (q (q (q (q (w 0x264c0b287030145 0x6c40dc86090086 0x28e3c681a90366 0x28c09487030021) (w 0x30c03981048023 0x6dc3d141a9834e 0x1e820dcc815100a 0x1e420d1c8070346)) (q (w 0x19dc0d183810e06 0x2b40ba86df0372 0x11400480c3026e 0x6a406680430052) (w 0x124a09bc60902ca 0xee422084ef0bbe 0x106c0a384df10ea 0x20bc170882309c6))) (q (q (w 0x20d440481a9902e 0x4430481370383 0x402008c0a302ca 0x440cc80af0142) (w 0xd2008c0a3010a 0x26740858d01003a 0x1e24005816902b2 0x5940ba86bd002a)) (q (w 0x42c065400b8c12 0x55a00ec16502fa 0x2674009839902b2 0x54005801d00de) (w 0x6fc1d9400b8c12 0x5f41d680b50f12 0x2c0018073133a 0x1e3400a81650c12)))) (q (q (q (w 0x15c035801a8017 0x18240ba86bd020a 0x1b440e481650f12 0x1e24005860902ea) (w 0x16bc2c5401b82ca 0x160c13683170f22 0x414009805700d6 0xa8a00ec70301d2)) (q (w 0x7406580810152 0x440ba86bd0036 0x2c30484e302ca 0x767d681a48037) (w 0x2d40e387030112 0x1b440028073020a 0x4f40ba801b0dca 0x1e24008860909c6))) (q (q (w 0x1e2a00dc00b02ca 0x10c3c8877d172e 0x68c381813d0dca 0x5943c48043019a) (w 0xd6005801b0c12 0xb92037c99300ed 0xd438180891326 0x2c0b2801109c6)) (q (w 0x182400d80450086 0x72407f401b8f1a 0x5940ba86d10f12 0x7242b940358c12) (w 0x5d436880350142 0x22630481650f12 0x1fc06081cd0231 0x22408084e30332)))))) (q (q (q (q (q (w 0x28e008801b0016 0x4bc01280690231 0x3042fa802f0026 0x424035810309c6) (w 0x6c005808902ca 0x11401480430022 0x206c40440898146 0x2243d38823106e)) (q (w 0x182405180cd0086 0x2e00d81b30016 0x1940ce89cb02f9 0x4c407481708037) (w 0x6e094801b02ae 0x44005818b01c1 0xf40bc810480cb 0x94429b812d0896))) (q (q (w 0x214381818f0bca 0x51c304841b13fa 0x4400d816509c6 0x123201ec0650016) (w 0x17941b440658a6e 0x33404281650c12 0x29340a3408984a2 0xf401480650112)) (q (w 0x44005801b02ca 0x2e0058085012a 0x1e1a008c19f0069 0x4406683a30646) (w 0x66c0ba86df0f12 0x67c20d88750c12 0x1d7a008c70302ca 0x1e443c28795061e)))) (q (q (q (w 0x32a00dc5910f02 0x59407f810100e6 0x1246ce89ee806b 0xf62c8816500e2) (w 0x2a44318a1f0575 0x3fc01a89ef0102 0x6a01ac59102ca 0x18240d8800b007a)) (q (w 0x64578401b8e06 0x12cc03f81d11b1a 0x1c46ce89ef00d6 0x3240ee403d82ca) (w 0x5043c0857300cb 0x2c01e800902ca 0x182427181b10022 0x6c02280290086))) (q (q (w 0x1c0c01a40118e06 0x1b4407b810b038e 0x16fc07f80b502ea 0x440b287890016) (w 0xf40a080648023 0x71c27180430016 0x1e040048573016a 0xa402281750da2)) (q (w 0x1e2400880150c12 0x1d7a008c70302ca 0x1e1c3c8878f0826 0x18240d8801b8f16) (w 0x1c0c0b287890b22 0x1e1c380878a806b 0x3343c481750dbe 0xd400a8609007b))))) (q (q (q (q (w 0x4bc00d406582ca 0x30430487890232 0x17d4009802f0e06 0x54271801102ca) (w 0xd40148065008a 0x94034801a80d7 0x1ea420987608037 0x12cc093881b0f56)) (q (w 0x1e1c3c5806b0036 0x17d4009802f0f12 0x1c0c05d8029008a 0x138c304800b00ca) (w 0x33400a80430022 0x282005c165006a 0x23140058035015e 0x26940c089208017))) (q (q (w 0x4e03f80fa8023 0x6e0f58253046d 0x27a012c03b091d 0x183c336814902ce) (w 0xd628683c6805f 0x1d1404d814b0139 0x3de44cd800f032a 0x940b382950df6)) (q (w 0x65c34281250036 0x8ec0fa836c801f 0x32b401782591146 0x6c00781a1037a) (w 0x5bc0cb86850ce2 0x1bec7bc8303004a 0x3e092848f052a 0x4b200dc00d0025)))) (q (q (q (w 0x126a017c26b0266 0x5d446484b51e12 0x131c0cb86a108b2 0x4fc08a872a8077) (w 0x1e2032c12d0942 0x1a608080ff003e 0x5400486810205 0x102c3c8406b8052)) (q (w 0x5ea044c00b00e7 0x3d409c8213022e 0x40204ec0050137 0x232400e409f80ce) (w 0x28e6828588803b 0x1a32054c62f0f21 0x16400540af818a 0x2ee04a808880b3))) (q (q (w 0x22064c6e3102d 0x3ee09c80e993ea 0xc2a084c1af02e9 0x42e05f85610162) (w 0x45600580eb01f5 0xee423781ff0889 0x1e5c05c837d0882 0x1e043c3878f0f16)) (q (w 0x1b7c36881c7034a 0x1e3a05cc1751192 0x1cb408bc7810c3a 0x49e3c482951336) (w 0x20243ea861d105d 0x49c0f380d10172 0x42c3c481150ac2 0x2c07d80070126)))))))) (q (q (q (q (q (q (q (w 0x158405d40d18176 0x1e246de80f881f7 0xc04d800a81f3 0x346068810b800a) (w 0x36f43c685cd0f11 0x4140ab80b50262 0x1afc34980e3009e 0x34400580eb056a)) (q (w 0x49e063868e822b 0x36c0b180251031 0x9608d80b502f2 0x14c09585e1102d) (w 0x414530806303ce 0x4b42fc85af004a 0x14ac5fc826b084a 0x962b080e10c06))) (q (q (w 0x70206dc1a91069 0x49c0128129834e 0x1584005810d0012 0x49e04b8176804b) (w 0x1dcc3b7892b0ed9 0xa544cd872d0706 0x1cb44a6812701b6 0x5d414a86bd1336)) (q (w 0x79c02b8023079a 0x30c0e580f5020a 0x4342b080250006 0x158434740258016) (w 0x76408c40db818e 0xdc03c8a610a46 0x1c04680e70402 0x31c05d800b01b6)))) (q (q (q (w 0xec3b540379142 0xadc18b81bb0ef2 0xee0ba81970d7a 0x20244118e810949) (w 0xf345c782db0076 0xee02b8153018e 0xdc01d856101cd 0x454012800b1142)) (q (w 0x17a01bc0bb01a2 0x4c44e58119011e 0x1c94077872c8077 0x4140f3817100c6) (w 0xa544cd803b0742 0x194132826b032e 0x454012800b0ac2 0xee01b80bb01a2))) (q (q (w 0xdc01d85610251 0xde05d80d1022a 0x4b43c2825105dd 0x158408481c08077) (w 0x8c01083cd0076 0x1406181cb020a 0x34408a8025006e 0x2ea002c0bb0016)) (q (w 0x1600280218ac6 0x1d4011cb2701e9 0x6ec54c40258016 0x1e9201bc4c703ce) (w 0x1f1c3fb403b81e2 0x3a031c7f90fe6 0x3e301878f09be 0x1f3c3cd81b70fa5))))) (q (q (q (q (w 0x3c03140658faa 0x10c0ba86df00ca 0xea007c0cd002a 0xeb456f403b82be) (w 0x18341b284250076 0x28400789930d06 0x10c0ba86df00c6 0x68a007c0cd002a)) (q (w 0x1b7c3c486e3022e 0x2c07d800f02ea 0x1400a8043019a 0x31c022806a801f) (w 0x6e201dc00f000a 0x5d436f860d00ee 0xb40ef808a80c7 0xdd425f85e100ce))) (q (q (w 0x5d436f81b90cee 0x5dc0bf84ff00aa 0x11a40648d59012e 0x5d436f80a100c6) (w 0x33405d800f0076 0x1400a80430052 0x1afa002c0950042 0x4e2007c0eb01c6)) (q (w 0x3a40674021808e 0x2e3c080402d800a 0x15606b802c8077 0x10dc02480b11bb5) (w 0x1e2440488230772 0x2c075800500e2 0x742b080b880c7 0xb404980eb00c6)))) (q (q (q (w 0x154038878902ea 0x7600280850016 0x2c00e80030139 0x28400ec005010a) (w 0x264c30f860c805b 0x5d446489a100e2 0x5402180cd000a 0x1e22016c02d003a)) (q (w 0x10c016807100de 0x1400e80cd002a 0xb60388004803b 0x9400480f30209) (w 0x14f202ac39500ea 0x1264212887303f2 0x1a140ba88c9002e 0xbac14a86fb032e))) (q (q (w 0x20dc6f5883080c7 0x264c09e874700c6 0x5d446487650022 0x219c3bc4063810a) (w 0x5c0c287910ba2 0x5c67280d4802f 0x264c3b2801100c6 0xa5437d81751192)) (q (w 0x24cc0044017810a 0xb402a801680c7 0x18c61d800b0ace 0x158c002801d072a) (w 0x15ec7bc4017803a 0x6840c8871d0932 0x23243c887650022 0x1bec0cb867102ea)))))) (q (q (q (q (q (w 0x15c2b18993052a 0x35b405f8011820a 0xb402a8c3b002e 0x14042800b0ace) (w 0x2bc0504017803a 0x5e00e8017002a 0x24016c0850145 0x18e002801d002e)) (q (w 0x2c4082836f023d 0x18c00e800b004a 0x18e2b3801c804b 0x12407a8b270021) (w 0x740168c3b00e2 0x21400b800b004a 0xb404e8063000a 0x7400280850016))) (q (q (w 0x10c0374011802e 0x1e2400880cd002a 0x46002801700e2 0x341407c801b00d1) (w 0x3fc0208071010a 0x76010809a802f 0x104005800f002d 0x5e00880050202)) (q (w 0x5c61d80491131 0x18ea00bc011000a 0x10c4c980cd00ee 0x4400b8071002a) (w 0x4603d8005800a 0x1e143af81bb0359 0x32c00e8104802f 0x3d2008c00b0022)))) (q (q (q (w 0x1c07f801d814e 0x4600880078016 0x14ac0a689af070d 0x8b409684b712d2) (w 0x86005802f04d6 0x1da43fe805b0fed 0xdfc0b081510fe6 0x134a012c1750d7a)) (q (w 0xc4420183ef014a 0x17a016c1610912 0x2d40828047006e 0x1e140168789038e) (w 0x266c012834f0ac2 0x840ba82950da2 0x14546800b01c2 0x204c0c188448043))) (q (q (w 0x840698784804b 0x4403d8009151a 0x4463c800b000a 0x1e142b180a88023) (w 0x65c35080110016 0x27c00180688023 0x8608580108007 0x8406183670005)) (q (w 0x12001c00b0022 0x341400e401182b6 0x21400580110196 0x4607f8101003e) (w 0x44001800701ed 0x1e07f8a8d1396 0x26340c682510095 0x1a8400287910f0a))))) (q (q (q (q (w 0x1e40208d05032e 0x1c00580ff003e 0x7600880030202 0x1400e83250065) (w 0x760088003000e 0x46c2a380350a15 0x1e1417c81cf004a 0x158402b87910dda)) (q (w 0x740e388df05b6 0x3c17180b5000a 0x40400380ff0082 0x19c433f86d10d7a) (w 0x2c09e871b032e 0xe00880030c76 0x3fc080801f0045 0xe005800302d6))) (q (q (w 0x29bc27d40078142 0x1e2c2bf84691e02 0x1e5a007ca470f12 0xf2008c78b08ee) (w 0x140ad8003002a 0x8600289f7003b 0x3a011c5630039 0x540668ecb0452)) (q (w 0x16002801d0006 0x1401986ed0325 0xc01080430016 0x145b48006800b) (w 0x16038801d0046 0x1e22007c3d50f21 0x27a436f80c50022 0x143be800702ea)))) (q (q (q (w 0xc00a8043019a 0xcc40da4003803a 0x2b456c80e4800b 0x2bac20b8593012e) (w 0x12b402689af0412 0x292c08780ab01b2 0x184005813b0ac2 0x272c09a40078006)) (q (w 0x20ea008c003002a 0x7600a83dd0d72 0xedc557837d0781 0xddc19186db0aae) (w 0x1b9436f87970f16 0xffc001813d02ea 0xc091801d0082 0xb12010c78d0f0e))) (q (q (w 0x10944cc86d30d42 0x94413883ad0122 0x163c480050d92 0xddc21383790bc9) (w 0x232437d811109e6 0x5d414a82e1024a 0x2c00187970f1e 0x292c2b780050f02)) (q (w 0x8404a8789021e 0x2ec00185610f0a 0x1792002c78d0f0e 0x1e140028141012a) (w 0x3ac07b8072800b 0x22d2010c0150016 0x1e1c3af878f0376 0x2c3c280210ac2))))))) (q (q (q (q (q (q (w 0x5cc3c080050fb2 0x1e1400a80eb01ee 0x341403440218016 0x14402980328047) (w 0x8e42348154804b 0x9409e87470f22 0x5b2012c089000a 0x9401980430046)) (q (w 0x8e00580890082 0x17bc2c681d91b59 0x3be426c84db06a6 0x3c041d2807d0956) (w 0x96001810f1496 0x158401281ab002d 0x84002800b0046 0x1e440de86f6802f))) (q (q (w 0x5c0a0800b0f0a 0x5042f287848047 0x125c26d4025802e 0x26341fb8f010b5e) (w 0x19e402984250f2a 0x5c0a080210f0a 0x8c001856109c6 0xb60128041000a)) (q (w 0x1044c68d9d010d 0x3dc27b80b6805f 0xbc02180b30132 0x5c0118025005a) (w 0xc00580050042 0xfc06f40058f0a 0x61c27b8100802f 0x8e00a81570043)))) (q (q (q (w 0xc00280610016 0x1145a88112804b 0x31c07a80ad0496 0x14030800b029e) (w 0x4cc070402d8006 0x138c007825101be 0x1e14005802d028e 0x3e0128003000a)) (q (w 0x223c3d3835d1045 0x94416489930d32 0x92c0de80cd0086 0x2c0638791026a) (w 0xc3cb812100c2 0x138c2828016805f 0x1e14007802f028e 0x2540128003000a))) (q (q (w 0x13c50f8462802f 0x2f400a801102ae 0xb427180dd028e 0xc00280610ac2) (w 0x8442f98ca2805b 0x245a8814301ba 0x3d4056824b008a 0x184005814f018e)) (q (w 0x292c0a340098006 0x5c0168009004a 0x3c6200bc003000a 0x1bb4158866b0236) (w 0x2a340b181870056 0x18400a801102ae 0x542008c00b0006 0xc03080f5151a))))) (q (q (q (q (w 0x2d4405640258016 0x9401480451396 0x3c0048011028e 0x5c00287850006) (w 0x5445480ec8013 0xb4525810f028e 0xc0028061000e 0x840834007802e)) (q (w 0x2632007c0030016 0x3c02180a11e62 0x1e1400280070012 0x1e142b18058800b) (w 0xd240814007800a 0x1b461d8cbf072e 0x1e1402988f7131a 0x260028007012a))) (q (q (w 0x22ac4c687d90d85 0x1400380950f0a 0x20407b40078012 0x2600580150046) (w 0x4f434b818d19ed 0x4843c280070282 0xc005800506b2 0x7ea003c071000b)) (q (w 0xc35182171546 0x4600a8082801f 0x1e34008899306c9 0x3a008c0711b7a) (w 0x6c01c400f802a 0x159c024878d00e2 0x15400e4017800a 0x3e4a00ec003002a)))) (q (q (q (w 0x264c0a284990076 0x1242718071003a 0x8600b8003000a 0xeb47c8842d100d) (w 0x1b6421289a115be 0x106424c83650142 0x264c0108023819a 0x140248071003a)) (q (w 0x2d40f383628043 0x3341d6830b0546 0x2024411860d086e 0x264c00580850042) (w 0x5c2718071003a 0x8600180050092 0x1264280838b0ef5 0x1624013826f0b5e))) (q (q (w 0x2c1ca8c3b01fa 0x1e44024899309c6 0x109413340258006 0xa4001814506ca) (w 0x1244c984e3004a 0x842b180258f1a 0x5c0028071003a 0x202402e862a803b)) (q (w 0x4c01c8771105e 0x138c06080490016 0x743c480710006 0x472009c017000a) (w 0x3d41b381e7016a 0x191400a807501fa 0x4c0058017052a 0x35ac3af40178006)))))) (q (q (q (q (w 0x6c3cb878d0f16 0x4c2b180170f22 0x14038813d0dca 0x37ac31088368027) (w 0x5410b80711bb6 0x16c3b840178f22 0x1e2c31088090002 0x403889928003)) (q (w 0x1d1c3728049002e 0x1420d86bb027a 0x159c00187910016 0x1c40c440018ac2) (w 0xea00bc0850006 0x264c3c680390046 0x14024801700e2 0x4c00084e3028a))) (q (q (w 0x62401240178006 0x138c00b8563000e 0x4c04280030002 0x1240098011000a) (w 0x3c1894001800a 0xd2a003c0030ace 0x159c00580150fb2 0x3f2007c005000e)) (q (w 0x3fc0808d05003e 0x1404280030016 0x1df440d878a8017 0x2c06687870f2e) (w 0x159c0038071001e 0x97a003c0050092 0x39d426284d51222 0x17d2007c0030872)))) (q (q (q (w 0x5402280118062 0x1c271800f0016 0x76c6c640078006 0x3600680190232) (w 0x27bc03f80670206 0xa400a80a11b3a 0x1242b085670016 0x42007c00500e2)) (q (w 0x54022800f09c6 0x1c0ad80030016 0x2143c08001000f 0xc0044001800a) (w 0xe0008005010a 0x1b461d800d0141 0x12444c816b1932 0x1e340ae8001000a))) (q (w 0x1c403f801b1b7a 0x226400180850082 0x1c00080050092 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h79 h80 h94 h95 h111 h117 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u53 := (R (R (R Z3935 u12 12) u76 76) u117 117)
  have good : Claims4 f s2546947 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4077,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1264,Z2171,(R Z3123 u128 128)⟩,⟨Z373,(R (R Z1472 u30 30) u61 61),Z2345,Z3575⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1801 34),Z2630,Z3794⟩,⟨(R u18 Z1088 18),Z2019,(R Z2883 u55 55),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),(R u63 Z3266 63)⟩,⟨(R u65 Z434 65),(R u94 Z1539 94),Z2374,Z3619⟩,⟨Z926,(R u53 Z1855 53),(R Z2673 u50 50),Z3829⟩,⟨(R Z1154 u55 55),Z2055,Z2948,Z3949⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4162,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1370,(R Z2271 u76 76),Z3328⟩,⟨Z554,Z1623,Z2448,Z3697⟩,⟨Z970,(R u34 Z1917 34),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3861⟩,⟨Z1197,(R Z2088 u33 33),(R Z2989 u50 50),Z4028⟩⟩,⟨⟨Z319,(R Z1415 u12 12),(R (R Z2325 u111 111) u125 125),Z3505⟩,⟨(R u79 Z656 79),Z1763,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3741⟩,⟨Z1021,(R Z1982 u55 55),(R u127 (R u119 Z2837 119) 127),Z3896⟩,⟨Z1228,(R u34 Z2119 34),Z3086,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4105,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1274,Z2179,(R (R Z3199 u30 30) u61 61)⟩,⟨(R Z401 u80 80),Z1490,Z2358,Z3589⟩,⟨Z792,(R u34 Z1813 34),(R u119 Z2639 119),Z3803⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2028,(R u119 Z2891 119),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1329 82),Z2228,(R u63 Z3270 63)⟩,⟨(R u65 Z447 65),(R u94 Z1545 94),Z2378,Z3635⟩,⟨Z937,(R Z1874 u33 33),Z2690,Z3833⟩,⟨Z1167,Z2059,(R (R Z2961 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1389 u95 95) u123 123),Z2281,Z3337⟩,⟨Z558,Z1631,Z2458,Z3716⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u53 Z2756 53),Z3874⟩,⟨Z1210,Z2094,Z2994,Z4033⟩⟩,⟨⟨Z332,Z1427,Z2329,Z3538⟩,⟨(R u79 Z660 79),(R Z1768 u33 33),Z2597,Z3760⟩,⟨(R u53 Z1032 53),(R u119 Z1990 119),(R u127 (R u119 Z2850 119) 127),Z3903⟩,⟨Z1236,(R u34 Z2132 34),(R Z3093 u59 59),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4112,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1283 u81 81),(R Z2193 u59 59),(R u94 Z3222 94)⟩,⟨(R Z405 u80 80),(R u94 Z1529 94),Z2363,Z3595⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),Z2653,Z3809⟩,⟨Z1129,Z2042,Z2921,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4137,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1343,(R Z2247 u12 12),(R u63 Z3274 63)⟩,⟨Z466,(R u94 Z1552 94),(R u63 Z2385 63),Z3644⟩,⟨Z951,(R (R Z1901 u97 97) u117 117),(R Z2696 u114 114),Z3840⟩,⟨Z1182,Z2067,Z2966,Z3960⟩⟩,⟨⟨Z276,Z1394,(R Z2300 u61 61),Z3441⟩,⟨Z628,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2472,Z3722⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),Z2767,Z3880⟩,⟨Z1216,Z2106,Z3003,Z4039⟩⟩,⟨⟨(R u79 Z341 79),(R Z1441 u76 76),Z2333,Z3543⟩,⟨(R Z694 u30 30),Z1790,(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨(R u53 Z1043 53),(R u119 Z2003 119),Z2870,Z3909⟩,⟨Z1247,(R u98 Z2148 98),Z3112,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4118,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1290 18),Z2205,(R u63 Z3236 63)⟩,⟨(R u1 Z421 1),(R u94 Z1534 94),Z2368,Z3615⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),Z2664,Z3823⟩,⟨Z1146,Z2051,(R (R Z2935 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1364 u59 59),Z2255,Z3323⟩,⟨Z532,(R u63 Z1566 63),(R u63 Z2396 63),Z3683⟩,⟨Z961,(R u34 Z1906 34),(R u53 Z2710 53),Z3849⟩,⟨Z1189,Z2076,Z2972,Z4022⟩⟩,⟨⟨Z304,Z1401,Z2311,Z3493⟩,⟨(R u79 Z645 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3735⟩,⟨(R u82 Z1009 82),Z1958,Z2794,Z3884⟩,⟨Z1224,(R Z2114 u97 97),(R Z3016 u114 114),Z4046⟩⟩,⟨⟨Z349,Z1464,Z2341,Z3560⟩,⟨(R u79 Z761 79),(R Z1795 u97 97),Z2623,Z3786⟩,⟨Z1063,Z2014,Z2875,Z3916⟩,⟨(R Z1256 u17 17),(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4078,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1265,Z2172,Z3177⟩,⟨Z383,(R Z1473 u61 61),Z2348,Z3577⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1802 34),(R u119 Z2632 119),Z3799⟩,⟨(R u18 Z1089 18),Z2020,(R Z2884 u55 55),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 (R u82 Z1319 82) 94),(R (R Z2222 u111 111) u123 123),(R u63 Z3267 63)⟩,⟨(R u65 Z440 65),(R u94 Z1540 94),Z2375,Z3620⟩,⟨Z934,(R u53 Z1866 53),Z2678,Z3830⟩,⟨(R Z1155 u55 55),Z2056,Z2958,Z3950⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4163,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1375,(R Z2273 u76 76),Z3331⟩,⟨(R u79 Z555 79),(R Z1628 u30 30),Z2450,Z3704⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3866⟩,⟨Z1200,(R Z2089 u33 33),(R Z2990 u50 50),Z4030⟩⟩,⟨⟨(R u79 Z328 79),Z1421,(R (R Z2326 u111 111) u125 125),Z3506⟩,⟨(R u79 Z657 79),Z1764,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3756⟩,⟨Z1023,(R Z1983 u55 55),(R u127 (R u119 Z2840 119) 127),Z3900⟩,⟨Z1230,(R u34 Z2122 34),Z3087,Z4054⟩⟩⟩,⟨⟨⟨⟨Z88,Z4108,Z88,Z88⟩,Z1277,Z2183,(R (R Z3200 u30 30) u61 61)⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),Z2359,Z3591⟩,⟨Z793,(R u98 Z1826 98),(R Z2644 u123 123),Z3805⟩,⟨(R u82 Z1114 82),Z2031,(R u119 Z2892 119),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z4131,Z139,Z139⟩,(R u94 (R u82 Z1331 82) 94),Z2229,(R u63 Z3271 63)⟩,⟨(R u65 Z449 65),(R u94 Z1546 94),Z2379,Z3637⟩,⟨(R Z941 u17 17),Z1880,Z2691,Z3835⟩,⟨(R u119 Z1171 119),Z2060,(R Z2962 u123 123),Z3957⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1390 u95 95) u123 123),Z2283,Z3339⟩,⟨(R Z562 u76 76),(R u94 Z1643 94),Z2459,Z3718⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R u53 Z2757 53),Z3875⟩,⟨Z1211,Z2096,Z2995,Z4034⟩⟩,⟨⟨(R u79 Z334 79),Z1429,Z2330,Z3539⟩,⟨Z663,Z1777,Z2598,Z3761⟩,⟨Z1037,(R u119 Z1994 119),(R u127 (R u119 Z2852 119) 127),Z3906⟩,⟨Z1239,(R u34 Z2134 34),(R Z3094 u59 59),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4113,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1285 u81 81),(R Z2195 u59 59),(R u94 Z3223 94)⟩,⟨Z406,(R u94 Z1530 94),Z2364,Z3596⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2654,Z3810⟩,⟨Z1130,Z2044,Z2922,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4138,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1344,Z2250,Z3317⟩,⟨(R (R Z509 u66 66) u76 76),(R u63 Z1557 63),(R u63 Z2388 63),Z3670⟩,⟨Z952,(R (R Z1903 u97 97) u117 117),(R Z2697 u114 114),Z3841⟩,⟨Z1184,Z2068,Z2968,Z4017⟩⟩,⟨⟨(R Z296 u66 66),Z1395,(R Z2302 u61 61),Z3456⟩,⟨Z637,(R u98 Z1735 98),(R (R Z2482 u111 111) u128 128),Z3724⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2768,Z3881⟩,⟨Z1217,Z2109,Z3004,Z4040⟩⟩,⟨⟨(R u79 Z343 79),(R Z1444 u76 76),Z2335,Z3546⟩,⟨(R Z695 u30 30),Z1792,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z1051,(R Z2006 u111 111),Z2871,Z3912⟩,⟨Z1248,(R u98 Z2151 98),Z3113,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1297 18),Z2211,(R u63 Z3246 63)⟩,⟨(R u1 Z423 1),(R u94 Z1535 94),Z2369,Z3616⟩,⟨Z917,(R u98 Z1841 98),Z2665,Z3826⟩,⟨(R Z1151 u55 55),Z2052,(R (R Z2938 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1366 u59 59),Z2257,Z3324⟩,⟨(R (R Z533 u12 12) u15 15),(R u63 Z1568 63),(R u63 Z2399 63),Z3684⟩,⟨Z963,(R u34 Z1910 34),(R u53 Z2719 53),Z3854⟩,⟨Z1190,Z2077,Z2977,Z4023⟩⟩,⟨⟨Z307,Z1403,Z2320,Z3495⟩,⟨(R u79 Z646 79),Z1746,(R (R Z2487 u80 80) u128 128),Z3737⟩,⟨(R u82 Z1010 82),Z1962,Z2795,Z3885⟩,⟨Z1225,(R Z2115 u97 97),(R Z3017 u114 114),Z4048⟩⟩,⟨⟨Z353,(R (R Z1469 u30 30) u61 61),Z2342,Z3561⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z1796 u97 97),Z2624,Z3787⟩,⟨(R (R Z1072 u81 81) u117 117),Z2015,Z2878,Z3917⟩,⟨(R Z1259 u17 17),(R u98 Z2158 98),(R (R Z3120 u123 123) u128 128),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1268,Z2174,Z3194⟩,⟨Z389,(R u94 Z1479 94),Z2356,Z3579⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1810 34),(R u119 Z2633 119),Z3800⟩,⟨(R Z1100 u30 30),Z2021,(R u119 Z2886 119),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1323 82),Z2223,(R u63 Z3268 63)⟩,⟨(R u65 Z443 65),(R u94 Z1541 94),Z2376,Z3632⟩,⟨Z935,Z1867,Z2681,Z3831⟩,⟨(R u119 Z1162 119),Z2057,(R (R Z2959 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4164,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1381,(R Z2275 u76 76),Z3333⟩,⟨(R u79 Z556 79),(R Z1629 u30 30),Z2453,Z3706⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),Z2753,Z3868⟩,⟨Z1202,Z2091,(R Z2991 u50 50),Z4031⟩⟩,⟨⟨Z330,Z1424,(R Z2327 u125 125),Z3531⟩,⟨(R u79 Z658 79),Z1765,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3758⟩,⟨Z1025,(R Z1984 u55 55),(R u127 (R u119 Z2841 119) 127),Z3901⟩,⟨Z1231,(R u34 Z2125 34),Z3091,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4110,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1280,Z2185,(R (R Z3201 u30 30) u61 61)⟩,⟨(R Z403 u80 80),(R u94 Z1527 94),Z2361,Z3593⟩,⟨Z797,(R u98 Z1827 98),Z2647,Z3806⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2039,(R Z2911 u128 128),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨Z173,Z4132,Z173,Z173⟩,(R u94 (R u82 Z1332 82) 94),Z2235,(R u63 Z3272 63)⟩,⟨(R u65 Z450 65),(R u94 Z1547 94),Z2380,Z3639⟩,⟨Z948,Z1887,Z2692,Z3837⟩,⟨(R u119 Z1174 119),Z2064,(R (R Z2964 u123 123) u125 125),Z3958⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),(R Z2297 u61 61),Z3341⟩,⟨Z618,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2460,Z3719⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R u53 Z2761 53),Z3878⟩,⟨Z1213,Z2102,Z2997,Z4035⟩⟩,⟨⟨(R u79 Z335 79),Z1433,Z2331,Z3540⟩,⟨Z664,Z1780,Z2604,Z3762⟩,⟨(R u53 Z1038 53),Z1997,(R u119 (R Z2855 u117 117) 119),Z3907⟩,⟨Z1242,Z2140,(R Z3096 u59 59),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1286 u81 81),(R Z2196 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z417 1),(R u94 Z1532 94),Z2365,Z3613⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2655,Z3813⟩,⟨Z1132,Z2045,(R (R Z2933 u59 59) u61 61),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4139,Z194,Z194⟩,Z1355,Z2252,Z3318⟩,⟨Z512,(R u63 Z1560 63),(R u63 Z2390 63),Z3680⟩,⟨Z953,(R (R Z1904 u97 97) u117 117),(R Z2699 u114 114),Z3847⟩,⟨Z1186,Z2070,Z2969,Z4018⟩⟩,⟨⟨(R Z298 u66 66),Z1398,Z2307,Z3488⟩,⟨Z638,(R u98 Z1736 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3726⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),(R Z2779 u50 50),Z3882⟩,⟨Z1222,(R Z2111 u97 97),Z3007,Z4041⟩⟩,⟨⟨(R u79 Z344 79),(R Z1446 u76 76),Z2337,Z3553⟩,⟨(R u94 Z707 94),(R Z1793 u97 97),(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨Z1052,Z2011,Z2872,Z3914⟩,⟨Z1251,(R u98 Z2152 98),Z3117,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4121,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1302 18),(R (R Z2217 u111 111) u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z424 1),(R u94 Z1536 94),Z2370,Z3617⟩,⟨Z922,Z1852,(R Z2670 u50 50),Z3827⟩,⟨(R Z1152 u55 55),Z2053,Z2946,Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1367 u59 59),Z2261,Z3325⟩,⟨(R u79 Z550 79),(R u63 Z1571 63),Z2435,Z3686⟩,⟨(R Z964 u81 81),(R u34 Z1911 34),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3858⟩,⟨Z1191,Z2080,Z2978,Z4024⟩⟩,⟨⟨Z310,Z1407,(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨(R u79 Z647 79),Z1751,Z2488,Z3738⟩,⟨(R u82 Z1011 82),Z1971,(R (R Z2802 u114 114) u117 117),Z3886⟩,⟨Z1226,(R Z2116 u97 97),Z3071,Z4049⟩⟩,⟨⟨Z357,(R (R Z1470 u30 30) u61 61),Z2343,Z3572⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1799,(R u119 Z2626 119),Z3789⟩,⟨(R (R Z1074 u81 81) u117 117),Z2016,(R Z2880 u55 55),(R (R Z3918 u12 12) u76 76)⟩,⟨(R Z1260 u17 17),(R u98 Z2160 98),(R Z3121 u123 123),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1273,Z2177,(R Z3198 u61 61)⟩,⟨(R Z400 u80 80),(R u94 Z1481 94),Z2357,Z3586⟩,⟨Z791,(R u34 Z1811 34),Z2636,Z3801⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2025,(R u119 Z2888 119),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1325 82) 94),Z2224,(R u63 Z3269 63)⟩,⟨(R u65 Z446 65),(R u94 Z1542 94),Z2377,Z3633⟩,⟨Z936,(R u53 Z1868 53),Z2682,Z3832⟩,⟨(R u119 Z1165 119),Z2058,(R (R Z2960 u123 123) u125 125),Z3952⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1388 u95 95),Z2276,Z3335⟩,⟨(R u79 Z557 79),(R Z1630 u30 30),Z2456,Z3710⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R u53 Z2755 53),Z3873⟩,⟨Z1205,Z2093,Z2992,Z4032⟩⟩,⟨⟨(R u79 Z331 79),Z1425,(R (R Z2328 u111 111) u125 125),Z3536⟩,⟨(R u79 Z659 79),Z1766,Z2594,Z3759⟩,⟨(R u53 Z1027 53),(R u119 Z1987 119),(R u127 (R u119 Z2849 119) 127),Z3902⟩,⟨Z1235,(R u34 Z2128 34),(R Z3092 u59 59),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4111,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1282 u81 81),(R Z2191 u59 59),Z3220⟩,⟨(R Z404 u80 80),(R u94 Z1528 94),Z2362,Z3594⟩,⟨(R u18 Z891 18),(R u98 Z1828 98),Z2652,Z3808⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2041,Z2912,(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨Z186,Z4135,Z186,Z186⟩,Z1341,Z2240,(R u63 Z3273 63)⟩,⟨(R u65 Z452 65),(R u94 Z1551 94),Z2381,Z3641⟩,⟨Z949,Z1893,Z2693,Z3839⟩,⟨(R Z1176 u95 95),Z2065,Z2965,Z3959⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),(R Z2299 u61 61),Z3422⟩,⟨Z624,(R u34 Z1719 34),Z2461,Z3721⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R u53 Z2762 53),Z3879⟩,⟨Z1214,Z2103,Z2998,Z4038⟩⟩,⟨⟨(R u79 Z340 79),Z1438,Z2332,Z3542⟩,⟨Z669,Z1789,(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R u53 Z1039 53),(R u119 Z2000 119),Z2859,Z3908⟩,⟨Z1245,(R u98 Z2145 98),Z3111,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4115,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1288,Z2200,(R u63 Z3235 63)⟩,⟨(R u1 Z420 1),(R u94 Z1533 94),Z2367,Z3614⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2656,Z3817⟩,⟨Z1140,Z2046,(R (R Z2934 u59 59) u61 61),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1363 u59 59),Z2254,Z3319⟩,⟨Z528,(R u63 Z1562 63),(R u63 Z2394 63),Z3682⟩,⟨Z960,Z1905,(R u53 Z2706 53),Z3848⟩,⟨Z1187,Z2074,Z2971,Z4019⟩⟩,⟨⟨Z300,Z1399,Z2309,Z3489⟩,⟨(R Z640 u15 15),(R u98 Z1739 98),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3733⟩,⟨(R u82 Z1008 82),Z1955,Z2793,Z3883⟩,⟨Z1223,(R Z2112 u97 97),(R Z3015 u114 114),Z4044⟩⟩,⟨⟨(R u79 Z346 79),Z1447,Z2339,Z3559⟩,⟨(R Z719 u80 80),(R Z1794 u97 97),(R u119 Z2621 119),Z3784⟩,⟨Z1057,Z2013,Z2873,Z3915⟩,⟨Z1254,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨(R u1 Z426 1),(R u94 Z1538 94),Z2371,Z3618⟩,⟨Z924,Z1854,(R Z2671 u50 50),Z3828⟩,⟨(R Z1153 u55 55),Z2054,Z2947,Z3946⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4157,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1369,Z2266,Z3327⟩,⟨(R u79 Z551 79),Z1606,Z2446,Z3688⟩,⟨(R Z966 u81 81),(R u34 Z1916 34),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3860⟩,⟨Z1192,(R Z2086 u33 33),Z2981,Z4025⟩⟩,⟨⟨Z316,Z1412,(R Z2324 u111 111),Z3500⟩,⟨(R u79 Z648 79),Z1752,(R u53 Z2499 53),Z3739⟩,⟨(R u82 Z1012 82),(R Z1979 u55 55),(R (R Z2804 u114 114) u117 117),(R (R Z3895 u12 12) u76 76)⟩,⟨Z1227,Z2117,Z3085,Z4050⟩⟩,⟨⟨Z362,(R (R Z1471 u30 30) u61 61),Z2344,Z3574⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1800 34),(R u119 Z2627 119),Z3791⟩,⟨Z1076,Z2017,(R Z2881 u55 55),(R (R Z3922 u12 12) u76 76)⟩,⟨Z1262,Z2170,(R (R Z3122 u123 123) u128 128),Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
