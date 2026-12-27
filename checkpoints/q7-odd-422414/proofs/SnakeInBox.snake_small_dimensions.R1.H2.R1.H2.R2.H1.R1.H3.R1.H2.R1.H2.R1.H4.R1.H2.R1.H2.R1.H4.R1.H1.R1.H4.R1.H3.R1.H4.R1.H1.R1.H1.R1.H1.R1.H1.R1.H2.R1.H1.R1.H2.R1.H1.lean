import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2567665 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138553901154406) (lf 141838208024582) (lf 141838208024582)) (lf 35737953542169) (lf 12765570287955625000986) (lf 3293443)) (node (lf 1761415) (lf 96718788228421268288241712) (lf 15101296856) (lf 3359063)) (node (lf 819750800968704134) (lf 1679437) (lf 68726792478765) (lf 3383707)) (node (lf 62125695688745) (lf 1089990970954113170) (lf 13724918087124272185396) (lf 113261912113206))) (node (node (lf 2885902347) (lf 106115288604825) (lf 68725987057755) (lf 3309861)) (node (lf 14698127515) (lf 47834058006599) (lf 56631493189671) (lf 3408225)) (node (lf 58827026571307) (lf 15906480269) (lf 1974479) (lf 1884262)) (node (lf 32439284424723) (lf 1761367) (lf 66528306077785) (lf 131953878499386))) (node (node (lf 1216014781350232070) (lf 102816351084699) (lf 139103053766869) (lf 3506487)) (node (lf 990878240020267148) (lf 5436416071) (lf 66527500754985) (lf 3359083)) (node (lf 1417261) (lf 62127843434569) (lf 13577380161131920359472) (lf 131951596797976)) (node (lf 3825639475) (lf 53332287348761) (lf 2072701) (lf 123159127523406))) (node (node (lf 14161240211) (lf 35738221977629) (lf 6510338139) (lf 3547567)) (node (lf 1482925) (lf 50033081278475) (lf 58830516477995) (lf 3424627)) (node (lf 26941189349391) (lf 63228026216531) (lf 1666395090623021106) (lf 136349911810076)) (node (lf 1396149973103861810) (lf 136903762043081) (lf 1056831) (lf 126458467762266)))) (node (node (node (node (lf 9799024774) (lf 133057014022256) (lf 9799024774) (lf 9799024774)) (lf 66524816023577) (lf 121510733439131) (lf 3482023)) (node (lf 1253401) (lf 96718788228420168508112928) (lf 63229100089443) (lf 3490135)) (node (lf 3825541159) (lf 6241787981) (lf 13429788191944845393964) (lf 3506559)) (node (lf 11216124826914795126824) (lf 7852466261) (lf 136905641320661) (lf 126456051843126))) (node (node (lf 11476770955) (lf 7084382990303170461848) (lf 68725718605853) (lf 3162411)) (node (lf 12550627475) (lf 47834057990151) (lf 1612345298024710182) (lf 3514795)) (node (lf 58827026554891) (lf 12322848423588720623630) (lf 1925295) (lf 2031736)) (node (lf 11289668611578937106450) (lf 1540282755513507910) (lf 13872528070710125199448) (lf 113262583201856))) (node (node (lf 13892706439) (lf 12550750362) (lf 123709890928797) (lf 3359035)) (node (lf 120956816359564) (lf 7047094345) (lf 13282196222757367775272) (lf 3244397)) (node (lf 4094042157) (lf 12396716465226540220488) (lf 16175145169) (lf 95667980976156)) (node (lf 3825639445) (lf 66526963769429) (lf 14020102025498824900700) (lf 133054732320846))) (node (node (lf 954862087250813074) (lf 68723570810909) (lf 6376087631) (lf 3293509)) (node (lf 56628003282983) (lf 12175328513094859710474) (lf 1630361895557480490) (lf 3342709)) (node (lf 11142112670088899674126) (lf 12470512451469814947858) (lf 133605898215603) (lf 105564793733166)) (node (lf 12416639155) (lf 123709622493337) (lf 8658067569) (lf 136354072559706)))) (node (node (node (node (lf 4765048839) (lf 138554706460786) (lf 4765048839) (lf 4765048839)) (lf 106115288719529) (lf 990912328639266970) (lf 3211535)) (node (lf 32437539397651) (lf 12953518256) (lf 133606435250403) (lf 3391835)) (node (lf 7046897705) (lf 14027432139) (lf 139104127639725) (lf 1425454)) (node (lf 132504104607917) (lf 14832804051) (lf 139104933028053) (lf 138550679928886))) (node (node (lf 11476885643) (lf 33539064487979) (lf 53332555702301) (lf 3522863)) (node (lf 14698373275) (lf 118211393167559) (lf 15504007367) (lf 3309923)) (node (lf 102816082665643) (lf 14027448519) (lf 1080992568866095278) (lf 102264782405656)) (node (lf 133603213615283) (lf 14430134471) (lf 136905641238745) (lf 126456722931776))) (node (node (lf 3422773267) (lf 35738222026797) (lf 139103053717661) (lf 3522875)) (node (lf 53328528777241) (lf 15638012103) (lf 136904835915945) (lf 3375473)) (node (lf 11879686315) (lf 132506252353741) (lf 1085497268139327664) (lf 113260167282716)) (node (lf 16443154611) (lf 66526963769369) (lf 139104664527069) (lf 123159664394326))) (node (node (lf 1499289) (lf 4362592303) (lf 53332555800609) (lf 3162443)) (node (lf 56628003266567) (lf 120410282221707) (lf 15772442827) (lf 3424633)) (node (lf 11879702695) (lf 120410819158163) (lf 1099011914909499570) (lf 123156980039726)) (node (lf 1515577) (lf 136904298930329) (lf 8658034785) (lf 131956428636256)))) (node (node (node (lf 1138699) (lf 136901614297241) (lf 120410617757850) (lf 3178789)) (node (lf 50031738707979) (lf 1745097) (lf 1892455) (lf 3539291)) (node (lf 15637815465) (lf 15906513101) (lf 139104127393965) (lf 1687630)) (node (lf 32439284441139) (lf 14564368533) (lf 1117027414004367540) (lf 119859250413626))) (node (node (lf 112161729912970) (lf 11584834534455804051498) (lf 123709890978005) (lf 3359031)) (node (lf 51131384602653) (lf 963883583378350214) (lf 66528037642343) (lf 3457383)) (node (lf 102816082649227) (lf 1712209) (lf 62129454063665) (lf 119856968712216)) (node (lf 133603213598867) (lf 66526426882133) (lf 136905573990584) (lf 136352327729216))) (node (node (lf 1269907) (lf 68723570860085) (lf 9298167940976811344028) (lf 3440961)) (node (lf 1297089471455658008) (lf 1663051) (lf 1080992019110232232) (lf 3482023)) (node (lf 15906218125) (lf 1728595) (lf 63228563054643) (lf 126454307012636)) (node (lf 1499191) (lf 119311441764505) (lf 16980476124) (lf 133055269191766))) (node (node (lf 1499283) (lf 1581121) (lf 106390194929471084095471648) (lf 3457359)) (node (lf 100616656707719) (lf 129207314768011) (lf 1941613) (lf 3375485)) (node (lf 1450033) (lf 133605361344659) (lf 66528306159669) (lf 136351119769646)) (node (lf 35737953558553) (lf 9150593986187708924056) (lf 8657838145) (lf 128658296356966))))) (node (node (node (node (node (lf 1138823) (lf 131957099724906) (lf 1138823) (lf 1138823)) (lf 66524816023605) (lf 12765570287955624935450) (lf 3326211)) (node (lf 1761463) (lf 96718788228421268288241696) (lf 15101296848) (lf 3408215)) (node (lf 1035923583082487942) (lf 5436448843) (lf 68727060930637) (lf 3408255)) (node (lf 62126769446959) (lf 5973385299) (lf 13724936101522781667380) (lf 117659958689846))) (node (node (lf 5033385995) (lf 136902151184553) (lf 53332555816989) (lf 3326245)) (node (lf 102814874558611) (lf 56630151028807) (lf 1612345848116297798) (lf 3440993)) (node (lf 58827831877675) (lf 1695823) (lf 1974447) (lf 1917034)) (node (lf 63225878470707) (lf 52232775721043) (lf 66528306077753) (lf 133053390143546))) (node (node (lf 11745222795) (lf 102816283967642) (lf 139103053766861) (lf 3522871)) (node (lf 120956816408724) (lf 5973286983) (lf 66528037642313) (lf 3391851)) (node (lf 3288703019) (lf 62128917192783) (lf 16175177961) (lf 133051108442136)) (node (lf 4094074931) (lf 66526426882121) (lf 68727329366109) (lf 126457662455886))) (node (node (lf 14161436819) (lf 68723839311925) (lf 6510338135) (lf 3178821)) (node (lf 12081004712) (lf 58829174300683) (lf 1630362445917470794) (lf 3506547)) (node (lf 34637770743847) (lf 50033618214931) (lf 134706483716307) (lf 138548935098396)) (node (lf 1396149973103861798) (lf 119311441666201) (lf 778303) (lf 128657491050586)))) (node (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 94300641405253634983526424) (lf 121510733373595) (lf 3514795)) (node (lf 48932092911641) (lf 12953518256) (lf 194620672491619) (lf 3539287)) (node (lf 7046766631) (lf 7315529805) (lf 13429788193594314162220) (lf 3539327)) (node (lf 106114751783085) (lf 5973385237) (lf 136905641320629) (lf 128655075131446))) (node (node (lf 10403045515) (lf 9150418326558640242840) (lf 68725987057749) (lf 3244331)) (node (lf 14698111123) (lf 56630687883271) (lf 15638257891) (lf 3539297)) (node (lf 58827831861259) (lf 12322848423588720590862) (lf 1892559) (lf 2064508)) (node (lf 11289920813158069854226) (lf 1540282755446358086) (lf 13872528070710125199416) (lf 117660629778496))) (node (node (lf 13892968591) (lf 102816283967642) (lf 139103322218701) (lf 3391803)) (node (lf 1269903) (lf 7047159881) (lf 13282196226605859799080) (lf 3309933)) (node (lf 3288702989) (lf 123709085573325) (lf 132507057856689) (lf 100066027552796)) (node (lf 7852204085) (lf 53332287332377) (lf 14020102025498824900668) (lf 136353267253326))) (node (node (lf 1253523) (lf 68723570745373) (lf 6376054863) (lf 3342661)) (node (lf 56628540153895) (lf 12175328519691929477130) (lf 15906726115) (lf 3252619)) (node (lf 11142112670088899641358) (lf 120410953392339) (lf 134156727894226) (lf 113261375242286)) (node (lf 12416639143) (lf 136903762026649) (lf 8658067553) (lf 138553095848026)))) (node (node (node (node (lf 1171591) (lf 138555109113976) (lf 1171591) (lf 1171591)) (lf 106115288719513) (lf 120960977617050) (lf 3490077)) (node (lf 50029725442067) (lf 630857) (lf 15705358563) (lf 3440987)) (node (lf 12416524455) (lf 14832738507) (lf 130307900154029) (lf 1490998)) (node (lf 132504104607913) (lf 16443416787) (lf 139104933028021) (lf 105565599039546))) (node (node (lf 13624369291) (lf 33539064487963) (lf 68725987057693) (lf 3211569)) (node (lf 120409073868939) (lf 127008023060679) (lf 15504007335) (lf 3342691)) (node (lf 96218878664843) (lf 14027448463) (lf 1974385) (lf 105563317338136)) (node (lf 102816619585683) (lf 118761685926086) (lf 136905641107641) (lf 128655746220096))) (node (node (lf 5570256915) (lf 35738222026781) (lf 139103053652125) (lf 3350935)) (node (lf 53330676293661) (lf 14564335817) (lf 136905372803273) (lf 3408241)) (node (lf 15906218155) (lf 132506252353737) (lf 1990771) (lf 117658213859356)) (node (lf 12416622741) (lf 103972048106303450790821912) (lf 139104597410012) (lf 126458199326806))) (node (node (lf 1761433) (lf 4228341815) (lf 53332555735073) (lf 3244363)) (node (lf 56628540137479) (lf 129207314800843) (lf 15772442795) (lf 3449251)) (node (lf 11879702671) (lf 133605361377491) (lf 133605831098546) (lf 126455514972206)) (node (lf 35737953558581) (lf 136903761928345) (lf 8658034753) (lf 133055940280416)))) (node (node (node (lf 1812062219) (lf 106115288703129) (lf 1810525) (lf 3195173)) (node (lf 10537361555) (lf 1745101) (lf 57731273482311) (lf 3244381)) (node (lf 15637881001) (lf 14027432077) (lf 1080994218401956012) (lf 1753174)) (node (lf 63225610018867) (lf 16443482325) (lf 1135041812513849524) (lf 123157785346106))) (node (node (lf 1171471) (lf 11584834534455804051482) (lf 123709890977997) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 1035941177416278150) (lf 62129454243913) (lf 3211625)) (node (lf 129205167055019) (lf 53331750412365) (lf 13577380161132188991568) (lf 123155503644696)) (node (lf 837769598330101906) (lf 48934106603545) (lf 1121530463204868280) (lf 138551351017536))) (node (node (lf 1466515) (lf 33539064438813) (lf 9298167940976811278492) (lf 3473729)) (node (lf 160532187676712) (lf 50033081294923) (lf 1117020816129196200) (lf 3506545)) (node (lf 1062946280693907596) (lf 50033618231379) (lf 1666395641519816786) (lf 128653330300956)) (node (lf 34638441930803) (lf 123709622509769) (lf 139104597410012) (lf 136353804124246))) (node (node (lf 1761427) (lf 35738222010417) (lf 106390194929471083827036192) (lf 3490127)) (node (lf 127005875314855) (lf 981897982156300426) (lf 68727060930667) (lf 3391869)) (node (lf 35737416622125) (lf 981902380739747986) (lf 68727329415221) (lf 138550143057966)) (node (lf 66524816023607) (lf 1794139) (lf 3162371) (lf 131956831289446))))) (node (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (lf 35737953443865) (lf 12765570287405265141786) (lf 3350935)) (node (lf 14429905031) (lf 96718788228421268288176160) (lf 15101264080) (lf 3424599)) (node (lf 1384489) (lf 6241755211) (lf 68727060930605) (lf 3441023)) (node (lf 62126769446957) (lf 6241820755) (lf 13724936103172250435636) (lf 119858981978166))) (node (node (lf 9597722763) (lf 136902151184537) (lf 68725718605909) (lf 3162407)) (node (lf 120407060603027) (lf 56630687899719) (lf 1612345848116297766) (lf 3473761)) (node (lf 32438747488267) (lf 43435743043599) (lf 1925351) (lf 1966192)) (node (lf 63225610002451) (lf 12617996333166656897094) (lf 66528305946681) (lf 136351925076026))) (node (node (lf 13892706443) (lf 12550815914) (lf 139103053766813) (lf 3211577)) (node (lf 120956816408716) (lf 7047028807) (lf 66528037642281) (lf 3457387)) (node (lf 4094009387) (lf 62128917192781) (lf 16175177937) (lf 136349643374616)) (node (lf 7852171315) (lf 48934106505241) (lf 68727329366077) (lf 128656685744206))) (node (node (lf 86321931657363) (lf 68723839311917) (lf 6510338127) (lf 3195205)) (node (lf 1368103) (lf 58829979607051) (lf 1630362445917470762) (lf 3277173)) (node (lf 25841409253391) (lf 63227757748243) (lf 134706483716275) (lf 100067235512366)) (node (lf 1396149973036711974) (lf 136903762043033) (lf 210015311609918) (lf 131956025983066)))) (node (node (node (node (lf 2617368583) (lf 138554572243056) (lf 2617368583) (lf 2617368583)) (lf 106115288719541) (lf 120410684874907) (lf 3547567)) (node (lf 12416393365) (lf 1581240) (lf 194621209362531) (lf 3211609)) (node (lf 3825606697) (lf 5436448781) (lf 139104396091627) (lf 1245208)) (node (lf 106114751783081) (lf 7852499029) (lf 139104664576213) (lf 131953610063926))) (node (node (lf 11476787339) (lf 9150449853405299277976) (lf 53332555767837) (lf 3359023)) (node (lf 12550627467) (lf 12027664488512367419398) (lf 128108608643271) (lf 3162467)) (node (lf 10994736874783114616842) (lf 12322848423038629232654) (lf 1892527) (lf 85772107743256)) (node (lf 102816619602099) (lf 14564384979) (lf 13872528070710125068344) (lf 119859653066816))) (node (node (lf 927837190347636870) (lf 102816283967642) (lf 123709890863261) (lf 3473723)) (node (lf 1261710) (lf 14027399367) (lf 136905372803303) (lf 3342701)) (node (lf 7315267629) (lf 123709085573321) (lf 132507057660081) (lf 102265050841116)) (node (lf 7852236853) (lf 66526963769417) (lf 14020102025498824769596) (lf 138552290541646))) (node (node (lf 12282175635) (lf 4362592315) (lf 1843297) (lf 3211591)) (node (lf 30239724199943) (lf 120410416455883) (lf 15906726059) (lf 3375481)) (node (lf 11142112669538808283150) (lf 133605092925651) (lf 134156727894194) (lf 117659421818926)) (node (lf 12282388647) (lf 136904298930377) (lf 8658067521) (lf 126458870415456)))) (node (node (node (lf 1368199) (lf 136902151184567) (lf 120960977551514) (lf 3178785)) (node (lf 50031738724379) (lf 178126521466952) (lf 16242229475) (lf 3473755)) (node (lf 15637749927) (lf 15906480331) (lf 139104396091597) (lf 1523770)) (node (lf 1080961229026328744) (lf 14832836821) (lf 139104664330421) (lf 113262180548666))) (node (node (lf 13624500363) (lf 33539064422427) (lf 68725718491165) (lf 3162419)) (node (lf 8043618171440365453450) (lf 127007083520135) (lf 1044962122311188646) (lf 3359079)) (node (lf 102815948431499) (lf 13893197967) (lf 62129722695729) (lf 113259898847256)) (node (lf 133603213631667) (lf 1777753) (lf 136905574121688) (lf 131954281152576))) (node (node (lf 1220755) (lf 68723839311931) (lf 9298167940976811344076) (lf 3375425)) (node (lf 53330676293657) (lf 15638077641) (lf 136905372803241) (lf 3441009)) (node (lf 11879686285) (lf 1080978823360118984) (lf 64329148555315) (lf 119857237147676)) (node (lf 16443187381) (lf 123709622509781) (lf 16980541676) (lf 128657222615126))) (node (node (lf 14429659271) (lf 4228341807) (lf 106390194929471084095537232) (lf 3359055)) (node (lf 10847144907794660253702) (lf 120410416439435) (lf 15772246187) (lf 3187075)) (node (lf 11745452175) (lf 120410953375891) (lf 2007157) (lf 128654538260526)) (node (lf 66524279136309) (lf 8265118743802991411352) (lf 8657969249) (lf 136354475212896)))) (node (node (node (lf 2885804043) (lf 136902151184565) (lf 53332555817045) (lf 3227941)) (node (lf 10537361547) (lf 14228750536) (lf 57731273482279) (lf 3318163)) (node (lf 1400875) (lf 15906611405) (lf 1974507) (lf 1785946)) (node (lf 63225878454323) (lf 14832803989) (lf 1135043461982617780) (lf 126456320278586))) (node (node (lf 43433863536651) (lf 11584834534455803985946) (lf 139103322218715) (lf 3424567)) (node (lf 85837127663781805736280076) (lf 1035945575462789254) (lf 62129454243881) (lf 3309929)) (node (lf 129205167022219) (lf 62127843434573) (lf 13577380161132188991536) (lf 126454038577176)) (node (lf 1089971177462849682) (lf 53332287348809) (lf 136904768684216) (lf 117661569302606))) (node (node (lf 1728659) (lf 68723570860077) (lf 9298154428528259072156) (lf 3506497)) (node (lf 1417385) (lf 58829174317131) (lf 1925227) (lf 3359091)) (node (lf 1433647) (lf 63228026200147) (lf 1666395641519816754) (lf 131951865233436)) (node (lf 31339772796967) (lf 136904298930391) (lf 139104597410012) (lf 138552827412566))) (node (node (lf 14429905043) (lf 35738222010401) (lf 123709890961617) (lf 3211601)) (node (lf 100617059360903) (lf 1053955576194228362) (lf 62129722712141) (lf 3416479)) (node (lf 62125695688749) (lf 1089988771796639890) (lf 68727597867093) (lf 102266795671606)) (node (lf 66524279136297) (lf 50033349713947) (lf 3187075) (lf 133056342933606))))) (node (node (node (node (node (lf 1204363) (lf 138554169589866) (lf 1204363) (lf 1204363)) (lf 66524816023593) (lf 121510733439179) (lf 3449251)) (node (lf 963870386017157254) (lf 96718788228421268019740704) (lf 1859683) (lf 3473751)) (node (lf 3288670247) (lf 7315497035) (lf 13429734148749316948012) (lf 3473791)) (node (lf 62126769446953) (lf 7852433491) (lf 139104933028083) (lf 123157516910646))) (node (node (lf 10403029131) (lf 136901614182553) (lf 68725718605901) (lf 3326247)) (node (lf 102814874558603) (lf 56630687948871) (lf 1612345848116068390) (lf 3490145)) (node (lf 58827831894059) (lf 12322848423588720623686) (lf 1925327) (lf 1982578)) (node (lf 63225878437907) (lf 1540282755513507922) (lf 66527500640313) (lf 138550948364346))) (node (node (lf 11745222791) (lf 12550815898) (lf 139103322218709) (lf 3326265)) (node (lf 990878240020267148) (lf 5973352521) (lf 13282160193960348811304) (lf 3178861)) (node (lf 7315234859) (lf 62128917192777) (lf 16175177905) (lf 138548666662936)) (node (lf 4094107701) (lf 66526426882073) (lf 68727329235005) (lf 131955220676686))) (node (node (lf 99516339626131) (lf 68723839311901) (lf 6376087639) (lf 3227973)) (node (lf 30239724216359) (lf 12175256455500821782538) (lf 1630362445917274154) (lf 3309941)) (node (lf 11142112670088899674150) (lf 63228026183699) (lf 134706483585203) (lf 102266258800686)) (node (lf 101717107957927) (lf 136904298930389) (lf 8658067577) (lf 133055537627226)))) (node (node (node (node (lf 4764852231) (lf 136355683172466) (lf 4764852231) (lf 4764852231)) (lf 136901614297269) (lf 120960977617098) (lf 3383707)) (node (lf 1269787) (lf 1581232) (lf 194621209395299) (lf 3359067)) (node (lf 7046832169) (lf 7315628109) (lf 139104127639757) (lf 1277980)) (node (lf 132504104607919) (lf 14564368595) (lf 139104664576181) (lf 136351656640566))) (node (node (lf 13624270987) (lf 1531963) (lf 68725987057741) (lf 3457327)) (node (lf 14698111115) (lf 12027736546106405347334) (lf 15638257863) (lf 3260771)) (node (lf 10994736881380184383498) (lf 14027448523) (lf 1695919) (lf 100065759117336)) (node (lf 133602945179827) (lf 14564384967) (lf 13872528070709319761976) (lf 123158187999296))) (node (node (lf 1204243) (lf 35738222026805) (lf 139103322218653) (lf 3506491)) (node (lf 35736342732825) (lf 14564270279) (lf 136904835915977) (lf 3285391)) (node (lf 7315365933) (lf 132506252353743) (lf 132506789224625) (lf 105563585773596)) (node (lf 12416622771) (lf 53332287234073) (lf 14020102025498287898684) (lf 119861129461846))) (node (node (lf 1253511) (lf 4362592311) (lf 53332555800657) (lf 3342663)) (node (lf 56628540203047) (lf 129207314784459) (lf 130307900334251) (lf 3408249)) (node (lf 11879702699) (lf 133605361361107) (lf 134156727763122) (lf 119858445107246)) (node (lf 101167352135846) (lf 123709622395033) (lf 8658034801) (lf 128657893703776)))) (node (node (node (lf 1630343) (lf 136901614297257) (lf 990912328639266970) (lf 3244321)) (node (lf 50031738707987) (lf 1679561) (lf 16242262243) (lf 3490139)) (node (lf 12416589993) (lf 14832771277) (lf 139104396091565) (lf 1572928)) (node (lf 1466419) (lf 16443449557) (lf 1135043461982863540) (lf 117660227125306))) (node (node (lf 112160656171146) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3326259)) (node (lf 1286173) (lf 127008023109831) (lf 1908841) (lf 3424615)) (node (lf 129205167038635) (lf 936862535504150670) (lf 62129722499121) (lf 117657945423896)) (node (lf 133602945163411) (lf 53332287348821) (lf 136905574121656) (lf 133053792796736))) (node (node (lf 10403094675) (lf 33539064504349) (lf 8265136760400524181660) (lf 3408193)) (node (lf 1297071879269613592) (lf 15638143177) (lf 136904835670185) (lf 3457393)) (node (lf 15906250925) (lf 1080987069898653896) (lf 64329148424243) (lf 123155772080156)) (node (lf 16443154581) (lf 136903762043093) (lf 16980541660) (lf 131955757547606))) (node (node (lf 14429905049) (lf 4228309039) (lf 106390194929471084095537184) (lf 3440975)) (node (lf 10847144912192706764806) (lf 129206509461643) (lf 1062978719843958954) (lf 3219847)) (node (lf 792729753094504590) (lf 133605092909203) (lf 68727597867123) (lf 133052584837166)) (node (lf 35737953558569) (lf 9150562459341049888920) (lf 8657969217) (lf 138553498501216)))) (node (node (node (lf 5033287691) (lf 136901614280857) (lf 53332555817037) (lf 3260709)) (node (lf 12550643867) (lf 1630279) (lf 57731273252903) (lf 3375457)) (node (lf 32438747504683) (lf 14832738445) (lf 1974503) (lf 1835104)) (node (lf 63225475784723) (lf 16443416725) (lf 2039929) (lf 128655343566906))) (node (node (lf 43433863536647) (lf 11584834533905444192282) (lf 123709890977949) (lf 3473719)) (node (lf 86321998758028) (lf 1646665) (lf 66527500755017) (lf 3342697)) (node (lf 1053937981860438154) (lf 53331750412361) (lf 13577380161132188794928) (lf 128653061865496)) (node (lf 1089973376486105234) (lf 66526963769431) (lf 1121530463204868280) (lf 119860592590926))) (node (node (lf 12013756563) (lf 68723570860061) (lf 9298167940976408625308) (lf 3522881)) (node (lf 1482921) (lf 58829979639883) (lf 59930564976683) (lf 3391859)) (node (lf 26941189349415) (lf 63227623530515) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 11437260579666835947558) (lf 123709622509721) (lf 1056863) (lf 123159932829786))) (node (node (lf 1499271) (lf 35737953509409) (lf 123709823844560) (lf 3162451)) (node (lf 127005875298439) (lf 1053962173263995018) (lf 62129722712109) (lf 3359103)) (node (lf 35737416622121) (lf 1089990970819895442) (lf 68727597867061) (lf 105565330604086)) (node (lf 66524279136281) (lf 12765570287955625001034) (lf 3195139) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205638881830e2d 0x205e1a18465064d 0xeca40cc2d30539 0x20542a0481b853e) (w 0x1ad638086b4903b 0x207e3f684b90fe9 0x1952410c3d10e79 0xf443a048238e02)) (q (w 0x197a412c80b0fe2 0xf44386465f8c1a 0x1ffc41087ec904f 0x20a637986f09043) (w 0x209c394482b8cb2 0x20b61f1829c904f 0x1d92316c7010c59 0x1a8a417c27104de))) (q (q (w 0x11ec378c6f10de6 0x20ce25c85a89063 0x16c41ac0130011 0x183c37f85e4906f) (w 0x1bb241dc6ed1073 0x1c0434f483d8e02 0x1a7c38086fe907f 0x210e23d88418bca)) (q (w 0x1ae2324c7010c91 0x211625486b98c12 0x18e2423c83b1065 0xbcc207483d907a) (w 0x212e01780089093 0x1b42426c3111031 0x1b22427c6ff0e02 0x142430e88518dd6)))) (q (q (q (w 0x1424428866690a7 0x3bc0b34509852a 0x21560c1828690a3 0x179241dc83b0b59) (w 0x94c3ae48578e12 0x216e13a876890b3 0x5a240ec4b91039 0x9b43b3485d824e)) (q (w 0x169c2a0485f84e2 0x1b44143847b10c3 0x22431c6550d3e 0x1bd431a48658372) (w 0x36c0d586190c6b 0x21a60fd81de90cf 0x1672435c2550501 0x9642e5486d83aa))) (q (q (w 0x14f2437c5e70afe 0x6ea438c181098a 0x54c2ea4873839e 0x21de324865490eb) (w 0x1204241838f1099 0x15ba43cc4150826 0x86c071487b8b0e 0x21fe1f7848490fb)) (q (w 0x332440c34f0909 0x10c00448838096 0x9b414247658eca 0x221e35486a6910b) (w 0x1b6433c48898cba 0x222e1f885be8cf3 0x1212446c1930521 0x1aa433d488f86a6))))) (q (q (q (q (w 0x181e303863c8cf7 0x18f637d86fd0cad 0x1a3a053c0a70011 0x224e34f88918e02) (w 0x192a44ac60b0c9d 0x225434b464b8dfa 0x225e2f687f6912b 0x2244cc8910df1)) (q (w 0x227604d889b813a 0xa5444fc6050cd5 0xd3414e48a18c46 0x121422584471147) (w 0x228a453c481114b 0xdd400448a98876 0x1c1638285e49157 0xa74225834b0905))) (q (q (w 0x22b645383ef07d2 0x22be22584470539 0x22c62ec8157051d 0x20b243ec22110f9) (w 0xdcc1d943d987b2 0x22ce304862e905b 0x78a45ac0450011 0x14bc3b448b783e2)) (q (w 0xd2c14e48b98f52 0x22f605780089177 0x1c0431c48bf8156 0x230641585ac8c73) (w 0x190231cc6390ca9 0x1bcc34248c38c16 0x1a0638086808d0b 0x179431786d90e0d)))) (q (q (q (w 0x18c2462c16b0c5f 0x1a1433b46318c1a 0x62c14746778752 0x2326221829c918f) (w 0x1e1c3c183bf0f1d 0x2336340869e9197 0x1fd2467c6fd0df5 0x23463c387af03f6)) (q (w 0x36c32286f70c35 0x182c35384788c8b 0x234e02280cc8c17 0xa5246ac18b01c5) (w 0x88407148d78cc6 0x36c302862291b3 0xa540e4866b0c0b 0x188e17a84148393))) (q (q (w 0x16e246dc0430199 0x63446a48dd8b0e 0xa2c0a8824491bf 0x238e444828491c3) (w 0x22472c1390011 0x1da2473c0ad0152 0x214c06d476984ee 0x23a617a800890a7)) (q (w 0x19d2475c5870ad9 0xd4c45746758e02 0x23be37e869091db 0x23ce20088f18d06) (w 0x23d62f685e70f71 0x203247bc5f30fb5 0x16d247cc7cd069e 0x17dc3dc48fb8b0e)))))) (q (q (q (q (q (w 0x179c3fa48fd8bde 0x17d43fa48ff8bd6 0x17c43dc49018bde 0x17cc3fa49038f5e) (w 0x16e2481c9030bf2 0x644147490583e2 0x242617a840e920f 0x1ff4485c3610fc1)) (q (w 0x9541298762921b 0xa1441186fe921f 0x244613388238bca 0x244e3ce82530eb1) (w 0x24563d683610f6d 0x245e3ad8267100d 0x82a48cc4b9094d 0x12243f746458c8a))) (q (q (w 0x1c2635487089237 0x24043f885f11015 0x182630486d69203 0x1b5e3b683bf0ef1) (w 0x1d5c3fb84290fbd 0xa6414d8356923b 0x1b0638086c086af 0x247e037806b1179)) (q (w 0x8f2490c4630e3d 0x8aa491c25f024e 0x6f2492c0dd01c2 0x249e122824900be) (w 0x1b72370c6f30dc1 0xc4c17e46dd8e02 0x91a380c4130832 0x118438e49298366)))) (q (q (q (w 0x2486490871a9257 0x24b62e6863d0505 0x24be3c280ef0fc1 0x1b7c31dc6fd0c75) (w 0x24ce02488b49263 0x2249ac6ed0b5d 0x24e6040893780f6 0x16449dc0811179)) (q (w 0x24fe0e78246927b 0x16ac2e488cf0ddd 0x33404088e69283 0x251605880cc9287) (w 0x8ea4a3c15101c5 0x17ea4a4c28310ee 0x430c894b8dea 0x484094894d81b6))) (q (q (w 0x1b7e37e86de929f 0x178c4a8c93103c1 0x78441e85ac92a7 0x177c4a9855f0746) (w 0x49c0b643a38bc6 0x20140fd87b292a7 0x17f42fd800092ab 0x17f603c80088bf7)) (q (w 0x233c369495780fe 0x25662bb855e8da7 0x20f60f1883d0b5d 0x256e0fc81fb0e89) (w 0xa0c43bc8770479 0x25762f185df04aa 0x257e3d281270ef1 0x224b0c0b10825))))) (q (q (q (q (w 0x1834328496380b2 0x19462bb85cc8c1b 0xe8a4b2c0ef0951 0x7ec14349678aee) (w 0x25ae25c85ae92d3 0x174a495c92b0e3d 0x94c4a4496d8aea 0x175a4a4c5e30bbe)) (q (w 0x68c4a4496f8aea 0x25c602380089293 0x23224b9c02d0199 0xe5c2cc44418882) (w 0x25d631c81e09193 0x13e44b649778506 0x1024124496d8ab6 0x25ee20d896e92f3))) (q (q (w 0x8ea362c6d90d89 0x49c27346d98346 0x1b0e37e86c292fb 0x146a4bfc1d10379) (w 0x1ac004454d8a9a 0x13a24c1c06f1303 0x183411c49858912 0x262607781de930f)) (q (w 0x19fa4c5c39b0bb1 0x19c233fc6630dea 0x10e445446718dea 0x263624084851153) (w 0x1c924c7c4670e39 0x205439249918306 0x265627d85ce9327 0x1ee24cbc59d0ad9)))) (q (q (q (w 0xf5414e499983fe 0x26761b984189337 0x1ada4cfc4fb0a7d 0x10ec14e46b78de6) (w 0x268612f874e8de7 0xa724d1c3950539 0xa724d2c3d507b6 0xfb414e49a7859a)) (q (w 0x18ee31d86909353 0x1e4a116c0dd0459 0x149424a4691824e 0xe4414e49ab89ee) (w 0x26be155894e935b 0x16d42de81d50b35 0x26ce21c86f29363 0x9324dac3c70b59))) (q (q (w 0x12243d949b7832e 0x25b427149b98f62 0x7c425b85bc92db 0x26f60e782289377) (w 0x16d42dc811b09b1 0x270608c85bc937f 0x14f24e1c6c509cd 0x5c19b49c5893a)) (q (w 0x106445188bf0196 0x22ea4e3c40f0876 0x10e420748bb869a 0x5e414849c7938e) (w 0xd341a589ac9393 0xeb419b84811397 0xcc41d949cd8762 0x22ec19b4331890a))))))) (q (q (q (q (q (q (w 0x273419883af07aa 0x273602280cd0066 0xa3a4e7c4690e39 0x274606f80e1032a) (w 0x173a4e7c9cf0e31 0x273a307c60f0df2 0x198a4e6c937139a 0x198e14a80011296)) (q (w 0x124a4a5c8730519 0x275629689d38a52 0x275e0cc81a11299 0x8aa4ecc3910901) (w 0x8ae147828d022e 0x27444edc3530539 0x33400480430456 0x26c416a829c93bb))) (q (q (w 0x120421e843b13ba 0x20c03983ad090a 0xdcc1b58375117e 0x269c1d94375939a) (w 0x269421d8439090a 0x269e4e683750876 0x120418882d31335 0xdd44d3840f0906)) (q (w 0x121c2b64375939a 0xdd604083749337 0x269e24283170901 0x273614b829b07ee) (w 0x27764c783750e35 0x1324efc0590199 0xc4c19a82fd0a52 0x33402e84190826)))) (q (q (q (w 0x277400280070156 0x278e0da824c93c3 0x36a4f2c46b0e31 0x279438d48a19142) (w 0x12024f3c37513cb 0x174a4f4c48305a6 0x151414e89eb872e 0x24cc4f3454586a2)) (q (w 0x10244e349e193c2 0xe3c45d49e78816 0x120c240832f138e 0x27744f080cd13ce) (w 0x1c621bac37513ca 0x17404349c78a42 0x1eea4eec419133a 0xae24f0c5eb0bf2))) (q (q (w 0x238c23b42b9859e 0x116414d845a91c7 0x116e35486da88b3 0x15aa36dc2ef0829) (w 0xdbc20989e78736 0x27be21e85d693db 0x135e26b83e10b69 0x46e2da811b0b71)) (q (w 0x18e60f08639050d 0x27c603e80850011 0x27ce20c83130825 0x237a4fac1b50ae5) (w 0x15dc41d49f7841a 0x2106420847693f3 0xffc4fdc8ef0e05 0x17ac21089fd8bca))))) (q (q (q (q (w 0x18ec0f049ff88c2 0x9cc1b081a30802 0xb6c17086628c77 0x103c01982fc9403) (w 0x99c1414a038826 0x23041414a058bda 0x2c412348c18be6 0xffc307868e940f)) (q (w 0x1a3e27d84e28c1f 0x28261d488cd08f5 0x282e1b1835b0cc5 0x28361f783e90539) (w 0x276a4d4c3e71351 0x20c42d749db86a2 0x100a418c4b907a2 0x224c23b4a0f8842))) (q (q (w 0x116c35348938802 0x12ec1a3853a88b7 0x284605080cc8d4f 0x1a22509c1970add) (w 0x28560f088c39186 0x38a509c5751425 0xd0c29d4a178446 0x286e09e89e29433)) (q (w 0x11da50ec33f08f5 0x1c243444a1f87a2 0x1c0c2f247098bca 0x288e21988409443) (w 0x1c0a512c4211081 0x179437dc6fb0dfa 0xa52381c5c90dfb 0x1be42e5466b8cd6)))) (q (q (q (w 0x18f631e85ce944f 0x1bfe37f883f08e9 0x173a344c6a90d11 0x219237dc5e50df6) (w 0x1834385483f827a 0x28ae2f2823f1453 0x1c2c321c6610c85 0x7fc330c5e503c2)) (q (w 0x28be12f86fa945b 0x2102518c0170765 0x97c11d4a3381aa 0x28de0f88290946b) (w 0x28e651882bb0765 0xd0c29f4a3b876a 0x28fe1ee89be947b 0x29060f780150205))) (q (q (w 0x290e18e831908fd 0x1792522c393137d 0x12e4251484f909e 0x1a8c34283a6948f) (w 0x292e0e780e29493 0x16d2333c6670529 0x161c2e94a4d899a 0x46608c84d8949f)) (q (w 0x103a528c08f0805 0x1362529c2ef0876 0x15d42e64a55822a 0xbae00f82ea94af) (w 0xea452cc8cd08e9 0x19a6334829494b7 0x167252ec4870ad5 0x297e2b5857303a2)))))) (q (q (q (q (q (w 0x189e14a889f0c4d 0x1602284c14d0a11 0xf7451c489f8dce 0x1bfe37f85e494c3) (w 0x1a5a33fc67f0529 0x2cc20c46978d52 0x28a651485e494c7 0x1d9a532c29b06a9)) (q (w 0xf5451c476784e6 0x28a6514823a94cf 0x29a62c684470ba5 0x1002535c19101c5) (w 0x12124fdc5e513f6 0x91a536c483072a 0x22bc2e94a6f813e 0x29c615383268ba7))) (q (q (w 0x22539c2a7102d 0xadc1d94a7580b6 0x29de0fc8286856f 0x264a53cc2150b71) (w 0x17bc419499384f2 0x283e2308a0e9067 0x21aa438c5ef10e1 0x9bc434486b84da)) (q (w 0x28262318a0890d3 0x238a2a2c47d0a89 0x118451248e38bf2 0x296e2318a5a944b) (w 0x2442449c4611125 0x17c441849118bda 0x218e2f988629063 0x2300c6010001)))) (q (q (q (w 0x17fc00046038c06 0x17fe30c80da8003 0x36a30cc61b01b5 0x187c06d461b8c3a) (w 0x36e31080da8c3b 0x179214ac6650529 0x1c1c2f2461f8e16 0x184e35486128bcb)) (q (w 0x1892310c6f50d59 0x1bd431446258dea 0x637b80008c53 0xa5230cc6f70c31) (w 0x1bac30d42958dee 0x199637586668c37 0x1872333c6cf0d5d 0x1a74300461d8d9e))) (q (q (w 0x19a634e86688c03 0x191a31bc6530c6d 0x194c30146478ca6 0x153618c854c8c07) (w 0x248a329c5ed10d5 0x17bc40e469d84ea 0x15161a985448d53 0x18ea356c5eb1449)) (q (w 0xee4334463b88ce 0xc4c23f43b98786 0x1aa619c86a88d5f 0x29c2367c58b01c5) (w 0x25451a46eb85be 0x1bde0f488728deb 0x2282383c2530505 0x21a385c4bf0982))))) (q (q (q (q (w 0xc409f481d8026 0x248e030824690d7 0x14fa512c8390ca9 0x64c0714a35909e) (w 0x29ee04f80c294e3 0x15ca4f3c39113cd 0x181253ec56d0726 0x2b40044a7f84ca)) (q (w 0x173c44c84029503 0x226612f8429012a 0x198a541c5891499 0x302542c2a90542) (w 0x2a1e04e80cd004a 0x2972544c8ef1441 0x1741bd4a5d86b2 0x2a36031837a9517))) (q (q (w 0xa1a301c6030d65 0x20ac2d74a8f944a 0xd642b7482b850e 0x2d2549c1971523) (w 0x48c45040b5800a 0x266e0cb899a952b 0x28d237dc4fb0df5 0xd642094a3589f6)) (q (w 0x2a660da8246952f 0xa3a54dc311081d 0xd9c5004a9d82f2 0x28060f8828c86cf) (w 0x183e27d82df0c1d 0xa0a50bc21d142d 0x155c2004a9f944a 0xa32550c5cd0dea)))) (q (q (q (w 0x1e4499487d90fa 0x2a962ba855a9547 0x1b2a35ec6690d79 0x131a365c5070cd2) (w 0x1a1a263c6190d76 0x12241d284e30d8a 0x1aee1b082df054e 0x62630c86330311)) (q (w 0x186628285031141 0x168c14881790a81 0x1b4437685af03e2 0x14ea319c6ed0b52) (w 0x13ec29d4aa7909e 0x2aae2c885d69553 0x2a8621480951541 0x2ab60478197048d))) (q (q (w 0x1a2557c6e10d25 0x15e06480c500ae 0x27f21b4c67f06d1 0xd0c37f467f85be) (w 0x1144229829c93fb 0x236646c82909563 0x27aa559c6050d99 0x35414149eb872a)) (q (w 0x150408685aa956b 0x13ec2e44ab7898a 0xa7c1ac83b29573 0x1741bf4abb87fe) (w 0x1b242834abd8766 0xaa615483a88a0f 0x2afe2d781cb0b05 0x2b062c6836d0ad5)))))))) (q (q (q (q (q (q (q (w 0x15b255fcabf0b51 0xc5417e4ac38b1e 0x1740044ac5805e 0x199434d8436958f) (w 0x1a6e45880e2886f 0xbae19582eb064d 0x14ec2a0830f0a11 0xc1427145098972)) (q (w 0x181435f4ac9861e 0x2b3615983b29597 0x2ae2567c88908ed 0xbe420a4ad18aee) (w 0x2926524847695a7 0xdf256ac655050d 0x294c56bc41500c2 0x2b6614d843b05de))) (q (q (w 0x194a56dc9db0905 0x221256ec187040e 0xe9256fc255144a 0x18c4914ae1854e) (w 0x81c0c382809247 0x17342bf857d0c32 0x4dc1244ae38b9e 0x2b9e281853a95cb)) (q (w 0xf54240433d867a 0xb3455e4ae995b6 0xacc55e4aeb8532 0xd642af4aed8532) (w 0x2bc617e841495df 0x280c1be800700c2 0x2bd60da81ee95e7 0x2257bc96f1075)))) (q (q (q (w 0xd641d54af98102 0x15d42db4afb8826 0x186c315812c95fb 0x19c446b412d8286) (w 0x182c42b414385d6 0x182e35e84c885d7 0x25b2315c03b0199 0x104c20a835905b2)) (q (w 0x25b61da85b88ce3 0x2bfe1f083d70539 0x2c0621583b708e9 0x2c0e1f983eb0539) (w 0x2062582c2250521 0x103a40cc395062e 0x8942de4ad795ae 0x2c2612a8282960f))) (q (q (w 0x2212052c0a50825 0x7ac0804b0b84aa 0x40625a80150226 0x44e2c9820f0b6d) (w 0x1762586c5110bb1 0xb544d84b0f8a1e 0x14dc2e749b18532 0x1c14370855a9623)) (q (w 0x2c5649480089627 0x16f258bc4b7094d 0x2c6e2688b19842e 0x13da58ec59301c5) (w 0xd741b34b1f85b2 0x6ce0d9800886bb 0x2b821b3c1ad01c5 0x1c263848ae186c2))))) (q (q (q (q (w 0x103a590c11b01c5 0x293a18ac31d062a 0xc5457f4b238886 0xd0c554431586e6) (w 0x162c0d8856e9553 0x2bfc18a8b22964b 0x296e1a18a5a862b 0x1752591c5870ba9)) (q (w 0x2a342b64b278a2e 0x97c5504a8d8ad6 0x21241c78ad69543 0x2ca61768ad69093) (w 0x2cae14c8591137d 0x133626a84cd0205 0x1752596c5910539 0xf041d34b2f8a22))) (q (q (w 0x2aae555829c9663 0x1744599c2d50b69 0x16ee0f885ba8ba3 0x2c3c14e4b358aea) (w 0x1bc63788476966f 0xa54008866d0559 0xa6422b42ad894a 0x6140c386048cdb)) (q (w 0x130407584a49673 0x2cf60e088669677 0x227a59fc2150519 0xc4c4d1489f8cd2) (w 0x215c34b84029683 0x7341c4889e9687 0x2d1e2c4856a968b 0x2d142e44b4986da)))) (q (q (q (w 0xe0c1b44b458b9e 0x2d3601980cc9697 0x16e24d6c3131359 0x19a43734b2d965a) (w 0x2d4622d847a969f 0x13a21b8c3710825 0xde40524b538256 0x1b8e34486e2814b)) (q (w 0x146a5aac5150bb1 0x14e41434b578536 0x20a432a847b0b5e 0x215c3828839110e) (w 0x2d6622d85408a73 0xe925adc361074d 0x15dc4604b5d86c2 0x2d7e43282469183))) (q (q (w 0x2cda44ac8950479 0x65c0f74b37915e 0x2d8e1cd829c96c3 0x120c5b2c3ed115d) (w 0x163c2eb4b67890a 0x2dae2c785d496d3 0x26a25b6c60d0479 0x88c2de4b6f8696)) (q (w 0x2dce0ab85d496e3 0x6525bac3970b35 0x6a25bbc0df01c2 0x156c2ae835f03b6) (w 0x17fc35986350916 0x18620d4c6190c0a 0x6a20edc57f0afa 0x9a412f84c50986)))))) (q (q (q (q (q (w 0x16b42d4883304d6 0x15dc2e68ad10b92 0x233c34f86dd0bc2 0x6a635188290d42) (w 0x6522e4c0950801 0x23442d5463582aa 0x17fc314812e96f3 0x2df609c824896f7)) (q (w 0x52c186838b0391 0x2ee05e80bb021a 0x1e3a05ec11d02d1 0x1cc397414b8412) (w 0x11b43c788cb07a2 0xc3651286528393 0x173a1c5c2670f21 0xf244504b7f84be))) (q (q (w 0x80c13182829703 0xa0c0e585cc9707 0x5fc2ff4b8584c6 0x112414e4b8782f6) (w 0x8041414b89889a 0x5fc06d4b8b849e 0x2c420c4b8d82f6 0x2e4622385d8971f)) (q (w 0x1134225838b0e95 0xe5c1c7856a8717 0x2e561c7837a9727 0x23ce5ae836111e5) (w 0x1bca424c2f31091 0x18420746f3872a 0x27c0664b5d882a 0x2e661c78a8a972f)))) (q (q (q (w 0x2afa5cdc1b10489 0x8841484abf969e 0x2e7e10d828c973b 0x20aa5d0c1b9048d) (w 0x1762415c1830972 0x29743474ba382ae 0x92402f824494bb 0x1a7604a869c974b)) (q (w 0x7e446883e50e75 0x2ea62208412974f 0x19ca5d5c6b70949 0x24c40f146738c36) (w 0x16f42ba81f10ab6 0x1a3c3fb49318b6a 0x21de43b8884975b 0x178c2ef81f912ed))) (q (q (w 0x9325d7c25312ef 0x65c4bb4bb183da 0x18e60fc863892ef 0x15cc2b581d10375) (w 0x2ed60a980e29767 0x3325dbc5010b95 0xdcc2b9493b9276 0x15ac0e885729773)) (q (w 0x6ec2b94bbb86e6 0x18e25dec3731776 0x123a31cc5e30bbe 0x35439c46038c06) (w 0x2e9e5d38786977f 0x13a25e0c81f0fe1 0x2bc0664bc3890e 0x2f1e22280c4978b))))) (q (q (q (q (w 0x24ca5e4c2b30539 0x119438c892100f6 0x248403d893b0e3e 0x3a44a649219256) (w 0xc7422b492b81e2 0x156a49dc5d70baa 0x68c2af4bcb8912 0x18a631485fe979b)) (q (w 0x59a5e7c6df0abd 0x68c0ef4bd18c62 0x4308804097a7 0x1060c18a768003) (w 0x1c52308c5770b55 0xdf420c4a77921e 0x284222841497ab 0x18b405e824c97af))) (q (q (w 0x10431c8655032e 0x2f60c185e30bbe 0x298c1be83910829 0xc00380868c5b) (w 0x259e0d189668c73 0x59c11c80e516c1 0x29d25b0c6310c1a 0xdf25ecc1ef00fe)) (q (w 0x3bc3f64bdb8722 0x2f7e037800897bb 0x9cc0cc82590471 0x121422488ba97c3) (w 0x14642ec4be38902 0x2f9e5b7848297cb 0x2eba5f4c9210902 0x12243f14baf8346)))) (q (q (q (w 0xb3e16782bc97d7 0x17525f6c4890ab9 0x25e42eb4bef8a1e 0x16dc43985d509da) (w 0xa7457f82d7151a 0x15b42b5806317de 0x38a276cb930b0e 0x46c0e78979965e)) (q (w 0x161c2b684ed0b72 0x2fbe153832a89db 0xfd2317c62f02d9 0x2e6403784150876) (w 0x2e4c16b829d0102 0x1da43bf4bf18ad6 0x13d45f84769905e 0x37c0dd8241107e))) (q (q (w 0x15ac03182d709b2 0x2f743c342418ada 0x20fe13b8712905f 0x136406f82490375) (w 0x15ac16b856d00c6 0x2fc6133875697bb 0x2e4c5f9c3ad1519 0x6ec5ee80b10ad6)) (q (w 0x13642b6806301be 0x9062b582d70482 0x2c437986db1351 0x24841f683dd151a) (w 0x10ec20a46db9726 0x21cc4d480b105de 0x15b403182410b6e 0x4dc27b4bdd8ad6))))))) (q (q (q (q (q (q (w 0xfd411380e30a26 0xa740e7829705de 0xcb2113c06310e6 0xe9434386790c56) (w 0xca2289c3b5054e 0x77c31f86790c56 0x1f4413b80ef0686 0x144c3c1876d0fae)) (q (w 0x2854598451383e2 0x1e2439e863f84ee 0x28563e987ed0ee6 0x3bc0ef88c31661) (w 0x1e043de873504ee 0x285428987c10ed6 0xb6420682f30a52 0x144e0f88359032e))) (q (q (w 0x1f0439a863f0ed5 0x1e043de85270a52 0x230e4c487108c7f 0x230c4c4c2770e21) (w 0x2c04217814297eb 0x1e442fa834314b6 0x1a7c5fa878d0f0e 0x1a1c34086430cf2)) (q (w 0xed415383a50d16 0x1a2e05884148d0f 0x190444384750836 0x1f445fa85e90686) (w 0x1a1c3c187dd0fae 0x14a42938a150c7e 0x89c15f83f30a26 0x13741fd837317ba)))) (q (q (q (w 0xed41ac819709da 0x21cc36d81f11726 0x15ac03182410b6e 0x2e4c2b58bf30ada) (w 0x9062198476844f 0x89e28e8525044d 0x14ea289c5f71019 0x2b457c463f8bd2)) (q (w 0x21cc09b88730492 0x46c2dc81cf01c6 0x89c2b6856b00c6 0x1a1e2fa8a188c83) (w 0x2a3436dc0b10491 0x14944df82990c82 0x73c07181370a3a 0x89c2dc811b10e6))) (q (q (w 0x89e2b6856b00c6 0x954320c9870c3d 0x2856058824c930f 0x25c23b3c2770ecd) (w 0x86c46a49718086 0x1c4210dc28f0442 0x84c10d883f907e 0x235647282488437)) (q (w 0x166250cc0ad0491 0x123a52dc5d50736 0x86c38b4b018c42 0x15b453e886c8437) (w 0x1bc637885ac90db 0x2c3242dc85b0f25 0xdea52dc51114b6 0x262c2cc4bdd8722))))) (q (q (q (q (w 0x2fce13687149317 0x1c4a5fac2710e21 0xc8401c4bf784de 0x1ac3b280cc8643) (w 0x9bc138807100de 0x73c12247658436 0x165e4c5859697f3 0x262e21084230ec5)) (q (w 0x1c525fdc0ad0e29 0x2fec0048bfd8152 0x2ffe473879a97f7 0x2fca5fec26d17f9) (w 0x86c0378bfd1502 0x4c4388421b8eca 0x2fce10680e28ecb 0x2ff63b083d10e59))) (q (q (w 0x30063f483d10e71 0x216a601c2750e21 0x9cc389485b90be 0x217e041871504e7) (w 0x30163cd84230e99 0x301e30286b30919 0x322604c2df064d 0x302e22684830636)) (q (w 0x1ec4b8894310bd 0x2fde5fb871690bf 0x30363d9826f0f15 0x250e03d89711285) (w 0x1c5a607cbf50e2d 0x1b742af4c1184e2 0x304e1088bf28dbb 0x262c3aa84330fd5)))) (q (q (q (w 0x305638588009317 0x305e39585770e4d 0x33460cc02d0491 0x147c2494c1b815a) (w 0x269c22e4c1d8a3a 0x20c41f4c1f8902 0x308e5c98a5e9843 0x90a42fc85f1841)) (q (w 0x20dc1234c21839e 0x45c4a34837819a 0x309e2448788984b 0x20da614c2a70f11) (w 0xc7428d48379836 0x175c2ea813b1857 0x30b60ea8bf90277 0x20fa617c8e70199))) (q (q (w 0xc7c01c4c3192e2 0x33201cc0bf0186 0x30e41f809f12e2 0x1e22618cc310199) (w 0x1d3a619c7b104de 0x121261ac74b04de 0x19dc3754c37876a 0x120424183b50672)) (q (w 0x178c20d84230f5e 0x30dc3d74677854e 0xc9c40b83a90672 0x1a5434986790d0a) (w 0xb7c15386770806 0x14b445c87b51866 0x1eb40ae85e30a46 0x9bc4a187ab0162)))))) (q (q (q (q (q (w 0x19de41f808f0e26 0x30d433b85291819 0x30e61880c3107e 0x5dc46f8bf90519) (w 0x5bc1474677808e 0x19e62ba8a9082df 0x20fc00a816f0ced 0x30c405680090186)) (q (w 0x30c05480cc8187 0x19de137871682df 0x237e003805d0e01 0x2a4614b829908b9) (w 0x27a248ec98b1239 0x5d40b74c0d9522 0x16c126416f907e 0x30e06180a902de))) (q (q (w 0x175a0b7c2230521 0x12020bac5d51856 0x30b4146424d876a 0x16e416b8a54907f) (w 0x29542de4c2b8b6e 0x30ac2cd83970532 0x295619c84848b37 0x14f2616c34308f1)) (q (w 0x30ce0c18c318972 0x136a61ac4d30aa1 0x11fa26dc5510a3e 0xb7c2014c3993b6) (w 0x2af400282ba9877 0x13ec55342bb86fe 0x49c2724aa78bd2 0x30fe267829c987b)))) (q (q (q (w 0x23fc3fb85f11025 0x278444b87ae91ff 0x17e40fc8a8e912f 0x21142f249e181aa) (w 0x2545a148458912 0x1b5c3b84b4384ea 0x1e941e387308daf 0x1e3c1e3872e8ee3)) (q (w 0x310e46380e29883 0x5da622c223043a 0x22623c29103d6 0x4cc6234c4980fe) (w 0x311e106828c8267 0x4ca625c2150b79 0x4ce02180e30316 0x31361df83c70e75))) (q (q (w 0x31343a283c10fe9 0x1f441e88736989b 0x120416a8b62989f 0x2d8e2de8485134e) (w 0x9b438b4c518b72 0x299614c8a6498a7 0x31366268c4f0fb5 0x1ef2627c2df100d)) (q (w 0x28e262ac7350782 0x1cfa62bc3b305a2 0xba262cc7ef0782 0x16c0df42e98ce6) (w 0x28344474c5b83de 0x1b8c2b04c5d852e 0x3132371c36116b6 0x29d262fc3b50b7a))))) (q (q (q (q (w 0x318612382490272 0x318e20d84131239 0x1e02305c2a10c15 0x21e2632c78d0686) (w 0xf5445d4c67887e 0x26942424c698906 0x31b64ed819498d7 0x1bca5e3c0a1178d)) (q (w 0xa6c1fa4c6f87b6 0x55c2a64c71852e 0xdd61ba89208a9b 0x2c2a5ccc3ad1731) (w 0x17a44cf4b0b8bda 0x19462f38650933f 0x2d6a4cac5e91329 0x11a43754b5b88ce))) (q (q (w 0x2bae1698aea8dd7 0x2e0a570c46915c1 0x9b45c54b838bce 0x2e9e13c8ba69717) (w 0x296a616c5f51859 0x17bc6194a5b81c2 0x2ad62fc8ab49867 0x1c22554c5f51551)) (q (w 0x9bc020470988d2 0x2ebe0678bae8083 0x237a41fc0e1107d 0xa9c30548df8156) (w 0x211e2f788468c17 0xaa24fcc5e713f1 0x17d44fe42a988d6 0x2ade2f78ab693fb)))) (q (q (q (w 0x2e12496c5ed1259 0x9b456f4b858bda 0x9b6136898695bf 0x20aa4c3c26f13c1) (w 0x17e4519482b84e2 0x18ce2f7863293c3 0x1a9a519c27516c1 0x17a419e46a78bea)) (q (w 0x2cc62318b30867b 0x2b425b0c4651859 0x17dc0204ad18bde 0x27f623289fc8083) (w 0x23ca33fc4690cfd 0x17b456f48f388ce 0x9b62f6826c95bf 0x20aa35dc46b0d75))) (q (q (w 0x17bc284482b8bee 0x30b612988228a13 0x31ce019840b05fd 0x24b24cbca7d132d) (w 0x26c01c4c7584ce 0x104a01cc00700ce 0x53c45040678836 0x31e624484a498ef)) (q (w 0x1c4205ac0030169 0x8341454c7b8a46 0x226616f889898fb 0xbea63fc2a7094d) (w 0x140814c818622 0xc40bb41bf837e 0x9ca641c043019a 0x320e6418c8592ae))))))))) (q (q (q (q (q (q (q (q (w 0x321e40084b91025 0x314a644c09d0199 0x9cc64181eb0522 0x120c4d1848483d7) (w 0x108c38e49a3939a 0x322e25c87209907 0x7ae13a81eb0e21 0x282a13acacb0991)) (q (w 0x3f400442a5854a 0x14bc38c40fd97b2 0x9cc62381328993 0x300c6428c53031a) (w 0x97c328413383d6 0x1ff425c880e83d7 0x1fe425c880484e7 0x314e0218bc49807))) (q (q (w 0x32163ef8b5b0fa1 0x13a2646c2df0809 0x2aec1934c8f85be 0x2aee0998714864f) (w 0x91a648c059048d 0x145c2ec4c9390d6 0x145c2cb8b26992b 0x325e22689a4964f)) (q (w 0x91264cc26b01b5 0x202264dc17703ce 0x1e0a64ec80d0aee 0x12e42d54c419882) (w 0x32861b9856a993f 0x298a651c3731461 0x295c2dc4a6385f2 0x1b4e369899e994b)))) (q (q (q (w 0x90a653c1b50489 0x54460940a38146 0x2bd600a8af48487 0x1752654cb390cd5) (w 0xf1c5ad45978b2e 0x165c5ab85989957 0xb4c2de4b5782ea 0x55c2cb4cad85aa)) (q (w 0xd640334b5796ae 0x179c37e865080cf 0x100433c85cc995f 0x20e434b86f90cf3) (w 0x2dd42de4cb190ae 0xf1c41e4b758b6e 0x68c0f0483d83fe 0x32d611485b89967))) (q (q (w 0x32de3e180ef0f01 0x1c4c65cc0ef0e41 0x17542a585b69977 0x6444468b1d0516) (w 0x161c2db454b8516 0x32f60938722963b 0x1f7a35ec6bd0995 0x5ba65fc7c105be)) (q (w 0x285c2a54cc18326 0x49c3c5454b920e 0x17c41754cc38efa 0x331e068870c998b) (w 0x2f4a664c5f11085 0x17c423a4bd38266 0x2f4430f4ccb87a2 0x1e3c07787fe97a3))))) (q (q (q (q (w 0xb4416b882c999b 0xb34169882c85a3 0x2417a8c56999f 0x20b42b784ad00b6) (w 0x2d041cd89e71946 0x27cc4ce82d1053a 0x1792668c3730826 0x28a2669c1330bd2)) (q (w 0x15d44cd4a298266 0x1adc2d58869094a 0x2b0a434c8290c0e 0x4dc653499b8362) (w 0x335e0c1828499ab 0x7ba66cc1a103c9 0x13445b84cdb842a 0x2f361b08bcc99bb))) (q (q (w 0x6ac2c086370dd1 0xfc462841ab838a 0x25b62ba896c8c6f 0xca415382df0ff1) (w 0x20543da432b8656 0x3bc3fc4c519322 0x337e0b5885d0f16 0x338640386530f65)) (q (w 0x144e32985130501 0x18f632985ed0c79 0x338e2fb85f31015 0x2a3a672c4fb1879) (w 0x25d40204a8f83f6 0x384116497583f2 0x225644a8402845b 0x2ad2673c42b0cd1)))) (q (q (q (w 0x98c53f4ab58412 0x29fe1a28ae684c7 0x4ba573cb390dd1 0x2c44175412f803a) (w 0x10bc215866a9623 0x72c57385808857 0x59c097816a99d3 0x28761e68a1c825f)) (q (w 0x316a673c42f19cd 0x15fc6034ceb8aa6 0x44413a4ced8aee 0x5a400680f699df) (w 0x7d430240f782ce 0x33ce2828cf183fa 0x33d629e85a30b95 0x3da67bc09f106d))) (q (q (w 0x129267cc5ff0c4a 0x15ca67dc4b901de 0x139267ec1b700ba 0xfc42dc4cff8d8a) (w 0x141e30d85069a03 0x340e27d8cff19a5 0xdea5b6cb6d0c3d 0x100a682c57314fa)) (q (w 0x19e226fc5cf09be 0x36a33cc8cf11de 0x10ec5944d0799ce 0x8742dc4b298536) (w 0xd2c5064d098b16 0x343602380869a17 0x20e2687c155017d 0xfcc5584d118266)))))) (q (q (q (q (q (w 0x344e18c8a0c87e7 0x161268ac4230b91 0x15d45774585870e 0x2b6c1f3848095df) (w 0x2484626883a9a2f 0x1b6609986d89a33 0xbaa68dc5870bad 0x132a68ec1330846)) (q (w 0x347e25284a9058a 0x3402690c1830ca5 0x39c0ef4b6396c6 0x10ec4d44d0183fa) (w 0x3b407389d69a47 0x11d2692c11f024a 0x8741464d27879a 0x1902695c0e31a53))) (q (q (w 0x223a320c133024e 0x26a42424d2d9352 0x121422689a89a5f 0x4c0264d318906) (w 0x15742c285609a67 0x1884374848b0b0b 0x13b269ac5ff0c0a 0x13fc61e44918922)) (q (w 0x34e608f81669a6f 0x175a69dc0630375 0x344c2ec4d3d8b1a 0x344e21e84830902) (w 0x120269fc8af0901 0x125c25a4d418b66 0x49c67c4d438a4a 0x351e6738b8c9a8b)))) (q (q (q (w 0xf4e14a868d07a5 0x2cf2346c1270471 0x4cc11e823900a2 0x35262448d02967b) (w 0x15826a5c1d50ba9 0xf342844d4d8912 0x1b603680089a9f 0x237458e82d70231)) (q (w 0x346c16b8ab08233 0x16e26a8c8dd163a 0x44c2c984d905ae 0x6be0d78ac29aa7) (w 0x16ac2d783890b05 0x2ace559850a9587 0xcda6aac3070a15 0x1ba42c24d5785b2))) (q (q (w 0x288436184e89ab3 0x1afc68f4d5b8912 0x60c56f4d5d8c0a 0x25f616f897c9abf) (w 0x348e2418d230909 0x1fa26b0c36112b1 0x1c726b1c8130842 0xa7c19b4d658d5a)) (q (w 0x35a6210871c9acf 0x35ae1de83b71141 0x25926b6c2670ea1 0x15a41134d6f854e) (w 0x99c38745698ace 0x35ce1df87289ae3 0x10cc3954d7588ee 0x35e66ba8d778e1e))))) (q (q (q (q (w 0x35ee38c83430e49 0x1c426bec1b10e4d 0x17a43f848e591ca 0xe5416b83f49aff) (w 0x1c3216bc5b90b6e 0x360638983f583f2 0x52e4ad814b0e5d 0x26664ad89990e65)) (q (w 0x208a6c1c3c10e19 0x161c5464d858306 0x2c862c38b209b0f 0x1c5a427c84f0a81) (w 0xa726c4c71f0bf2 0x23126c5cab116aa 0x7ec39448c581de 0x324e64982449b1b))) (q (q (w 0x35d66ba84230e1d 0x1ca46c7c1fb0e25 0x28f26c9c2831b23 0x2b843b94a3d8306) (w 0x1dae3b7876b0eee 0x116e51e845b16c1 0x2d661a18b5916c1 0x20326b4cd690e55)) (q (w 0x21526cac75d04ce 0x19aa444cb611112 0x16f2216c431085a 0x954395443183e2) (w 0x36666b484769b2f 0x1c3a6cdc1971451 0x2543a84d9d84a6 0xc0c2014d9f8f7e)))) (q (q (q (w 0x107c51082eb11de 0x368e57a80089b43 0x369614188551b29 0x10aa6d3c367048d) (w 0x99c4094da984c6 0x257c4024dab8ec2 0x36b62888b2292bf 0x2a3a44fc2c9113d)) (q (w 0x36126d7c5f30306 0x68c5144d858bee 0x36ce0cb86609b63 0x349a6dac0d30e1d) (w 0x162c2dc4d27867e 0x3bc63f421f843e 0x7ec1df85ae98ff 0xa9c2544db78bf2))) (q (q (w 0x36e60d882468953 0x36ee3e284fb0f8d 0x323a6dec4450bb1 0x34c3a84dbf824e) (w 0x68c1b085609b83 0x17e40698c2c9b87 0x371e6a887269b8b 0x21ca6e4cb1d0e4d)) (q (w 0x372e2b5856d00c6 0x373604b80990c01 0x16da20bc359082d 0xa941d445658aca) (w 0x108c3a742a5874e 0x37460778c789b9f 0x31fa6e9ca6b051d 0x49c4024dd58972))))))) (q (q (q (q (q (q (w 0x32f438a4dd78f4a 0x376e07081749bb3 0x204c3b0869d0fd1 0x1c3a34ec7a5100a) (w 0x20326eec72b1446 0x200a6efc5f50bd6 0x23626f0c7a1024e 0xb5c2eb48d994e2)) (q (w 0x3543da4a718b26 0xa9c3fd4de38e82 0x1cd41e887ca9bcb 0x37a61e887a49bcf) (w 0xa32413c82708ed 0x320c3874deb8422 0x331e663870e9907 0x204a6f6c3fb1b31))) (q (q (w 0x1cc26f7c74707a2 0x10cc3b04de99bd2 0x1d4421987cc9be3 0x2034219875c9be7) (w 0x1d1c1e087dc9beb 0x37c66f888129bef 0x20926b2cd650e55 0x11dc23c8de70686)) (q (w 0x8444464df988da 0x37ee1e0873c911b 0x1d426fecdbb0f99 0x1bfa6ffc73501a2) (w 0x11b46268d7b1ad2 0x1d04068875c9c03 0x9226ffcdff13fa 0x6a43f34e03813e)))) (q (q (q (w 0x1fa43aa87eb0fca 0x1f346dd85ce8353 0x3141ce80689c0b 0xb5c68d439d817e) (w 0xe3455f4e078b0e 0x211c1a383091052 0x332442087050972 0x2c9e0708b26957f)) (q (w 0x12ce66d84b30ae5 0x20b22b2c4ab0ac9 0x12d2257cc4b095e 0x12bc2d881ed075e) (w 0xdcc25985651942 0x12ce1a18842895f 0x1ca22b2cd69104d 0x27e440445b187a2))) (q (q (w 0x49c4034c4b901a 0x35244054cdb8f4e 0x203c3ff880512be 0x202a6a4c7a51026) (w 0x305c4194c4b9896 0x1bb439487210e4a 0x20e449a4e099072 0x15ac2578b98926b)) (q (w 0x2c7446e84ab1c0e 0x2dcc0ba44af8b0e 0x381e25c893496e7 0x166428c83931405) (w 0x1e6228cc5d70bb2 0x8446d14c05980a 0x6bc4fa80e300ba 0xc42988cd509e6))))) (q (q (q (q (w 0x6be65381b5048e 0x1c6a66ac1570329 0xe9c38d4da3877e 0x213e25c884e9c17) (w 0x6fe52081bf18b5 0x316e10981191609 0xf9454684411a35 0x316c26784ab07d6)) (q (w 0x84c58e88dd0b0e 0x19c6244867087d7 0x2ff262dc4fb0e05 0x209c706cdef0866) (w 0x20e434f8cc71bba 0x1d041e087d69c1f 0x384e4ca87e49c23 0x234a62ccc590fa9))) (q (q (w 0xf043cb4e15813a 0x2aec7074e178e62 0x38660ae85309c1f 0x386e39683c10ea5) (w 0x3fe00480ff17b1 0x21025ecc577108d 0x941ce4dff9bfe 0x387e04e8e1d819a)) (q (w 0x255c03c8213041a 0x2aec41c4e21851a 0x1d42711c4770d3e 0x38963aa875b12fa) (w 0x84c71082151c1d 0x4cc49a4e0f851a 0x387e70f80089c43 0xc4c6394e2780f2)))) (q (q (q (w 0x31460ae8c5098e7 0x8f211dc1330475 0x4cc11f423d8266 0x8e60998238847f) (w 0x217237ac1330de9 0x11ac5f7485d8266 0x30262348c0897df 0x2c9a230c4611a29)) (q (w 0x16c6484d158a96 0xe607080389923 0x2152714c1ad048d 0x17a453f48558bee) (w 0x28762328a1c94ff 0x349a618c5ef1861 0x111c2eb4d278be2 0x225609988949c57))) (q (q (w 0x2312289c1330a25 0x9dc6d748c584ee 0x28ae0998a2a9b5f 0x25d266fc13319bd) (w 0x119c195497584ee 0x2a3e1378a8e8657 0x2db2444c5f91111 0x4cc5504b6d8266)) (q (w 0x2fee0998bfa9543 0x2102616c1331859 0x118c6bc4e2d8bd6 0xa9623382a488c7) (w 0x32ca571c5f715c5 0x9c442a4cb38266 0x28762f88a1c90ab 0x349a680c2771a01)))))) (q (q (q (q (q (w 0x11a461d446588ca 0x1a36099868c88d3 0x26c261dc58d1c55 0x95431e42d385a6) (w 0x26c62fa8b588c7b 0x1b8a51ec5f71479 0x17cc547446788ce 0x28d62f48a348dc7)) (q (w 0x222222dc5f708b5 0xbc316488984e2 0x2d66609828c951f 0xa6c5784d27920e) (w 0x2bc6380837d0722 0x26d26bcc3610e4d 0x1d0440587d7193a 0x4c60d85fc993b))) (q (q (w 0x35e438d4e2b819a 0x4c54780089af3 0x2a3e05880cd00f2 0x38ac0478d791125) (w 0x36646ee891d0352 0x6a6663846d189a 0x1e41ce8635051d 0x84c1068211013e)) (q (w 0x854693815d0352 0x383c547828d0426 0x329c0a8828e8353 0x383c14681a91826) (w 0x320c42041a98106 0x224e5bb8b568c6b 0xa3a609c0711899 0x224e0d4815d1126)))) (q (q (q (w 0x6a44498a5b16b1 0x2d66315885c9127 0x8346e94d79811e 0x224e69388929b33) (w 0x224a5bbcb7718f9 0x16b43944893967e 0x3776275849298fb 0xa3c60d8151027d)) (q (w 0x37ac34d4e0f994e 0x383c5bb8e230836 0x1a6e0ae81a91126 0x124c03c81e91a09) (w 0x1bfe6bd86fe96ef 0x2f1c20d8b770a56 0xa3c0ca81551162 0xa341088213198e))) (q (q (w 0x304c34d87150266 0x6a44498e0f08da 0x151c147469b82ba 0x241c44680e296ef) (w 0x1a6e623869b111b 0x11d4351882918f9 0x2c34597841b0aea 0x7c4108828f032a)) (q (w 0x304c2938d7b051a 0x11b40d4869b0a3a 0x12bc08c469b82ba 0x8542a5829107d6) (w 0x6a423688930d36 0x85604a875a8353 0x1fba0d4c0830351 0x126c2ad43eb89f6))))) (q (q (q (q (w 0x1a4c41486e10b52 0x12be1b0840111e6 0x1c7a34dc4b70aa1 0x10f423f48938352) (w 0x13940b184a491e7 0x65c11d41638912 0x1b040b18838978f 0x13ec61886d10d6a)) (q (w 0x119e244846682c7 0x58a35ac8b50a61 0x7a412241638972 0x844147819502a2) (w 0xbea609c15d051a 0x31f629389ab1836 0x383e4e683551345 0x1f4c3eb81630fa9))) (q (q (w 0x1b4c5684e238fba 0x1f8c1e384ae8da7 0x15dc36987f90e7e 0x1b544cf879e895f) (w 0x27e42d688290266 0x12bc20d8481076a 0x97c5b644af8aee 0x1e843ae8de10da7)) (q (w 0xccc066808f095e 0x27341aa815d1a92 0x12be60689a30672 0x1e8464e8d110dd9) (w 0x2b4604e8c488dab 0x4c35a4c9d80f2 0x12bc03c8c9d019a 0xa340f88a9d1c46)))) (q (q (q (w 0x5746a4889300e2 0xf1c71044af9826 0x1ad63a387a7190e 0x1b546a484af0fba) (w 0x1c4609828d03e2 0x149c1aa44af82ba 0x1c44e68c0d1346 0x26ac29382fa9347)) (q (w 0x5540a8839d013a 0x1e4147819519aa 0x1c44e684af1346 0x834108815d1126) (w 0x58c3cf44af851a 0x29544cf41638f3a 0x18241da83c70e7e 0x58c0998cd31076))) (q (q (w 0x2a7471186b50aee 0x58e0ae86d51a92 0xbe406680791069 0x33540a889ab0816) (w 0x1dc43cb440b832a 0x27a4205828e8d6b 0x12bc0b185271c1e 0x304c0ae889300e2)) (q (w 0x58e146821103e2 0xf1c09982731269 0x1f6440787a31012 0xa340f881630e86) (w 0x2f520b1cc1300e2 0x383c0268299005e 0x22f403880cd0a56 0x102e0ae807f00f2)))))))) (q (q (q (q (q (q (q (w 0x14ac7078e271819 0x83403f80710816 0x58e4498163051a 0x58a106cd990519) (w 0xe3c20841639a4e 0x24d44fc8c868817 0x120c4268ad68823 0x12041f48ada895f)) (q (w 0x58e59f816287d3 0xea45ad82a70fc1 0x2ed41b382448dab 0x20d62cb8b570a22) (w 0x22cc26284b91a89 0x179449a87ef0af2 0x4cc0a08a5b1a32 0x1fc43cd80e3189a))) (q (q (w 0x175a449c7f50fe6 0x2dca4d1c4811192 0x38c52d84470b32 0x6a40bc88931346) (w 0x844147883503b2 0x7c41098163188e 0x2cfc623888d051a 0x8461218ca682c7)) (q (w 0x139c07b83030c4d 0x4cc27d8127133e 0x131425c84c30afa 0x1b4449a883b190e) (w 0x22cc51086c31072 0xce451a40f78bca 0xed41e384850e8e 0x271467240f781ee)))) (q (q (q (w 0x3dc40987ff09f6 0x20e4368812717a2 0x381a07bca210d86 0x201439f87f9078e) (w 0x13ec61840f781ee 0x1f743ed87d30faa 0x3de41c86d101ee 0x3394438886f180d)) (q (w 0x1b44395824389f6 0x288436188390df2 0x3dc39187290932 0x3de38a872503b2) (w 0x1c6a313cc8b1269 0x1ca43868627078e 0x2aec07b85250e4a 0x5e42a98bf30282))) (q (q (w 0x7c410982110e3e 0x58c6f5828f051a 0x3de6f5820d0352 0x8363ea83c70e7d) (w 0x311c6538947051d 0x8460b18deb0e2a 0x229c1da883b0e51 0x15d40f8815d0a62)) (q (w 0x6a4147871f16e6 0x84409980f7051a 0x70c1b188668c4f 0x28ac5b684010f7a) (w 0x334085808f08d2 0xec394871d0b56 0x1bb4093885d17a2 0x22cc51088ef1072))))) (q (q (q (q (w 0x20ea085c1330bca 0x10f40858805041a 0x38c0a088b10836 0x84409986270a56) (w 0x154c0d481d90e3e 0x84c0f88deb188e 0x2dcc2ba8179051a 0x42e07b8163051e)) (q (w 0x6a63ac80950fc1 0x83639489b50e19 0x1f6c3eb8c9f0fa5 0x15d441c86ed041a) (w 0x4cc0ae8195165e 0x84621e8482841b 0x7c4109820d0e29 0x149c0d7828d051e))) (q (q (w 0x3dc0b1810b0a4a 0x311c4468deb02ba 0x42e296871081ef 0x58e3cb83bf0f35) (w 0x6be49a841104e5 0x8363e983c70e79 0x3dc38889f70519 0x6be0d78c4a81ef)) (q (w 0x1c7a07bc0f7051d 0xefc3ee4213877e 0x20c07b42738fee 0xd8e4d2848081ef) (w 0x2b241c6857b1141 0x104612f8b7f0b96 0x1722313c1271465 0x1924448823b1526)))) (q (q (q (w 0x303466784848f2f 0x269451c483587b6 0x1c42437c37314a6 0x325c24148719886) (w 0xdcc207488d890a 0x268e566829c9127 0x7aa4e2c4890e45 0xefc3f841eb8852)) (q (w 0x1e924fbc80b0fae 0x6341484a5582c6 0x296e21187e88523 0x1762549c09508d1) (w 0x113c241828f0a9a 0x1d0c25c8610959b 0x20846f788250dda 0x18460d7883907a2))) (q (q (w 0x20aa5abc34317dd 0x35438b4bb58412 0x11b46268e0897ab 0x1eec5ec87b697e7) (w 0x3dc6078bf297b3 0x301e07b8c0e97e7 0x2f663d88bd90f69 0x304e03c8971185d)) (q (w 0x15dc4194bf397e6 0x1d043a3873d0e86 0x2fcc55d4c2f8dda 0x20e41048c2e97e7) (w 0x2f642368c4d0c22 0x3dc2368c4d17e6 0x1e4c06a87308c23 0x124c714899697b3)))))) (q (q (q (q (q (w 0x2405681b51436 0x286c02c8a989437 0x1e525f9c6111437 0x82441883430a5e) (w 0x1e4c3d0879d0e62 0x20c607b813310b6 0x314438a8adf0e2d 0x14c2617c7110e56)) (q (w 0x30ba623c2f905ea 0x2ad2617cbf301ee 0x1f3439a8ab584aa 0x57429788b90f2a) (w 0x20c441c86550966 0x313407b8c2f17e6 0x2ad43a048b988da 0x2ad63da880d0f42))) (q (q (w 0x20c441c86551172 0x3802418c0f717e6 0xce46b348b9808a 0x37fc23a83a917e7) (w 0x3224066898b0066 0x215c34f86891172 0xce2368c4d1072 0x106c6bd8a59074d)) (q (w 0x106420a804506b2 0xcc0578c47019a 0x17f438d846d189a 0x184450d8bd90266) (w 0xca45cc0f71062 0x22e42fe8043178a 0x286c38d8bd90266 0x20c07b86111062)))) (q (q (q (w 0x1ce41048e068067 0xca021c7e10f5a 0x2e34411403380e2 0x21042158ce704c6) (w 0xefc03b87aa8c23 0xa0c12a87a29063 0x236a45cc5a50aee 0x304c6034a1b815a)) (q (w 0x4d46d34a599576 0x8243864bd98492 0x30cc27c85da980f 0x210436885750836) (w 0x29222edc839108e 0x106420a83590836 0x1aac32f88549493 0x2d465a885409827))) (q (q (w 0xd14103820318ed 0x1b4443188551866 0x60c41c8d850caa 0x1c842ed83c9079a) (w 0x296438880f70e2e 0x1c438645db8066 0x30be38b80d510c7 0x1cca2edc0f70bb6)) (q (w 0x2743a7807101a2 0x176e2ed872481a3 0x2d6c55f852f0f85 0x30ce42b84b30d12) (w 0x106c0218a97074d 0x215c4208c330d12 0x1c4626871b0b82 0xcc23680f70106))))) (q (q (q (q (w 0x30c2019c5db14b2 0x2ce43028823029e 0x81c101838d0cd6 0x20e43688e07108e) (w 0x2a5e5738ac28087 0xefc573c0830e35 0x27405786351867 0xd141a380428c6b)) (q (w 0x18d2021ccc91082 0x15ba019c03314b2 0x1b439b463586da 0x1f603e800880db) (w 0x10c1df83d100da 0x296407b87210e2e 0x373c3d640338066 0x1b622284128087))) (q (q (w 0x176c03c88db0011 0x34c06a872c8bb7 0x34603880d1013a 0x1ecc3d68c8d0f51) (w 0x176c068896294b3 0x1ca439280f70066 0xe0c0e08ca88067 0x21046d08a29068e)) (q (w 0x25468e84610506 0x195412984231b8a 0x4cc42b86971072 0x9542108b1081a3) (w 0x4cc41c86f915be 0x6dc1bc85728383 0x11dc466876a8707 0x176e23686d70eda)))) (q (q (q (w 0x176c1388da31081 0x14843a845db91a6 0x1d7c13883bf0e12 0x108c3a487590ea6) (w 0x236c54c85db0e3a 0xa41cf80c68bb7 0x92412381d10b32 0x21046f6841b0bae)) (q (w 0x148c5fa88390d3e 0x1c5c2ed8071189a 0x11b401980f71532 0x31e15387c88053) (w 0xa604180290e39 0xe7e1e888310e65 0x17f22edc3611a99 0x12fc30840298052))) (q (q (w 0x27e45c185a9040e 0x195438288290aee 0x31c3fe46119072 0x1484063cb5b0752) (w 0x282c15483488daf 0xe9c16082950cfa 0x107420f871b0752 0x215c34488411992)) (q (w 0x6438d83bf10b6 0xcc04180f70a66 0x4cc35642958052 0xcc29182948693) (w 0x19f628e8032852b 0x215c34486d70e35 0x3dc014803310b6 0xa6619829500fa))))))) (q (q (q (q (q (q (w 0xa42498cfd0011 0x26d2014c67d052a 0x148c019407d8412 0x351a014c71d0052) (w 0x2b7c5c18caf079a 0x20e432a82550c22 0x339c2e642958266 0x2e0c1418b8d0b4a)) (q (w 0x1be432a825515be 0x19f61e681331072 0x2c5401a80070c59 0x2df458a40358db6) (w 0x1f6430887dc8daf 0x2a3a308c3a70fa6 0x19c43d947498106 0x147420d86e10d86))) (q (q (w 0x1edc42087051442 0x1d24014475f8f62 0xbe4455871a8e93 0x122424d87b3074a) (w 0x104c20a83591626 0x15dc42085a90836 0x1a243c98d110dda 0x1edc3dd839f10ae)) (q (w 0x18421cfc85b0f62 0xd6438888570d12 0x216c014839f0106 0x351a24dc0f70e92) (w 0x1e744008b0b1706 0x106c24d84128c23 0x3dc3a4885b1082 0x2f2c3cf449b8052)))) (q (q (q (w 0x173412a879d0f46 0x1dc3a3476b9172 0x10541ac841b0ed6 0x20e437c86550832) (w 0x1e7a3eec7050dc2 0xa562ad8489052a 0x184233ec67d0f45 0x22e43b5867d052a)) (q (w 0x20e437c8655079a 0x201a14ac7050dc2 0x20044088cdb130a 0x32bc12a8de88c23) (w 0xd64209841b00ee 0xb64308867d052a 0xf4451086c30fba 0x126c28e83bf0e36))) (q (q (w 0x1d241cf885b0e22 0x148c07b80330052 0x19c439f42958066 0x382a1cfc73d0e86) (w 0x7442eb449b80ee 0x82424d839e8c23 0x106c2098af706b2 0x1a24014875f1082)) (q (w 0x1b0c38286e110ae 0xcc14a851d1442 0x30cc07b874910b6 0x210214ac0330a46) (w 0x382a1cfc41b1866 0x216c1b988570d12 0x104c1ac80f71532 0x104c1b9871b077e))))) (q (q (q (q (w 0x216c1cf8029052a 0x148c07b82951532 0x35d438e40298066 0x20e434f80830e36) (w 0xa444d802917f6 0xa214ac02900b2 0xa40558295117a 0x1842b94029852a)) (q (w 0x354386405f80be 0xa407b8c2e852b 0xe7e6da87168053 0xd224dc0290e51) (w 0x263449046718106 0x1d264c7871a8cfb 0x1d7e14b850f0ba5 0x234a3b5c90f0d19))) (q (q (w 0x1fc3eec009117e 0x10521c1c4930706 0xe0c4f247fd85e2 0xe0e04189e50a4e) (w 0xe0e1c180830e91 0x297a31ac58d0c69 0x20c61ee83d51732 0x15ca44dc589147d)) (q (w 0x18b2455c1b706ee 0xdf2059c0070166 0x248420c84150872 0x146c07085188c5b) (w 0x1466490843d0bb2 0x1c52178c2f1081d 0x23244f748b984aa 0x212428d48cd81c2)))) (q (q (q (w 0x2ca421e85d9119a 0x2ac1b8451b9242 0xdc605786228157 0x188e3ed846b0f95) (w 0x2405782f50c59 0x20c1c1807f00f2 0xd521c1c08313ca 0xe0c3a4462d85a6)) (q (w 0x2bc3fe43838106 0x1e542148b7e8fb7 0xe0a3fec7bf0ea2 0x280a1c1c9e50a56) (w 0x60c29e42f185e2 0xe0e04183829093 0x17623fecdbb0ff9 0x26164d288cd8632))) (q (q (w 0xd6436e49f98902 0x26942d68a530dda 0x1b7649085df076a 0x1462547ca9b1405) (w 0x146649085d91486 0x1462521c1f11965 0x258c209451993b6 0x2ce17a80b292c7)) (q (w 0x14f217acc3b1175 0x177c4a04a9b9392 0x2c2e24189209283 0x1e9c588c0b1106d) (w 0x2cda487c90f04ce 0x31bc4904b2987aa 0x363a585cb0b139e 0x11fc4904b378706)))))) (q (q (q (q (q (w 0x2c2e49089b31616 0x24825bec9b308fd 0x2c2c4e748f391e6 0x11ac3e64b0b93ca) (w 0xf1c39a4bcb8e36 0x2fee067870e97eb 0x14ac617c4931061 0x2c2c49084851242)) (q (w 0x311e1ba87169867 0x120c49088af1865 0x12e44a04c339242 0x36543ad875909f6) (w 0x178c60b892d04ce 0x2506386841b17f6 0x20043bd80cf1055 0x52c4a08763101a))) (q (q (w 0x311c297870d0706 0xf7c29585211712 0x24842428483076a 0x1dee3948c331616) (w 0x2484415c8af0905 0x149c585477b8ef6 0x1cac63a870e9283 0x1dea585c5e3182e)) (q (w 0x2df4490477b9282 0x1bcc24149418ef6 0x1d244a0877b1242 0x24844d984828ef7) (w 0x2c45d9477b8ef6 0x25061c1836f13da 0x1dec49083db0909 0x2df64c7871b13db)))) (q (q (q (w 0x2b4a619cb0b0e51 0x11ac3a84ad3815e 0x11ac3e44c4b8ea6 0xf6c4f247d98fb2) (w 0x31be3bd8921090a 0x99c4ca4c758a56 0x146e28d88f298ef 0x2772479c52118dd)) (q (w 0x102420380cd0092 0x27a4249843d14be 0xe0c490852710fe 0x2df4637877b0532) (w 0x2fec58549dd98ea 0x248421f841b13ba 0x2f43bc4b0b96fa 0x2c4066803b0096))) (q (q (w 0x1d845d780cf0f4a 0x2c2c3c7880f1016 0x23cc63783830296 0x2df4490843f13ba) (w 0x24842418c470e1a 0x31bc28d8b7c8097 0x2f64ee88f313da 0x1dec05e887f0095)) (q (w 0x3cc4a6404b9242 0x146e5e4882c817b 0xe0c3c1846b0f01 0x1cd423587368ef3) (w 0x46c4de856c8e6f 0x2ebc3ca477b8b72 0x1e0e3bc871b08d6 0x1e7c3d08c770f4d))))) (q (q (q (q (w 0xf743a4480f8e9a 0x23ce0258921090a 0x23cc4908d230095 0x2a0c1b68a608097) (w 0x99c4bb48f387ba 0xe6c5fd870f0ae2 0x1cac45d8b890722 0x24841a683830e26)) (q (w 0x311c29584930096 0x2fec6194571939e 0xe0c4bbc14b129b 0x15c45c48c470112) (w 0x12c490841b069a 0x1cc3864089939e 0x248423e88a70112 0x12a044c9cf0096))) (q (q (w 0xd8a2b8c92105ea 0x24844e7804b0696 0x2264c7871b0112 0xe441cd82b7147d) (w 0x22ec240836387ba 0x273c025834f069a 0x226490808907ba 0x1d224dec9df010d)) (q (w 0x26cc54740898112 0x12c4908ccf06e6 0x26cc57447498112 0x1c94025892106a6) (w 0xb341d943538112 0x233c45c85ca93bb 0x177c2bb85ad0dde 0x52c39485df89f6)))) (q (q (q (w 0x25dc38646ef8706 0x248420d843f00e6 0x22e63a480890706 0x1c8c490824d0bbd) (w 0x21e4490424d966e 0x93439445df8112 0x22e439385df0162 0x311c1a987490112)) (q (w 0x261428c424d8e56 0x10f4547837306d6 0x2240258921049a 0xd2c4d2867c849b) (w 0x224126804b1242 0x26cc66782d2849b 0xd4e490804b087a 0x248412683dd0902))) (q (q (w 0x14664f2824d8112 0x248404484391146 0x1e522efc04b062e 0x14bc388467d92ce) (w 0x2502451c1270e93 0x193436284e9090e 0x1d7412f88a3047a 0x23c05880a10f42)) (q (w 0xdbc207841305b2 0xc8c47c80ab1006 0x177c1a5834d053a 0x248428c834f0112) (w 0x7ec623464d8096 0x12c490834f0f1a 0x25143d048b98706 0x193440488b912ce)))))))))) (q (q (q (q (q (q (w 0xdc405580090092 0xc8c2ef808911f2 0x1e34405824d0fae 0xd341a7829d0706) (w 0x248402585190696 0x68c05887a08c9b 0x15d41c983a31752 0x15c42eb88b91012)) (q (w 0x202c3c6829d0c9a 0x93404483830fae 0xd341a7834b0bbe 0xe8e02589210a32) (w 0x1c9c37789670f3d 0x7ec126871b0746 0x1c54451895c8ae3 0x23c050870d17f6))) (q (q (w 0xd2c14e836f0826 0x1c8c0258921069a 0x177c044851903f6 0xe0c1ba87170e26) (w 0x22ec0558bde8697 0x2ae49083710096 0x14642ef80890696 0x259c393434b8e52)) (q (w 0x1c6c2b8814b0ee2 0x1e2a2b8c383049a 0x15c43938c410dde 0x9341c183750e2e) (w 0x222126c34b0746 0x93428c85df0156 0x1052055c72b0e52 0x22405580b1065e)))) (q (q (q (w 0x2ae02585190bbe 0x175c45d83970901 0x24842ef85190156 0x22a45f440ab8096) (w 0x12c49080ab0112 0x333c4f240898a32 0x2ae490804b1366 0x93662587830fb1)) (q (w 0x52c386841b1299 0x2ac490843f0706 0x7fc33e40ab939e 0x1c6c31187d908d6) (w 0x311a197c7791796 0xd4c4f240ab8156 0x24da055c0ab139e 0xbbc17c89a51946))) (q (q (w 0x279404489211126 0x23021a5c0ab139e 0x1e943a687a3121e 0x20421a9c5e312ba) (w 0x1e443b187a71292 0x26ac5fd811d06a6 0xf544d2884d0632 0x120404780a1076a)) (q (w 0x224025892110f2 0xd2c19780ab139e 0xcbe62383830296 0x24840a586dd0901) (w 0x68c3a285770112 0x1d0c62383830e5e 0xcbc39b87470e62 0xcbe05589cf0696))))) (q (q (q (q (w 0xd4e49083dd0901 0x2b641c1c9a90901 0xd2c490808906a6 0x2ae05589cf065e) (w 0x2ae0558b11139d 0x222197c3911471 0x2ae055834b8a4e 0xe8e4f2835380e6)) (q (w 0x2f7a1a9c3530e35 0xbcc454837116ba 0x2ac1d18353131e 0x2ae044804b1242) (w 0x2ac49089f90095 0x12c667886e85e7 0x27944908089139e 0xbca025c0890a4a))) (q (q (w 0x248405589cf087a 0x2c4050824c8113 0x10f41ba871710f2 0x1cdc49080ab139e) (w 0x273c689804b0112 0x12e1a580ab1242 0x1d32044cbfb0e19 0x20e2055c731019e)) (q (w 0x26643bf424d8096 0x17bc2f3880c85e7 0x1f3423487ea8697 0x2a242344353900e) (w 0xd4c2f6828286e3 0x193c32486970caa 0x384c3f14375847a 0x11ae0ff873e8747)))) (q (q (q (w 0x1eec27d85e91131 0x1d3c3d687b30f52 0x202a28cc04b0f6a 0x1f1a2b8c5e70bd2) (w 0x15c437e87fd0bd2 0x256c14145df8096 0x4cc33f45e38e26 0x1ebc1e889348c47)) (q (w 0x12c17987b90e66 0x1c8c311871c8c9b 0x3312327c7190c47 0x4cc584467d9af6) (w 0x224446784de8dbb 0xdd436e86550cae 0x1cd45c482091b3e 0xf6c12a85ed0f96))) (q (q (w 0x1efc3d483dd07be 0x106c3e087c50f9a 0x2b7a1bac04b0266 0x23c23446ef8096) (w 0x1d0e51286dc8e6f 0x2e2439a80cf0ea1 0x1f043d483df07b6 0x1de60258a888ee3)) (q (w 0x1e0e39c80cf0ea9 0x367c09385e70da5 0x1f143e687cb0ea2 0x97c44a46d38096) (w 0x24d23d1c04b012a 0x1d84396874b03fe 0xb7c3d147d98096 0x1d5427d8a2e8f47)))))) (q (q (q (q (q (w 0x12c2b881330fca 0x11a411a89948ffb 0x1b1434b86f909ce 0x4cc66988571072) (w 0x8d602584fb0bd2 0x1cfa408cbbf0f59 0x160243cc7b301aa 0x9541d148918dca)) (q (w 0x2a744cf43a38f5a 0x228e4478b889133 0x269c28f832f08b9 0x366c658432f9522) (w 0x2eca454c04b0266 0x28841ac86c31786 0x2306451832e9173 0x24b432a85750f2d))) (q (q (w 0x17b412f81330dba 0x2f1c33c47978096 0xa5c14c84548cf3 0x243e33f872291f3) (w 0x147c51c83590c45 0x230444b88f90836 0x22e44ff46238e32 0x225e025822f0266)) (q (w 0x1cc14ac2950e3d 0x248616f88949173 0x1cca311c51d0c45 0x12c665892d80e6) (w 0x193e47f864e9283 0x193c6948cc101c5 0x28e41ac851d120e 0x23e420d86230a3e)))) (q (q (q (w 0x3bc31746239182 0x192433c462f8096 0x3292324c6550cae 0x17ac38f464f83e2) (w 0x33044838d2a8cf3 0x23fe26a8b189183 0x29e42dc805b10e5 0x25161c8839b0ade)) (q (w 0x25263d482551c09 0x1d6c11ac2df0469 0x8d4391494d8eba 0x288446789490e4a) (w 0x188c2b881331293 0x183a4adc04b0836 0xafc571460f8096 0x1bf41d1495d9712))) (q (q (w 0x15c4099841b12b6 0x100237ec04b0c46 0x168c33083590466 0xce41668aa70766) (w 0x1e045c48703090a 0x1f143e58e050bbe 0x3dc20d8dbb0f8e 0x15c451088cf11de)) (q (w 0x168e0258133045e 0x177e12f80951151 0xb341d98359121d 0x15c44d3848506aa) (w 0x188c20d85a30266 0x28b43a045a38dfa 0x1e3444b8073046e 0x8d423487f11016))))) (q (q (q (w 0x15c451088ef05be 0x8de025807b0266 0xd0c66580730e7d 0x8dc3f78803100a) (w 0x15c442b888701ee 0x168c38c804b0266 0x1c7437e86230836 0x233c4ae8750846f)) (q (w 0x187c51085df0cbe 0x12c12a81330836 0x15c43e387a90f96 0xc1c18583268b47) (w 0x7ec329814d0d96 0xafc2be80830f1a 0x9545c485cf0b9a 0x168c26e87b50eba))) (q (q (w 0x197c20d85df046e 0x288446788ef0c3e 0x188c2b888570cf6 0x1d2a193c04b0266) (w 0xa8c04184a7017a 0x26404b85050afe 0x173c2e68ae30972 0x95456e87591152)) (q (w 0x8dc2d1874f0a4a 0x187c32f841b0bbe 0x1c1435b8a21119e 0xc9c09986230ae2) (w 0x978096 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,351290667546263558),(20,614087779472288341232139903070),(25,614090803521052000414520320094),(26,73148092724462486729998470),(28,12147990675),(32,96718234826095207838384153),(33,8043645193034236928064),(37,95),(43,8117522254519789093004),(47,133605830647955),(51,120406858768467),(54,1139531116342124698),(62,113643749955257344492838937),(68,85772108046369),(75,1544941103023782949597916602302308336601883479410618359867),(81,842270998262947987),(82,1094495670428213395),(83,842259452384133254),(85,6862891440529069260833),(89,8929210537655454359691),(90,981886983818403975),(93,386576056749472643801173466243810168381466),(97,12550848575),(99,846824135369716860208856891479),(104,2596428233036211833611294427316253),(109,222104838832168),(123,1116998822741934174),(126,828762948495360138),(127,1040432681274458250),(128,8560329705973257543854),(133,1892398),(137,1139547610493149365),(140,76473745663680668939780273),(141,136905573990569),(150,32038452901873012317683722),(151,6126025544605040431963892701560870),(153,516155),(157,76473561182699992212930731),(161,55497418992198156086805039802011418694),(165,1116992773347090489),(177,8265105217604838694970),(183,136902151110825),(186,1139544862251368620),(196,4132304886632685076520),(212,8486484144393913065499),(213,36272091640008663909163026),(215,343045836833112708383660386748562493915192),(217,842273747645841542),(223,599232499111769452597506064552),(224,2596457948432968655185943898578976),(228,1116992769656299574),(237,37783396502006285545832488),(245,114852565094406981922807837),(262,8486466127797655748697),(264,139103322202320),(265,123153423212631),(266,8633778846318163615771),(269,12416393279),(271,1121529912375025817),(275,9187577560622870315190),(277,1116998822675251352),(278,1116998273120706712),(282,37783101309053563839307835),(283,343045836853380259990078380318056004952123),(284,1414163272303001642),(285,1414163272303001626),(286,1414163272302936090),(287,1414162721943142426),(288,871548477895258300936769241117),(289,4237642543515028428393852329292736487647207468),(294,27717009470),(305,1842040971433844776),(310,4612109392530448465962),(313,9298167937122211668057),(314,36271648864101102147436584),(328,106115221545129),(330,123155503390753),(338,846782120068758970748452814854),(340,1540279456911450119),(342,59485062437019035034756677438475403335),(347,1040450275608510671),(348,977398780709625990),(349,4908912642396202648349303235002568),(359,1035947225669755014),(360,1094502817254269129),(361,1135044011537080521),(363,75264635291046463315312792),(372,262466865186226001313681178634),(373,38689205319407381120532512),(376,8634067138824709456011),(377,9150449851754151936057),(378,1139544311488717007),(390,316950432457200961457880498224),(394,9335174031209609765079),(400,130303671771274),(403,1544941103023782949597916602302308336601743865622542639163),(405,827014676888993628745944915982),(407,5111763975229388296234159853650076),(408,1013428677844287695),(414,13577366650333038239821),(420,4612122917624927969312),(421,138554572284025),(425,856730678146176996341057290266),(427,131956429463761),(430,34759974995184208725999622),(433,616566683415326501548989210824),(435,842273747646120104),(436,34457559077345613054541842),(440,316944992291134308760794152986),(442,2810212436034642000418163687688968128768204832),(449,136904298954956),(453,68010231737541454230691894),(462,6641535016349532831884),(463,105563586043937),(465,7707909931336695836263705259753531),(476,1824024375511933004),(489,36271058496239748084465688),(492,119311441690777),(500,132506252443801),(501,8634085101539662078048),(505,9335174019114847150233),(506,83567246254135),(517,8117553800061904306330),(520,34714700495735221733825297156590293775344506044445),(523,990912328102002771),(533,1837537373954220104),(534,1837521980522823709),(536,136904768684089),(539,37480131907821365445066780),(544,139103053766856),(556,1135030266232520860),(557,279807093454708262015361998880),(560,12765583798204147130397),(561,871585959133831127644051791904),(562,12987052816778924777545),(563,34760565381073157921366066),(564,12765628834750780792858),(565,8633760840166997958711),(584,9335174031210683621558),(589,74961887142613322904117342),(596,13208332681419566997542),(599,73148314112430563477078228),(601,316946805790553200696800821280),(611,33853797224871843798024232),(612,1433678),(614,9187564044322335940742),(619,1121530462063894697),(621,74962293209714411527602344),(623,517286689427102108695301729244003095109658),(630,9335174031210683580598),(643,33853944816841031007174696),(644,61147003124512628533347499552801423432),(649,792357796324009019919118565424),(652,5111761502069282085085689812615227),(653,73450766923757856256327884),(668,21270102383924464616588045829473239072),(674,1139543211977154769),(677,139104932995265),(678,130307833077937),(690,7140032177226632102028646422396960),(692,9187573052623585460403),(696,136355549028477),(706,921139219441970303187357696050),(715,1139547061408858292),(717,623997044361407791257462669479),(721,337600488154278367270138843609299272974395),(728,136345952133145),(733,1121530463204868153),(740,104575551798932480008347677),(744,76473745636648624875774153),(745,1139544861982859464),(749,111829881547431942942285874),(751,73446966471072129072193565),(753,6490985146439753263439996122529824),(754,233105055793214),(765,213856219643910),(766,12282052742),(767,213308745809960),(768,222652312666118),(769,4206335084793312657414),(770,224853617901608),(771,3449143),(772,3481969),(773,297137346941367964621597106216),(774,3547451),(775,2596457948433337581060219975884860),(776,139102986346675),(777,3514653),(780,37783101318056363772248104),(781,218256548134952),(782,220455571390504),(783,237503102304318),(784,3187043),(785,623994625734906224017009131579),(786,3186983),(787,1072111691360831840131811246127),(788,164380478373928),(789,1261583),(790,76171514204273410609627340),(791,38689426536200734379425806),(792,3547439),(793,124526480408516941180502096),(794,1139544310817661106),(795,136904298659993),(796,117659959230603),(797,284754017687187866719888007194),(798,37782916774043986778587184),(799,13577366650333306880080),(800,38689574254271261716135983),(801,3547447),(802,36269877760486248263516184),(803,3350841),(804,53340202273353869213500852066616565786),(805,3416379),(806,5030592236878368756464622873608254),(807,940909693458729988909940834361),(808,14020088512500852293692),(809,11806479192865622130736),(815,3547457),(816,4722789855323237048370),(817,3099395317538511470598),(818,218258695880776),(819,3285347),(820,222656742391880),(821,224306009833544),(822,8265136760399987286172),(824,8929210522810436501638),(825,181972664418344),(826,3383631),(827,12885418039),(828,15033442429),(829,3514703),(830,594273483001241652038864453664),(831,38689574245281106435366974),(832,3383639),(834,3449175),(835,13577312604388730871887),(836,3514711),(837,120960977551547),(838,11585037196439035723823),(839,13356005721448725102666),(840,7084387452663326171179),(843,3514715),(845,1085497266528452713),(846,6369300612288459218998474782474287),(851,13577312604388663763017),(852,111228887008355488753393767),(854,4612122917624927993888),(855,1013428677374484683),(858,9150548933144977547322),(859,3449191),(860,3481959),(861,284758853980834210783664201807),(862,36271907132035531643879464),(864,3383659),(865,3416427),(866,3481963),(869,33853944816845430664527916),(871,1121531013698519208),(873,5111781309109910651150291754770479),(874,846820508149126330986011484239),(875,842273747377537158),(876,11585073225236054728730),(877,14698373290),(878,96718788498638895130804256),(879,3416435),(880,3449203),(881,4464535439940503601184),(885,100949254004974105169363023),(887,562985691509030944),(888,2596448045819348736855267885908000),(889,1013431426891849928),(890,11585118278274758623261),(891,102266997989522),(893,316950433158366405037593706556),(895,594273483259496069070798389310),(896,8634062630277010899082),(898,230906032537662),(899,792320313167227029267520159773),(900,316947410474810426097557692478),(901,36573880323514957748928556),(923,12765845015779298992207),(929,316950432457200961457880498208),(932,1695790),(943,1139544861915750605),(946,102815948431406),(947,102266258841655),(948,105565331505215),(949,777502512753720606170252984367),(952,547235089522879973916045590561),(956,23287824446),(957,616567893005251421378190950552),(961,8043483061248158343201),(971,40377835900975748787504809006319509530),(977,309517351981630540618521722909),(1004,5030488239033629495245859931537436),(1005,120960977576075),(1006,120410415972486),(1022,5030631858816684363827940768301115),(1031,7707939643711617683618049972248634),(1032,8043645190835213647905),(1034,105564794134577),(1035,12322934001327489499206),(1036,14832836817),(1037,118761685925959),(1038,963870386017157263),(1039,9150621011627119288416),(1040,9150621011629736509529),(1041,38689094508322055652769824),(1042,9150666047626010296409),(1043,871584746666110533030445285408),(1044,3449209),(1045,139103322112200),(1046,1094495120471548102),(1047,8486511180284925698087),(1048,76171292771278686323941591),(1049,13872496542763753201752),(1050,9298253511568553222300),(1051,1532058),(1052,227057741840446),(1053,38690090862203211029659704),(1054,316949223900415307494430392345),(1055,9335133471323024957615),(1056,38689205319407381657403424),(1057,38689205319405182097276960),(1058,316947410622438425180156444710),(1059,36574286196931022201487422),(1060,111225898279994892218802223),(1061,111610229284998),(1062,119311240405195),(1063,316949224232528776009104212016),(1064,91277699689437103546294314),(1065,37480722275684918531293224),(1066,11806425149669892284448),(1067,235304079048766),(1068,8855139778499468304443),(1069,105565599940671),(1070,11142315338119512449038),(1071,1761343),(1072,911162559004888571988586995760),(1073,1499160),(1074,1094477525801844870),(1075,34456378341592113233592338),(1076,69955552220664109067963232467118645286),(1077,1053937981860438171),(1078,9298276039463032791218),(1079,601709891971112877298493800648),(1080,106114953052206),(1081,837771247731761298),(1082,139104596893867),(1083,2596309380213084992755351517659162),(1084,8633941001194523336737),(1085,1139547611231568050),(1086,12953419929),(1087,123709018415257),(1088,132506252411087),(1089,13892968602),(1090,96718788228420168709439520),(1091,3514721),(1092,279803768724178326555694850080),(1093,9187577554574884929689),(1094,123709488234653),(1095,132506252411081),(1096,14757935755252007075892),(1097,1094495670428688586),(1098,232760536037143348928926007322),(1100,13577672901705373409360),(1101,616567590663134072626495529160),(1102,10537361542),(1103,297140974715045566830726447156),(1104,3099395317540793450536),(1105,1085491220087242909),(1106,1139534415615688911),(1107,139103322177743),(1108,601677549331022881359477039130),(1109,1094498968694874259),(1110,139103322103961),(1111,139103322218696),(1112,139102986444973),(1113,3481903),(1114,113809252540550),(1115,1396217593471623206),(1116,123159731249185),(1117,123709286916303),(1118,120406926311558),(1119,14698111110),(1120,16712081601),(1121,93698170950976262201860146),(1122,38689426680315922522431502),(1123,12953444525),(1124,1117027414004408500),(1125,9150593984536427307062),(1126,139102986576077),(1127,3416445),(1128,9150593972441799458873),(1129,13892796555),(1130,842269347921674374),(1131,213310893555784),(1132,1085473625149374617),(1133,11745312907),(1134,1139547611231617208),(1135,128657558978707),(1136,869297544769192109),(1137,1967626492090138453476072975892512),(1138,842267148361449518),(1139,12550627462),(1140,986402131471908998),(1141,1139547611231699122),(1142,1139543211977187537),(1143,3416411),(1144,2842967),(1145,616567590700005037278085365960),(1146,136352327803005),(1147,1117010363989803073),(1148,1135030266232520905),(1149,1139547611231748312),(1150,136352327802993),(1151,1121528812863414441),(1152,136355549806721),(1153,136354475802753),(1154,136905573990457),(1155,16174817453),(1156,990912328639307915),(1157,8486484121853924925523),(1158,8929260079443331440723),(1159,70726883228319875366248510),(1160,37782400143611082966302749),(1161,8486340029205837258813),(1162,8929206021953145167936),(1163,9298212941231439749181),(1164,13208413754460270542886),(1165,8634085096041432768608),(1166,1135030266030686301),(1167,14698111129),(1168,2170450588126765901229282950463514),(1169,14161502355),(1170,1116994424628682904),(1171,1089973926376145066),(1172,102816619380883),(1173,31131758528153741401669642),(1174,118210385412120),(1175,8486484158686758821927),(1176,5050894460773731803735195015110694),(1177,13892731023),(1178,38690090808160015501213752),(1179,14429536390),(1180,1761418),(1181,9335151502766045298844),(1182,14698602651),(1183,102816753819802),(1184,871574774503806713038992179264),(1185,14429937839),(1186,75264598384044768167993530),(1187,98967926169768),(1188,2810220604971200145253232192443618765058850875),(1189,869296994879168658),(1190,4868357707967505525086157099458588),(1191,32340684347767820887670790),(1192,1670869550373462066),(1193,91277847263391892178780174),(1194,9150639008432972570679),(1195,1499274),(1196,13651153631026661179442),(1199,9150639005139001606187),(1200,120960977617083),(1201,990912328638742662),(1202,13208332681418425950255),(1204,792320315233275877971072516128),(1205,113643749955255696299327544),(1206,136901546647641),(1207,16980344949),(1208,11745247375),(1209,11476877451),(1210,34154552728568326877610009),(1212,1139544861915381928),(1213,16979501149),(1214,109411771653779054783848495),(1215,1103514961828012178),(1216,10268786822),(1217,1253514),(1218,9335065932174034919633),(1219,3579091724402445123609),(1220,11677458487),(1221,1135026963334570077),(1222,123709756735695),(1224,131945757810735),(1225,131953072807985),(1226,14020088508102268911676),(1227,9298276039463032750258),(1228,1116998270905163831),(1229,1139544311555645621),(1230,1094495120404332698),(1231,13577366650333239574576),(1232,7084252354570109820987),(1233,8523368657785053659340),(1234,123709622509772),(1235,15101264077),(1236,136904298930380),(1237,1090000867967975594),(1238,121510196502728),(1239,2170472869535577772188658445910034),(1240,34155991763780352463994912),(1241,123709890977992),(1242,113643749955257344492765209),(1243,102815746965555),(1244,8634112159971199967296),(1245,136903694032953),(1246,963870386017124486),(1247,9187577558973267247304),(1248,1121515066820534441),(1249,1914089222441615402),(1250,128650578813027),(1251,1974350),(1252,12953518129),(1253,1013431426354913487),(1254,1117016417008984216),(1256,131954348826798),(1257,15436898479),(1258,1859759),(1259,17833685210871661313736710),(1260,123709555384531),(1261,132506252378321),(1262,972895731106586825),(1263,1204366),(1264,29319919527920163474620441),(1265,1094477526070542490),(1267,133605831188693),(1268,15101296841),(1269,139104060383445),(1271,139104597319899),(1272,14429905034),(1273,120410617782426),(1274,1094498968359362743),(1275,9150666047630171045977),(1277,38689094629935189986885658),(1278,4169401060405654708286),(1279,4612122917624525439038),(1280,1581113),(1281,8634067138824709456076),(1282,96718677547956825762299933),(1283,14698373298),(1284,38689205292383034577305632),(1285,27506272503542194532073478),(1286,123709622419609),(1287,12765709902292852490266),(1288,14698127502),(1289,133604756594739),(1290,120409074057386),(1291,136902151184556),(1292,12550750347),(1293,12550791307),(1294,12987052816778052313120),(1295,871548477747684348347361263641),(1296,228707009282110),(1297,316950432568012044583183843357),(1299,15200693646216236204092),(1300,4722789854223926706202),(1301,4722789853673566847002),(1302,38690090763106424826773529),(1304,118761685926023),(1305,1072111691360620170398830813226),(1306,37783101309054662612598832),(1307,12953452601),(1308,8486475169637500305608),(1309,8486470663288825380953),(1310,111225344855148633803726895),(1311,75264635363109005894017224),(1312,8486331036855090659496),(1313,1396217597028425783),(1314,75264487744112722557165768),(1315,13208413754460270772294),(1316,4442347877523953975022446956961824),(1317,101716839465128),(1318,1121530463808970968),(1319,1139547611231781084),(1320,12765845008632473411658),(1321,1058469622188753101),(1322,9150593984536695742522),(1323,14020628948305098539068),(1324,7018293144695921616952871096942618),(1325,9150566911255912357917),(1326,896342341883292443312474710090),(1327,9298276039463033012434),(1329,1058466323049701515),(1330,131955691233486),(1331,69521536631065378811396296),(1332,1139544312227045589),(1333,1085473625149415592),(1334,15101239504),(1335,12550815901),(1336,76473745578097979281547416),(1337,100949475365906288218857546),(1338,12013617286),(1339,1135009371148263485),(1340,1121530462130938039),(1341,120958829699220),(1342,133605831123122),(1343,13577366650333038387277),(1344,102814740267142),(1346,26297235985448724523532298),(1347,120956816359563),(1348,190773858123838),(1349,119861130461395),(1350,9003105606939157643476),(1352,1135028616763613340),(1353,104576031414278396255363101),(1354,264944558653512676857186967592),(1355,511805950012342414503751356674017593819185),(1356,133603213631642),(1357,111228296676491043724427368),(1358,1581105),(1359,38689094508322055652835360),(1360,63145348290971402350547985950191345693),(1361,13893034127),(1362,1666466560019808338),(1363,37783101309060161110409278),(1364,111225787599529900205940815),(1365,1139547609688015048),(1366,12549775387),(1367,3039579),(1368,139103053611165),(1369,37480832969660159670714408),(1370,53174231592886009296296560361787367486),(1371,113652604392412726822567977),(1372,114852675792886373922201692),(1373,1523775),(1374,8929206035155875692742),(1375,174245177351909006016041866308099236151328),(1376,1139544311555875029),(1377,7627107077052457967525339045756980),(1378,1067481768373346447),(1379,14161100934),(1380,1630361895557636173),(1381,198465338834984),(1382,1139539363686260893),(1383,97021019827457707991564320),(1384,100615851303058),(1385,129207382007947),(1386,124524082079557739037982752),(1387,8929215044004330766538),(1388,8929282601297611768013),(1389,132506252443860),(1390,96718677800186443045756969),(1392,103367400792108542938767439),(1393,63144820480378256494233441151901745212),(1394,129205167038618),(1395,1499222),(1396,132506252443863),(1397,1089990971021205705),(1398,8929264583050610270409),(1399,1666466566462398514),(1400,599233709255209296722970951818),(1401,599233709292125307270466224332),(1402,1094477526137757831),(1403,626464155521392693811075334200),(1404,14429601930),(1405,103371275130816213738512454),(1406,136904768422005),(1407,136903762043084),(1408,213862662881379),(1409,136903761952921),(1410,136902151110809),(1411,1121523865061171353),(1414,139103993299117),(1415,139103993299149),(1416,1794235),(1417,38689906390261073732845630),(1418,842273745968119942),(1419,1612416766616059942),(1421,1121523315305275561),(1422,1139547611231748280),(1423,1062978719843696715),(1424,9335174031209408135340),(1425,139104933011692),(1426,1121529911972421813),(1427,1139547061408899245),(1428,9335110970919087694024),(1429,9335174029561080512725),(1430,9335174016365196017848),(1431,139104597401773),(1432,1540284404713799705),(1433,1121530462131069129),(1434,1121523865060548665),(1436,1842034374364004401),(1437,13208413748962376736809),(1438,6368958884011645846577117779017768),(1439,16711688375),(1440,121510599155912),(1441,316941063208429071974319644701),(1442,63140926257734053179022696360545189960),(1443,1121529913046376658),(1444,1121529913046393045),(1445,34457669766817254566592530),(1446,13624262795),(1447,205064556347464),(1448,2596428235151942711924782415609888),(1449,13355924648406880313355),(1450,139104395952333),(1451,100949475365906288218857486),(1452,11142527033691016134703),(1453,1540294300586934359),(1455,1094477524124123270),(1456,12987016787981905813536),(1457,1121520016770400409),(1458,1139547610023698649),(1459,139104932864208),(1460,139104530170037),(1461,139104530301109),(1462,4722789854223926640666),(1463,1121520016837714127),(1464,1121523865061171369),(1465,1139544862251368625),(1466,9298280542513306992820),(1467,16175177921),(1468,62478746394127924395127306217507848288),(1469,32038674276311596202786826),(1471,114852675792881974466011165),(1472,299610809242050439560963653672),(1473,96718677800160054565314592),(1474,940931148534558564588705980448),(1475,1747432393037717551),(1476,123709890822301),(1477,96718788228419618550841369),(1478,1819489987075645487),(1479,120410617757883),(1480,139104060448981),(1481,133605831155925),(1482,981904030141407378),(1483,12550643854),(1484,14631510227),(1485,133603213615274),(1486,106114684625049),(1487,12953493657),(1488,133603213394067),(1489,139102986313901),(1490,12550750355),(1491,67707852753721205614714937),(1493,1896072624640639014),(1494,896344759033901351275193958474),(1496,842273747042099354),(1497,8966135548799832473746),(1498,299615645461891771488432029721),(1499,114852675792886373519163437),(1500,1094498968963571890),(1501,1094498968963571893),(1502,73450582456316567458594962),(1504,9150666050929376960608),(1505,1630427866859126826),(1506,14698004619),(1510,111829918476942290041921591),(1511,1878064824006098994),(1512,38689094494803559316799526),(1513,11437499272096421175334),(1514,105559626096665),(1515,139102919409821),(1516,842273746907775115),(1517,1089992620221554834),(1518,995415378779332754),(1519,10268852362),(1520,11585118260682304167978),(1521,123709555335325),(1522,139102986543277),(1523,1121520017039106255),(1525,8634058074443668545626),(1526,13651113095330943262770),(1527,12322888959833724805134),(1528,8264843975289668640829),(1529,932356183070220359),(1530,7600743172038122463310),(1531,12886392895),(1532,102816753819818),(1533,85766269313049),(1534,9150287705671201398812),(1535,1008891537675518010),(1536,9150566928848098377817),(1537,9150639029324163661929),(1538,8265123232005697019962),(1539,83571004416057),(1540,12322906976431257542726),(1541,123708816728212),(1542,1135030815786868892),(1543,12886327359),(1544,12885418031),(1545,13023910258534722691104),(1546,5111736710019457214804648511569964),(1547,138554706436213),(1548,102814673133707),(1549,1532043),(1550,1974499),(1551,9298172442927037055132),(1552,842274847291949210),(1553,9298276039463033053394),(1554,101716906614955),(1555,8486321992267675230262),(1556,8486321976872633163830),(1557,9187577558973266985127),(1558,38689094508320405579890717),(1559,623995230677485425391577014487),(1560,13577348635934797389872),(1562,9187564045973885362352),(1563,15101198425),(1564,1085491220020134100),(1565,139104530211029),(1566,13355929156955920621615),(1567,1121524415823773900),(1568,9150548930945954291766),(1569,106114953109672),(1570,136902151184559),(1572,12282118282),(1574,1117015867252736089),(1575,9298212923638247186507),(1576,131954280636463),(1577,14698274955),(1578,7896134288640320413774),(1579,8597218685024632193230),(1580,8634085150470546735193),(1581,316950433269073898224575283262),(1582,132506252288153),(1583,8560298174177856389209),(1584,102816082509958),(1585,9298167934925336166493),(1586,8855364996965891448886),(1587,123709756252314),(1588,1013430877001801935),(1589,123709488234700),(1590,68009899714159784504950952),(1592,1008925627905581208),(1593,128657693171867),(1596,13208386729564038815782),(1597,1974318),(1598,73148720008353628869320874),(1599,108202698242195238399959087),(1600,981899631557959818),(1601,119857237205085),(1602,103371422700298190545748056),(1603,9298276032309361516649),(1604,10537255051),(1607,13355924648408021327914),(1608,1532051),(1609,1053945129088696492),(1610,139104395952301),(1611,1013431426757615773),(1612,14905532195049333653533),(1613,56524108186546687029100686),(1616,1099011914909573335),(1619,133603213631658),(1621,12618117945200271351833),(1622,136903225057464),(1623,37783396492988639789695036),(1625,1396179110363332663),(1626,616567892008974100318041473176),(1627,8486430115490425069607),(1628,126447528566823),(1629,126456051392551),(1630,128646820257835),(1631,8265123242997524987979),(1632,136905372475561),(1633,8633913996085943459883),(1634,36573585135081780064796704),(1635,85772108308513),(1636,36573585135079581041541152),(1638,9150620988537844391975),(1639,1094495120404390089),(1640,1094502817254269082),(1641,1909594969065898043),(1642,1080994214576505000),(1643,792320314938127972792055226400),(1644,11437260581316103290899),(1645,9298212957725321977899),(1646,1121523315305357481),(1647,747786514375139103323181146126),(1648,792357796103220073476047437872),(1649,136355549028417),(1650,109412398870107956040917039),(1651,1824026575072108616),(1652,297140974715081595626671513649),(1653,6863017558368784269427),(1654,37783396502000237560561704),(1655,36271648864101102483046444),(1656,1842038771873669164),(1657,123617277286611945135743031),(1658,63145794043468081231188187460934246448),(1659,1532061),(1660,50180425800181033961131493015947657256),(1661,108203325476538538166509615),(1663,1914089222441812010),(1664,11437526291494759424041),(1665,37783101309056862575353898),(1666,8966135553199758000274),(1667,37782510950181812616658984),(1668,1121529912375124149),(1669,1013429227197423769),(1670,7896026214897338695823),(1671,797232252337733780),(1672,227057741840443),(1674,1139543762806513837),(1675,136905372737756),(1677,139104933011676),(1678,316941969976580762539573641245),(1679,891425031574052344718489354278),(1680,96718677764131257345048623),(1682,2176963526717933445159),(1683,16174817463),(1684,16711688373),(1685,136902151078056),(1686,1121528813467566281),(1687,136904298856652),(1688,136904298856605),(1689,113261375774858),(1690,61479310120983581885907971940762877992),(1691,109411956121223638827786285),(1692,91276187042908412123127846),(1693,950361788171845811),(1694,139104530170069),(1695,139103322177736),(1696,1121531012490952889),(1697,1089998668676251814),(1699,309514329703889416103032922159),(1701,139104060121269),(1703,500916249596007452945182734355896176640080),(1704,1139547611231355037),(1705,626472924366146514227314466984),(1706,13429788193594314154028),(1707,936862535235256395),(1708,1010270902270517682980094640178),(1709,316947410622438425180424880170),(1710,7261399777570449922909246547361830),(1711,37783101250491923128770592),(1712,111830250545370408986271794),(1713,9298276025712023183453),(1714,9298140851200600817696),(1716,138553095626845),(1717,29319735037954830299922472),(1718,7600761188634916823101),(1719,108202661326189092844003375),(1720,85770296107069),(1721,136345952133207),(1723,138548934877277),(1724,11142315338119512449051),(1725,131955220553809),(1726,102816485367922),(1727,1080987064529297504),(1728,100065759207481),(1729,83569393999959),(1730,34155622684767196247613472),(1731,76473745663672971553325268),(1732,15033958529),(1733,1139543211104600221),(1734,136343804387383),(1736,136351656190009),(1737,792356585258650822265140641824),(1738,9298239962829606625341),(1739,138542827675707),(1742,85766269542459),(1743,8043708243427744768027),(1746,53174231592875126823705870541974265888),(1748,37782510950181813489213480),(1749,9298275991627162460221),(1750,1139547611231772845),(1751,36574175430877293685628960),(1752,38689869402176441069002778),(1753,6604510890821530615863),(1755,113643491624268673533354039),(1756,133603213615258),(1757,8855491110951476633678),(1758,139104060399773),(1759,109411734719758510718410799),(1760,7600761173241754034209),(1761,111829881506892948957519927),(1762,29319919406308679481688093),(1763,1139547607271710834),(1764,1139547610493157490),(1765,9003105606937009922230),(1766,1824007880823758854),(1768,108203104088588605979025455),(1769,132504104632488),(1770,886401642303803698614343491631),(1771,9150639005135377129515),(1772,128655343083563),(1773,1139544862251368629),(1774,15906685155),(1775,138554572284001),(1776,8855491099955487432747),(1777,8855301930079440609313),(1778,8855473044873370263623),(1779,9150512885652569923662),(1784,9298275991627162722397),(1785,9298086840441269624910),(1786,9298239962829606887517),(1787,9298122867041077305433),(1788,58491062446391488167112047417361137696),(1789,8486186877131357364311),(1790,9298240005716868702286),(1793,12550750365),(1795,316949224232528776009641082936),(1798,76171476923427309207920729),(1799,74962256266689967145156760),(1800,8855401009271242760281),(1802,13892821131),(1803,7896044216647773003834),(1804,1080992568866095151),(1805,7895909108658951888924),(1806,6641535016349532831883),(1807,810734254791213190),(1810,7342811698354348181614135569932316),(1814,37782510954696409776373792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567665,get4 s2567665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b745c482bf0c31 0x1bf65808b3a817b 0x2e2415f81db11ae 0x149405e877f0f62) (w 0x1734281857f0afa 0x13742a9841b0b9e 0x2884467861f0cbe 0x12c09987050d6e)) (q (w 0x1c0e03982f2817b 0x19ac46b86fd0c09 0x1c0c70385ab0712 0x14943d884b9067a) (w 0x9743bf8b89057e 0x154c05e825504b2 0x1b4411b85a309ba 0x1c1435b88390dda))) (q (q (w 0xc9c09986230ae2 0x1ca4041804b012e 0x2f60258648812f 0x4cc3f880731569) (w 0x11940ed4327845e 0x3cc48c433d8fda 0x11941518dcd0f0e 0xba419e81db01b6)) (q (w 0x20c51c835907fe 0x140c282857f0132 0xd0c4a040998096 0x26456e87a90f5e) (w 0x22a42e785cd064e 0x233c477861f0cbe 0x1adc42b88871442 0x26602581330e0a)))) (q (q (q (w 0xf2430c85c5156d 0xd0c4fe84650d0e 0x1ed43d887af0972 0x26412a82590f52) (w 0x20e444386d10dda 0x15c4025813310ae 0x35403987448133 0x202c3dc804b0382)) (q (w 0x23e429280990fea 0x188c2b8841b012e 0x8aa04bc23709ba 0x3ce4e8809980e6) (w 0x12c2b880f70a52 0x6ee1bb81ba8383 0x188c04b81c1046d 0x30fc2da40978e3a))) (q (q (w 0x25220e0c449089a 0x12c31181330836 0x2ccc69842378a4a 0x95452b42e9947e) (w 0x106c548874f137e 0x10041198660864f 0x20c12a83590efe 0xb342e681f10766)) (q (w 0xba42428575195a 0x4cc51088cf11de 0x177c1938b890096 0x4cc51088cf0836) (w 0x1cc1ce42338096 0x23c18f89bf0b16 0xd641c8840108aa 0x23bc20d807b1472))))) (q (q (q (q (w 0x23e422c81331442 0x188c04b82370466 0x37843d142338096 0x8de11788030eba) (w 0x1ed2174c05b0ded 0x188c11985e90bda 0x279c25585b48467 0x158c08043278736)) (q (w 0x70426782b3195a 0xc9c22e829d1346 0x251460f41018a5a 0xace0258d108383) (w 0x343a19ecc450a61 0x14a46368009013a 0x204034828f067a 0x2e246568223044a))) (q (q (w 0x4040e084491a52 0x188c11789a7090a 0x1a604b823300f6 0x8941ce809d15f1) (w 0xc9c22a831f051a 0x40622c8d2900f6 0x88c19e894709ed 0x26b418e828d051e)) (q (w 0x251451c84550ac6 0x23e46948101137e 0x8cc311822f00d2 0x12b42b54069812e) (w 0x8740dd40978b6a 0x29e42dc856b0ada 0x88c4e0816e8203 0x70604b83b28377)))) (q (q (q (w 0x1c72119c3910736 0x14a4388406980d2 0x1a6034872a863f 0xdd2193c34b1025) (w 0x13ec10a433d8ee2 0x52c289863d017a 0x20c11b82550306 0x14b4388851f0a32)) (q (w 0xf7447a83df0836 0x1a42368525067a 0x233c28f83a2817b 0x8240678a050cae) (w 0x1fa439c87ad0eaa 0x4cc20d8525017a 0x325c03483df07ba 0x147461740bd80d2))) (q (q (w 0x33c04a8796842b 0x202c3a0875d0412 0x60c18642378f6a 0x14a404187110296) (w 0x1d3a186c04b0266 0x30ba19ec8f50bbe 0xf7c11b88f5061a 0x85610a83dd067a)) (q (w 0x1d5410480cf0e85 0x8543f487390f5a 0x23d41ef81330836 0x12c05e806907ba) (w 0x253205ec069192e 0x85628f85710bbe 0x8543f1851f0ff9 0xf7420d85250da6)))))) (q (q (q (q (q (w 0x856034852d0e22 0x1f2c3a885e70bbd 0x140471242378f7e 0x147438587110eb6) (w 0x1d742bf857d0a46 0x1bb40ff84b90b5a 0x1cb43a587d90d86 0x288441c87610eb2)) (q (w 0x12c09980f70bbe 0x1d843d18804861b 0x179c291851d12be 0x8dc117830d0ae2) (w 0x147428087e2846f 0x130425f87e51142 0x16bc703857f0afa 0x1bb40ff8b7f0b9a))) (q (q (w 0x288441c8785119e 0x1f842f3825f01ee 0x8dc3f487390eaa 0x325c4d282150602) (w 0x106c1ee83df017a 0x12c03483b50266 0x85603983f8817b 0x1a405e88f9072a)) (q (w 0xc361f587f0846f 0xf941da82950691 0x2f411b871f0e2e 0x27843ef433d80d2) (w 0x106c19e87390f5a 0xf9405e83b50266 0xcf60258069046e 0x374a1a4c18d02dd)))) (q (q (q (w 0x12c37f43759982 0xe7627d897c8713 0x106c69483750711 0x1c7c1da85eb0266) (w 0xcf403480bd046e 0x1efc1a187e480d3 0x38c1108290817b 0x1a3a11bcb9f118e)) (q (w 0x1a4395429185be 0x19fc2e4875a80d3 0x2eca19ec04b0266 0xcf21bac07b0106) (w 0x12c0998a2111de 0xe261ac871d067b 0x268a1d1c49306ea 0x8bc38c83a30712))) (q (q (w 0x113c223844b0836 0x17cc3e5438980d2 0x94c49043a38f52 0x1d84402895f012a) (w 0x1c5c025822f0be6 0x1fa42f987ac87d7 0x106c29183ea88ab 0x338c3da43eb889e)) (q (w 0x11541f5846591fa 0xe2603483890746 0x1fbc4028a1f0e7d 0x12c42b867f110e) (w 0x1f7c600884087d7 0x278439a44c18096 0x1ea40398de709ef 0x4cc281c41b0f82))))) (q (q (q (q (w 0x106c1f545058096 0x1ce460089e087d7 0x144e02587ad0fbe 0x19fc28cc8790fdd) (w 0x240c20d851307d6 0x158e20d890e87d7 0xd64282807307d5 0x4cc28f849306ea)) (q (w 0x3421f5c389045e 0x1ea43a887c701a6 0x12c48187c10f7e 0x168e54987568a0b) (w 0x23bc4438df90fde 0x12c0998a2110ae 0x171628280731206 0x1f7c3f283431989))) (q (q (w 0x141409985c50fd2 0x205c3ab45c58096 0xecc04a829f0eba 0x23bc33d835908d2) (w 0x4cc5108857067a 0x146219ec04b05be 0xcf619e851980e6 0x1eb43aa80d30fbd)) (q (w 0x14142e2833d0bbf 0xfac1c4841b1206 0x140e0258502867b 0x1fbc401851916c1) (w 0x106c42b867f110e 0x268c1ac89030096 0x4cc281845308a2 0x1cc40884c08a07)))) (q (q (q (w 0x4cc20d85030fbe 0xcf41f583891206 0x158c38c433d80d2 0xd641c489030266) (w 0x8bc19e849306ea 0x16c2b9433d8e3a 0x216414143759766 0xe26099814b10aa)) (q (w 0x3bc1ac881b1231 0x1d3c3da877f0b92 0xe2402587b10f72 0x187c32f8a2111de) (w 0x12c09987050d6e 0x1c4428e80730106 0xcf4292841b0a52 0xfae28e84648713))) (q (q (w 0x2a5a1c4c33d0712 0x93c28e87f1103e 0x17040998283050e 0x20c46844c18fea) (w 0x20e432f86ed0982 0x4cc2a985250c3e 0x113c3d78903067a 0xe261c4804b00d2)) (q (w 0x14a43f28d850e21 0x1d5412981330a3a 0x1f7c0258069089e 0xe2619e83890f5a) (w 0x35ea260c2970cd9 0x240c20d82eb0a3a 0xcf4099804b08da 0x2a242e443898712))))))) (q (q (q (q (q (q (w 0x140e02581330eae 0x106c51c8359115e 0x1a5c2e4870e8a0b 0xecc1ac813310ae) (w 0x13040258485059a 0x1a420d85250a0a 0x113c38f4505867a 0x1c7403485050a33)) (q (w 0x1c5a282c33d07d6 0x60c1404563852a 0x141423688b88b8b 0x1cc32643898712) (w 0x1ec43dc87b50972 0xfac041846d0712 0xcf4282851d0a4a 0xb545b3433d8266))) (q (q (w 0x161c2da88af0713 0x21cc31a893a87d7 0x1ec2c388dd0106 0x1a419e83eb045e) (w 0x15b41bb86f68a0b 0x2ac4267849318ae 0x16d446e822f0a0a 0x1416034833d0b0e)) (q (w 0xfac260851d137d 0x1ed2311c5250b0e 0xbac31ac5f50bf2 0x12c099871f1af6) (w 0x2ac426980730ac6 0x106c2828623089e 0x1a419e85870b6a 0x1cc041822a867b)))) (q (q (q (w 0xcf45bb85d48a0b 0x2dcc147462380d2 0x1a419e86230c7b 0x163c282833c8c47) (w 0x1ca2311c0690c46 0x1fba324c7250bde 0x1c44093895f0be2 0x1474079464d845e)) (q (w 0x188c19e86578a52 0x1a1e28e86488cdb 0xcf4311866d01ee 0xe441d946238096) (w 0xc7426784ad053a 0x38c5978b230926 0x16d408d8101043a 0xcf4311858711ba))) (q (q (w 0x22ba080c069045e 0x37043d4433d87b6 0xe542608214895b 0x404034833d042b) (w 0x15ac0938bc28c47 0x148c1ac85750e22 0x288433f883b0d86 0x1fbc65f87c10266)) (q (w 0xf6439d82090096 0xed420d87f50f5e 0x113c48184530202 0x2102336c0690c46) (w 0x240c1ec83b50ac6 0x114c025841b0266 0x404034866d089e 0xf64289466d8c46))))) (q (q (q (q (w 0x113c229851d0cda 0x1a4099841b0c46 0x168c3e045138202 0x288419e88ef0fde) (w 0x168e02581330836 0x1d72311c0690202 0x12b44fe87b501a6 0x1ed2336c04b1082)) (q (w 0x19b431146d390b2 0x11941da81330836 0x28a2311c1010a26 0x94c1ac88471426) (w 0x1fc428187ed012a 0x4cc3fa87af0eae 0x1494336804b08ca 0xed4099841b0c46))) (q (q (w 0x1a419e851308ca 0x1dc3c245038202 0x1aac32f828303f6 0x1d54069825308ee) (w 0x140c3f487ad0fbe 0x106c19e84c107f2 0xe541da80690266 0x12c28984650202)) (q (w 0x65c330878680ef 0xd642ba856f0106 0x4cc20d867f1076 0xfe602587ef0f82) (w 0x140e034851900ed 0x378c4fe84f70f51 0x12c1da884107b2 0x119408081330836)))) (q (q (q (w 0x1a403b84530a26 0x64426d40778a06 0x25f4559810501c6 0x1a5449d86c50b1e) (w 0x2254234825b04ae 0x32fc180831d012a 0x130422b87570c9a 0x206419e87c10fde)) (q (w 0x106c29187110b46 0x1dc08083950b82 0x416025853300d2 0x3dc1fc81ff0f0d) (w 0x8aa12bc04b0fea 0x96e1468b771a96 0x41603485190209 0x41419e89010b45))) (q (q (w 0x1cea1fcc0690202 0xfe455883e304ae 0xed4082833d1202 0x41603480770202) (w 0x1b442ea84f91535 0x381c41c857503e2 0x14943f6881f108e 0x1fd428e89010fe2)) (q (w 0xed40998105067a 0x12c03480770202 0x11b410a8100820b 0x20c12d4215820a) (w 0x114c1ec807700d2 0x95e080821500d2 0xa3c115858f16e5 0xf6412b890101ee)))))) (q (q (q (q (q (w 0x1dc080821508a6 0x12c082846d00d2 0x73c275856c84af 0xa34115858f1a96) (w 0x12c236890101ee 0x854229851d07b2 0x404034810504ae 0x24ea03bc71d00ee)) (q (w 0xf740348587072a 0x1a4558810100ee 0x1a6080807707c2 0x1eea03bc04b1045) (w 0x40647a88130be6 0x1162082cc1f08b1 0x147c6174215865e 0xa4210ac459042a))) (q (q (w 0xd643608a5f090e 0x99c407860f0df2 0x1e9c3a687930f42 0x95e08087950f3e) (w 0x96e025814b153d 0x1eec3da86fb0f65 0x96e025810104b6 0x36541c58daf1b55)) (q (w 0x23bc528432f8096 0x1ecc51082df106e 0x1da412d832f0f52 0x20c02581010836) (w 0x95c296871108ba 0x116410a841b00d2 0x2241b887b284b7 0x1da40258837011e)))) (q (q (q (w 0x96c3b880830202 0x1164236852d020a 0x106c034821504ae 0x124c4188c1e820b) (w 0x1f32082c459020a 0x22438b42579ada 0x1b0c2ba8a5c84b7 0xb7c5108c5b0cfe)) (q (w 0x416039810486e3 0xf541d984b11471 0x2a44082839113ce 0x1a438a410588b2) (w 0xf561c88a668717 0x381a197c32f0bc5 0x1ee43da87b105e6 0x30c30f865f065e))) (q (q (w 0xf7c041804b0202 0x14a43888c1f076a 0xe2c28e845908ba 0x1164082852507aa) (w 0xf7c12d41019522 0xf540808c1f065f 0x116454881050a4a 0x4161388cd68203)) (q (w 0xdc2080c1010e39 0x8543d0885f0096 0x1e7c3d387a50bce 0x1a420d87990f2a) (w 0x20460d8008842b 0x15c4193437180f6 0x8561b88214864f 0xf7c70381ff0e61))))) (q (q (q (q (w 0x14a44d38767076a 0x1e743d0877d0096 0x12c19380f70f4a 0x7fc07781e286e3) (w 0x1d043fd878d07b3 0x12c30f86431016 0x19a464c85ce87c7 0x13142bf857d03b6)) (q (w 0x24d441d87590986 0x12c41c86f91c0e 0x7fc67d873c87f3 0x106c50083f88963) (w 0x239c4db43f98186 0x3334279808103ca 0xf8a275c0c30f1e 0xf8e1da80c307f2))) (q (q (w 0x20343c884b11c0d 0x121c27583e31002 0x1c1432186b71062 0x14a438883010c3e) (w 0xc9c07b80c308ba 0x12c22c83df076a 0x40428e8371183e 0x14941ea845d00d2)) (q (w 0x1a65488459042a 0x1a41ee88f3183d 0x1caa080ca9108b2 0x226a10ac7170bda) (w 0x1c92119c3dd0466 0x8cc60f43278bd2 0x1a41ee8a910202 0x325c451406988b2)))) (q (q (q (w 0x8ce33f87ee8203 0x181c5d381971185 0xd643828a390ae6 0x1ebc3f687870466) (w 0xe2a1b8c04b0926 0x1a603483d599ee 0x1f343e28dbb09c9 0x15cc518886487c7)) (q (w 0x29e05380be87f3 0x1cd406a8acf0081 0x1f043d487c70f02 0xc343fb44598096) (w 0xe441ca8a38861b 0x12c60fd886888bb 0x13ae3fd80ef0f19 0x13de6ef8d7f0fed))) (q (q (w 0xe6c592811b1969 0x12c38245038722 0x144c30381e28a27 0x266439080ef0a33) (w 0x1da428f871100e6 0x17cc39445718a46 0x1c4c2b885a38e2e 0x1c8c33f871c8ae3)) (q (w 0x14b43b484650bc7 0x106c19e89a306b2 0x15c438c84470896 0x2b4630460f80d2) (w 0x178a1fcca3107f2 0x119429883f906b2 0x1a420d833d0926 0x183c38c85710716)))))))) (q (q (q (q (q (q (q (w 0x12b433e43f997ee 0x15c602587c10f96 0x1fc434f80731bf1 0x12c4818daf1072) (w 0x91a2f1c41b0216 0x23bc234808f1b66 0x183e025841b1442 0x183c3ad80d30fdd)) (q (w 0x178e48181fb0bc6 0x188e1a180d305d5 0x12c3b0880b0fea 0x19342f1871c8c9b) (w 0x24b22f1c9030836 0x1ebc3da89fd07a2 0x15c420d85e30f72 0x147c1fc838b0836))) (q (q (w 0x1a6c25845e38e26 0x12b4371870502f2 0x1f2c3c087c3196e 0x12c48187c10f52) (w 0x21041ac8a3a8c9b 0x1c8c336c04b0cfe 0x266234ac41b0cfb 0x1eca307c60f00e6)) (q (w 0x183c360c75b01a6 0x240c20d83710d2a 0x1c44326838b0e3a 0xc5c18e84c10a46) (w 0x1a42498ac108ae 0x19b21b8c5e307f2 0x1e1c3c5877f01a6 0x19341b887850e96)))) (q (q (q (w 0x130448185230e22 0x115c18e83170836 0x1a42f184931582 0x28ec703437187f2) (w 0x23443f8823306b2 0x12c48187f50fda 0x1936481867d0467 0x16bc13083cd1701)) (q (w 0x61c32f88290506 0x26c435586a3030a 0x1f7c25c81fb16c2 0x1fa43d687e10fca) (w 0x986481864d0eaa 0x106c30786c10465 0x130413085df1206 0x124c56084570602))) (q (q (w 0x178c1b8857100d2 0x8ce20d838b07f2 0x1e1c3bf86230f19 0xdc42b882330e96) (w 0x12c1fc89030836 0x12c2119c38b0186 0x1c8407787290972 0x264c14386590e4a)) (q (w 0x1c4423280731332 0x8cc292851d0a52 0x222130c7130e2e 0x1da4130871700e6) (w 0x1f02119c2330a52 0xf541194261895a 0xc064e8822a8467 0x3ce296851f01e5))))) (q (q (q (q (w 0x3cc249899b0131 0x26603482330716 0x262079c04b13f5 0xfaa04cc2330cae) (w 0x45c08c423387ba 0xdc61ca85028233 0xe563e0863508b1 0x161c1c583711275)) (q (w 0xdc603480990466 0x2642c3845d1275 0x24ea1eac4c100d2 0xf941ea81c10722) (w 0x2642c3823306e2 0x25e431e41c180d2 0x237408d821d843a 0x152c2ea831d15fe))) (q (q (w 0x1a404c85870382 0x1d404680a68383 0x564475877b0372 0x134c6a881750926) (w 0x161c57f85b5099e 0x13bc5fc80e280eb 0x135c03a84ed0a22 0x2ac42c384531aa2)) (q (w 0x135c2da84d3043a 0x2c8c5588aff1aa2 0x2642c381c108a6 0x1a604180690716) (w 0x1d657a80710459 0xc654c8031194d 0x1a451c845d0575 0x26602586f0811b)))) (q (q (q (w 0x11ea053c04b0749 0x12c23b41598096 0x87602584028383 0xffa119c04b0801) (w 0x12c23c42bb8096 0xdc60258474863b 0xeaa1c5c04b0751 0x12c1d343a58096)) (q (w 0xea60258404874f 0xcb2194c04b0651 0x12c488432d8096 0xf5602588408757) (w 0x19821f2c04b11c5 0x12c51643eb8096 0xffe025883a87f3 0x2882200c04b0c3d))) (q (q (w 0x12c42b44038096 0x116602585e4880b 0x2a8222ec04b1455 0x12c57d44658096) (w 0x50e025814288eb 0x9b223bc04b1085 0x12c5a1426d8096 0x11ee02585c888f3)) (q (w 0x2112256c04b154d 0x12c58944b18096 0x140e02589e089af 0x30b22b8c04b130d) (w 0x12c17545c98096 0x177e0258cae85d7 0x33222f1c04b0dc5 0x12c66245e58096)))))) (q (q (q (q (q (w 0x187e0258cd28c1f 0x137a311c04b1a05 0x12c32044df8096 0x18f60258a348c6b) (w 0x3472320c04b1abd 0x12c6ad464d8096 0x19660258e2c8caf 0x2312330c04b17a1)) (q (w 0x12c5b6466d8096 0x1a5602588268cfb 0x3712355c04b1bf1 0x12c6d746c18096) (w 0x1bc60258d848dc7 0x2afa37bc04b1b61 0x12c0d746fb8096 0x1bf60258e06835f))) (q (q (w 0x1b5237fc04b18b5 0x12c12046d58096 0x159602585648483 0x288a381c04b1269) (w 0x12c07b47058096 0x1c2e0258b5081ef 0x2962014c04b0051 0x12c06347438096)) (q (w 0xce0258032818f 0x14e2259c04b0965 0x12c42745398096 0x1d9e0258a488e8b) (w 0x2bda068c04b01a1 0x12c24d47698096 0x2364d9808c8097 0xe2a24dc4d516e1)))) (q (q (q (w 0x1b3c54647718d12 0x2b6c1f3847e8d9f 0x1dec2a485b48ef7 0x1c9c56d83e70b12) (w 0x10f460e8a8c8a93 0x22ba3bdc587088e 0x1dec1ee85b509a6 0x97c3ce477b8b0e)) (q (w 0x241c36747978eb2 0x30744f389b300d2 0x85424d888f0a42 0x126e39385490ef6) (w 0x307454685b30519 0xf9c393877b042a 0x1bcc2a4849b07ba 0x126e2a4849b07da))) (q (q (w 0xcae16f832b0fa9 0x15263f08bef0f9d 0x2baa193c3270e55 0xf3c33546cf887a) (w 0x322449c43cf8796 0xd341b188ba8de7 0x2c6c15c84b486c7 0xc3c29f42b989a2)) (q (w 0xd1434f86d1063a 0xcec20f831c861f 0x33e40848166896b 0x7cc12782808ef7) (w 0x47c092860101b6 0x5ac0b480e701da 0x9be137865f0c62 0xefc202888706e1))))) (q (q (q (q (w 0xc644d546018be2 0x197c37c8ae28633 0x4cc12a8401049a 0x233c20147a38bda) (w 0x1bc613886f08fb3 0x41222ec12708b9 0x2d6c3d647fd84ce 0xcdc2938c72901f)) (q (w 0x205e1b080f29023 0x282a40dc3610751 0x3f4388412b8256 0xbee18982fa81fb) (w 0x1e82189cbf9124d 0x17dc39248238346 0x20c638b8521104f 0x20e640285f30f65))) (q (q (w 0x11a241dc8f70f55 0x26a43ff48418d2e 0x210e6c487b10be6 0x21166c483e70b45) (w 0x21146c4847d15b5 0x21166c48a6d08fb 0x8f2423c5e30e51 0xbca0a3c14f028e)) (q (w 0x10f457942f38296 0x176420d82ba909f 0xd8434184f911de 0x115416f8ae10d76) (w 0x2694421883b109e 0xe8c6c483b5042a 0x2d521d1c8391062 0x147c1d144558896)))) (q (q (q (w 0x211410a84550a3a 0x2d9a1d1cd890e4e 0x36241d1821508fa 0x154c24d85a28747) (w 0x1c5a1d1cd890746 0xe8e1d18455904e 0x120223ec4ab0925 0x315c2da449b889e)) (q (w 0x34fa2d1ca4d0957 0x2abc1194683911e 0x1aee0cb808f0abe 0xe8c22a86831b11) (w 0x93456a4215842a 0x11560568bd88747 0x1df2413c85d0e45 0x20c666f879d0cda))) (q (q (w 0x175a41cc3610465 0xd841d2483b8882 0x1e6c38387569087 0x1952422c2150f5e) (w 0x21661418857849a 0x217e66382950f5d 0x21a62c98bf90b71 0x2182439c60908b1)) (q (w 0x218622c83a30c12 0xe8a43cc6890749 0xcac194488f8306 0xcae5e784028653) (w 0x2e5a44ac9c308b1 0x2e241f448978026 0x10840e0489b98ba 0x19603280c09147))))))) (q (q (q (q (q (q (w 0x289a060c6c508b1 0x22a627d85e9049a 0xc4a45ccb0311b9 0xc4e0a881571646) (w 0x5d2461c34302b1 0x131a462c0e10b26 0x77468f44c7821e 0x23ce33d840491c7)) (q (w 0x2fe449f850d10d5 0xb7c44a450d9a96 0x1024030837a90d7 0x147464940618722) (w 0x1d0a0d8c1b101c2 0xb7c1d44743922a 0x1e143c0878b06c2 0x1f663ec85ce912b))) (q (q (w 0x1ec247acdd902d9 0xef433548f7948e 0x25ac3c448f9876e 0x1baa47ec78f0bde) (w 0x309414646eb91e6 0x10cc1754903851e 0x1dc4202490f8bd6 0x4cc23b4771854e)) (q (w 0x1f6612a87d89223 0x2ca248aca0b014d 0x9ac2ff43db87b6 0x10a43ad426984d2) (w 0x304274426b900e 0x1e940fd87928183 0x248609e82489233 0x1ca2496c18302cd)))) (q (q (q (w 0x160249ac70d03fe 0x9543ec85cb071a 0x240a2c0c24d0df2 0x27c124828d127e) (w 0x25062278482927f 0x144a4a2c13d1431 0x35ec38f49499756 0x256e1a1863c929b)) (q (w 0x1f143e185db0f79 0x1fb23e4c7bf0f92 0xe3c2dc491b9236 0xf5403383a692bb) (w 0x267a4b3c5130d0a 0x2d6c38e496b8306 0x210e153884292ef 0x25e64538b6f16cd))) (q (q (w 0x2aaa407c80f0f55 0x133c07188af17ca 0x2f92268cd4309a2 0xc4418c49878896) (w 0xc6643985408623 0x1f8a439c07f0365 0x1d6a3f3c7e717da 0x119c3b7498f97da)) (q (w 0x1ddc3b687750ee6 0x1c843b8871a88cf 0x144c37087c90edb 0x119e29084671822) (w 0x38c43981351431 0x6d40d68b7509aa 0xd423341ad83d2 0xed4124813d0a3e))))) (q (q (q (q (w 0x11542a588ff042a 0x148c04180ad035a 0x21cc00181b5032e 0x8546088404806b) (w 0x1fc41868848827b 0x1fc20d6c2150f5e 0x2b446944679c22 0x11523b7c87309ab)) (q (w 0x20c00185310572 0x21cc01a876f092e 0x2b446d81b503da 0xd843f3403590e6) (w 0x1b543df42b98abe 0x21cc4a28034892f 0x1dbe1c9837e806b 0x1eea3b9c13502b5))) (q (q (w 0x1eba3bac80d0306 0x35c4395477797e2 0x2662f880988fcf 0x2126233834318a9) (w 0x16f2439c2c919dd 0xe2a469c21907e2 0x13244c449998782 0x178459f80f68993)) (q (w 0x132438887131822 0xb3a264c7190a5e 0x161c5b942cf875e 0x178646280e2875f) (w 0x1ca233cc6790e55 0x1c7a2f3c72b0bce 0x278a4c4c7290be2 0x1fc540800912e6)))) (q (q (q (w 0x176c3d6499b9922 0x1ecc3d887ab0f6e 0x268e07089268f6f 0x26b621e89a51871) (w 0x20ea4d8c3bf1065 0x7022c8c2990b22 0xd40f7483b877e 0x270607c821703df)) (q (w 0x8441cb8985095d 0x133c22043978902 0x26160c18de0895f 0x6c24e1c5870ad5) (w 0x17ac12041b18a46 0x273e2218b548483 0x1b723edc43b0fb5 0x17dc08246dd8bda))) (q (q (w 0x214613b8850820b 0x230a451c5eb1145 0x17c401448c38bea 0xbc648482f08053) (w 0xc3a2f8c5f70ff9 0x4cc383430f8bea 0x1c1e138892c8bef 0x1c2a360c1330d81)) (q (w 0x4cc3ec470b8bea 0x1436070850c8fb3 0x1c122f4c5e90dfd 0x17bc3a246ff8bd6) (w 0x19c605686708e0b 0x36923a2c2711b25 0x17e429c427184e2 0x6be1a581ae8a73)))))) (q (q (q (q (q (w 0x1da2068c0d301a1 0x854142434b8be6 0x5c167428584f2 0xa62cf8028859f) (w 0x18ba2f7c5ef0df9 0x17b43ec45f384ee 0x18be1078d528bdb 0x6ba259c5f50965)) (q (w 0x17e406841af8b3e 0x17e642a874881a3 0xaba04cc3bf0131 0xb7421b42af893e) (w 0x127e49288e0886f 0x26b237ec25d176d 0x1474501436b86d6 0x84456d8351071e))) (q (q (w 0xea42ac8c8e86a3 0xca619485488753 0x3de07b8d270c91 0x3da2a4c5f50e3d) (w 0x243c70d40f7967e 0x25222fac4771bee 0x1da63f687f31236 0x24323eccd7707a9)) (q (w 0xae619586df0572 0x1ce23f9c2e90add 0xc741e08df70842 0x25a3fec3a102b2) (w 0x8243d240978b12 0x7fc1ff49098e62 0x24b64e080e2921b 0xdde1bb81b90ae5)))) (q (q (q (w 0x21aa4a4cc4f0fd5 0x1f7c3e087ef061a 0x14c5a544f789ee 0x1fd440f8b7890d7) (w 0x1df24d6c9010fe2 0x7ec40549199232 0x202a4e0c78d0f6a 0x27463e587f50966)) (q (w 0x1f324f0c1fb0db9 0x29a4f1c7bf0842 0x2f6c20c40a7854e 0xd5c1bd49e5882a) (w 0x27b66f287c686af 0x1ea21cfc39f0e3d 0x1e824fcc7b50686 0xbe44b149fb8686))) (q (q (w 0x224e44983731462 0x22f20a1c3050285 0x10aa45ec0cd00de 0x258e0e08159067e) (w 0x8ec11c80210259 0x2ee16380ba825b 0x22061ee88810119 0x177247ecc4111f9)) (q (w 0x153c26c4a0b9a82 0x25a440242d585aa 0x30fa26cc7b30f16 0x2e8c2a7c44b088e) (w 0x284e244872092d3 0x3744b482d50909 0x254124879e85ab 0x2c8c3934969811e))))) (q (q (q (q (w 0x1c4a50fc1571433 0x11ec34986e1179a 0x2f32510c71d06c2 0x1d543a581a312a2) (w 0x16d42ba8a210266 0x10f4227841b03e2 0x254607b82d51746 0x16fc2ba8a210e1d)) (q (w 0x113c20d80f712a2 0x2e8c21e8a1f05aa 0x7c442b82808b7f 0x4cc16a81790b7a) (w 0x215e10a871704a6 0x1d2c1b081a30655 0x10f422788570eaa 0xb542da85751746))) (q (q (w 0xe8a42bc2150266 0x5e43a7872d17f6 0x8540998ba3089e 0x215c2de81f111a6) (w 0x25440b495185aa 0xe8a510c1330836 0x288439c87ad019e 0x234c2de81f112a2)) (q (w 0x4cc2df821510ae 0x10f450f82d502f2 0x10f438e45bf9746 0x12243cf48579746) (w 0x216c29685291226 0x157c2ad8197048a 0x25a242dc0f70e2e 0xaec16c82df1356)))) (q (q (q (w 0x91405542338466 0x157c42d81970512 0x1a64349865f0dc2 0x85426487170466) (w 0x17e43d0428981ee 0x271c3ca87930156 0x23bc04782330492 0x100420180f30cbe)) (q (w 0x3dc10a8b230512 0x5440bc885706c2 0x16d42ba844f0836 0x7c446981571746) (w 0x1aea055c2d50b7a 0x1d54124824506c2 0x106c0a880ab0e9a 0x16d42ba843d089e))) (q (q (w 0x268a055cba305aa 0x1c540ab8b2302a2 0x1c6c50f85bf0156 0x22bc16684848157) (w 0x55c59180ab157a 0x2ae5d1843d088e 0x291a0a8c77908d1 0x18fa119c2a70912)) (q (w 0x2ac115428989f6 0xaee07b80e1051e 0x1ea208dc5870235 0x1f12166c75104a6) (w 0x1de43a142d5824e 0x49c33e455f842a 0x17e607b87128b7f 0x1eb231fc0f70455))))))))) (q (q (q (q (q (q (q (q (w 0x1ce2349c73903f2 0x1f3c3d687e900fa 0x261c1c1407d842a 0x200c2ed87fa8707) (w 0x1a663eb88090fca 0x120235dc1830a7d 0x175c07083831192 0x37422a8c488707)) (q (w 0xe0a3a1c153174a 0x1d0c2cb89a9114a 0x31f23a1c98701c2 0x10f44c38511026e) (w 0x2ac3b947798706 0x9e4c380271352 0x2ac0b885b303dd 0x924013803702b6))) (q (q (w 0x165c2ea85310262 0xe0c227898701c2 0x5da013c7430ef2 0x91429881ed0196) (w 0x8cc3f040378492 0x5c63f487e30f9e 0x9c0ab8153006d 0x2bb2013c7430ef2)) (q (w 0x2ab41954037934a 0x106c6078361102e 0x15d407b82150a5a 0x55e38d8383004e) (w 0x86c15a84d10459 0x115407f800903ce 0x924047871b102e 0x55c43a8245174a)))) (q (q (q (w 0x9c20d80dd01c2 0xe0c45780f7042a 0xe0c21e871d0e4e 0x55c01b88ae82af) (w 0xe0c21e8987004e 0x22bc4ed8c34804f 0x145c4d480ab088e 0x261c1c18027164e)) (q (w 0x245918074804f 0x329c0188c9102a6 0x128a013c0f7004e 0x3dc3a74037855a) (w 0x1d60ff82090e96 0x11ea0abc1d50bad 0x5de1b08b5b11e2 0x19f20f3c99d00d1))) (q (q (w 0xf5210dc09504a6 0x1d4396422d9906 0xab6161866a80eb 0x7dc5c38d390bfd) (w 0xf42f942b583e6 0xc2c2714383824a 0x42425243038606 0x114469e41098222)) (q (w 0x19540ee865288a3 0x49c12686350cc2 0x372c2dc44d184aa 0x1e7c244879c89c7) (w 0x19f6613878a8b2f 0x21423a1c3bf08ed 0x19ec1964773824e 0x138435b8d6e8ef3))))) (q (q (q (q (w 0x23cc19685f30a26 0x33c40f1432d854e 0x1ae4252848f0d66 0x1386200864308b2) (w 0x5ba404ca11073d 0x4665cd80e30232 0x22e446e89a905ad 0x15dc5e6416f8b0e)) (q (w 0x216e210860090af 0x1c5a452c0131421 0x19cc17348b981ee 0x2eb2173c307029e) (w 0x19ce3f887ef1236 0x1caa464c1790745 0x234e38e87291ac2 0x1c8a15cc2b90805))) (q (q (w 0x23c638e87210bb6 0x1cea4a8c9930745 0x19043fb4969976a 0xe9a4c3c79b0fe2) (w 0x5e40ad4a1f8d12 0x60c385415b850e 0x27d402e8d048e17 0x14dc2f641b5836a)) (q (w 0x179229bc6ef05d6 0x60c13c8c1110c2 0x21866118a308bcb 0x172a4faca531349) (w 0x1202510c2810a6a 0x1dca511c4831a16 0x112c2eb4a2582f2 0x1212513c9a90b0e)))) (q (q (q (w 0x1fcc2dc4a2987ba 0x28e21b6c36d0b12 0x323c1f147f393ba 0xdcc49e89f293bb) (w 0x28ae36e872a927b 0x2bfc14e80970765 0x28b66fd87ec812f 0x255c03f80ad0dad)) (q (w 0x28be6078abb17ee 0x28bc07b80c31575 0x1cec41e87f48187 0x5443e0483d8f0e) (w 0x108417541518fde 0x1ba42c045eb8bd6 0x9b459c85550b03 0x1b1427d8be109ca))) (q (q (w 0x22a4200860d0c3e 0x1602517c13304aa 0x14f22c0c1331672 0x9b45178555113e) (w 0x1b143048be109ca 0xe34200860d0c3e 0xc2409982551152 0x2a522aac4fb0bda)) (q (w 0x7dc18485550592 0x1824329863d0a7a 0xe34200865f0c3e 0x17b409982551152) (w 0x4407a42c989f6 0x3d669489028023 0xfaa05fc1d3017d 0x5ac69285559402)))))) (q (q (q (q (q (w 0x2a74200863102d2 0x23665cf88d8913f 0x28be62e89b307d1 0x345c21d8d2d1365) (w 0x107419f866a9463 0x12d41e783d508ee 0xe8a51ac405110e 0xe2a102c17f040a)) (q (w 0x2ea51dc2a7077e 0x1bfc48788590c26 0x1af205dc433080a 0x169e08882cb0b4e) (w 0x236a185c30b10a5 0x7fc0f14613813a 0x214e1e3838a8d7b 0x9e09880271345))) (q (q (w 0x98c45481cb10b1 0xf1c1a54a3f9672 0x10f420a4a478412 0x293604a874e9493) (w 0x13ec272811d0491 0x67c1af856094a3 0x1b1c36485fb0cca 0x43c29a850b1566)) (q (w 0xb1400f800f029a 0x18c463c816d0cc2 0x1b7c22c86b90802 0x122406083070806) (w 0xd7e12f85de833f 0x15ba285c5771151 0x3022332c39b0722 0x153c47d46c791e6)))) (q (q (q (w 0x333c4d9454f9a36 0x95432786dc8d93 0xa4624482908c9f 0x6ec15d886901c5) (w 0x1b2403441bb81ea 0x18b436783548d93 0x2cbc249462d862e 0x153c2c38b2109c6)) (q (w 0x1c9a271cd0901ee 0x2ee439346cf89da 0x2e6c2c7813a90d3 0x63c0c6818b01c6) (w 0x20fc071413b851e 0x62e147818f031a 0x4ec0c581311345 0x1524392413181ee))) (q (q (w 0x3dc48189a28277 0xc4c115418b81c2 0x38407b828d051e 0x9140378864831b) (w 0x38460d8903031a 0x13bc08c418b8316 0x2c8c0ba849109da 0x152c0c580f70b0e)) (q (w 0x73c66a828a8233 0x3d4122418d81be 0xc4e48189268517 0x1754145818d01ee) (w 0x164c189418d8a96 0x46409880f7031a 0x63607b83008233 0x1fb43f884b91079))))) (q (q (q (q (w 0xa2e48087f5105e 0xd8439c83c70fd1 0x702180c38b074a 0x14340c643139906) (w 0x46407b822b0262 0x4660c5887d051a 0x62e22489db1a61 0xcf6341833d15d1)) (q (w 0x10f429083510d05 0x33431c8d3286a3 0x164043444981ee 0x13b607b8449016a) (w 0x19e2046c51f0119 0xa3410a450d8a96 0x644525828c8a93 0x164e19382150326))) (q (q (w 0xa3417481190429 0x1a2174c593042a 0x26222c9c82d0a42 0xa3c10a46798a96) (w 0x104a174c2e9105b 0x21b4393483d887a 0x38c6948214907f 0x85441681910326)) (q (w 0x15cc39345e78bce 0x85433c85e68ae7 0x2dac535882c8cf3 0x2a2c2b7486d842a) (w 0x2da44f7844700d2 0x271c19182e90b1e 0x145c07185e70cf2 0x13b2223c5e710da)))) (q (q (q (w 0xc8c4a08b9f067a 0xba464980e30a9a 0x19e4416851702ba 0xba610a85e7138e) (w 0x11fc4d28595109d 0x38c174843d13de 0x145c28a882d0a9a 0x19e44e383230bce)) (q (w 0x352c14642e9888e 0x152c5c885d50b32 0x111c10a85e70cf2 0x3dc65d42e985d2) (w 0xba40c9882c888f 0xebc39342e9842a 0x13b61748648875f 0xd6424385590ae5))) (q (q (w 0x23ac23e8b1c8a2b 0x88c146447d8e4e 0xc9a2a6c4ed042a 0x153427682e90bc2) (w 0xa3c2d98b728a9b 0xc9c10a82250576 0x13b41748215051a 0xaee174813b0a9a)) (q (w 0x6545058b650155 0x376a055c11719aa 0x2ac14741178b1e 0x854193815d051a) (w 0xaea055c2bb0a3a 0x287a055c0ab0d0e 0x64c5ce42bb86b2 0x1434055813a8327))))))) (q (q (q (q (q (q (w 0x1c9a09dc2150156 0x4ec4c442e990f6 0x63c32440ab8156 0x8540558711105a) (w 0xc9e46387108277 0x152410a8a170275 0x8540558711118e 0x150413f87028157)) (q (w 0x93436884c30682 0x186467a413b8156 0x2ac1408203040e 0x1cca10ac66b1672) (w 0x256c3d04341852a 0x13b63d3879f0f2a 0xc62286c0ab0b89 0x300c40143198156))) (q (q (w 0x153647b87b48a93 0x4340d181f30259 0x156608c8714825b 0xfaa2aac0ab0aa9) (w 0x65c2aa43eb8156 0x17e44a38277048a 0x3322aac0e101ba 0x39c4eb845d011e)) (q (w 0x155438a81270cc2 0x5e401e803f0e46 0x17e413b81410076 0x14622aac7190156) (w 0x149465d828d03e2 0x3dc2fc855504ee 0x5740ca42778156 0x146658b85bc832b)))) (q (q (q (w 0xf522aac06b1179 0x2ac1e8890d12f6 0xdce1b987268b2b 0x1c9a2c5c58b0e4d) (w 0x15b4393458f8b1e 0x15ae2b587268adb 0x1c9a2b7c56f0e4d 0x2ac143459990ca)) (q (w 0xa060558280850f 0xdfa0dec5530379 0x2ac0ac437f8aa6 0x70605581c082b3) (w 0x1c9a2c3c5870e4d 0x2ac2d6458d8b1a 0x16be05585ae8b5b 0x16aa2d4c0ab0b51))) (q (q (w 0xdbc39345ab8156 0xdf62a9837c86df 0x1c9a1c0c5530701 0x159c393437986f2) (w 0x14fe055853e8acf 0x173a29dc0ab0a75 0x2ac29e45c58156 0x172e05585ca8a7b)) (q (w 0xdc218ec0ab0639 0x2ac2e643718156 0x16262c487268b9b 0x1c9a0dcc1b90e4d) (w 0x2ac14141b7836e 0x150605585408507 0x1c9a2e7c0ab1109 0x154c24a45e1933a))))) (q (q (q (q (w 0x179e0558a08892b 0x1c9a1eac0ab07a9 0x2ac1fc4619949e 0x1926534872687f3) (w 0x932335cc3b0e4d 0x2ac1ff424d8156 0x1006055840087ff 0x100a289c0ab0a25)) (q (w 0x2ac20244038156 0x11660558458880b 0x1c9a33cc0ab0cfd 0x29f4393467f93ce) (w 0x119605584648d0f 0x2d12416cb490e4d 0xc5439348658156 0x21b62a98ad6862b))) (q (q (w 0x2baa169c55305a5 0x154c56c487b8aa6 0x1c260558708910b 0x1c9a159c0ab0565) (w 0x2ac5c548c79726 0x296052872691e7 0x1c9a47bcbbd0e4d 0x89c39349019776)) (q (w 0x11de0558476844f 0x12c223cc0ab08f1 0x154c2cd44b18156 0x25ee5d087268b37) (w 0x1c9a26bc0ab09ad 0x154c60b48eb91d6 0x265e4cb87269313 0x1c9a2e4c0ab0b91)))) (q (q (q (w 0x2ac175499d9942 0x268e2a98b2685d7 0x1c9a4dac0ab1369 0x2ecc39349e7964a) (w 0x2826668872693df 0x26aa505cccf0e4d 0xb4439349ab8aa6 0x137e05584de85a3)) (q (w 0x1da31ac0ab0c69 0x346c39340778156 0x237646e8726942f 0x1c9a525cd050e4d) (w 0x2ac56144918922 0x1936055864c949f 0x198232bc0ab0cad 0x2ac33646618156))) (q (q (w 0x118e05584628cdb 0x1aaa34ac0ab0d29 0x154c49346ab8156 0x1bde05586f6924f) (w 0x6ba37dc0ab0df5 0x2ac20841af8aa6 0x6fe2a981be8823 0x1c9a437c86f0e4d)) (q (w 0x154c68a4835906a 0x1596055856494af 0x2dfa381c0ab0e05 0x154c0634a598156) (w 0xce0558032818f 0x1d9a455c8ab0e4d 0x2ac02547678156 0x19c62a986708097)))))) (q (q (q (q (q (w 0x1c9a059c5530165 0x1a4393405f80be 0x17ce05585f280d3 0x1c9a1bac3750e4d) (w 0x36b439340318062 0x146e28d872694bb 0x1c9a079c0ab01e5 0x2d7c39345698ad2)) (q (w 0x12d605584b494bf 0x2bc240bc0ab102d 0x154c4274a618aa6 0xe8e05583a2909f) (w 0x20c2137c0ab04dd 0x361c39348318156 0x270e4e1872694cf 0x25fa47dc8fb0e4d))) (q (q (w 0x2ac2fb497f8aa6 0x1d1605587448bef 0x3023b8c0ab0ee1 0x6c439340c18156) (w 0x244605589108363 0x20ea375c0ab0dd5 0x2ac4b3483b8156 0x1db6055876c92cf)) (q (w 0x1c9a3fec0ab0ff9 0x154c3db499b9336 0x29a62a98b748f6f 0x17d23e4c5530f91) (w 0x154c18845f58156 0xe5e2a983968623 0x1da605585530ed1 0xcaa3ecc0ab0fb1)))) (q (q (q (w 0x2ac138432b8156 0x1dbe2a9876e84e3 0x1c9a37ec0ab0df9 0x154c4f24a6b968e) (w 0x1a662a9869893cb 0x157a116c0ab0459 0x2c84393455f8aa6 0x224e449872694db)) (q (w 0x1c9a0f3c1e70e4d 0x2ac10d4a7996d2 0x216605588588437 0x2ae222ec0ab08b9) (w 0x2ac4864a7d8156 0x46e08d8726921b 0x1c9a4b1c0ab12c5 0x2ac26c437786ee))) (q (q (w 0xe0e055838289b3 0x1c9a464c0ab1191 0x2ac102445188a2 0x5be0b78726840b) (w 0x1c9a540cdb90e4d 0x2ac2df4a839736 0x54605581508b7f 0x2542447c0ab111d)) (q (w 0x2ac29b49518156 0x25e04b87268a6f 0xb22196c0ab0659 0x2ac2f242c98156) (w 0x154c05582b88bcb 0x28d60558a348573 0x1c9a510c0ab1441 0x2ac35d436d86da))))) (q (q (q (q (w 0x56e055815a8d77 0x1c9a44fc0ab113d 0xbd4393486190c2 0x134605584d085eb) (w 0x2ea2c0c0ab0b01 0x24f439340bb8156 0x6d60da8726927b 0x1382513ca270e4d)) (q (w 0x2ac43b44e18156 0x9e2a9802690ef 0x1d0a51fc0ab147d 0x2ac0cf47438156) (w 0x19963328726833f 0x1c9a363c0ab0d8d 0x2ac327454f8a9e 0x1b2636487268c9f))) (q (q (w 0x1c9a2a9c5530c59 0x2ac18944e389c6 0xc4e2c987268157 0x1c9a08bc1170e4d) (w 0x364438b421f843e 0x18b636987a08b27 0x144a369c9870f5d 0x296c3fa47278c0e)) (q (w 0x296e2448c8e930f 0x11a21d4c2df0751 0x25ec46a4a898086 0x25ee65f867291ab) (w 0x1be2545c2c51811 0x21042024a8d849a 0x1c02420c0c30852 0x7e442c4a8f86e6)))) (q (q (q (w 0x97c26f823c9527 0xe8a11ec0950852 0x122467f414b8296 0x1f0c3e284df88b2) (w 0xefc3f44a958992 0x12c43ce4a978fbe 0x7341954a998f3e 0x1004306819d0d1a)) (q (w 0x2a6e25c8c788d1b 0x21ce29f88730a79 0x18ba54fcb391ab1 0x37443be462f81be) (w 0x1dfa550c79f0f3a 0x30141ea4aa79ba2 0x1b942c24aab8f36 0x1ec455387b2955b))) (q (q (w 0x2abe0d183ea954f 0xffa55ac1a308b9 0xb3a55bc56f0aea 0x32e06588110a56) (w 0x103e207838f10d9 0x24023c0470e21 0xa7418d80c49023 0x2af634285129573)) (q (w 0x8941464abf96b6 0x2b060cb856e844b 0x319a561c3590ad5 0x31a42404acf8142) (w 0x11341a68c6a95ab 0x2f8a1a6cad51712 0x2832226cd3116de 0x2b3411585d90a1e)))))))) (q (q (q (q (q (q (q (w 0xf52115c44f0902 0x2b56236839f1ae6 0x1eba04cc5930131 0x1ca40ec80990bc6) (w 0x6441cf85d50aea 0x111420d851702f2 0x1a6c2534099887a 0x144c30086b70672)) (q (w 0x3bc33b841b054e 0x1a6e28b85230e22 0x9861df826107a9 0x1d643d880d307a9) (w 0x1c7c1df82610d36 0x147c39489070cee 0x106c38d80990a42 0x1b6a04cc43d088a))) (q (q (w 0x16c2a889ef128e 0xdcc1688a0b10d2 0x7642208c1d0132 0x176428b80dd01c2) (w 0x26628b8a190a2e 0x16f438b81f102b5 0xce42a8894702aa 0x134c06e80e105d6)) (q (w 0x23220aac4010cbe 0x134c28b85510862 0x11040aa871e82b7 0x19dc28b841b087a) (w 0x2322130c09914ae 0x154439d87af03f2 0xed440c8b030382 0x1104269844304c2)))) (q (q (q (w 0x1a7c28b841b087a 0x26452b8677049a 0x295c222843d073e 0x268c28b85d90132) (w 0x84c2d640998132 0x19dc109c5131052 0x17542ba871b0322 0x1ca20c8c7290a2e)) (q (w 0x64414786770426 0x145c2ea85750e36 0x12141da83fe8323 0x19dc0c8872913b6) (w 0x17542ba858d120e 0x1a20c8c9a30a2e 0x145c4d185d90a42 0x164a0c8c0990322))) (q (q (w 0x644109c1d9120e 0x9862a5839e8323 0xb4668b88ed16cd 0x1c6a130c2610321) (w 0xcac1b0843180e6 0x2c0c26985b50aea 0x68c64a84531562 0x286406a83410e2a)) (q (w 0x19dc38e8cf70a2e 0x6442a5809904c2 0x1c7c0c8854b0e2e 0x17620c8c19105a2) (w 0x1eba130c517089e 0x152c28b815b02aa 0x152c33b81911562 0x55664a841b04c2))))) (q (q (q (q (w 0x106c0adc2eb0e3d 0x19dc0c881550672 0x55664a82610a96 0x144c1ea86851909) (w 0x114c0aa83b515fe 0x19dc1308c950836 0x26428b854b1432 0xd8419541558322)) (q (w 0x1e943b987fe84c3 0x114e0aa89a28883 0x1c6c03482b10625 0x362c1ea883b076a) (w 0x93434f84510f5e 0x114c2ec841b089e 0x19dc04c81910a2e 0xce418e871e8563))) (q (q (w 0x16ac46484b70aa2 0x20a434f82b103f6 0x106c0c88513049a 0x17542ba85d9089e) (w 0x55439486770a2e 0x2b543d74155920e 0x1d82158c6770746 0xc4e1758743130e)) (q (w 0x1612229c2530ded 0x181437286bf11c6 0x134e0f981f70c3a 0x1c44077817f1ab9) (w 0x50429983a30a46 0x134c33b85130d6e 0x17542ba855d0336 0x145c0a085c10a66)))) (q (q (q (w 0x144c37086b70322 0x167c4e289070cee 0x474493458d8a3a 0x12244e387b3191e) (w 0x16343d687930f66 0x1b1407081d90a3a 0x264483867708b2 0x1ec22c6c9a30e42)) (q (w 0x114e0d4875908a6 0x25428e8beb09a5 0x94c2fb86d903f6 0x6440a085c10a66) (w 0x1adc200860d0cbe 0x114c33b85130dc2 0x2640aa89070b1a 0x263a0a0c9070e2e))) (q (q (w 0x145c2ea85750a3a 0x144c37084530282 0x19dc0aa858d0346 0x21120a0c099120e) (w 0x29343d6445391a2 0x50628f81408b1b 0x12dc2a888c90e2d 0x144c41487290b56)) (q (w 0x276c2ba86770322 0x28642ec85d50736 0x164c48381410a2e 0x50450c890703b2) (w 0x286410945518a2e 0x1c6a109c1410a2e 0x84c29080690562 0x115c18b84db02f2)))))) (q (q (q (q (q (w 0x106c1cd85510982 0x5042ec85d51432 0x2640c88155120e 0x1a204cc0dd0a2e) (w 0xefc2f741418a4e 0x2afc0d1879882ab 0x1a244bb419187d6 0x32cc1e0879a8427)) (q (w 0x10043218a010322 0x3dc08c87131576 0x113c222871b0e1a 0x1eba0c8c44f0ac6) (w 0xac6227834117aa 0x387218bc9390321 0x2746448025017e 0x64403d828d062e))) (q (q (w 0x2fc14a82b0817f 0x64612d80bf889e 0x25431d808b02ed 0x1c4c38d81190e2a) (w 0x21ec635417781ee 0x106c45781770563 0x10f438e844b0322 0x10f422582b082ef)) (q (w 0x22c55f42b1915e 0x1d3409981a307d6 0x5dc158871b0232 0x1c740c880f70e26) (w 0x22e38680bf087a 0x22c099ccc70e3d 0x34c3ac408b817e 0x21a205fc7ed0f62)))) (q (q (q (w 0x2b020bbc8f700b6 0x30c27b42b18aea 0xe6e20d8694862f 0x1f02225c2511a69) (w 0x360c38f44c198aa 0x13de1b08b3089b7 0xa0a28bcd630fe9 0x21e4202455183f6)) (q (w 0x100432f82808b6b 0x29dc4d087ba8503 0x10a621488388c77 0x1bdc40b85c70655) (w 0x265233bc1a306c2 0x13ec26f469b951a 0x7ec1df85388d7f 0x108427d845a8a73))) (q (q (w 0x1b6e02e89328db3 0x2ce4cd80b30701 0x1e4a43ccabd074d 0x16d243dc7a1111e) (w 0xa7c1ac83230992 0xa12464c3b10e36 0x9cc40948e39326 0x18ec53b879284e7)) (q (w 0x33341df882e8c77 0x1c7c6b4831c91db 0x232c47681e491ef 0x65c3448643074e) (w 0x124c34384050802 0x14ac29389bf0e22 0x1c6c19184c90a5e 0x35a417546878532))))) (q (q (q (q (w 0x23b62c389be9197 0x1abe19b86af05fd 0x251e51189cb0909 0xe3e45d838f13b1) (w 0x121424189b31729 0x25de02e808710fe 0x263e1c783ad0909 0xcdc23f84070d5d)) (q (w 0x101c1da8878880f 0x25dc0018049002e 0xc8c264898f0e36 0x126293838f06b2) (w 0xb3c4748aa3066d 0x1742428b950a56 0xe3c024808300fe 0x1745e283568093))) (q (q (w 0x255c02280830092 0xdec14c8a44859f 0xcc5e2805d1732 0x20c022807f0a56) (w 0xcdc16c80c086af 0x16d4330829f0942 0x60c093852b0fda 0x1ebc3f887ef0f36)) (q (w 0x149c02280b306ae 0x3dc024805d06b2 0x14bc3888ae70106 0x255c16783230992) (w 0x20456340b38a42 0xd5e4418710859f 0xbb614d82ed06f5 0x1a241c7c4db074d)))) (q (q (q (w 0xc8c264871b080a 0x1286024840786b2 0x2d32357c05d11d1 0x12841678879808a) (w 0xb3c17b8982859f 0xbb443c82fe85ef 0xbdc02e82cf00e6 0xb3c03786af05db)) (q (w 0xcdc19c815a859f 0x12419184c90762 0x56a17bc41b059e 0xc8c26485b517e6) (w 0x1241ac82f70e36 0x24cc16784150836 0x68c4ac42f780ba 0xbdc0578ac685ff))) (q (q (w 0x204037840685ef 0x247217bc04905ee 0xc8c26482eb1912 0x22dc3c34407808a) (w 0x1aec29f87af1392 0x101c41787f1061a 0x144c12686070da2 0x101e19184c90e22)) (q (w 0x1fd446889c90e09 0x7940f8819708fa 0x1fb441787f103c6 0x144c30387110f0e) (w 0x28dc65d81e2882b 0x1324289860702f2 0x13e42ec447d8646 0xce423e84a18a7e))))))) (q (q (q (q (q (q (w 0xc8c264824d0da2 0x11f440a84a088fb 0x106c12686d10e22 0xc8c264833905d6) (w 0x209403989f688fb 0x106c50b81c908fa 0x132420a82eb08ee 0xcdc19c84070646)) (q (w 0x14ac02285210a4e 0xbdc16788c90a5e 0x1a1a0e4c0490166 0x14841c9c37b0726) (w 0xd640e48ac70102 0x2e64059804900ba 0x101c49c41c985ee 0x14ac1c0852f0092))) (q (q (w 0x148429385d70166 0x7241bf83910ede 0xcda1c8c05d05ee 0x23241c88339116a) (w 0x7241c08081059e 0x3320e4c05d05ee 0x1145e242cf881a 0xaf414c837a85ef)) (q (w 0x5e02e83b1002e 0xbb400b86db066d 0x16d438d40178a56 0x1b6c19b829f0762) (w 0xaf61ac83230992 0x5c15e8335059d 0xaf602e87dc802f 0x2041ac838f0e35)))) (q (q (q (w 0x101434482bd00de 0xaf602483230992 0x1fb45ff8a25051d 0x331c20086310fde) (w 0x20442f83230992 0x2cc389804900e6 0x14bc38885270a56 0x72400b8333019a)) (q (w 0xd641c083928393 0x27449c42cf8a42 0xaf45cc82cf0392 0x2cc00b8333019a) (w 0x198200bc05d0092 0xdfc03440499976 0x30740e7883e8167 0x23c2df41c9851a))) (q (q (w 0x1dc1c68ce8857b 0xb3e454869b10b2 0x56107801503dd 0x154215bc017056d) (w 0x5145bd42ed84aa 0xcce1da864e8647 0x24b219ac03b1421 0x117c5014015802a)) (q (w 0xdfe0348a1686f7 0x1eaa1c0c9e30729 0x18440de438f8abe 0xe4e70a8af88723) (w 0x21921cac3490e21 0x5fc55943b1868a 0x1812203c14d0306 0x2164102817b0386))))) (q (q (q (q (w 0x7e42b88a3507d6 0x27d444941c381aa 0x33c2fb440d86e6 0x202c17687a0819f) (w 0xbb640687b50f1a 0x17ea20acd91111d 0x78a23ec03f007a 0x10543c684eb1382)) (q (w 0x105613c85130c0e 0x355a250c9910bc5 0xb0c2d444c98672 0xa3a161c4bf0946) (w 0x250c388418f831e 0x16be25c85ae8aa3 0x1f4a308c0c30e4d 0x136c3ec4687945a))) (q (q (w 0xefc48846af8186 0x30c3a187ca8db7 0x101606184048e0b 0x562200c0c30801) (w 0x30c23b47278782 0x1ed4316885888ef 0x43459e462d8186 0x197c30685cf0506)) (q (w 0x30c549476f8186 0x20fe2448802902b 0x5aa1ecc0c307b1 0x30c0b4416b8186) (w 0x59e061816682d3 0xa1a0b6c0c302d9 0x30c14242878186 0x78606181e0850b)))) (q (q (q (w 0xa0a0f1c0c303c5 0x30c0ef42838186 0x79606181e483bf 0xf521d5c0c30755) (w 0x30c1f243d58186 0x21e606189fe87cb 0x1ab2441c0c31409 0x30c1f546ad8186)) (q (w 0xfe606183f887d7 0xffa126c0c30499 0x30c4fe43ff8186 0x144e0618512916b) (w 0x1162201c0c30805 0x30c33c44598186 0x1c2606187088cf3 0x2e0a45bc0c31709))) (q (q (w 0x30c49848c98186 0x12b606184ac91d3 0x135a258c0c30961 0x30c28144d78186) (w 0xbae06182ea8a07 0x177a097c0c3025d 0x30c30745df8186 0x18f6061863c8c1f)) (q (w 0x195a03bc0c300ed 0x30c32c46578186 0x198606186608cb3 0x6ba37dc0c30df5) (w 0x30c2f741af8186 0x17a606185e88bdf 0x1bfa381c0c30e05 0x30c25946ff8186)))))) (q (q (q (q (q (w 0xd2e061834a8967 0x205a079c0c301e5 0x30c3bd48178186 0x180606186008ef7) (w 0x21121d1c0c30745 0x30c47a48458186 0x1dc6061877091eb 0x302454c0c31151)) (q (w 0x30c48740c18186 0x1bae06186ea921f 0x1db2496c0c312cd 0x30c2fa476d8186) (w 0x1da606187688beb 0xcaa3ecc0c30fb1 0x30c116432b8186 0x24c606189d0845b))) (q (q (w 0x21622afc0c30abd 0x30c48648598186 0x24ce0618cd8921b 0xad226cc0c309b1) (w 0x30c10242b58186 0x5460618150840b 0x2542447c0c3111d 0x30c29b49518186)) (q (w 0xcb6061832c8a6f 0x28d215cc0c30571 0x30c42d49678186 0xc66061831890b7) (w 0x227a4bbc0c31441 0x30c268489f8186 0x2ee06180ba89a3 0x291a270c0c309c1)))) (q (q (q (w 0x30c4ad498f8186 0x21de061887692b7 0x13b20cfc0c3033d 0x30c51f44ed8186) (w 0x85606182149327 0x1b1a145c0c30515 0x30c3a146c78186 0x142e061850a8e87)) (q (w 0x1652286c0c30a19 0x30c09d45958186 0xc4e06183128277 0x1220a5c0c30295) (w 0x30c29c40498186 0x55606181548a73 0xd7a35fc0c30d7d 0x30c2da435f8186))) (q (q (w 0x26860618aae8b6b 0x2aaa4d1c0c3157d 0x30c0ad49c78186 0x17ae06185ea82b7) (w 0x137a34dc0c30d35 0x30c55b44df8186 0x254e06189529393 0x1a324e5c0c31531)) (q (w 0x30c471468d8186 0xa06061828091c7 0x21ea33bc0c30ced 0x30c35e487b8186) (w 0xb3e06182ce8d7b 0x114a1c7c0c3071d 0x30c46544538186 0x27460618d649197))))) (q (q (q (q (w 0xbb20e1c0c30385 0x30c20a42ed8186 0x30e0618260882b 0x78a130cd7b06e1) (w 0xfaa4ecc4010c86 0xeb4158c3ff0562 0x3dc4a549db876a 0x27d62a588c49297)) (q (w 0x26f2059c0b317b9 0xd3c1b149bd81ee 0xc63388030869f 0x127a0c5c18b1a2d) (w 0x1c70e436381ee 0x19c60d3845c893f 0x1d824fec63b0de1 0x1bc4392407580ea))) (q (q (w 0x204a502c71713ff 0x36441414a0b933e 0x102a510c4010cbe 0x2784402440b9032) (w 0x201c3c587b30f3e 0x27164e287209033 0x104a4f0c6890809 0xddc0bb4a2586e6)) (q (w 0x31e435c845886ef 0x10142ab8a1e946b 0x287e0ff890d07d6 0x7ec2d6855703c1) (w 0x16b651587148aaf 0x28ae3a382091025 0x20cc05385751585 0xb8e1718b529067)))) (q (q (q (w 0x8ee11c80210475 0x94435c86e109a5 0x116428983a30912 0x200c2f186ef00ee) (w 0x9740a385c4947f 0xe9c03381c0948b 0x195432e8681110e 0x1a4634887b2948f)) (q (w 0x29363e581ff0e69 0x8e252bce151305 0x181c3068cb304fa 0x29de0d185130802) (w 0x1da546c19f09bd 0x101205dc2670176 0x1e323bcc2a70ef2 0xb2c67748239046))) (q (q (w 0xa1c46181c70597 0xa1632a869f050a 0x8fa24ec49d0ab9 0x53c1424a938752) (w 0x1c5a54cc5410a7e 0xf241ea4aa38746 0x265e60e89969557 0x9820e4c1c90c7d)) (q (w 0x1a7c0e48d690b62 0x212c20c41c9849a 0xdcc0508a11114a 0x724663826180f6) (w 0x15bc13080b28393 0x252c228858f02ae 0x1ec146893f0c7e 0xe4c1c9198e))))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,351290667546263558),(8,10847144921538958262311),(10,1121499123834781831),(11,1728719),(19,9335065914029274144883),(20,1035928528602734689),(24,986391135013396614),(25,9150666050926625734753),(26,136901748514995),(27,7261360160768925175141195976376392),(28,12147990675),(32,96718234826095207838384153),(33,8043645193034236928064),(35,9597673518),(36,1035927973074952234),(37,1117019163707097185),(43,8117522254519789093004),(47,124255217016946),(48,121510397894811),(50,8117274542246364078220),(51,120406858768467),(52,995415378846400626),(54,1139531116342124698),(58,1116978479695863836),(59,35738154827808),(62,931005870987166365753912754266),(68,85772108046369),(69,1139532211961094177),(70,72846082662028856409047240),(75,75264155635162102235725938),(76,139104395567159),(81,842270998262947987),(82,990912325082046578),(83,12618036865563303231567),(85,12987489698378708353056),(89,8154442781860782784658),(90,981886983818403975),(93,4612122903327518466074),(94,8855419053355559501905),(95,8486511185786510819361),(96,58830449360938),(97,522480784801194034),(99,103371644007129452095668311),(101,995414828620832923),(103,11806208973589243469849),(104,4169401059854355226653),(109,222104838832168),(121,50583642456090),(122,16711688363),(123,1581239),(126,828762946549137454),(127,1040432681274458250),(128,1085491220087234717),(130,11806425149670160719904),(132,1612345298024603689),(133,1892398),(137,1139547610493149365),(139,1139542662825025650),(140,16980123835),(141,1139547609419292786),(149,2170443158975077753019965922172934),(150,52174531574125303540517569615538561070),(151,747805852612901954708832616486),(152,139101174456495),(153,123155772538913),(157,36574175403863393710907425),(158,28724166703),(160,1058467423098429554),(161,55497418989722276008234279252146061382),(163,1414190210337841178),(165,9150404799259365212192),(168,70730425516595134570651674),(170,4464621029226963460152),(171,139102986379445),(172,1585320401054597152),(173,123151476981792),(177,8265105217604838694970),(179,1360113478899417126),(180,1360113478899417102),(181,1360113478899384334),(182,1360112928808026126),(183,76473745564587181741637746),(184,59487983428382150590640564383324520527),(186,1139544862251368620),(187,8338914727845095194738),(196,4132304886632685076520),(197,136905372737693),(198,1117024661936652440),(199,16174817455),(200,9335047902377999753249),(201,132504104542361),(202,1080961228892078127),(207,2515303550009019421672902249234470),(212,8486484144393913065499),(213,36272091640008663909163026),(214,7464550728467797809687260811755567),(215,76171182108771461058199608),(216,132503701987442),(217,842273747645841542),(218,8338910223695779127410),(219,100617327632498),(220,102816350888050),(221,76473745582602679024574616),(222,819754100241612915),(223,569508639911113083534869594227),(224,1585320401323098144),(225,29319808788896281006563353),(228,5030569958189307816632801359568921),(237,37783396502006285545832488),(239,1396146674501828646),(240,170428060852274),(241,170428060852262),(242,170427993702438),(243,8154429267762761384050),(245,114852565094406981922807837),(247,1121499123901980838),(258,292759817054060569),(262,8486466127797655748697),(264,139103322202320),(265,1932164094627610711),(266,4237642536536581450522740695042061408007585844),(269,409863304178384925),(270,1558296054712582170),(271,1121515066619011186),(274,16711688345),(275,9187577556224219463794),(277,76473708689101886483497117),(278,981870487184015392),(281,886401642377635721902182555727),(282,37783101309053563839307835),(283,12953444505),(284,1414163272303001642),(285,1414163272303001611),(286,940939013525403961419945697309),(287,1414162721943142426),(288,12987070831177165439005),(289,4237642543515028428393852329292736487647207468),(294,413),(299,9298086840439994327101),(301,105563586494497),(304,120410952933490),(305,1842040971433844776),(308,1747465378990456861),(309,9298212941231439978587),(310,562985691509047338),(311,1072075721242671580855396352014),(312,792357796324418850233786949664),(313,9298276029016866521177),(314,36271648864101102147436584),(315,7600927850414807048207),(320,35738154893360),(321,1441187618913452064),(322,560805281397815644977811022260677948833824),(323,1441187618644951072),(324,13577366650333239771216),(325,5030631862445970836595770831593519),(328,896306371617738378730550288463),(330,123155503390753),(338,846782120068758970748452814854),(340,1540279456911450119),(342,1837517581872365639),(343,98531328466168114862940166),(344,7748177509190992330807),(345,3383355),(346,960732746783178471124440047654),(347,127008090284239),(348,70730646931578211273465906),(349,235859404849239),(350,698116770141528111),(353,113652235457531251960594505),(356,2535598340221989594370845293576240),(357,36271648864110448331882540),(358,7600923335263932358715),(359,309521281802300121991927529504),(360,139104932995297),(361,1135044009322422387),(362,8634004010904221769771),(363,75264635291046463315312792),(369,13355924648407215857675),(371,269898132273184108093777444874),(372,1139547609016713330),(373,53332488618016),(374,6490995069910590485377454237941792),(376,1053963273782313099),(377,1116998272919207993),(378,1139534414810308722),(379,14698537099),(381,995415378242396298),(383,111830250545370408382062647),(384,103372308143979643743690822),(385,1630361895557537869),(389,37480722275687667310362664),(390,9298240005718076661856),(391,15200626076826045120544),(392,1058460825155879027),(393,614085967374930066595136536608),(394,9335174018015335997554),(395,623994323983093688972834766890),(396,62129386946608),(398,1585320401323032608),(399,1925166),(400,130303671771274),(401,32038784983802034270830602),(403,12953428014),(404,827014676889565655717609332750),(405,63779392602162),(406,32342566095827116572925966),(407,8302012232498823790625),(408,1013428677844287695),(409,7708108006273021775885082789634080),(410,14698127375),(414,139104395993303),(416,1008911879848075288),(420,136902151102633),(421,9335043359741414219832),(422,123709488226461),(423,9187491980133980053711),(424,139104395993307),(425,856730678146176996341057290266),(427,13892796462),(430,34759974995184208725999622),(431,4612231017210392829981),(433,9150454358104304099480),(435,842273747646120104),(436,34457559077345613054541842),(437,76473450434699150415782092),(438,9187451444438664429682),(439,120410819158130),(440,1585320401323098192),(441,120410953375858),(442,1017928976990388338),(443,8338914727844826472562),(444,120410684416114),(445,5111746643766533032005462230925468),(446,963886882650996851),(447,9335174017465445892210),(448,2810220603309908574118997187653465000548876335),(449,3800385095994014294027),(452,1139547610560602313),(453,188022394642502),(455,579421832738861276574572347418),(456,9335043393282626437235),(457,118211392807058),(458,136902151053358),(459,9335156006915562758259),(461,12987624842105348431904),(462,896306371543924372040243961903),(463,123158188490785),(465,35737886392352),(466,188022327492678),(467,188022394642514),(468,7343088965789655503642497999257626),(469,562985690770702365),(471,9335174029561348628594),(472,517249969341432040698140380590894528208968),(476,1824024375511933004),(487,1837521980254421017),(489,36271058496239748084465688),(490,53332488683552),(492,11437526317883374034969),(493,1139539913442271447),(497,896344759624742151614636867626),(498,29319845722916825407553568),(500,132506252443801),(501,3758546994),(505,9335174019114847150233),(506,83567246254135),(508,66524144877593),(511,66528238829624),(512,432),(513,416),(514,428),(515,37480722140570882396266543),(517,8080651302515938771098),(518,8670983145520625279090),(519,8117553800061971415155),(520,4237634337359640094458002761658449904707895325),(522,74962256289190363632361504),(523,990912328102002771),(532,104576695600647841765367834),(533,1837537373954220104),(534,1837521980522823709),(536,1253462),(539,2515283738132060302267488045432860),(544,6125901788082387373775800200724527),(547,126456789590055),(548,7896134311185476698264),(549,4125806661722910743014262085153365794906062888),(550,136904298848413),(553,6490985159134950370192605347315744),(554,102816619495563),(556,424),(557,279807093454708262015361998880),(558,481917599077490714),(560,12765583798204147130397),(561,106394770402078992993280032),(562,940939013525403965817992208413),(563,8855446079355061403737),(564,12765628834750780792858),(565,8633760840166997958711),(570,12618563858742213533766),(571,53332220182560),(572,3394610777814538248221),(573,12765561280206010277917),(574,1751943688910684175),(584,9335174026812368273522),(586,15436898419),(587,846820508149536170097108516951),(589,139103322177693),(590,111829918476949987696984103),(591,810734254925480075),(592,8854982126673315880992),(596,13208332681419566997542),(597,75264635318065312367788238),(598,563012083009781840),(599,9335174025712856965339),(600,517972787932479526),(601,508960090113040416),(602,12986944727088460570656),(608,8265105228602035347534),(611,33853797224871843798065196),(612,932353984046964811),(614,9187564044322335940742),(616,37782879758955350617096239),(617,4126125166683064173642484422395012804478689324),(618,13893066891),(619,63779392733266),(620,792356587177400500631468638240),(621,123155503587415),(623,517973337956999210),(624,299615947804099218073278840870),(625,76473745582602679024566386),(629,8855473083357954695207),(630,623994323983012606580040876080),(635,12618090913706902478873),(641,436899747295928345),(642,136353871831220),(643,33853944816841031007174696),(644,61147003124512628533347499552801423432),(645,4612231017211802509372),(646,11806425149670160793647),(649,420),(650,97863179329587),(651,9298276029017134923869),(652,108208048306936699987476518),(653,69823546729544850863652978),(667,37783101264017565820608544),(668,36574175444400187866800160),(669,1657386792527921232),(670,1657386792527921200),(671,1657386792527724592),(672,1657386792259289136),(674,1139543211977154769),(676,9150666053128802877545),(677,139104932995265),(678,886437612163876186140134916160),(679,9335174024612942643314),(680,14429937710),(681,616566683415326501548720767091),(682,14698094734),(683,931024605758256128664122433591),(684,16980123706),(687,579421832443650278667359617050),(689,123158188458017),(690,106394770402113081544810528),(691,134704335839346),(692,9187537010630480781426),(693,134155586912370),(694,134155586650226),(696,436884901674221593),(697,124258908258418),(704,2535598340524442603861469882122289),(706,921139219441970303187357696050),(707,139104933027954),(708,136905641074802),(709,136905640812658),(710,8043645193032022056987),(712,139104932815061),(713,136352328237113),(714,9334597490181950144537),(715,8634112156672665083962),(716,842271545871089778),(717,623997044287575753677314777203),(721,75264635367604908268863694),(723,4132543599405718667321),(724,1693419988130267224),(725,1693419988130267192),(726,11807051216539154317344),(727,13872496541113814548536),(730,5839142982),(733,1121530463204868153),(735,481918149437284378),(738,1711436585126035516),(740,292766414593589277),(741,1711436585663037500),(742,1711436585662906428),(743,11806208974139200765984),(744,76473745636648624875774153),(745,1139544861982859464),(749,111829881547431942942285874),(751,563016481593065532),(752,986406529451376754),(753,544971292731113504),(754,36574175444396339576037408),(755,3579064714900986708000),(756,563013732679901276),(757,563003285842821152),(758,563009333223759931),(759,544997684231733304),(760,96718677764131256539545629),(761,463901001343385614),(762,76170222544830296958304288),(763,11806208973589243494429),(764,1581110),(765,213856219643910),(766,12282052742),(767,213308745809960),(768,544988887400505424),(769,4206335084793312657414),(770,224853617901608),(771,3449143),(772,3481969),(773,297137346941367964621597106216),(774,3547451),(775,544988887400448032),(776,311),(777,11745337483),(780,1139547610761887858),(781,218256548134952),(782,220455571390504),(783,233104854622267),(784,3187043),(785,4612194984015730008106),(786,3186983),(787,1072111691360831840131811246127),(788,164380478373928),(789,1261583),(790,72542633564357355064721440),(791,9335174029561080242357),(792,3547439),(793,124526480408516941180502096),(794,481918149437308975),(795,136904298659993),(796,117659959230603),(797,1135012671697158205),(798,563012083009585200),(799,136352395329688),(800,4612194960923368480800),(801,3547447),(802,36269877760486248263516184),(803,3350841),(804,1139540463198052466),(805,3416379),(806,3579078221850168524829),(807,7708108006276379231926934898696224),(808,14020088512500852293692),(809,11806479192865622130736),(811,517972787932512298),(812,563003285909995552),(815,3547457),(816,26391433527334),(817,3099395317538511470598),(818,121510330515570),(819,3285347),(820,222656742391880),(821,139103322153074),(822,463901001410535438),(824,4243233054552072863763),(825,7342856270845887814182767992504394),(826,3383631),(827,37783175023969513712836634),(828,481935743771099215),(829,3514703),(830,8634112154473641828406),(831,124259646742642),(832,3383639),(833,139104395993304),(834,3449175),(835,8486511197880870289497),(836,3514711),(837,120960977551547),(838,4243233067197262110767),(839,13356005721448725102666),(840,8633941019883402027051),(841,8043645190834743615543),(842,12987624804168506245152),(843,3514715),(844,7505085835300621971024521898885170),(845,563012083009683516),(846,6369300612288459218998474782474287),(851,13577312604388663763017),(852,111228887008355488753393767),(853,871584749913088801011032358944),(854,563003285842886688),(855,76170591479711771149393952),(858,9150548933144977547322),(859,3449191),(860,3481959),(861,13577312604387119996975),(862,1396182408629633049),(863,4612203994514123972650),(864,436884901942657053),(865,3416427),(866,3481963),(867,481935193277063238),(868,8302030246898474532978),(869,33853944816845430664527916),(871,9335174026812032729202),(873,623994323614014674710999457824),(874,103371644061172647422779471),(875,842273747377537158),(876,2535581007247682051848164851703840),(877,4464548962835691429920),(878,11806479192865622130720),(879,3416435),(880,3449203),(881,4464621008333423632416),(885,3948067152569081397327),(887,562985691509030944),(888,508942496047685664),(889,14429692046),(890,11585118278274758623261),(891,517946946456313882),(893,307045703955184262902547415072),(894,14020088509751536082989),(895,563003285641101341),(896,8634062630277010899082),(897,66527433523256),(898,74961001311562375147143200),(899,11142342363015744405542),(900,4243215057748501389391),(901,279805884528870633537433624608),(915,12986944724889504055321),(923,12765845015779298992207),(929,544988887064903712),(930,96723215973921764250345504),(932,1695790),(943,1139544861915750605),(946,102815948431406),(947,66196141802114400809312288),(948,70730646958599258543751206),(949,777502512753720606170252984367),(950,126458199212111),(951,8782565628357388804040473824280608),(952,56630755123279),(953,91277847448039477437923375),(954,9298239982621621100591),(955,8265006121920630620221),(956,463918595677175822),(957,6125540257300004097690147737665578),(961,8043483061248158343201),(971,8486340029207381065789),(977,37783396483980339681173563),(987,7505070978810781986962331767668786),(996,7505070978810781986970028349177906),(1004,1134992874514612256),(1005,123709756645515),(1006,120410415972486),(1011,138548934615101),(1017,8486475169637500330190),(1022,871585958027008451779867836448),(1028,1008926725940297761),(1031,103371201321342812893675584),(1032,80273946525742),(1034,292766964819165209),(1035,517964540790104090),(1036,6490995069910369124448569723273248),(1037,12765664862997775466522),(1038,963870386017157263),(1039,9150621011627119288416),(1040,9150621011629736509529),(1041,8855274924974552252467),(1042,9150666047626010296409),(1043,11142887295272188502030),(1044,3449209),(1045,139103322112200),(1046,1121520566459342962),(1047,8486511180284925698087),(1048,747786514375157185341655736334),(1049,62480652945560966867165760774480781391),(1050,9298172441276762521714),(1051,1532058),(1052,12765664863547799822362),(1053,12987052816778924843040),(1054,1139534415481421978),(1055,8855491060922825105507),(1056,4612167953620597448730),(1057,12618090917005437362255),(1058,792349332072929274772731658272),(1059,1116928445407166496),(1060,594278926599015239825683587153),(1062,119311240405195),(1063,5132029053672416166341365542256755),(1064,11142297321521979711530),(1065,1540297598853234713),(1066,11806425149669892284448),(1067,916113412467674390415538610231),(1068,35738154893344),(1069,4612231007314721300560),(1070,11142315338119512449038),(1071,1008911880117485601),(1072,76171477238713925323776114),(1073,1499160),(1074,7707625170669437038695704552898632),(1075,34456378341592113233592338),(1076,1017933926738837618),(1077,34457669766817254566592539),(1078,8117553798412569755763),(1079,581901340000777810079152406642),(1080,106114953052206),(1081,7464223873909382567510261274902572),(1082,139104596893867),(1083,19647258443765338347929626),(1084,563003285842837578),(1085,72542633564303475236790304),(1086,12953419929),(1087,123709018415257),(1088,75264524637605818315497672),(1089,11806479192865420607517),(1090,8670983144970533838963),(1091,3514721),(1092,279803768724178326555694850080),(1093,9187577554574884929689),(1094,123709488234653),(1095,508942495779250208),(1096,14757935755252007075892),(1097,8670960626972531286130),(1098,7018293144695921571928420030791706),(1099,12550643847),(1100,13577672901705373409360),(1101,132506251927705),(1102,10537361542),(1103,869227167366897678),(1104,3099395317540793450536),(1105,12987070831177367224352),(1106,14698127495),(1107,139103322177743),(1108,563013732679901244),(1109,1017931725567844466),(1110,139103322103961),(1111,139103322218696),(1112,139102986444973),(1113,3481903),(1114,508960090381549647),(1115,114859759342597481028821024),(1116,1499200),(1117,123709286916303),(1118,120406792093838),(1119,14698111110),(1120,16712081601),(1121,12987016787981637378080),(1122,1139547611030438069),(1123,124259378307186),(1124,11806479223652350337056),(1125,1135026959375007776),(1126,139102986576077),(1127,3416445),(1128,9150593972441799458873),(1129,111834936590378910347878450),(1130,842269347921576050),(1131,213310893555784),(1132,132504104566937),(1133,11745312907),(1134,1139547609419415666),(1135,128657558978707),(1136,869297544769192109),(1137,11806997166746556137504),(1138,842267148361449518),(1139,12550627462),(1140,616564265231168433073143865382),(1141,1139547610090455154),(1142,76473745650164371560136818),(1143,3416411),(1144,111834272426527463511351346),(1145,11806208973589042167833),(1146,11142887365091109683214),(1147,12987642858157554401312),(1148,1837521980254511180),(1149,1139547610493419634),(1150,7626800098753644282063944331755574),(1151,1121528812863414441),(1152,1017933926738862194),(1153,12953485483),(1154,136905573990457),(1155,16174817453),(1156,9150422813657874776121),(1157,8486484121853924925523),(1158,544999332492271641),(1159,563003285104230429),(1160,436897547735752736),(1161,8486340029205837258813),(1162,6936809416135599331503817682403334),(1163,9298212941231439749181),(1164,9150449853955188408377),(1165,8634112177563386011744),(1166,1135030266030686301),(1167,14698111129),(1168,129205166882955),(1169,14161502355),(1170,1116994424628682904),(1171,842273197957398643),(1172,102816619380883),(1173,31131758528153741401669642),(1174,8080367511959618904096),(1175,8486484158686758821927),(1176,74962256262181963698995232),(1177,1396148323769171987),(1178,136349642858551),(1179,14429536390),(1180,1761418),(1181,9335151502766045298844),(1182,120410953326706),(1184,139103322112157),(1185,14429937839),(1186,15772115083),(1187,1013428677575827609),(1188,9298212975317508284491),(1189,106115355795602),(1190,131956429406289),(1191,32340684347767820887670790),(1192,1080959572443070496),(1193,11142315338119445266446),(1194,9150639008432972570679),(1195,1499274),(1196,13651153631026661179442),(1197,4612194984015663063088),(1198,1121530461929758904),(1199,9150639005139001606187),(1200,120960977617083),(1201,123323420671523352985853984),(1202,13208332681418425950255),(1203,15052980063343929983001),(1204,37221467107853044957138850601087918112),(1205,111225787599529898595065903),(1206,136901546647641),(1207,16980344949),(1208,11745247375),(1209,11476877451),(1210,34154552728568326877610009),(1211,7708107968795989421022639869624376),(1212,139104932864207),(1213,492770742851743850281249112283767907377248),(1214,109411771653779054783848495),(1215,1103481976277581939),(1216,10268786822),(1217,1253514),(1218,72544183090809514660061227),(1219,9150593986731289845789),(1220,138546586230899),(1221,1135026963334570077),(1222,123709756735695),(1223,9335043359741347110937),(1224,131945757810735),(1225,1012672735236750103585097056288),(1226,14020088508102268911676),(1227,9298276038360434098290),(1228,1540284404713701401),(1229,12550856818),(1230,1099002568590942322),(1231,13577366650333239574576),(1232,63225878478903),(1233,63228026224727),(1234,123709622509772),(1235,15101264077),(1236,136904298930380),(1237,1062978718233084019),(1238,7626800101776549316084055187292256),(1239,2170472869535577772188658445910034),(1240,113643491678320666228826199),(1241,123709890977992),(1242,13872496542762007986201),(1243,102815746965555),(1244,8634112159971199967296),(1245,136903694032953),(1246,963876433331077254),(1247,9187577558973267247304),(1248,9150666030035837517881),(1249,1139547610090717298),(1250,128658296430691),(1251,67707889516590669651984416),(1252,7748434218219788238904),(1253,70730646787462470421659686),(1254,1117016417008984216),(1255,139104395944141),(1256,1135026959375073312),(1257,15436898479),(1258,1859759),(1259,17833685210871661313736710),(1260,3758546982),(1261,8006855268437934407735),(1262,7342856270845887706032054364495914),(1263,1204366),(1264,343),(1265,9298140911124588765262),(1266,8080637785666051260531),(1267,1121511768487010418),(1268,15101296841),(1269,139104060383445),(1270,8855473096552094556231),(1271,8338874179505261527154),(1272,14429905034),(1273,120410617782426),(1274,1139547610627449013),(1275,9150666047630171045977),(1276,8855365002463449587776),(1277,8855274878243026100282),(1278,623979815102064579838136934432),(1279,1080899648723738656),(1280,1581113),(1281,8634067138824709456076),(1282,1080969467712102432),(1283,14698373298),(1284,1049459124130234482),(1285,911200040390801158608572252208),(1286,123709622419609),(1287,12765709902292852490266),(1288,14698127502),(1289,126451555590243),(1290,120409074057386),(1291,139104932823154),(1292,139104932954226),(1293,12550791307),(1294,12987052816778052313120),(1295,4464630028179209642009),(1296,1116992767508578336),(1297,123709823770777),(1298,990912328974418034),(1299,1139547610023665778),(1300,136904298914000),(1301,9298275989428407640121),(1302,8486511163792654278743),(1303,132506252435609),(1304,136905372737755),(1305,1072111691360620170398830813226),(1306,517972787999858726),(1307,12953452601),(1308,8486475169637500305608),(1309,12618117938603604238415),(1310,111225344855148633803726895),(1311,39881586242154793436902133908132724768),(1312,8486331036855090659496),(1313,1396217597028425783),(1314,114859537981668596111482906),(1315,97024377391585950889074720),(1316,1139534415481356442),(1317,8338910223695174844530),(1318,9150512885651294593079),(1319,931043344219167655751412285492),(1320,109414686451030577359183970),(1321,1058469622188753101),(1322,9150593984536695742522),(1323,13892821145),(1324,14020088505352482938909),(1325,109412029908202684592807978),(1326,1139547610694393970),(1327,842257801975742578),(1328,579422134970316159343226077299),(1329,1058466323049701515),(1330,131955691233486),(1331,76473745587107379573063794),(1332,9298280537012527595635),(1333,1121520566325100658),(1334,9335174016363585175666),(1335,12550815901),(1336,76473745578097979281547416),(1337,100949475365906288218857546),(1338,12013617286),(1339,4243043903368260304929),(1340,139102986346610),(1341,120958829699220),(1342,14020088509751939129436),(1343,13577366650333038387277),(1344,102816485163122),(1345,102816485294194),(1346,26297235985448724523532298),(1347,120956816359563),(1348,57493532858407334707833202927762669594),(1349,100949254013981303954333769),(1350,307043890308155370335036063782),(1351,70730241089747271422132338),(1352,1135028616763613340),(1353,60154585300451411963409791226657194010),(1354,70730646877534465519370282),(1355,9150593986729276547159),(1356,4594454426482128090202614201080816715860148256),(1357,108203325485551235583762470),(1358,1581105),(1359,61479310120983582144144381721146966065),(1360,7261682063565781206096727329161263),(1361,105556874756128),(1362,1666466560019808338),(1363,7261682063566002567025611843829807),(1364,111225787599529900205940815),(1365,544988887400488992),(1366,990463861641951598581708652594),(1370,4243233054552609906714),(1372,8117522270465593417882),(1378,1067481768373346447),(1380,1630361895557636173),(1381,198465338834984),(1382,1139539363686260893),(1383,15101288605),(1384,100615851303058),(1385,129207382007947),(1389,132506252443860),(1394,129205167038618),(1395,1499222),(1396,132506252443863),(1399,1666466566462398514),(1404,14429601930),(1406,136904768422005),(1409,136903761952921),(1410,136902151110809),(1411,1121523865061171353),(1414,139103993299117),(1415,139103993299149),(1416,1794235),(1418,842273745968119942),(1423,1062978719843696715),(1429,9335174029561080512725),(1430,9335174016365196017848),(1434,1121523865060548665),(1436,1842034374364004401),(1437,13208413748962376736809),(1438,6368958884011645846577117779017768),(1440,121510599155912),(1447,205064556347464),(1451,100949475365906288218857486),(1452,11142527033691016134703),(1453,1540294300586934359),(1456,12987016787981905813536),(1457,1121520016770400409),(1459,139104932864208),(1475,1747432393037717551),(1476,123709890822301),(1478,1819489987075645487),(1479,120410617757883),(1483,12550643854),(1487,12953493657),(1490,12550750355),(1491,67707852753721205614714937),(1496,842273747042099354),(1504,9150666050929376960608),(1513,11437499272096421175334),(1515,139102919409821),(1518,995415378779332754),(1519,10268852362),(1520,11585118260682304167978),(1523,1121520017039106255),(1527,12322888959833724805134),(1530,7600743172038122463310),(1534,9150287705671201398812),(1535,1008891537675518010),(1536,9150566928848098377817),(1539,83571004416057),(1541,123708816728212),(1542,1135030815786868892),(1545,13023910258534722691104),(1546,5111736710019457214804648511569964),(1548,102814673133707),(1550,1974499),(1552,842274847291949210),(1556,8486321976872633163830),(1557,9187577558973266985127),(1560,13577348635934797389872),(1563,15101198425),(1564,1085491220020134100),(1566,13355929156955920621615),(1569,106114953109672),(1572,12282118282),(1574,1117015867252736089),(1576,131954280636463),(1577,14698274955),(1578,7896134288640320413774),(1579,8597218685024632193230),(1580,8634085150470546735193),(1583,8560298174177856389209),(1585,9298167934925336166493),(1586,8855364996965891448886),(1589,123709488234700),(1592,1008925627905581208),(1597,1974318),(1599,108202698242195238399959087),(1600,981899631557959818),(1601,119857237205085),(1602,103371422700298190545748056),(1603,9298276032309361516649),(1604,10537255051),(1607,13355924648408021327914),(1608,1532051),(1609,1053945129088696492),(1610,139104395952301),(1611,1013431426757615773),(1613,56524108186546687029100686),(1621,12618117945200271351833),(1622,136903225057464),(1625,1396179110363332663),(1627,8486430115490425069607),(1628,126447528566823),(1629,126456051392551),(1630,128646820257835),(1631,8265123242997524987979),(1632,136905372475561),(1633,8633913996085943459883),(1635,85772108308513),(1638,9150620988537844391975),(1645,9298212957725321977899),(1646,1121523315305357481),(1648,792357796103220073476047437872),(1650,109412398870107956040917039),(1651,1824026575072108616),(1653,6863017558368784269427),(1654,37783396502000237560561704),(1657,123617277286611945135743031),(1659,1532061),(1664,11437526291494759424041),(1667,37782510950181812616658984),(1670,7896026214897338695823),(1675,136905372737756),(1680,96718677764131257345048623),(1684,16711688373),(1685,136902151078056),(1687,136904298856652),(1688,136904298856605),(1690,61479310120983581885907971940762877992),(1691,109411956121223638827786285),(1693,950361788171845811),(1699,309514329703889416103032922159),(1703,500916249596007452945182734355896176640080),(1706,13429788193594314154028),(1716,138553095626845),(1717,29319735037954830299922472),(1719,108202661326189092844003375),(1721,136345952133207),(1724,11142315338119512449051),(1725,131955220553809),(1726,102816485367922),(1728,100065759207481),(1734,136343804387383),(1739,138542827675707),(1742,85766269542459),(1743,8043708243427744768027),(1748,37782510950181813489213480),(1755,113643491624268673533354039),(1757,8855491110951476633678),(1758,139104060399773),(1759,109411734719758510718410799),(1761,111829881506892948957519927),(1763,1139547607271710834),(1764,1139547610493157490),(1766,1824007880823758854),(1768,108203104088588605979025455),(1769,132504104632488),(1770,886401642303803698614343491631),(1771,9150639005135377129515),(1773,1139544862251368629),(1774,15906685155),(1776,8855491099955487432747),(1784,9298275991627162722397),(1785,9298086840441269624910),(1786,9298239962829606887517),(1787,9298122867041077305433),(1790,9298240005716868702286),(1793,12550750365),(1798,76171476923427309207920729),(1799,74962256266689967145156760),(1802,13892821131),(1803,7896044216647773003834),(1804,1080992568866095151),(1805,7895909108658951888924),(1807,810734254791213190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1c06483210bb9 0x18fc49281d303aa 0x32607b808b051a 0x1ca44c483d11219) (w 0x72407b87130192 0x1ec1c940c9998e 0xdb2064c0c9198e 0x68c0f241c987ae)) (q (w 0x75650083ea83a7 0xac24f43218346 0x1ec69480130012 0x3260648cc70de6) (w 0x18fa1b6c64303c9 0xe4e146815782ae 0x32638f80c90e19 0xf7439489350561))) (q (q (w 0xc8424083b5075a 0x22ec0658484875b 0xc841d680690cca 0x3dc38980af0e2a) (w 0x32e06480071296 0x3dc38981e70759 0x33401780450192 0x1c5419087150196)) (q (w 0x312065c0f70e26 0x32e447a41e7992e 0xf5e0ff85ee875b 0x78a065c0cb1271) (w 0x306457c44519976 0x15be03d80b1019a 0xb42c7c9b707d5 0x1c4c0ff80ad019a)))) (q (q (q (w 0x32c386893901ee 0x2a4404683548b63 0x269c24281bb069e 0x15bc39483dd0902) (w 0x6ee2d880c90196 0x1340168c21093d 0x27c44b834d051a 0x57406481bb172e)) (q (w 0x184c49c40cb8196 0xb4c04685528377 0x1ca41af870e811b 0x1b24045872b011a) (w 0x1c444a181bb0e2a 0x120420d84850196 0x32c388852f0192 0x1c5419089da869b))) (q (q (w 0xf7439481ff1286 0x1c4407b87130e1a 0x326064834d0196 0x20bc065c36d0801) (w 0x1b244a38330869b 0xcc61ef84850902 0x19821a7c0ef03c5 0x1cc064435f905e)) (q (w 0xdb66b483708193 0x96a1efc9710e21 0x1cc567849f8192 0x32403985628adf) (w 0x1bda2b7c56f0b63 0x26c03245dd8c76 0x38542ef806880cb 0x1ca4395800904aa))))) (q (q (q (q (w 0x1c5403d841b0102 0x1214064832e8137 0x26c38b432f911a 0x126c0628069011a) (w 0x3854644802503ce 0xcbc0648939013a 0x234039849e811b 0x1342046c5b10ade)) (q (w 0x9f44d0409b8306 0x197c20041e78dee 0x127e0cb83ea865f 0x1c4a2b7c9770b55) (w 0x7e404680830b1e 0x1c3438b80830e26 0x2b4066802d00e6 0x204004808d0192))) (q (q (w 0x7e40f1408d80f6 0x163e28786188193 0x36c23981490b89 0x76c334853b0a7a) (w 0x14ea0edc57d14fe 0x76c1a386010b86 0x1bb40fe81f50b52 0x93438188cf0da2)) (q (w 0x8e20edc3bf0806 0x17fc15a811f03ba 0x7cc13e826f08fa 0x7d6318827f03ee) (w 0x38a0fec57f1a0d 0x3dc3c58b9f0132 0xb040ac41938326 0x10bc21588f90716)))) (q (q (q (w 0x7c414f851884df 0xb0600b81e30766 0x1b9c2c181c507d5 0x3c25841c58cd2) (w 0x8c06043b3801a 0xa9c34340218042 0x285c25788fa8047 0x146612a8814895f)) (q (w 0x35bc0f281970a29 0x2d6c3f4451581de 0x15f6128877a8a7b 0x1d5a2d4c2510b9d) (w 0xaec15845b1888a 0xe9a158c1ff080a 0x20a430386850aae 0x155e1b78a6a8577))) (q (q (w 0x170e28986850715 0x125a2e7c94d08ed 0x125e28986851346 0x4b21d7c3af051d) (w 0xaec29e412d84f6 0xaee342880f0d0a 0x1ca229ec5390fc9 0xef40a145df8e86)) (q (w 0xa9c5b08343076e 0x12cc3fd414394e6 0x208c34c46658f86 0x11da34cc4030dbe) (w 0x210c38e46c9868e 0x1bbc09686dc8dbf 0x100c325824d0caa 0x1bea379c641025b)))))) (q (q (q (q (q (w 0x9541674829877e 0x76e25c81da859f 0x1ffc40283430dd5 0x212e3e587e91016) (w 0x1e2a446c6790f95 0x225e06083a312aa 0x22ee5b0883b0f95 0x5aa492c17b0edd)) (q (w 0x33a0b6c16d130a 0x320c38f40cf8412 0x100449286ee926b 0xd0c1428540927f) (w 0xcec217831c850b 0xf3e1e78962885f 0x80621782010c0a 0xa122c9c5930745))) (q (q (w 0x29400449438da2 0x19542d48942814b 0x1f2c4a685e48b53 0x251e29c871a9287) (w 0x28824aac1f10745 0x22ec405496384a6 0x121c2b648bb9076 0x1bf4280857509ca)) (q (w 0x19043e646fd8246 0x10f41cb85d692e3 0x202c6728812872f 0x9544924977900a) (w 0x1e844068de10dde 0x5443ef49258802 0x1f7c65f881a82a3 0xca4c4c7ef130b)))) (q (q (q (w 0xf246a74085810a 0xf2428449b78da2 0xd0c2598b61143a 0x68c0fd81e093b7) (w 0x144c303878914d7 0x48c28084e4955f 0x6260f981889563 0x8c42728d550181)) (q (w 0x181436686e90b0a 0x144c370824f04a2 0x48c0a684e48d9b 0x43c0838a348247) (w 0x122442c83a30d9a 0x1d6444d873c820f 0x15040a7830a829b 0x80c103827b1862))) (q (q (w 0x1d0439e814f8972 0x150440142078412 0x53c447430b8a92 0x14a4388814f8de2) (w 0x139612686d109ba 0x16c20a6c14d0fd9 0x1ba452745b1887a 0xed41a54a358c0a)) (q (w 0x2ace1da85ee8697 0x2d841da841b1125 0x230c3fd48939186 0x216255bc3bf1476) (w 0x183a55dc70d0412 0x26de12684b3136e 0xa4e14983090a11 0x23438d83c30275))))) (q (q (q (q (w 0x80c2bf856e8277 0x197444388f68787 0x15be4a688ca8a13 0x1e52143c187050d) (w 0x7dc143465d93f6 0x1b7425b8b34850f 0x232e12a84ad1152 0x146a47bc315095d)) (q (w 0xa6614b829907c2 0x106c22282cd07c9 0xed43888183142e 0xf521f0c4af0a5a) (w 0x274c4e143e591f2 0x161c18a85a2895f 0xc54255451b86e6 0xb3218ac3730b0e))) (q (q (w 0x223c37881f11b8e 0x41c09184d28a5b 0x4340c444d38912 0x62636e84891562) (w 0x2002096c12d100d 0x2a6403b45a384da 0x2a924e9c24d0da2 0x28e44df89fb86b2)) (q (w 0x134e2698a3e937f 0x1d424b7c96f0ab9 0x2f251cc7c5047a 0x173a0acc1591146) (w 0xfbc4d945cf876a 0x11ae235880487df 0x1fa254ccbf50f95 0x2a962ae87eb0aee)))) (q (q (q (w 0x233c477864b1471 0x26344d98be68c97 0xcae2ba832a9473 0x2af624189e906a9) (w 0x1e3466186230f21 0xbaa311c67d0f16 0x1b22149c3450526 0x76c38d43cd879a)) (q (w 0x96431a41db811a 0x1afc5464259833a 0x12f40d2819b135e 0x3bc55081e51396) (w 0x181c3cf877d0f3a 0xa4a35fc5130d6e 0x16ba149c24d0da2 0x1f0c3e58a4d1532))) (q (q (w 0x29e411545af8f8e 0x1e52364c0f7089e 0x27843ce87991086 0x1cc435e87a4935f) (w 0xf5c3d249e181de 0xf5e3ce87a10e62 0x192e3df864b0f99 0xa32526c41b05d5)) (q (w 0x190c521c7151486 0x67c4b24abf8802 0x190c22381d2833f 0x27ba223c7150802) (w 0x17e066805f002e 0x17c1d6c03b0759 0x3dc249852f0e22 0x2afc29384010c62))))))) (q (q (q (q (q (q (w 0x270c031894a9583 0x14ac560406391d6 0x23d401d805e9583 0x17e388849301ee) (w 0x2b0e0938a9d0cc1 0x292563ce150011 0x2b042fc40a5914a 0x1a341fe823e95ab)) (q (w 0x8fe200860d033a 0x36c4958dcd0ce1 0x13a427f82e5047e 0x100c361867d09be) (w 0x3a63c480f101d2 0xb960918d79028d 0x29321fec94d05d5 0x12ca27fcad3129a))) (q (q (w 0x24bc0e94671877e 0x100432180f70f32 0x118e45284628d1b 0x1c05782f913c9) (w 0x564259880c815f 0x22ec4f18517077e 0x68c6e18aa485f3 0x1c446298af893c7)) (q (w 0x10741e68036949b 0x1f2c24484b9083e 0x1adc3e187bf0f8e 0x35a45b040378a26) (w 0x2a961908794883f 0x20403d8c530011 0x67e0cf8c3c95a7 0x1c6a382c94d0e09)))) (q (q (q (w 0x235a56bc8930286 0xf3437d83c90526 0x339c55586688527 0x1ac4310829314fe) (w 0x1c4407784a5091e 0x1f2c1e684b90a52 0x2afc56a87c30f8e 0x1adc12686d109ba)) (q (w 0x25343a142938a26 0x221c44987248793 0x1cc41044a5880a 0x137439284b313b6) (w 0x9343688405110e 0x1a2455b48d78b82 0x17aa53fc405110e 0x1f944068aab929a))) (q (q (w 0x235c56cc41f156f 0x2b5453f871b094a 0xa4c2028887157e 0xa34110839291af) (w 0x193456b898694ff 0xd0c3d2867b09ba 0x1936202888716c2 0x22c64588a7f01c5)) (q (w 0x13fc052498794f2 0x19343b089870a2e 0x1ffc4058b610836 0x2b5414988d71262) (w 0x1c7c2028887157e 0x18c6ee8a18814b 0x37cc050892c80c7 0x1c6c1128c5507aa))))) (q (q (q (q (w 0x1efa149c4ff1272 0xa4e3e682931556 0x26643a081430965 0x221c344867b054e) (w 0x1a1c33244ff880a 0x129438d822509fe 0x18c14984dd07f6 0x129656a8abf014a)) (q (w 0x13fe202888715b1 0x190c15385150b69 0x145e28986b70802 0x2b5414984a509fd) (w 0x1c7c55f80a500c6 0x1aaa052c51d0a4a 0x24f40398a030836 0x5e4024429386e6))) (q (q (w 0x22ec20d8986894b 0xa4c38d8405110e 0x2b541d78405110e 0x22c2149cabf014a) (w 0x22c227fc11700d2 0x13fc38d88bb0836 0xa4c08b8405110e 0x2afc05283af15aa)) (q (w 0x29643a842938e3e 0x1c6a27fc7cd1be6 0x36ec27f82610792 0x2b543ca87cb0f9a) (w 0xbc4039839a89ff 0x101444383731272 0x43c30584748737 0x2aa44ad842f0142)))) (q (q (q (w 0x27dc1db82731be2 0x221c34484770e86 0x106c12686d1080a 0xe6c38d88bb129a) (w 0x93444386f909fe 0xa4c56a8723080a 0xdea139cabf014a 0x7241308373127a)) (q (w 0x13b442e87108393 0x21c582817902e6 0x3dc50888a50076 0x1d720b9c4010c62) (w 0xd0c424880d0dfe 0x1c640b982250bea 0x9cc0e488df0e46 0x2941498abf15aa))) (q (q (w 0x203411e875c8393 0xbac5b0865d017a 0x101444386971316 0x93437c84010c1a) (w 0x9864a687fc817b 0xa4c56a81c90add 0x3bc56141c98e3e 0xa4e04c88d884e7)) (q (w 0x31341d3835913dd 0x237c20286890526 0x152c07b81770e36 0x18fa1bdc51f0926) (w 0x152c034839b94f2 0x106c1cd44758526 0xa4c23a8c4d07aa 0x21a1bdc54b06f6)))))) (q (q (q (q (q (w 0x118c07b890711b2 0x162c6e944638e36 0x221c2318cc10ada 0x252c249840510d2) (w 0x1c7c1bd88df0a3e 0x2b5455f80a50392 0x241c46c856488c7 0x13fe325879488eb)) (q (w 0x1c7c202888708e9 0x118c460871f06f6 0x2afc56a80a50392 0x2082052c0f70e26) (w 0x15820e4c3b5056e 0x25b42e642b78916 0x1be4219825f0dfe 0x34ec4e1437b849a))) (q (q (w 0x383434a446391d6 0x11d620288870fb2 0x13de3a384f70fd5 0x1cac387823d0e39) (w 0x162e0938c7a8adf 0x15dc5e9849d0b55 0xf6c240449d8346 0x113c0ab43db887a)) (q (w 0xf1c50f4157851a 0xa340f881e28b57 0x25922fac4010c86 0x3bc2fa460b93da) (w 0x17d639085290e22 0x180e301803f113d 0xc841eb83b5114d 0x22b431f464b915a)))) (q (q (q (w 0x1fe2325c64b022e 0x12e4550464d88d2 0xc843d0879d0f4a 0x1a5628986b701ee) (w 0x27a41fb82370a61 0x124c21e81770902 0x1412355c66b01ee 0x1c8a282cabf022e)) (q (w 0x1c5465d87d99586 0x208607b82370e22 0x1ca21ebc6b507ad 0x1ad6153870d10a6) (w 0x6a63f081a90c99 0xa744f4841b0d6a 0x20844e685af07ae 0x1aac282871b0c9b))) (q (q (w 0x192c55f866b159a 0x93434486970dda 0x141605285f5080a 0x163a325ca2709c5) (w 0x10f41ed8abd110a 0x12042a984e287b7 0x2af2271ca2907ba 0x23c40b458f961e)) (q (w 0x14a438884490d1a 0x1c6c1ed858f0836 0x192c112897909c6 0x138e1da849687b7) (w 0x14141ed8abf075d 0x10fc41a43db814a 0x31aa206c40d10de 0xd6452989a50fe6))))) (q (q (q (q (w 0x3bc666880112b2 0x68c0e98ad30e22 0x100432180f70e2a 0x141629385130dc2) (w 0x1e743d28dd50f29 0x260c39e458f8f42 0x74c0778ccd07f2 0x14a4388858f0346)) (q (w 0x3dc282871b015e 0x144c35b84010c86 0x314c5ef40af8a4e 0x192e03587110a0b) (w 0x16ba410cc531305 0x1c6c41086b58d6a 0x93437684050d12 0x208629380af081a))) (q (q (w 0x1adc25c8c7f0e31 0x20d639287290a26 0x1c6c41088698e22 0x1c8429380af081a) (w 0x1c52057c3db014a 0x2002206c0ef03a6 0x190c20641eb83d6 0xce461b440d8802)) (q (w 0x12e40ff85410e06 0x1fa22a0c24d0da2 0x11963d2881308ca 0x15043ce81eb0fc1) (w 0x1c3c147817908ca 0x1c94039870d0376 0x100430684050d2e 0x6320f5c24d0df2)))) (q (q (q (w 0x234a0f5c1eb00e6 0x1b8438d89af0346 0xbfc40048218a26 0xbfe3ce87ff1216) (w 0x6320f5c1eb1041 0x7ae0f585290662 0x1c840f588690e35 0x2941ed80af0a52)) (q (w 0x1a5438840af8a4e 0xfbc51141eb8a5e 0x200c2a0873e87df 0x14a60778ac3100a) (w 0x20043cb82bd0199 0x20c4294803b0ff2 0xfbc1eb828f02f2 0x14bc567898d0e22))) (q (q (w 0x18c424981eb02ee 0x292a0f5c0f70802 0xeb44ef82bd9296 0x100431884930662) (w 0x1a540c6852f0e22 0x7ae0f5852f0e22 0x163c198c0ef0fb1 0x144c35b85050e22)) (q (w 0x1c6c39083ad80d6 0x29321f7c1eb00e6 0x124c0bb807b0d2a 0x1ad438d450581ee) (w 0x1bb420286890a0a 0x14161f781eb049a 0x142e2858acf0f2d 0x252c4e48359074d)))))))) (q (q (q (q (q (q (q (w 0x5dc46f871b041a 0x200439e81ff0a16 0x14143fd87ff0ff2 0x1014344849307de) (w 0x1f8a1f7c0f703d6 0x1e7c402880710ae 0x8cc4f187a48a0b 0x1a642828aa50912)) (q (w 0x17ba282c71b01ee 0x12b45008339186e 0x1c9439484b90e56 0x8dc38844ad8e46) (w 0x1fe4400839d046f 0x1e743fd87e10f86 0x7ac20186c3095a 0xd54242450b87de))) (q (q (w 0x7fc0d783b5134e 0x6ec606870f08ca 0x183420286970e1a 0x6ee12686f90802) (w 0x6ec38d850505fd 0x1b8435b86950e22 0x142c1f781eb0a26 0x1c942a08a0a8377)) (q (w 0x1b4414781790616 0xce4285870d049a 0xfbc0dd80690906 0x4aa0ddc72103d6) (w 0x109c27382a90542 0xb7c27d8853074e 0x200439e820d046a 0x1fec3ff87e10ff2)))) (q (q (q (w 0x1c6c1eb85af095a 0x7ac1f7850b0376 0x93437684050d12 0x2bc095c4030d86) (w 0x2c7a057c3db014a 0x154c24041bb89f2 0x12020f5c3dd1452 0x28e211ac3dd00d2)) (q (w 0x103a17fc98d07da 0x120424183e7109a 0x10ec1698d2e8617 0xbfc0f5830b1366) (w 0x18468680cc83d7 0x15b414685b30902 0x14c446f894b13de 0x7ac24980f702ee))) (q (q (w 0x7ae2fa822505fe 0xec34784c91131 0x1e9c3cf8597053e 0x74c4e588f50f42) (w 0x1004321863100be 0x100c361824d0da2 0x1d6202fc52f0e22 0x1e743fc8801047a)) (q (w 0x1c4402f80ef125e 0x1a5c07b844d0a5e 0x1be4200860d080a 0x17e0f585f5049a) (w 0xbfe1a48d291885 0x201c3ad86f50fc5 0x33405a89bc8617 0xbfe17f8710816b))))) (q (q (q (q (w 0xcc62fa87150662 0x1fe4400839d05fd 0x1e743fd87e10f86 0x1b0c0f5805f0662) (w 0xf6c05785f50806 0x1dc43ca405f814a 0x20141ec873e815f 0x2bc139819303d7)) (q (w 0x148c38884010c86 0x192420d8ada815f 0x25f436484f90352 0x1f843e187f90642) (w 0x148c38880af0f3a 0x101420186970d86 0xd4429083b50e36 0x29428e8683067a))) (q (q (w 0x147402f419380be 0x7fc2c587308663 0x257c0b281e308d6 0xa3c0bc80491062) (w 0x18c4517818f0e22 0x59607b84010c86 0x11a4196808f0c55 0x1b2a0c7c7990f3e)) (q (w 0x296452282db06b6 0x1f8c04a847908f6 0x63c56188070eb6 0x1cc38d8c7f097e) (w 0x13fc388869d01de 0xfa444d841b0a46 0x101434b84030a66 0x93437c84010c1a)))) (q (q (q (w 0x59429085130d6e 0x4060808ae8812b 0x3bc4f08ac303d5 0x25463d84010c86) (w 0x2941988721012b 0x1e720c9c19300be 0xd6c448418f831e 0x11ec0cc86670b9a)) (q (w 0x1f8c185848f04be 0xc846b788070eb6 0x13fc0c781a904e6 0x1c6c30686f90d6e) (w 0x144c20186970e22 0x148c4408401049a 0x28c420d8a91080a 0x14740c58d170a42))) (q (q (w 0x64c0c7c54b0b3e 0x13202fc0a500be 0x57409f404d82ba 0x4e609c8710827f) (w 0x1c42081c15d0205 0x574354419393aa 0x7ae0ae84cc8353 0x6fa12fc15d1481)) (q (w 0x326c38841bf82ba 0xc2e46d871085b7 0x324a190c6d70e21 0x5744a8433182ba) (w 0xd263098710867b 0x1c420c6c15d0319 0x5742244027804e 0x5760ae88e286b7)))))) (q (q (q (q (q (w 0x1c421cec8d50e21 0x4c438843d79436 0xf6e25787108263 0x1c6a1f3cc530e21) (w 0x185c06b43e9811a 0x29441a83e881af 0xfbe390831f0a4e 0x1adc1c186031add)) (q (w 0x190c07789330a26 0x14741f7443b8802 0x1e6c21d87c087df 0x34aa224c0a507d2) (w 0x111c0314465872a 0x1cc2031c3ef063e 0xec4cc80cd123e 0x1e843ca8b57054e))) (q (q (w 0x10ec38c44478f36 0x1374223840d0877 0x101433d85130d0a 0x2941f48527063e) (w 0x19da206c7210a3a 0x122c40086b11b9a 0x74c6e180ef01da 0x1004321868d135e)) (q (w 0x385a223c5130dc2 0xdc425b83b5160e 0x1e5432e842118fe 0x1a7c3ce87990f4e) (w 0x11ae28986b7049a 0x1fb441781d30891 0x190c26e80f70f36 0x112618f85270802)))) (q (q (q (w 0x1474235843b0e41 0xc7c2938449088e 0x13741f78063081a 0x18e05283e9011a) (w 0xeb45f78335198d 0x1c841f484050cf6 0x1c7c63d8719129a 0xcd605280630e92)) (q (w 0x21c21d6cbdf198d 0xeb21cac39513ea 0x31ec1ca88df02e6 0x1c8c04683e7066a) (w 0x18c05287490e3e 0x106c11b839282e7 0xfa4425894d0c02 0x31ec0b987490e3e))) (q (q (w 0xc9c2328063014a 0x1f840ed87e4864f 0x212c395894d10b6 0xfa43a481730e3e) (w 0x294031832718f6 0x9cc38a417385fe 0x18c39181730e42 0x18a0b9c52500c7)) (q (w 0x133c59642738216 0x1bf40cb8634864f 0x186c06b425d84ba 0x2f8432183f91a02) (w 0x35e09384010c1a 0x5e442e803b1179 0x21721c9c28f066b 0x38c0bc827784ee))))) (q (q (q (q (w 0xa3431f8221051e 0x45c20086310ab2 0x5cc391852b0a3e 0x8860318abf04e6) (w 0x130c50081fd07fd 0x1804319817d0302 0x1e843d3865d09da 0x23452a879b0f4a)) (q (w 0x9cc0b98221049a 0x147c29580a507d2 0x2a7441341fd80c6 0x10043188a110076) (w 0xe560fe817304e6 0x10043188393198d 0x7f4031852b11be 0x9cc05281730e46))) (q (q (w 0x9741214395872a 0x1fd43fb87f10487 0x126428f81fd072a 0x1be43688063157e) (w 0x88420186c3049a 0x7f613981730e46 0x976046881d0199 0xe561398a570319)) (q (w 0xb944a489d701ad 0x30f41f182e309d2 0x1004306863112ee 0x35e09384030d86) (w 0xdb215ec06b0579 0x35c24382bd189a 0x23413c8395129a 0x7f4126869f157e)))) (q (q (q (w 0x1c5456180e701da 0x2940b987230442 0xc5a05bc0b704e6 0x7f403180b70a56) (w 0x1c8c1108715024e 0x18a05bc27302e6 0x147c05b40d78a56 0x1be42b740b780c6)) (q (w 0x1c5420188ef049a 0x9e639184010c1a 0x7f411080b702e6 0x36f42958ac4816f) (w 0x197444c41fd97ae 0x8863cd87a70f42 0x1b44031851f0e46 0x972171c173049a))) (q (q (w 0x209c0bc88df160a 0xec0fe80d705c6 0x18c07b8a110142 0x5cc05b84010c62) (w 0xeba0fec0a504e6 0x190c031851f1486 0xb8e0b980b70802 0x18c466383351609)) (q (w 0x88446f871f0802 0x1c8c0fe80d705c6 0x93436880630a3e 0x2941398173016e) (w 0x35a426d837083fb 0x49c18b894d044a 0x1c8c17180d70442 0x1b4434f80630a3e))))))) (q (q (q (q (q (q (w 0x9cc0b980b7049a 0x1c4c0fe80a507d2 0xec44f406381ee 0x14942fa40a5816a) (w 0x1aac115864c816b 0x2b0455f81170cd6 0x1a5c344824d0dda 0x18c07b80b5080a)) (q (w 0x2de02f83e9011a 0x1e7414981570149 0x1a0c1da80af18f6 0x2d456080b706a2) (w 0x17c1f4808d00c6 0xf1c676890c814b 0x323c073814d0a02 0x49c561823d12fa))) (q (q (w 0x1fe43e187e11002 0x25463d879d0ffe 0x2b04236812b02ca 0x101434b824d0df2) (w 0x100c36184010c1a 0x17c1f48063016a 0x233455e405f814a 0x2b0421e8211012b)) (q (w 0x42c02f40a580c6 0x51c0cc8604815f 0x1ac43598dcd08ba 0x1c744be8c8f091a) (w 0x39c38c8723024e 0x183456087d901da 0x126420186c30802 0x2afc08580a50e2a)))) (q (q (q (w 0x17a052c0b500be 0x1c8a052c0a50a3e 0x18c41c940b7816a 0x2dc56088df0802) (w 0x17c0858715016a 0x35e02f810b031a 0xaf438e848713b9 0x1b0c5608073024e)) (q (w 0x35c55f80a50806 0x1c5405780b5016e 0x2ba2052c0af031a 0x147c05240af80d2) (w 0xfc44d3405f80be 0x88c13b8194814b 0xbfc147828d02f2 0x1c5405b84010c62))) (q (q (w 0x63a05ac05f1582 0x17c03180b50a3e 0xfa44db405f8bf2 0x17c38b406382aa) (w 0x1a2451d83e8816b 0x27e43d48405136e 0x17c3d887af0f6a 0x19740318794816f)) (q (w 0x7ec3cd879d0f42 0x2dc0fd89a1016e 0x1ca429385c109ba 0x5f40b340638a3a) (w 0x10042708631023e 0x28d205bc0ef0972 0x1bb40c38185049e 0x7ec12685e310b2))))) (q (q (q (q (w 0xc7c25080b481af 0x160c1c383a6822f 0x944127861d0dca 0x4ae1df84c50a1a) (w 0xffc34486550e4a 0xefc09e824d0e06 0x170402f814787d2 0x2dc3f8414d83f6)) (q (w 0xc7c08b814d0fda 0x2d438a806309ba 0x45e4b1876080c7 0x18e28e80630e51) (w 0x12720a6c25510b1 0x10ac29d889319e6 0x1a7c37686430dc2 0xf3430786090f56))) (q (q (w 0xf2412684010a26 0x12e42f5861f0f5a 0x1ed44fc87bb0f52 0x17c3c987b10f5e) (w 0x20020abc52700c6 0x20343fb87cd13b6 0x93412a869f0da2 0x55c0fd871510b2)) (q (w 0x55e03184dd0a4e 0x1ebc3da81db0f75 0x194a0b2c05f0f62 0xefc0d781471322) (w 0x93432a81fb07d2 0x2f4c05b4147863e 0x51c3f687f1105e 0x7642008643063e)))) (q (q (q (w 0x17c38a81fb09ba 0x51e0ab806302ca 0x7d20abc1d91441 0x51c39441739266) (w 0x5f62478964828f 0x18c395814d0e29 0x21620a6c0b503f6 0x3bc4ec418f9b2e)) (q (w 0x6be0fd8801032b 0x76e0fd81950f39 0xe2a0fac1fb0329 0x7d40fec4c7058a) (w 0xa04344857f02f6 0xefc202870307fe 0x76c108c25503f6 0xfa42998063035e))) (q (q (w 0x51c0a680b5063e 0x1fb40fa831e80c7 0x1ca402f80630f5e 0x126c227834a80c7) (w 0x7ec2fb870f028f 0x1c54031805f0e2e 0x16b20a6c24d0caa 0x19540a680b503f6)) (q (w 0x190c0e9414d849a 0x2acc3a041af8802 0xf6441a88ad114e 0x5341f484010c86) (w 0x18c18f80b503f6 0x6ba031c51d0e42 0x1ed405b814d81de 0x2de02f87930f62)))))) (q (q (q (q (q (w 0x1c54140823102cd 0x77c318805f18a2 0x7ec200864301de 0x59e18f84dd016e) (w 0x1e743fd8d211001 0x195405b81fb02ce 0xc7c03184dd049a 0x1d12031c7290a3a)) (q (w 0x2bbc62b40b784aa 0x29b20b3c5bd0b72 0x1a20d7ca5d043e 0x285a0edca17062a) (w 0x3bc0f2421f8836 0x214400e83228443 0x34d2111c79d0cda 0x68c12882258442))) (q (q (w 0xa1c44781c70446 0x93432a81830de2 0x1b8420086430c62 0x371c49d422b8a26) (w 0x8f62c3888f03e2 0x223c0f8816f142d 0x1ec40d1822084e7 0x1004321805f0f26)) (q (w 0x17042cf822a84ef 0x208c0f2428d84ee 0x190c0ec828d09d6 0x145c3d4428d8802) (w 0x2862149c05f0f62 0x1fea139c2730a1e 0xa4c13982bd8c16 0x1b3c24381db0e36)))) (q (q (q (w 0x13740ec8527051a 0x18c18f85130d6e 0x93c0738d3484e7 0x1e740d1825117a6) (w 0x34d2146c50d069e 0x29ca171c239023e 0x1e6c3ca8a3d0376 0x3bc428811d03a6)) (q (w 0xb8a0ddc183092a 0xa3413e81f703e6 0x13740dd879d0346 0xfa42e080630b3e) (w 0x1f1c0b98bd28377 0x6ec3d0817389d6 0x1b4432a81d904ee 0x18343218631049a))) (q (q (w 0x1b84202867b0802 0x149c139831f0a26 0x7449980008377 0x19b442887950556) (w 0x18c40778d6f12ca 0x144c35b84010c86 0xfcc30c401d87d2 0x28f414a84f9035e)) (q (w 0x743f680bf0f86 0x934368805f0306 0x1b3c24383e90526 0x121c15e806303b2) (w 0xfa429381bb0d9e 0xc7c28986b704e6 0x8aa00ec06303b2 0x18c2e0859f09ba))))) (q (q (q (q (w 0xc7c02f87170e4a 0xa1c0f98222835f 0x1e8443d81830de2 0x93432a805f0f26) (w 0x59a0ddc4010c62 0x47c112416787ba 0x9f40fb81f30472 0x5cc0e9c1a3051a)) (q (w 0x6bc38a89790e2e 0x167c26e81d900be 0x93432a801d0b82 0x1b84200860d0c86) (w 0x5ce031831f0a26 0x26a4476838911f5 0x740b985870ebe 0x3bc065401d80c6))) (q (q (w 0x68c32088010197 0x6be12a89fe82e7 0x1c5c0b98223901a 0x13740dd801d00be) (w 0x9dc18f4173863e 0x19540e9880c844b 0x10043068643049a 0xada115c5130dc2)) (q (w 0x17fc2fd86b306ca 0x7cc07780ed0c0a 0x47c1f581e503ee 0x8ac12a826d0476) (w 0x1b8411287150346 0x100428986430c1a 0x13740b983e9063e 0x47e00e80630b3e)))) (q (q (q (w 0x12ca0b9c8930e35 0x200440687cd15ae 0x93434f84dd0fee 0x8961fd84050cf6) (w 0x1f320aec63b02b9 0x1ea2115c80d083e 0x47c3da829302e6 0x1a7c00e805f0da6)) (q (w 0x5ce293831f049a 0x1f1c3a085170861 0x5cc32085190ff6 0x47c00e8527044a) (w 0x5ce26e831f0376 0x1eec4fc85eb0f59 0x93434f822a844b 0x108428385ec8457))) (q (q (w 0x5ec0bf81f3085e 0x1bbc36e87c70fca 0x149c112822b0c82 0x195434f81bb02e6) (w 0x17c18f86d3049a 0xc7a0b9c01d09ba 0x5cc567863b140a 0x1c6a115c05f003a)) (q (w 0x149c1498239846a 0x47c0b9831f0456 0x145c11c423b80c6 0x6bc18f88010f9a) (w 0x6ec11585270476 0x7426e8173063e 0x5f200ec11f00c6 0xad40008621001e))))))))) (q (q (q (q (q (q (q (q (w 0x9fc428866d024a 0x18c4077893313b2 0x144c35b84010c86 0x1c841f484dd0a2e) (w 0x47c05a8715063e 0xccc3564001803a 0x93437c86550842 0x628e8000801f)) (q (w 0x2f4c12880eb0c09 0x259c0fc881511e6 0x1004321824d0caa 0x18e1df89a2803b) (w 0x260a075c53d0fd1 0xd2449b411f8692 0x253449a82ea824b 0x496040812482e7))) (q (q (w 0x1ebc3da86710f51 0xc9c2de417d8f72 0x2bf426b41af9606 0x1e64447836103e2) (w 0x149400041bb8f42 0x19740c189d28003 0x8ae3c987a10f2a 0x1eba11cc9710f8d)) (q (w 0x7cc2254225844a 0x8ee44786f1050e 0x8aa0f3c08f03cd 0x1a9c683422b80be) (w 0x2846ce86f684e7 0x106c4b74277811e 0x1ebc4fc89b905d6 0x1fe213ec5130dc2)))) (q (q (q (w 0x200c40287c513b6 0x934368869f0fde 0xd6413b8412851b 0x68c28986e10ac2) (w 0xa4e55787fe84ef 0x106c22283fd08a5 0xa34149848904ee 0x1704126865503b2)) (q (w 0x1c540d1874904fa 0x32ca14ac05f0002 0x19a437385850396 0xbac1ea8303058e) (w 0x157413b83870836 0x1b0c20086430ac2 0x144c37081a30806 0x72e509859f0b82))) (q (q (w 0x21142e481f3153d 0x246c13b84450b62 0x167c39181cb0fe2 0x195402f827d052a) (w 0x144c37081a3049a 0x1c543a485c10002 0xf4c15186c68397 0x26842d281f90fd2)) (q (w 0x1a7c01b88c30686 0x15742b08387049a 0x2b240d185130dc2 0xa4c24484030d86) (w 0x14e4425403783b2 0x48c4504037806e 0x1f1c59d8579143a 0x2b2401b880b147e))))) (q (q (q (q (w 0x1adc126869f07fa 0x15841c384030d86 0x76414984890aba 0xde0d185130dc2) (w 0xa3401b88d11341 0x47c3ad403783b2 0x1f8c00e80d10e7e 0x1fbc40187c50ff2)) (q (w 0x1f242e784aa81a3 0x2d3a091c5130dc2 0x7cc38d8585077a 0xed456489a10956) (w 0x15d409188c316c2 0x15842ae8359070e 0x1b0c126869f0912 0x144c37081a30806))) (q (q (w 0x107415641238b3e 0x2d8459c84b50d8e 0x16a43f081f30686 0x48c4d086650f86) (w 0x3442cf824d0d3e 0x1adc26987fa8247 0x144c37084030d86 0x26845d384aa84ef)) (q (w 0x157438d83590aea 0x1f7c48d85db0ac2 0x34413b81230fda 0x72c38b80370b3e) (w 0x76402f85c10e92 0x68c00085130dc2 0x2842ee40378e2a 0x105a068c05f011e)))) (q (q (q (w 0x48e2b082d90836 0x1ecc4dc868f16c2 0x1ebc3dd87b50f52 0x144c370824d0d3e) (w 0x1ca20e5c4030d86 0x36343958293093a 0x190c12686ed03b2 0x9f628986e10802)) (q (w 0x230c1da89051341 0x15742ba824d0d3e 0x68c28986e10912 0x14dc2bd8272851b) (w 0xa343e68ab109f6 0x1b0c36884890aba 0x144c37081a30806 0x9ce1268655050e))) (q (q (w 0x7cc55481850595 0x19943e188010b52 0x93436882731342 0x28fa139c59f025a) (w 0x9cc3fd880d0312 0x1b0c126865504fa 0x1d240e5812d0806 0xdc02f81a301a2)) (q (w 0x17b20c4c7150002 0x1fdc48d86730246 0x1d240e58189061a 0x144c370805f01a2) (w 0x68c00084030d86 0x1d1a068c0370e2a 0x1fac05e801d023e 0x409688010f9a)))))) (q (q (q (q (q (w 0x746b48536803b 0x17c0688749044a 0x1d2455b8715006e 0x4b44bd803701a2) (w 0xdc0688749044a 0x100c361805f0e2a 0xf7c404401d8002 0x79c066403791be)) (q (w 0xec4a68328817b 0x19ec3db87c9017a 0x23428986e1080a 0x1c543a480370346) (w 0x76000805f003a 0x1fea01bc0011389 0xdc4b740bd907e 0x7428986e1087a))) (q (q (w 0x1c3201bc7150346 0x36344d040d18a32 0x1d1c0fc89a08247 0x17c38b864b01a2) (w 0x12aa01bc715006e 0x439140d187ba 0x16140fd89a08313 0x1954143861d0dca)) (q (w 0x144c3708489049a 0x55c128824f0346 0x222a0abc1d90526 0x128c0f88693096e) (w 0x1f242ed82a71342 0xd642ba80d10e36 0x1adc24485610aba 0x3460d185130dc2)))) (q (q (q (w 0x1204485841b0cf1 0x59c39e871b07e2 0x1f0c3f081f103f2 0x6240ab80d11342) (w 0x17040d185130dc2 0xdc38a87490e2e 0x55e02f8001003a 0x55c4018a6b04ed)) (q (w 0x190c02f85c10e2e 0x55e38a80010802 0x1ea43d682910f65 0x59e3d887bb0f6a) (w 0x7409180d10e41 0xdc3a48167025a 0x55c02f84030d86 0x23c201bc7150002))) (q (q (w 0xe5c3a489af0346 0x7400085130dc2 0x1c5a00ec03707d2 0x34602f87150246) (w 0x7cc39182c90e55 0x167c3928cb304fe 0x1c5c200864301a2 0x401b801d0e2a)) (q (w 0x694556401d80be 0xecc01bc94f0c3a 0x7cc0b68707028a 0x3bc25c84bd020a) (w 0x1e7c3c987a110f6 0x17c3ce85971542 0x18c4126865503b2 0x144c37086b70802))))) (q (q (q (q (w 0x30f2068c01d0002 0x26e455387730a6a 0x7643d887b50f66 0x68c06587f8820b) (w 0x32e000801d01a2 0x3bc3b9827b17a5 0x24ba091c1a30c6a 0x3b427c8dcd1b7a)) (q (w 0xa1c383887301b6 0x2abc4898183111e 0x93c12881230ff6 0x32c0938ab50c6a) (w 0x17c06881a3020a 0x934368865503b2 0x1adc20086430c62 0x420186c30a26))) (q (q (w 0x1e4a065c5c1003a 0x1004318805f020a 0x100c36185130d6e 0x1e82068c01d0002) (w 0x7400081d90d7e 0x74c0fd834e820b 0x93432a88030ff2 0x1b84200860d0c86)) (q (w 0x34400e80010a26 0x32c1f481050b82 0x55e0938a76825b 0x32c1f48105025a) (w 0x1e52065c0d1003a 0xc9419c803b066e 0x25ac0b6829f05b2 0x1e9c07789650d1e)))) (q (q (q (w 0x1e742cb879f0f42 0x1004318824d0da2 0x100c36185130d6e 0x32c068801d0002) (w 0x49c09185a2820b 0x8843fc41238346 0x414091c1a30246 0x190c00e80d10196)) (q (w 0x7600084010c62 0x72065c58d071d 0x1ac2b140d18216 0x14ac115410587be) (w 0x2943cd412d8932 0x24640f881af025a 0x93432a87a110aa 0x21ca052c05f0f26))) (q (q (w 0x1e9c096c4fb04ca 0x1040f98731014a 0x60c42a86f10dc6 0x17c3cf87930f42) (w 0x195400e849903b2 0x4068824d0da2 0x200c0c184d8814b 0x18c40c18b5882cf)) (q (w 0x1284405416d8802 0x2ad4047816d0313 0x93432a81d902ce 0x195411d880282db) (w 0x144c37081a3049a 0x14c19585d4835f 0x3b400d84f90bf6 0x1c1c42e85ff10e6))))))) (q (q (q (q (q (q (w 0x19540c1828710aa 0x1004318824d0da2 0x9441278ab5024e 0x1b200dc1a30c6a) (w 0x1c92029c59106fa 0x5b42cf81af0036 0x17c05a85c10932 0x29400080d1003a)) (q (w 0x200c37988068037 0xa1429587cc80db 0x1264369816d0b3e 0x93440686d1003a) (w 0x9b43ba863504a2 0x1b402f81a3024e 0x4052801b016a 0xfc4240401d81a2))) (q (q (w 0x746c68747087e 0x36c0768dcd0fd6 0xa1c42a80410e0e 0x9b41278251101a) (w 0x49c55a86350ed6 0x68c00d80b500da 0x18c41268655014a 0x406884010c1a)) (q (w 0x40ab87228037 0x6c06880b50e2a 0x7646284628037 0x1b600d800103b2) (w 0x286420d84f908b5 0x219432c40a5942e 0xd140fb86f91b52 0x223c378824d068e)))) (q (q (q (w 0x13ec37181830c7a 0x55e25c80d681a3 0xd6408f84610e9d 0x5dc1ba87330f5a) (w 0x20a437d871b07a2 0x17c3d887af0f72 0x35c402416d8b82 0x55c39041af8a92)) (q (w 0x1a5c0b687290397 0x17040ec8493080a 0x1c94000801b0e2a 0x6bc0c1844082db) (w 0x1c5400d87170dc6 0x420086310b82 0x1ed20d7c05f02da 0x17c0b681af0312))) (q (q (w 0x1d2451d87a882db 0x17c3d887af0f72 0x26c44d6418987d2 0x15b45088575017e) (w 0x7ec1f581971496 0x93437684930036 0x1a240c483e9011a 0x33402c8001080a)) (q (w 0x1ca402f81d9020a 0xffa05fc72502da 0x36dc1df81fb0256 0x1c5c0c1835f0882) (w 0x19542e0801b03b2 0x1004318824d0dda 0xfa402f84050d12 0x1c8c38a80bf024e))))) (q (q (q (q (w 0x202a095c00102da 0x4ac3fd87b503ea 0x1c7a05fc05f017e 0x1c3c092871b0a72) (w 0x93432a81fb0bee 0x5b644e80cc8257 0x1c5405a812b0e51 0x846e682e68257)) (q (w 0x774246845d112e 0x21cc06d86b301da 0x94430285a90e0e 0xa1c3fa8dd703e6) (w 0x1b8c44786f102ce 0x1b4431880b50306 0x4ac12684010caa 0x1c5400d800103b2))) (q (q (w 0x1c9405f849900be 0x4ae08580be8043 0x188430d848d1a6d 0x139a0b3c6150c2e) (w 0x6be093897d086e 0xe340d784fd0389 0x1b0c38183ff0986 0x245417341af8806)) (q (w 0xabc27e801f0772 0x293c61e84e90986 0x1acc33786e9091a 0x1a24376860501b6) (w 0x217420186c3080a 0x1c1c07680e70306 0x93c2008631024e 0x19540fd850d04a2)))) (q (q (q (w 0x6bc45a401f849a 0xfe406c41af877e 0xf40d7816713ae 0x94c1278251003e) (w 0x143442e80e701da 0x1c5c0fd81830e0e 0x19541f484990b82 0x1b0c2008631049a)) (q (w 0x1ca439181270806 0x2fc02f87150256 0x1c9400080210036 0x1b408584928043) (w 0x8406cc001017f 0x2946e3875681db 0x1bc429681f104a6 0x13e450c412b911e))) (q (q (w 0x1c8c20186c3187a 0x84036848701da 0x8638a801b0002 0x1ca436e8c8701ad) (w 0x1954176801b1b1a 0x17c38a81d9049a 0x17c010871701af 0x1fdc092894681db)) (q (w 0x1ca442c86dd0c76 0x1c9432a87171b1a 0x17c0108715049a 0x1eec12187b882cf) (w 0x7146c6888e838b 0xbb440c80ed0932 0x195436886f90d86 0x7640b3824d0806)))))) (q (q (q (q (q (w 0x401087150036 0x28442f40ed80be 0x7840cb8a4b0aaa 0x363408280cd00b2) (w 0x23400d84930312 0x101434484010c86 0x42c000805f01da 0x17c0b287b880b3)) (q (w 0x20020b2c0ed0042 0x1ca40aa818309a2 0x2034108880a82ab 0x5566c6871502aa) (w 0x5543f8881f0359 0x3b439183e902ca 0x8402c824d0da2 0x1ed20aac05f0002))) (q (q (w 0x6bc00f4165838a 0xfa4394818309a2 0x12640b280d31b1a 0x1be420186c302aa) (w 0x1c8c02c824d0da2 0x6c38a80210002 0x7f200fc0ed00be 0x13445f08db702f6)) (q (w 0x7c406880b13ee 0x1a2409383e9011a 0x59430686ed027a 0x100c36181550932) (w 0x1c8c12686d10df2 0x100400d871501da 0x16402f80010042 0x1fc404d87f6803f)))) (q (q (q (w 0x55424c8165003e 0x100c36886f90d86 0x17c3918059049a 0x401087150036) (w 0x166010872a803f 0x1c942cf82cf0e45 0x2d402c801b003e 0x134204dc0010e2a)) (q (w 0x203440180ed9322 0x59608f876282ab 0x9fc2c0819907d5 0x13ec34d84730c7a) (w 0xd040b2872504aa 0x1c7c39180d501a6 0x1c8c076805881a7 0x7c2cf80b501a6))) (q (q (w 0x8402f801b0e2a 0x2200fc09b0002 0x113c506831b00ca 0x1bc1a4849b1282) (w 0x72c08b4021803e 0x2704316405983b2 0x42c2e0802100b2 0x17c0ec8715016a)) (q (w 0x55c48940218036 0x216439481470c5a 0x17c085802105e6 0x6c2e080b50e2a) (w 0x405f801f03b2 0x214c31280108043 0x1d1c38d85ff0d7a 0x47c4098125050e))))) (q (q (q (q (w 0x93c128863b05da 0x1954321868904aa 0x934200840510b2 0x7646c680d70932) (w 0x1c5405a802100be 0x1cfc16787408023 0x7c45b140598a32 0xfc408f863b10b2)) (q (w 0x164395406580be 0x2d400f871500ca 0x442cf80010042 0x314442340118036) (w 0x86008805f016a 0x124c02cca270a9d 0x8400f801b00da 0x190440340658002))) (q (q (w 0x269c1aa409b9006 0x113469883f1195a 0x223c31d874703e2 0x17c37886410082) (w 0x93432a801f0e2a 0x2d403280110042 0x19400887150446 0x1bac38c4011816a)) (q (w 0x20aa010c3e90e42 0x1c8c010833910fe 0x86085864b0e3a 0x224707844f13d1) (w 0x2d40108065811a 0x400f874901b2 0x10d410a40218022 0xe3438c870f0276)))) (q (q (q (w 0x1cac34d88a90786 0x1c8c3a4811f0c76 0x195405a872900be 0x93437c86ed0da2) (w 0x2fe00080210022 0x2af415f841b0f45 0x1d2439589cd1c1e 0x1c54046801f017e)) (q (w 0x8400880b50e52 0x1a6c39140bf8e4a 0x120420d872b04aa 0x6642c040d387e2) (w 0x1c8c32983eb09f6 0x1cfa06bc24d0caa 0x35c13f81f9133e 0x2243958d310672))) (q (q (w 0x167c00f871501a6 0x1b4405a801b017e 0x40108011049a 0x2544a040218e4a) (w 0x94c3878095889e 0x2fe39481fb0a1a 0x22b417a89410111 0x195400d8715017e)) (q (w 0x2d4008801f049a 0x13e42e940118042 0xce42a786bb07da 0x1b42c38b670926) (w 0x1b4405a801b0022 0x4010801f049a 0x134439140118e4a 0x4438a81830e56)))))))) (q (q (q (q (q (q (w 0x55405a80210002 0x1c5401080b50022 0x6e63d80118002 0x10f44e7836b1405) (w 0x8665d8bd2803f 0x6840ee847d12a5 0x18c403b8635170e 0x1c82036c1f30802)) (q (w 0x147c00d80b503ea 0x8205fc7290022 0x86200864303b2 0x2142069cacb0995) (w 0xdfa06bc12102f6 0x3bc0cf40d98a36 0x1ecc3d889b9024e 0x144c20186c30d6e))) (q (q (w 0x1c54010801a81db 0x1ac02987e08043 0x19840068dcd00e6 0x9ec48980db10ba) (w 0x117431a808f04a2 0x5343fc873d024e 0x840f981f903ee 0x402f81a301da)) (q (w 0x1c5420086310b82 0x3722006c01b017e 0x118c0e78a190a86 0x764249800d11d6) (w 0x147c05f80110002 0x48c38b400d8022 0x190c318805f0e2a 0x6c000800d0802)))) (q (q (q (w 0x2fe006872a8043 0x93432a81d9016e 0x2de05a801b0e2a 0x11f44eb82b503bd) (w 0x24cc3e68383007e 0x3bc00886430a42 0x201c3b9817f01ae 0x2d420086310e2a)) (q (w 0x3466d88010be6 0xf9201fc01b0002 0x1f14302842f04de 0x1014344869f0fde) (w 0x7cc377817f02f6 0x35e12686550dba 0x1f042ba826f0b99 0x65c302806d0ada))) (q (q (w 0x1c6c29080d70c6a 0x1a7c24981d902ee 0x8400884050d12 0x5fc0bd86f904aa) (w 0x1b740f9801b0dde 0x41268655017e 0x1f8a010c0b50e2a 0x1efa06bc7ef001e)) (q (w 0x35c03687c1001e 0x95436e80210a42 0x195400880b7017e 0x6c38a8001049a) (w 0x28bc3864021816a 0x62c2b7406d8022 0xfc28c806d0e46 0x1c5405a8021016e))))) (q (q (q (q (w 0x183412686f90022 0x3420286970802 0x9fc4ec40218002 0xfe400877301de) (w 0x134413f81950e41 0x2d438a801b007e 0x3420086310e46 0x4428f80210002)) (q (w 0xec2006c7130003 0x10842f586ad0d4e 0x1e9c3cd879909f6 0x1b443cf87a10f3a) (w 0x53a008c24d0df2 0x13c495401b8c82 0x27fc10387288043 0x6a419b403f867a))) (q (q (w 0x195c2a682d9053e 0x1ec43dc89b9024e 0x17c3c987b50f66 0x1adc12686d10a4e) (w 0x1fe2027c7490a26 0x1b443cf88030036 0x301c447401b849a 0x1f94655874080db)) (q (w 0x1c400482f700da 0x1c6c202868900f2 0x1d240068083009e 0x17240b68760816f) (w 0x2dc3d2880b0306 0x1a42027c749009e 0x8400440b780be 0x51442e81290f3a)))) (q (q (q (w 0xcf44ff801b038e 0x31440b48dd7016e 0x13c01d804511ea 0x1004318852700be) (w 0x1fc00640218e92 0x6c40240218042 0x223c03889088037 0x31344b440458f42)) (q (w 0x18b2027c7f10fda 0x1d0417a82091282 0x17c027806d124a 0xcc03880830002) (w 0x1d240108527016a 0x25043b0404f801a 0x60c40985c905ea 0x13c40582cf0fea))) (q (q (w 0x149c00d8021008a 0x2d43a4800d0066 0x96a00dc00d00fe 0x1fc03c80091c2a) (w 0x3402f801b00e2 0x33c387401b8a42 0x15f2010c24d0caa 0x1bc44478631049e)) (q (w 0x6a022c1830802 0x1e4563401b8a56 0x8f2027c07f073e 0x161c4e181f112ba) (w 0x1d243d08011111e 0x46249801b0b3e 0x4b2036c8c71655 0x2f7450b40bf838e)))))) (w 0x6dc1bc82e8819f 0x36e03f82f70012 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(6,1523894),(7,75260244393928289509924896),(8,326709956828486505585701066138046278615072),(10,1121499123834781831),(11,1728719),(13,16644694202),(14,626472924366164551715769466994),(15,76473450475234845865468110),(16,702628066685837337),(17,569520125813064405312535650375),(19,9335065914029139451950),(20,1035928528602734689),(24,986391135013396614),(25,9150666050926625734753),(26,136901748514995),(27,33798608172834084827045338062267115496124772057094),(28,12147990675),(31,61149518437968573467819339860316381216),(32,96718234826095207838384153),(33,8043645193034236928064),(34,279805278885238586821382062112),(35,9597673518),(36,1035927973074952234),(37,1117019163707097185),(38,927820147581829167),(39,1008920128870866977),(41,626472923591311190692121952371),(43,8117522254519789093004),(44,1139547610426384498),(47,1581242),(48,121510397894811),(49,544998783340732503),(50,626472622134669104664430518305),(51,120406858768467),(52,995415378846400626),(54,76473745650164372231331954),(58,1116978479695863836),(59,35738154827808),(62,931005870987166365753912754266),(66,9150666050928773619809),(68,85772108046369),(69,1139532211961094177),(70,1761313),(74,1139542662221250717),(75,75264155635162102235725938),(76,139104395567159),(77,623994323982562180094300119072),(81,842270998262947987),(82,5132066158321991996705743103713312),(83,12618036865563303231567),(85,12987489698378708353056),(87,8892344073305359761522),(89,8154442781860782784658),(90,1523776),(91,1053944571681431595),(93,4612122903327518466074),(94,8855491124144945102947),(95,61147023404446352143336132103339712560),(96,58830449360938),(97,522480784801194034),(99,103371644007129452095668311),(100,1396151622304055321),(101,4746623653796751577721440081281083),(103,76473745551076383328977010),(104,2535583484941518313926033114783776),(105,36271907132028932963270696),(107,5050899414955540735375121408548896),(108,9335174030109829611634),(109,9335174018014664646770),(116,2609500278247919831964112394942857018977108007),(117,5030631858814507490390259154739232),(121,50583642456090),(122,16711688363),(123,1581239),(126,828762946549137454),(127,1040432681274458250),(128,132506252402845),(129,1035920284480225327),(130,1008911879244202017),(131,492749472769627473792103545255422111186976),(132,1612345298024603689),(133,1892398),(137,1139547610493149365),(140,16980123835),(141,1139547609419292786),(143,10537345070),(149,344407132089128371078284693446645527207968),(151,747805852612901954708832616486),(152,139101174456366),(153,123155772538913),(156,102815813951534),(158,28724166703),(159,1053936882281431087),(160,1058467423098429554),(161,479173070185680136428511368532915827367968),(165,9150404799259365212192),(168,70730425570698803507068954),(172,871582331249792817666055667744),(173,123151476981792),(174,6490995067490967931679021480665120),(177,8265105217604838694970),(180,1360113478899417102),(181,1360113478899384334),(183,76473745564587181741637746),(184,59487983428382150590640564383324520527),(185,72543814300120751295701024),(186,1139544862251368620),(190,614090803299794686204520693792),(197,136905372737693),(198,1117024661936472111),(199,1134942844185149472),(200,9335047902377999753249),(201,1859630),(213,36272091640008663909163026),(216,132503701987442),(217,842273747645841542),(218,8338910223695779127410),(220,102816350888050),(221,2776769486841340585650732990359750957808869408),(222,819754100241612915),(223,569508639911113083534466506799),(224,1585320401323098144),(225,29319808788896281006563353),(228,74961665925839760250421337),(234,12952461362),(237,9335174024062515658866),(239,1396146674501828646),(240,170428060852274),(241,170428060852262),(242,170427993702438),(245,9187564044321865908271),(247,1121499123901980838),(256,58488567355921001171205125268318715929),(258,292759817054060569),(262,8486466127797655748697),(265,1932164094627610711),(269,409863304178384925),(270,1558296054712582170),(271,139104931954781),(272,1396172513025081391),(274,623994323614131779302869958688),(275,9187577556224219463794),(278,981870487184015392),(281,886401642377635721902182555727),(282,9187491978484712587378),(283,12953264174),(284,623994322949418411176998854688),(287,284758551158957378383563317290),(288,12987070831177165439005),(294,413),(299,9298086840439994327101),(300,4612203991212367454255),(301,105563586494497),(302,819739804778512417),(303,8486331036855090610223),(304,58491143576035345375303537775019221024),(305,1842040971433844776),(308,1747465378990456861),(309,9298212941231439978587),(310,562985691509047338),(312,792357796324418850233786949664),(314,36271648864101102147436584),(316,1135035763589071004),(320,35738154893360),(321,1441187618913452064),(324,13577366650333239771216),(325,5030631862445970836595770831593519),(332,9187519000632232583282),(338,846782120068758970748452814854),(340,1540279456911450119),(344,4464625524579582271513),(345,3383355),(348,70730646931578211273465906),(349,8539508527291192037313336746631223),(352,7261870236195257180381788319965222),(353,113652235457531251960594505),(358,7600923335263932358715),(359,309521281802300121991927521312),(360,139104932995297),(361,1135044009322422387),(362,8634004010904221769771),(363,75264635291046463315312792),(365,56524108186546686693326894),(373,53332488618016),(376,1053963273782313099),(377,1116998272919207993),(379,14698537099),(380,58491143595847221928563082456961048608),(381,995415378242396298),(383,16711688238),(384,103372308143979643743690822),(389,10335903790),(390,9298240005718076661856),(391,15200626076826045120544),(392,1058460825155879027),(393,614085967374930066595136536608),(395,623994323983093688972834766890),(396,62129386946608),(398,1585320401323032608),(399,1925166),(400,842273745968087086),(404,827014676889565655717609332750),(406,32342566095827116572925966),(407,321),(408,1053945129088679983),(414,1080899648455303200),(416,1008911879848075288),(420,10537230382),(422,69521499588894111855689775),(423,1396172513092231215),(425,856730678146176996341057290266),(427,13892796462),(429,7896134311184134504495),(430,34759974995184208725999622),(433,9150454358104304099480),(435,842273747646120104),(436,34457559077345613054541842),(439,120410819158130),(441,120410953375858),(443,8338914727844826472562),(445,75262421235833074935398429),(448,2810220603309908574118997187653465000548876335),(455,579421832738861276574572347418),(456,9335043393282626437235),(461,9335169514963853312114),(462,842257801707143214),(463,123158188490785),(465,35737886392352),(466,188022327492678),(467,188022394642514),(468,7343088965789655503642497999257626),(469,562985690770702365),(470,702641815480442913),(473,517972787932028935),(487,1010265462141119302712112185369),(490,53332488683552),(491,12550496302),(492,11437526317883374034969),(493,9335174024062179360814),(495,9799065646),(496,23112771397529418286660421712315002382879967109152),(500,704545),(501,3758546994),(506,83567246254135),(510,8855446074953323741216),(511,66528238829624),(512,432),(513,416),(514,428),(515,37480722140570882396266543),(517,8080651302515938771098),(519,8117553800061971415155),(520,4237634337359640094458002761658449904707895325),(522,74962256289190363632361504),(532,104576695600647841765367834),(533,1837537373954220104),(534,1837521980522823709),(535,12987070831176561827872),(550,136904298848413),(552,11438017253673533890607),(554,102816619495563),(556,424),(562,136902151077934),(563,8855446079355061403737),(564,12765628834750780792858),(570,9298275991629310205984),(571,53332220182560),(584,9335174026812368273522),(587,8486484171882576412759),(589,139103322177693),(591,12012945463),(594,1035927981731995690),(596,13208332681419566997542),(600,517972787932479526),(601,508960090113040416),(608,8265105228602035347534),(618,13893066891),(619,63779392733266),(621,123155503587415),(623,517973337956999210),(625,8486484177935997493335),(626,71028967239887428214333472),(635,846827157241300861127171514455),(641,436899747295928345),(644,11843944725587562201120),(646,11806425149670160793647),(649,420),(650,886458763679773548575596142639),(668,36574175444400187866800160),(671,1657386792527724592),(674,1139543211977154769),(680,14429937710),(683,1121520566727778418),(687,579421832443650278667359617050),(689,123158188458017),(690,106394770402113081544810528),(691,134704335839346),(692,9187537010630480781426),(693,134155586912370),(694,134155586650226),(696,436884901674221593),(697,124258908258418),(707,139104933027954),(708,136905641074802),(710,8043645193032022056987),(712,139104932815061),(713,9150449851748313333792),(714,9334597490181950144537),(715,8634112156672665083962),(716,842271545871089778),(717,623997044287575753677314777203),(723,4132543599405718667321),(725,544998782669348889),(730,5839142982),(733,1121530463204868153),(735,481918149437284378),(737,5906292806),(738,1711436585126035516),(740,292766414593589277),(741,1711436585663037500),(742,1711436585662906428),(744,76473745636648624875774153),(751,1116946039740956704),(752,986406529451376754),(753,544971292731113504),(754,36574175444396339576037408),(755,3579064714900986708000),(756,563013732679901276),(757,563003285842821152),(760,96718677764131256539545629),(761,463901001343385614),(763,11806208973589243494429),(764,1581110),(766,12282052742),(770,224853617901608),(771,3449143),(772,3481969),(774,3547451),(776,311),(780,1139547610761887858),(784,3187043),(785,41875550224955184880565993347488333871),(787,1072111691360831840131811246127),(788,164380478373928),(791,9335174029561080242357),(792,3547439),(794,481918149437308975),(795,136904298659993),(796,117659959230603),(797,1135012671697158205),(799,136352395329688),(800,4612194960923368480800),(801,3547447),(802,36269877760486248263516184),(803,3350841),(807,7708108006276379231926934898696224),(808,14020088512500852293692),(809,11806479192865622130736),(811,517972787932512298),(815,3547457),(816,26391433527334),(817,3099395317538511470598),(818,72544035606949261717733408),(820,222656742391880),(821,139103322153074),(822,463901001410535438),(826,3383631),(828,481935743771099215),(829,3514703),(830,8634112154473641828406),(831,124259646742642),(832,3383639),(834,3449175),(835,8486511197880870289497),(836,3514711),(837,120960977551547),(841,8043645190834743615543),(843,3514715),(845,563012083009683516),(854,563003285842886688),(855,76170591479711771149393952),(859,3449191),(860,3481959),(864,436884901942657053),(865,3416427),(866,3481963),(870,492749472769627473792103522737424108576808),(871,9335174026812032729202),(873,623994323614014674710999457824),(874,103371644061172647422779471),(876,2535581007247682051848164851703840),(877,4464548962835691429920),(879,12618554794364931596367),(880,3449203),(885,3948067152569081397327),(887,562985691509030944),(888,508942496047685664),(895,563003285641101341),(896,8634062630277010899082),(897,66527433523256),(898,614090803299794633977718489120),(899,11142342363015744405542),(900,4243215057748501389391),(901,279805884528870633537433624608),(915,12986944724889504055321),(923,12765845015779298992207),(929,544988887064903712),(932,1695790),(946,102815948431406),(947,66196141802114400809312288),(948,70730646958599258543751206),(950,126458199212111),(951,8782565628357388804040473824280608),(952,56630755123279),(955,8265006121920630620221),(956,463918595677175822),(957,6125540257300004097690147737665578),(961,8043483061248158343201),(1005,123709756645515),(1006,120410415972486),(1011,138548934615101),(1017,8486475169637500330190),(1022,871585958027008451779867836448),(1031,103371201321342812893675584),(1032,80273946525742),(1034,292766964819165209),(1035,517964540790104090),(1037,12765664862997775466522),(1042,9150666047626010296409),(1046,1121520566459342962),(1047,8486511180284925698087),(1049,62480652945560966867165760774480781391),(1051,1532058),(1052,12765664863547799822362),(1053,12987052816778924843040),(1054,1139534415481421978),(1056,4612167953620597448730),(1057,12618090917005437362255),(1058,792349332072929274772731658272),(1060,594278926599015239825683587153),(1061,5030631863655118179298559530901591),(1063,5132029053672416166341365542256755),(1065,1540297598853234713),(1066,11806425149669892284448),(1068,35738154893344),(1071,1008911880117485601),(1072,76171477238713925323776114),(1073,1499160),(1075,34456378341592113233592338),(1077,34457669766817254566592539),(1078,8117553798412569755763),(1082,139104596893867),(1083,19647258443765338347929626),(1084,563003285842837578),(1085,72542633564303475236790304),(1086,12953419929),(1089,11806479192865420607517),(1091,3514721),(1092,279803768724178326555694850080),(1094,74961001415156162498355282),(1095,508942495779250208),(1098,7018293144695921571928420030791706),(1101,132506251927705),(1105,12987070831177367224352),(1106,14698127495),(1108,563013732679901244),(1109,1017931725567844466),(1111,139103322218696),(1113,3481903),(1115,114859759342597481028821024),(1116,1499200),(1117,871584749913088770774127009824),(1119,14698111110),(1121,12987016787981637378080),(1122,1139547611030438069),(1124,11806479223652350337056),(1125,53174170686215824254681170998230212640),(1127,3416445),(1134,1139547609419415666),(1135,128657558978707),(1136,869297544769192109),(1138,842267148361449518),(1139,12550627462),(1140,616564265231168433073143865382),(1144,111834272426527463511351346),(1147,9335174024612539981938),(1148,1837521980254511180),(1150,7626800098753644282063944331755574),(1151,1121528812863414441),(1152,1017933926738862194),(1153,12953485483),(1155,16174817453),(1156,9150422813657874776121),(1159,563003285104230429),(1160,436897547735752736),(1161,8486340029205837258813),(1163,9298212941231439749181),(1165,8634112177563386011744),(1166,1135030266030686301),(1168,129205166882955),(1169,14161502355),(1170,41875550224941884039903806350348902432),(1171,842273197957398643),(1172,102816619380883),(1174,8080367511959618904096),(1176,74962256262181963698995232),(1179,14429536390),(1180,1761418),(1181,9335151502766045298844),(1183,2535583470432674313464720629514272),(1184,139103322112157),(1185,41210936202296669909881335473833893920),(1186,15772115083),(1190,131956429406289),(1194,101709188038688),(1195,1499274),(1197,4612194984015663063088),(1200,120960977617083),(1209,11476877451),(1210,34154552728568326877610009),(1212,139104932864207),(1215,1103481976277581939),(1216,10268786822),(1218,7018268385895135562577349572223002),(1220,7018293146509753131294524483231770),(1221,1135026963334570077),(1223,9335043359741347110937),(1225,1012672735236750103585097056288),(1226,14020088508102268911676),(1227,9298276038360434098290),(1229,12550856818),(1230,1099002568590942322),(1231,13577366650333239574576),(1233,63228026224727),(1236,136904298930380),(1237,1062978718233084019),(1242,13872496542762007986201),(1245,136903694032953),(1247,61481845719324408449308839558192717922),(1249,1139547610090717298),(1251,67707889516590669651984416),(1253,70730646787462470421659686),(1256,1135026959375073312),(1257,2434168957718266375670546225823776),(1260,3758546982),(1266,8080637785666051260531),(1267,1121511768487010418),(1268,15101296841),(1269,139104060383445),(1272,14429905034),(1273,120410617782426),(1276,8855365002463449587776),(1277,1666466566462398562),(1278,623979815102064579838136934432),(1279,1080899648723738656),(1283,14698373298),(1284,1049459124130234482),(1287,12765709902292852490266),(1288,14698127502),(1290,120409074057386),(1291,139104932823154),(1294,12987052816778052313120),(1298,990912328974418034),(1301,9298275989428407640121),(1302,8486511163792654278743),(1303,132506252435609),(1304,136905372737755),(1305,1072111691360620170398830813226),(1307,12953452601),(1315,97024377391585950889074720),(1316,1139534415481356442),(1317,8338910223695174844530),(1320,109414686451030577359183970),(1322,9150593984536695742522),(1325,109412029908202684592807978),(1327,842257801975742578),(1328,579422134970316159343226077299),(1329,1058466323049701515),(1330,131955691233486),(1331,76473745587107379573063794),(1332,9298280537012527595635),(1335,12550815901),(1336,76473745578097979281547416),(1337,100949475365906288218857546),(1338,12013617286),(1341,120958829699220),(1342,14020088509751939129436),(1344,102816485163122),(1345,102816485294194),(1346,26297235985448724523532298),(1347,120956816359563),(1348,57493532858407334707833202927762669594),(1349,100949254013981303954333769),(1350,307043890308155370335036063782),(1351,70730241089747271422132338),(1353,60154585300451411963409791226657194010),(1354,70730646877534465519370282),(1355,9150593986729276547159),(1356,9150512885652033036366),(1357,108203325485551235583762470),(1361,105556874756128),(1372,8117522270465593417882),(1373,684613668176363552),(1374,1080987620392681676),(1379,113809990762630),(1383,15101288605),(1384,100615851303058),(1389,132506252443860),(1394,129205167038618),(1395,1499222),(1404,14429601930),(1414,139103993299117),(1416,1794235),(1418,842273745968119942),(1429,9335174029561080512725),(1438,6368958884011645846577117779017768),(1440,121510599155912),(1456,12987016787981905813536),(1459,139104932864208),(1476,123709890822301),(1478,1819489987075645487),(1479,120410617757883),(1490,12550750355),(1496,842273747042099354),(1504,9150666050929376960608),(1515,139102919409821),(1534,9150287705671201398812),(1535,1008891537675518010),(1536,9150566928848098377817),(1539,83571004416057),(1541,123708816728212),(1542,1135030815786868892),(1545,13023910258534722691104),(1546,5111736710019457214804648511569964),(1550,1974499),(1556,8486321976872633163830),(1557,9187577558973266985127),(1564,1085491220020134100),(1566,13355929156955920621615),(1572,12282118282),(1574,1117015867252736089),(1576,131954280636463),(1578,7896134288640320413774),(1580,8634085150470546735193),(1583,8560298174177856389209),(1585,9298167934925336166493),(1586,8855364996965891448886),(1592,1008925627905581208),(1597,1974318),(1600,981899631557959818),(1602,103371422700298190545748056),(1604,10537255051),(1608,1532051),(1610,139104395952301),(1621,12618117945200271351833),(1622,136903225057464),(1627,8486430115490425069607),(1629,126456051392551),(1630,128646820257835),(1633,8633913996085943459883),(1635,85772108308513),(1645,9298212957725321977899),(1646,1121523315305357481),(1648,792357796103220073476047437872),(1653,6863017558368784269427),(1659,1532061),(1684,16711688373),(1688,136904298856605),(1699,309514329703889416103032922159),(1717,29319735037954830299922472),(1721,136345952133207),(1725,131955220553809),(1726,102816485367922),(1728,100065759207481),(1743,8043708243427744768027),(1759,109411734719758510718410799),(1763,1139547607271710834),(1768,108203104088588605979025455),(1773,1139544862251368629),(1774,15906685155),(1776,8855491099955487432747),(1786,9298239962829606887517),(1787,9298122867041077305433),(1790,9298240005716868702286),(1793,12550750365),(1799,74962256266689967145156760),(1803,7896044216647773003834),(1804,1080992568866095151),(1805,7895909108658951888924),(1807,810734254791213190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b624980171385 0x1b453341178a56 0x8646e3406d81b6 0x35e06b880681b7) (w 0x1e12091c255127d 0x1d2c07482d917ae 0x60c2e486610182 0x19f43118cc30f16)) (q (w 0x402f877f0f1a 0xf0440740e98e92 0x1c4004873305ee 0x1ebc041871b00f2) (w 0x1014344807f00be 0x1fc17b85fc824b 0xae4573412981d2 0x30ac38385750462))) (q (q (w 0x1bc40f88ceb01ca 0x18c4074862f111e 0x4a400d87490802 0x1b342038a32825b) (w 0x424183823f03e2 0x2f426f80c1020e 0x1fec3f28de11006 0x1b0c0928129025a)) (q (w 0x100428984030d6e 0x149c07487490b3e 0x2f62e0801b0e2a 0x1fac6fb80f10549) (w 0x19043838045068a 0x1ff420086310d12 0x1ab2022c405110e 0x1143f2880d08ce)))) (q (q (q (w 0x1c4004801905ee 0x49c041871b00f2 0x17c36981250136 0x3a403f87490002) (w 0x11605e87150a4e 0x1e4204dc6410f21 0x1df43c68641003a 0x1d24000805f0efe)) (q (w 0x149c24980450036 0x6c041806c803b 0x1fc3ee801080db 0x149c00e8045016a) (w 0x1c46fb89d08023 0x2432082f70106 0x4492807f0022 0x1b43a486d3016a))) (q (q (w 0x1142938493003a 0x14ac00e807900be 0x11344fe40118a42 0x6c02f87a1003b) (w 0x4074877c808b 0x6ec38d406d8a4e 0x6fc17b81150106 0x7c403c800919d6)) (q (w 0x1d2402f887b0b2e 0x1b403f8527016a 0x86c3ae40bd8036 0x4a43f28de1089a) (w 0x149c05a8749025a 0x1b431780bd0022 0x1143a4406d8036 0x1160368011016a))))) (q (q (q (q (w 0xacc32a844d02b9 0x4405a874900be 0x116022806d0036 0x18d41c680910355) (w 0x18ec454869b0b7e 0x1ecc3dd844d0e9e 0x402f87930f6a 0x1b600d859f0e92)) (q (w 0x17c036801d1249 0x4408b87490002 0x148402285270036 0x86431b40118a56) (w 0x22e42268089003b 0x440008713009e 0x212008c05f0036 0x44382401b8216))) (q (q (w 0x3400d80458e36 0x13c1a185de809f 0x1c94006801b0e36 0x13e16c886c8037) (w 0x28b2036c07118a9 0x243c0a18759023e 0x11dc036872b0bd6 0x101433d824d0d3e)) (q (w 0x246008894c810b 0x11da05ec0830019 0x344a6801100da 0x1ce2036c011017a) (w 0x1a1c3758a73009e 0x42c595807118b2 0xd0c38d84050cf6 0x61c4c9404f876a)))) (q (q (q (w 0x214395895b0856 0x1c9c1de841b009e 0x1b41a184b316c2 0x1c6c085824d0d3e) (w 0x2d4008831f017a 0x1c7c392800d0036 0x223c4dd83188037 0xb543ca404f8306)) (q (w 0xb3443b406d8022 0x17c3ca8d9f00da 0x1c439940c18022 0x17c3d484b30782) (w 0x2f438d800d0022 0x11605e804481d3 0x29541e082510c89 0x179418c8111038e))) (q (q (w 0xd0c44786f10966 0x2f438d8001008a 0x11600d80e90306 0xd0c0c185e513a5) (w 0x317c029821281e3 0x3e40048071013a 0x1e40df8ceb022a 0x1e5411c82cd0c5e)) (q (w 0x7c4008805f027a 0x1c6c00d86f1111e 0x12f4323820a80a7 0xc6439389d311f2) (w 0x71c18783430966 0x60c126888f0de2 0x1494036877a813b 0x1e5402982510932)))))) (q (q (q (q (q (w 0x221c31881c7013a 0x4f4200888f0de2 0x3a40c180450b3e 0x402f80bd0e36) (w 0x1c9400680110036 0x1fc019401b8e3e 0x285a022c10b001a 0x1c40f4805385ae)) (q (w 0xc7c2c384930ada 0x1cac465871481d3 0x195423b8085076a 0x1c6c05a824d0122) (w 0x3402280e90022 0x116085801b017a 0x1e4c4fc86db0f71 0x1c2a042c01100be))) (q (q (w 0x1f0c1df84b9129a 0x12e438540918f96 0x3a63d281630f3a 0x3a41a18d731221) (w 0x11404280910686 0x21605e871b0022 0x17c3ca812b0471 0x272048c01b0022)) (q (w 0x402f813d110e 0x167c05a8091013b 0x11405e871b010a 0x2d40088942810b) (w 0x11405a80f1008a 0x1f32048c0850932 0x443ca8641142e 0x1e04052809a81d3)))) (q (q (q (w 0x6c00880010efa 0x26e0488045016a 0x13040e081f11825 0x3a406d841b05ae) (w 0x1f342c383e10182 0x17c3ca85250c82 0x2f400d80850022 0x24402280b50306)) (q (w 0x167c04e401b8136 0x1c6c05a80910036 0x1c7c3928045017a 0x1164c7870c8037) (w 0x1c8a042c0110e31 0x1ae418f80850466 0x246390872908b2 0x26e3df8a99018d))) (q (q (w 0x1c9405e80910e35 0x1fcc4fd85d68123 0xf744df847f05a6 0x1e4204ec5130dc2) (w 0x1be420d843d0c9e 0x19f4159809d0caa 0x20c18f877f0efa 0x44000805f07ba)) (q (w 0x2ae204ec01b0122 0x2af44f484830536 0x255a052c43f0142 0xc7c2c8884f0fb6) (w 0x14d420840c18022 0x128c387872b0976 0x1dc2448187030a 0x294060863b0e46))))) (q (q (q (q (w 0xc7c05a8085054e 0x6c02f8715001a 0x116436286b90e36 0x24404e824d0df2) (w 0x212048c7210022 0x34041871b0dbe 0x1c8404884050d12 0x10f450b40918e4a)) (q (w 0x2963358a66813b 0x1c5439182cf0e55 0x20cc1e388628183 0x21437686890e52) (w 0x1c6c249824d080a 0x24405e800d063e 0x2d2063c7250e42 0xc7c2cf809d0182))) (q (q (w 0x24400d80c70e4a 0x1e41a48c488183 0x29445580b281b7 0x124c1ed866b142e) (w 0xc7c06d8279063e 0x3406080910036 0x1d2048c0c70022 0x1d6378888f04a6)) (q (w 0x386427280951225 0x6c37887290e56 0x24438a86410022 0x16da04ac0b50e4a) (w 0x302c18d805703ae 0xc6414e8b89096e 0x18dc19c8a65195a 0x1c54129870f1a62)))) (q (q (q (w 0x7c402f8c510036 0x15e05a89ff067a 0x1c940088091012a 0x1caa04ac10b0123) (w 0xac01280c5089e 0x1d403c80ff1912 0x7c403889090c82 0x34048801b111e)) (q (w 0x15c3928095016a 0x6e3928011012a 0x17c012c0710ac5 0x400d802b8e26) (w 0x1cfc1048ce080af 0x1c40444075900a 0x36c04ac0b50123 0x2ce00d80010e26))) (q (q (w 0x30600080710e25 0x3043958c070ca5 0x93432a87150e52 0x440388064818f) (w 0x400d8713016a 0x3e6603872881d3 0x17c62880e9018d 0x15e02b80b3016a)) (q (w 0x19540f8862700e9 0x1d612684010502 0x312059c0010055 0xd545c4831b15a2) (w 0x3166988079195a 0x1e4062820f1c3d 0x15c0598011003a 0x1fc000801b0e26))))))) (q (q (q (q (q (q (w 0x7412d80010e26 0x1c4c02f80570166 0x194200dc0010036 0x1bbc46482551a8e) (w 0x31621783ce80af 0x101a063cc7b0035 0x17dc36080e98406 0xb643c28bd70e96)) (q (w 0x30f42748a5b060e 0x147433e878b1986 0x1b1450e80570f22 0x116432a869f0df2) (w 0x1e043c4878f0566 0x17c3bf877d0f0e 0x15e008801b0002 0x1722084c51d0035))) (q (q (w 0x2f5c3ab884501d2 0x17c3d7879b0b82 0x2e341c2866881d3 0x9542e6855b0586) (w 0x1fdc12c85770dde 0x13a416c82dd01d2 0x246c3f78c3d024e 0x1ebc3e087f50fda)) (q (w 0x1bb432a805f0f36 0x1b1435c824d0df2 0x4428986e108b2 0x1ca403f802881d3) (w 0x15c08480e90053 0x36fc3f740e9818e 0x1f043ef851d1236 0x1164362801b0f36)))) (q (q (q (w 0xefc24b41158022 0x20c38d81150e52 0x44063805701d2 0x3a628f801a80af) (w 0xbc205405780ae 0x2b6c24088a50012 0x28403c8a110906 0x45e31d8aba822b)) (q (w 0x45600d843f0229 0x147400f80450e35 0x6c51780b5087a 0x17c08b801100ae) (w 0x28bc0068115016a 0x7e39480570036 0x1ec439983c70e11 0x4402f87a90f5a))) (q (q (w 0x45e603818e808b 0x45c24d83b50da9 0x226c02287190e2a 0x1014344801b0022) (w 0x15c00680830e36 0x844314045803e 0x3402280b50e2a 0x1eb46558732808b)) (q (w 0x2b6c1cc8a86823f 0x45c22781258936 0x1c6c004811f0e2a 0x17c44d810100f2) (w 0x1fc20286890036 0x15e02b801f001a 0x149405b8a930f65 0x1e4c3d487ad0b1a))))) (q (q (q (q (w 0x1c3a05bc01100be 0x1c8a080c71d0436 0x1c5408081270a4a 0x1a5c0228057016e) (w 0x1164202860d0d8a 0x1ca400f80c70802 0xae000802b003f 0xc0436a82a70419)) (q (w 0x2a1439a40458136 0x32ac0d38427084a 0x95403e80c30b9a 0xc04008805f0aee) (w 0x17c0c8812480af 0x15a03ec01b1136 0x93434486ed0df2 0x1f4395805f027a))) (q (q (w 0x1fc00487150032 0x2d403c83e9011a 0xac08a801b1136 0x31c000801f0e26) (w 0x30412d40198e52 0x6600c801f00be 0x1cd439c88430e79 0x21426d876c803f)) (q (w 0x1c428f80830e36 0x3400c801b0316 0x17c06587928057 0x41c3ad40578022) (w 0x97c0e881be80fb 0x21600d88ff0b72 0x26e20c805d13c9 0x195c183819d080d)))) (q (q (q (w 0x1b042448c3d0c6a 0x1d4416687c500da 0x17c3ca87c10f86 0x1b600884590d8a) (w 0xb641d1815f0cad 0x22fc675809b03e2 0x39425b807f0226 0x1e7c15389cb0946)) (q (w 0x116435c879d0b2e 0x1c4538409b8e36 0x1f43ac40b799d6 0x1b1412686550bee) (w 0xf4331407d88b2 0x29c3bc8365070a 0x5ec0ce8604807b 0x10b403b863502fe))) (q (q (w 0xf448987590ff2 0xcfc20782d90552 0xf5423b841b0612 0xed438d84050d12) (w 0x1fb448d84a8807b 0x21405b80e5007a 0x1b404d807d03e2 0x1ae42cf85330b82)) (q (w 0x6c08480b508b2 0x1bfc3e6403d8e36 0x1fb2036c7c10ea2 0x1dc439e88010402) (w 0x2141da806d00e2 0x21640bf817b03e2 0x1c6c01e863b00ee 0x93434f805f017a)))))) (q (q (q (q (q (w 0x31c00680b50022 0x21201ec0190056 0x211204dc01109c6 0x86403e89c71c2e) (w 0x6c299805f03e2 0x2de12686550b3e 0x2dc42c85c10c75 0x20c38d809b03e2)) (q (w 0x17c08480b5007a 0x3400c80c70056 0x64518801a807b 0x147402b403d807a) (w 0x138c38d40578036 0x4401e800d0106 0x7c403e8714816f 0x170428e80b7010a))) (q (q (w 0x15c2cf801b0a66 0x31c01e800d0106 0x26a03ec0190056 0x1f431d885903e2) (w 0xf4041871b00ae 0x64063802b00be 0x22402b403d801a 0x234059801d1462)) (q (w 0x6c00c800d007a 0x6600d851f0056 0x7638f80290019 0x2d438a80210e19) (w 0x745178acf0e52 0x151424d40218036 0x1c5408b80299282 0x7444d80b50e52)))) (q (q (q (w 0x49c080401d8036 0x2d406387150e46 0x6c28e8021003a 0x86059801d81d2) (w 0x219c386857f1369 0x14413f817f02f6 0x1ca413685bf00ea 0xfa402f824d0dda)) (q (w 0x1c8c09380010e26 0xa438a872b04aa 0x147444d80db016a 0x400e87130042) (w 0x1c4c04a801b0032 0x70200ec001003a 0x19c0534021843e 0x1cc470b879d0a06))) (q (q (w 0x1c6c008879b0f2a 0x285a014c4050d12 0x32f4091402b888a 0x2cc28e80010e56) (w 0xac05a802918f6 0x147c04180a100e2 0x6400e800d0036 0x5bc10c80288057)) (q (w 0x285c4e184430812 0x147c60e8083016a 0x6400e800d0036 0x5ec45b8d6a8053) (w 0x10cc37f842f021a 0x18ec3d3885900ee 0x1e6c3ca874d0052 0x31ec05a80b300be))))) (q (q (q (q (w 0x195400880830e36 0x3412686f90d3e 0xf52014c02b0036 0x86442285f71c36) (w 0x106c221816f03e2 0x2d4059805f142e 0x3412686550106 0xa4015801d0032)) (q (w 0x466d876e807b 0x2cc00d80190a3a 0xdec3ad4051816a 0x14409181270fde) (w 0x216403b81f102f6 0xac014803d0c76 0x1474000805f0802 0x6463d80b50166))) (q (q (w 0x1caa014c01b003a 0x36438e871f001e 0x6c01480b50166 0x3e00e80190022) (w 0x1caa015c0cf1385 0xac06b81270246 0x42498715001e 0xa405a80b30a3a)) (q (w 0x1e400c801b003a 0x6c28f800d018e 0x307433f8a66801f 0x4406c85870bae) (w 0x4600d801d0032 0x5ec30681271679 0x1dc2008723021a 0x28c4007402990b2)))) (q (q (q (w 0xa201ec01b003a 0x2d400087150122 0x64063800d0a3a 0x62c01e80110c76) (w 0x17c00d801d001e 0x137a006c22f0003 0x2007c7ed061a 0x3c3f740118492)) (q (w 0x666be8000801f 0x200dc1370001 0x2c4000401d8b32 0xf605680008053) (w 0x2028c09f0001 0x91400040578152 0x19e125800080bf 0x203ac2470001))) (q (q (w 0x4e400040778eca 0x2160dc800080fb 0x2048c1350001 0x2384000409591ce) (w 0x27e53780008137 0x2050ca7b0001 0x2b9400040a79246 0x2b65d280008153)) (q (w 0x2ffa058c8370001 0xd9c00040b3801a 0x2de5318000816b 0x4ba051c0a30001) (w 0x279c000400d801a 0x30616d8000817b 0x2061c3210001 0x33dc00040c7962a)))))))) (q (q (q (q (q (q (q (w 0x33e52f80008197 0x206bc9270001 0x1a2c00040db92c2 0x406494800081d3) (w 0x2083c4550001 0x380c00041099622 0x44e1988000821b 0x208acc910001)) (q (w 0x248400041178362 0x48e4a28000823f 0x2092cb8f0001 0xd8c00041279336) (w 0x4ae0f780008253 0x201ac0350001 0x2a04000412d940e 0x4d65418000825f))) (q (q (w 0x209bc1b50001 0x9c00041198232 0x4e65288000804f 0x209dca150001) (w 0x239400040318062 0x51e1ce80008287 0x20a6c5510001 0x1354000414f87ae)) (q (w 0x4c6098800082ab 0x20abc1b30001 0x2ec40004015802a 0x203405d875c8003) (w 0x220aec7b50fe2 0x57e1b9837710c2 0x57c2ce867f05e1 0x57e480899d06e6)))) (q (q (q (w 0x58e38d84db07a9 0x5d20b2c7770fed 0x17ac3c8416792fe 0xff20b6cc650f0a) (w 0x59c02f416f9316 0x5c43f240ad815a 0x37f454a41678f7e 0x1dc00a814282e3)) (q (w 0x1c0402e8a6082ef 0xc7c0a780290e92 0x108c40b4185829a 0x62640b871c830f) (w 0x3ac33287090f8d 0x1c4c0be83bf0a72 0x1c6c0988c7b1096 0xbe2075c14d063e))) (q (q (w 0x1c6c075817d98f6 0x3ae0a6824d0d3e 0x1fb43ef88430f81 0x144c34280eb031f) (w 0x5340c2871b0e92 0x1d2424b871a81d7 0xd844464191829a 0x64454b83bf08e2)) (q (w 0x3ac3a487230e36 0x63c0c2814d063e 0x6143a485130d0a 0xf7a075c14d0e36) (w 0xc7c1ab80cd11be 0x65c03a418f8052 0x1bc17983eb0323 0x1c4c09880eb028e))))) (q (q (q (q (w 0x6561df822c828f 0x1d840ccc42308d1 0x6543f488050f96 0x1a5c0a3808f00a2) (w 0x63c0a6871b080a 0x51e38f831f0e92 0x1c6a0cac06b0285 0x51c126869f02fa)) (q (w 0x1c7c0c78749029a 0x5f60378094828f 0x32c082885f019a 0x260466341058262) (w 0xc2c023801d013e 0x27e0a380eb019a 0x14401e80570759 0x2204fc147013e))) (q (q (w 0x1ac03780b30616 0xa9c34488530e76 0x1fd43a487c1080a 0x53438d809f0fda) (w 0x31ec019871e813f 0x1d4a04fc09f00fe 0x1f543e787bd0332 0x1efc0c387508167)) (q (w 0xf402b8c4881d7 0x128c2d084d6828f 0x122435c83610e12 0x124c3f78459026e) (w 0x1f443f682a70fbe 0x4446f8142830f 0x6663a4831f0052 0x16d4496802318a9)))) (q (q (q (w 0x1bc38083590e36 0x1d2418f81990006 0x8e38f8029029a 0x19a0ccc3c1092d) (w 0x29d400f8195832a 0x6642028689029e 0x53438d80230e92 0x292c0a7801c833b)) (q (w 0x15ca0cfc14d00d6 0x67c043808500ba 0xc7c249814d033a 0x66400f40878046) (w 0x31ec0158260803f 0x1a24002806f003e 0x93420280870d3e 0x27c3a4831f0926))) (q (q (w 0x21e011814d0e36 0x254344806f003d 0x8c0438749080a 0x5ba0cec14d0e36) (w 0x124c0ce8c7b0056 0x8c0a6809f063e 0x1d24043805700a2 0x1441d680238e3e)) (q (w 0xae0588057007a 0x1f0418f88410e45 0xac3ab87df0fee 0x1d24058808f00a2) (w 0x8e0118105031e 0x4ea015c07d12ad 0x5203ec02b006a 0x27c00880c300ee)))))) (q (q (q (q (q (w 0x1e407e40878046 0x5e440880c08187 0xc7c3a4838f0746 0xf404780f7029a) (w 0x4da060c1f100ae 0x30c0bb80c10326 0x534043803d00ae 0x9404f802300fa)) (q (w 0x104a011c02301ee 0x119203ec43906de 0x474008407780ee 0x1ca411b8044810f) (w 0x1a2438d8749029a 0x11204fc14d080a 0x33439480471302 0x1d2438d814d0616))) (q (q (w 0x6140a684050d12 0x205c20d8480808b 0x1c6c0118045011e 0x116435c874902ce) (w 0x1160a68185063e 0x1141da82bb0e25 0x61438d8513013e 0x652022cc7b029a)) (q (w 0x30340238e0f003a 0x4c40a780cd0196 0xf7c066401d829a 0x23f43c6404780d6) (w 0x27c0c881e0813f 0x190c376804705e6 0x740a68401049a 0x1d240c780450046)))) (q (q (q (w 0x3034707401d98f6 0x30e0a681310183 0x190c0f081971495 0x1bb4179809f0802) (w 0x8c0be80c3049a 0x124c0c78045029a 0x15c0288749063e 0x4200ecc7b003a)) (q (w 0x65c478404580ee 0x63c28986e100ea 0x1de0a6871b063e 0x1c4c38b83f507d5) (w 0x1dc0228a4b032e 0x63c00e8493008e 0x1d2022c14d063e 0x11603b8045010a))) (q (q (w 0x1de12b88150e69 0x622042c2ff0039 0xd8426b409f8836 0x1f0c3df87c50912) (w 0xf141dd86628187 0xe9c18282e10e7e 0xd8440b881b0752 0xae40d280c30e3a)) (q (w 0x50c0ba800b0aea 0x1b143448057023a 0x101434b889508b2 0x1d240be8029011e) (w 0x53438d8045063e 0x9c0568023004e 0x9aa013c023063e 0x2b640b881b05be))))) (q (q (q (q (w 0x1fac3aa86931105 0x1a5c03b80ad0187 0x3f6200865f080a 0x5f407e8c7b004d) (w 0x23c38d8895071e 0x101434b808500a2 0xc7c02280290e92 0x21043dd4027829a)) (q (w 0x1ecc3d487ad0e9e 0x1cfc48b881481fb 0x1cac420870e820b 0x197c03b80c3020a) (w 0x29407e817d0802 0x2143a48023004e 0xa4028801d0926 0x53418f8045011e))) (q (q (w 0x1e04420879080ef 0x1dc3c2878b0e96 0x1443a48027014a 0x8c022808f0052) (w 0xc7c249801d029a 0xca40438170804f 0x121424083390116 0x19ec38d8497076a)) (q (w 0x17401d8573080a 0x11c066825d00b6 0x1d240138023029a 0x11618f8493031e) (w 0x5340be8089071d 0x3f2023c051011e 0x11c0be80a50112 0x1140478051010a)))) (q (q (q (w 0x124c0c780270046 0x53418f8749003a 0xd743de401d98f6 0x20e410e80f3057e) (w 0x101434b841b115e 0x19c015801c8047 0x9c1858156804f 0x740a3801d00fe)) (q (w 0xefc4618df4803b 0x10a43d640279176 0x774389402b8f76 0x76085801c808b) (w 0x3002023c6af0e3d 0xbac23b8bfd0846 0x514314800c80bb 0x66c0f981de801b))) (q (q (w 0x21654684b080ef 0x17cc087812101a5 0x34383408b8cda 0x60c378885503ee) (w 0x44c0e88dda801b 0x22cc0b440a581c2 0x14541d240c388b2 0xe8c088803681a7)) (q (w 0x1b841d981610bc6 0x48428986b71ba2 0x190c0778077010a 0x7ec0f140378802) (w 0xdc0b581830116 0x1004321863100ee 0x144c35b8dd1058a 0x1d1a01bc0ef0962))))))) (q (q (q (q (q (q (w 0x1de3f588131956 0x22e10b80fb0255 0x2c3428882fb1355 0xf3a079c0150036) (w 0x1b4405f40fb84c6 0x2fe126888f0de2 0x3ec42c41058f8a 0x1014443842f0402)) (q (w 0x804131828281f7 0x316062817b02fe 0x4ac08180df0b35 0x42e00e888f03e2) (w 0x7ac08180df14d1 0xbdc06340df8256 0x40e08a8008818f 0x1fd43f488a31025))) (q (q (w 0x334009804c821f 0x44653a8074809b 0x1c090c1bd00e9 0x4c629288c50222) (w 0x13a09bc0810129 0x482027c4b3076a 0x14944628131000a 0x72098c71b026e)) (q (w 0x22c0838143809a 0x41c4f8871a828b 0x42098c1310116 0x1c6c024811d026e) (w 0x13c3e8414d98a2 0x20c3de87d70f56 0x744a68131029a 0x1d40028a74809f)))) (q (q (q (w 0x3aa098c121000e 0x157c38f872513a6 0x4c4047802900a2 0x53600e8c51129a) (w 0x15c2af895501fd 0x31440a2808f0052 0x23140a6808b020e 0x167c00e84990a4a)) (q (w 0x474024404f809e 0x47c0a140ff8022 0x50c46281308287 0xa402881728263) (w 0x252098c71f0262 0x3ce01e802901e6 0x7470c81230205 0x5140548014828b))) (q (q (w 0x13c0988e1901e6 0x38409f404f803a 0x2a603a8011037a 0x37f2070c11f126d) (w 0x1c9438b853f13a6 0x3144126871f0da2 0x13c24c859f129a 0x562079c525003a)) (q (w 0x1a2427b87fd1092 0x3fa098c71b110e 0x3ce00e8c5101e6 0x59207fcc5101fd) (w 0x221c378825716c2 0x2474112840502ba 0x4fe047802900a2 0x3ce027801d01e6))))) (q (q (q (q (w 0x4403a80910169 0x1fc079808b0012 0x1c9203ac0f300f2 0x3cc03a87170216) (w 0x4fc079807f009e 0x14ac027c01d009e 0x1fdc05f87ee80eb 0x1d042f8872c80f3)) (q (w 0x22e13881f90e8e 0x1d603a80ff0039 0x1ebc3d68043102d 0x198402282b88087) (w 0x35c43a811d0aea 0x10c628833d0226 0x149c462852b037a 0x1c6c02b8051011e))) (q (q (w 0xa400e80950102 0x1d52022c04f00ea 0x205c37887eb04ce 0x11448e815d0086) (w 0x14404780810e36 0x7403a80950052 0x1c1c08e80668087 0x7c409580e503da)) (q (w 0x1004318801d111e 0x25402187170e4a 0x22021c04300fe 0x32c1cf4045823e) (w 0x60c04380c2809f 0x1c94066803b0e2e 0x26042b14075803a 0x2fe028839e816b)))) (q (q (q (w 0x164a021c04300ea 0x7403ac71718a2 0x3ce45c80c38086 0x40e06180310205) (w 0x1f2c3df80630f79 0x1c7c019849901e2 0x30c021801d0106 0x18e392810301e6)) (q (w 0x3134642852b0065 0x1014344808300e2 0x30c03180c70086 0x30c0a380c300fe) (w 0x25cc0044033809e 0x32439a40438022 0x1a2400f404f996e 0x1474019401f880a))) (q (q (w 0x10c003811080c7 0x7403180a8800f 0x1e00380050006 0x22038c0710ac9) (w 0x1c03f88df0062 0x2143e9403180c6 0x424b811d0faa 0x85c1da812b01ca)) (q (w 0x147c08385c111fe 0x1f040c387f48003 0x2404180010096 0x1fc28f801d0202) (w 0x38c04880668003 0x83c10b803512ae 0x400e851f01be 0xcc00380630062)))))) (q (q (q (q (q (w 0x221c038871e806b 0xc40008035080a 0x1fc019800700c6 0x14840194001800e) (w 0x442000c001000f 0x14054403185ee 0xd615380d2800b 0xe42025c0bb0ea9)) (q (w 0x225404c8113013e 0x1c620286970e36 0x1eca042c51f0065 0x1ebc3d487ad1512) (w 0x1cf42448036813f 0x2b402540378e7e 0x3ac038891d06a6 0x27c09b871b1312))) (q (q (w 0x7403184050d2e 0x15c028808f0066 0x20c025c0010052 0x5440c480b280e3) (w 0x8b2041c4050d2e 0x1a5c059831308de 0x26143e8409f880a 0x5404f40ad8fde)) (q (w 0x106c056898b192a 0x101434b80950106 0xcc025806300e2 0x40148051011e) (w 0xb40084001800e 0x1c641968720800f 0x33401d871307d2 0x18c3918085004a)))) (q (q (q (w 0x405f8001003a 0x33400980b4804b 0x401280bf02aa 0x46406580468003) (w 0x38400080258e36 0x482016c04500d6 0x56a019c0f7014a 0x129201dc94d123a)) (q (w 0x1ec0214045823a 0x32c0538c62808f 0x1f043ef83610cf2 0x408c871b0e46) (w 0x147c00f404b91be 0x1ac46f804b0262 0x46438d84050086 0x7e000802d008e))) (q (q (w 0x7400f80030099 0x7e04080950007 0x253440b82eb0fbd 0xb4483887c805b) (w 0x1f7c0cc8738805b 0x14940414043902e 0x1c6c48e802d0086 0xa4028801f0232)) (q (w 0xe0008003011e 0x1484019401f8a4e 0x400e8003022a 0xce0408030805b) (w 0x2ac1da82c10e41 0x10043218405110e 0x3a021c5130d6e 0x1c4c65d8043010e))))) (q (q (q (q (w 0x2a6c394400f81ee 0x10e05581c9104a 0x3c0218bc10ed1 0x1adc20288871976) (w 0xcc07b87230a26 0x1cc00e852b005a 0xc0408ac7003e 0x1484001400f8002)) (q (w 0x3e09b807b001e 0xb600181550011 0x282018c0310005 0x10e20d898b00aa) (w 0x3132023c52b0005 0x12dc1b083b511d2 0x246c3b487df190a 0x10143448787105e))) (q (q (w 0x10c0b1404b8e36 0x1ac01880470096 0x7c08c80f7005a 0x14000800f003a) (w 0x3dc00e801f02aa 0x254001c0030002 0x1ce41e08240800b 0x1a7c3ef87eb0eaa)) (q (w 0x14037824d102e 0x23c0148051123a 0x3c08c871b0006 0x18e402640038002) (w 0x3e046835a800b 0x3c03580070151 0x33407b801d0286 0x28a003c0030002)))) (q (q (q (w 0x97409980391206 0x55453a898101ee 0x40668013000e 0x6241f440078006) (w 0xa4028891d011e 0x400180070232 0x12428e8c508003 0x1e0a587168007)) (q (w 0x1c4a007c7e710b1 0x3604007401f8116 0x1c5a018c717005b 0x3e40074039803e) (w 0x1e62880068087 0x1e1439c85ab0fd1 0x12604a80b0808f 0x26a41aa85d11579))) (q (q (w 0x320428e83111356 0xf4014800116ce 0x54001404b8162 0x74025811d0036) (w 0x96c01c40038a4a 0x74200865f0a3a 0x2c402880490006 0xc2001c04900fe)) (q (w 0x3144551401584b6 0x6e179805104b6 0x934368803f0e2d 0x742e085250a3a) (w 0x2c4028825b09ba 0xeac51540318006 0x31443878717001e 0x1d3a01cc05104b6))))))))) (q (q (q (q (q (q (q (w 0x147401c402b8056 0x2c400e80030062 0x204011871c8007 0x44c02f81530bb2) (w 0x254462800b037a 0xa40008057011e 0x2e00e80030162 0x225401b81f908a1)) (q (w 0x147c00480810e36 0x14412d85c10016 0x1a5c38b84010c86 0xa402b8003027a) (w 0x74058808f007a 0x14412d8717005a 0x51c05840098162 0xe42004c0090017))) (q (q (w 0x11a404c81130836 0x1c8c38c871d0e26 0x23c09e86970036 0x74001802900ae) (w 0x6e00580b10012 0x14412d804301f9 0x2400d808f0052 0x122001c0b10006)) (q (w 0xe001800980de 0x35a00dc02b0f55 0x8e07b8d2901ea 0x10a403b402b8006) (w 0x12041da89a28063 0x1c6c02388170836 0xac000808f01ee 0x20405880290006)))) (q (q (q (w 0xe00480b1012a 0x1a015c00112f2 0xac028801d04b6 0x148400140078162) (w 0xac00580068057 0x25e4290818c800f 0xc000801d000e 0x7c040801a8003)) (q (w 0x4f420086970cbe 0xa412d808f012a 0x400e814700a2 0xe00185210162) (w 0xc402340078046 0x1a2434b80810e36 0x3dc3878049080a 0x23c00080070006))) (q (q (w 0x5f4058802900a2 0x18403340018162 0x175400c80bd09de 0x237408d8a170452) (w 0x2002001c6cf0b0e 0xd439e4007818a 0x1a14303801d03f2 0x161c02940198d6e)) (q (w 0x8e00088f68037 0xae1b980b71271 0xc608e808f0021 0xd601483731079) (w 0x4ea01bc1231271 0x115c01484190ad2 0x31c44f58619021a 0xc2788ddd09e6))))) (q (q (q (q (w 0xd02001c4910d9e 0x30a42f3403981aa 0x1c341a183c112ea 0x1e1a01ec71b003a) (w 0x97401e873b12ea 0x1c5c096819700b6 0xf63928029003a 0x1f1c06a8a470081)) (q (w 0x1f0439a87810982 0x740148525007a 0xfe01b871b0e2e 0x1a8c32f801910a9) (w 0x740b687fd0802 0x6638b80390686 0x1e1c41781f913b1 0x1c5c00c80438e76))) (q (q (w 0x70c3f24019803a 0x1e343f88741008f 0x6600e87170032 0x643e084c10701) (w 0x1c6c001803f0a4a 0xe00e8001006e 0x1c5c04685250829 0x7201bc003003a)) (q (w 0x14941458039082a 0x1c6c0018717003a 0x1a42eb4003806e 0x8e00085870046) (w 0x2d042c485bb1111 0x28244f9829d0836 0xdcc2f08299144a 0x234000801d0052)))) (q (q (q (w 0x2342848854806f 0x7e40b640398686 0x1b6439c403f811a 0xe401f87470e7e) (w 0x1c94046801d006e 0x1c5c001871f0046 0x18246bd899e806f 0x1f343e280410cb6)) (q (w 0xdc3e087350f02 0x60c04680030046 0xde00e87170e4a 0x1784547802f0199) (w 0xdc70c402f8052 0x5d201bc003003a 0x231400d822901ba 0xc01b80010b0e))) (q (q (w 0x60c1a189d28073 0x1060c18078807f 0x10401f81050f99 0x5ec07d403f8306) (w 0x1d044068571040a 0x1063e3878d0fe2 0xfc24c803d0031 0x167c2b180390082)) (q (w 0x1c6c00e87170006 0x3443e24019806e 0x1c4c00c87c10f9a 0x42b180390082) (w 0xe001801d0e2e 0x740c1808d0745 0x1c9400182f30e2e 0x11c014892c8033)))))) (q (q (q (q (q (w 0x1f1c3c687f10e82 0x1c6c2b18c4d111e 0x7400182f30032 0xd3c39040038e2e) (w 0x1004321801d03f2 0x283c19f886a8033 0xb7c2f588a310f2 0x1d1c39f8739085e)) (q (w 0x101434f86970032 0x2341d08001049a 0x147c0178713006f 0xe6000851d01b2) (w 0x1e0201ec0430039 0xf401c87350032 0x1a7c01040398a3e 0x46c1da83a70d02))) (q (q (w 0x6c4e1822906b2 0x1a7c003401b8e36 0x9342b887710caa 0x169c4ec40078782) (w 0x170c253842f076e 0xa9c07788870d6e 0x1d1c39e84050a26 0x1dc2003c01d000e)) (q (w 0x1c39787890782 0x45c60e85330036 0x1c5c01c85630e36 0x1e00180010a3e) (w 0x1c3c08611009d 0xc28f8717003a 0x1c5c00e851f0086 0x147c00140078006)))) (q (q (q (w 0x26424f81128037 0x6439a4021803a 0x40178021006e 0x6c01e851d0e26) (w 0x1c17980030e2e 0x171c0e68c148033 0x20ec0bd8309071a 0xf43a183ff0e06)) (q (w 0x1a7c08788590746 0xa00dc01d049a 0x147c00d40378a3a 0x158c08487130042) (w 0x6438d8c4d006e 0x1c5c001800705e6 0x190c228801c8007 0x149438b83f50802))) (q (q (w 0x19438b40078e26 0x6e000809c8033 0x1c5c00d832f003d 0x7400388df04ba) (w 0x6e0018acf0052 0x1c5c00d82d10059 0xa400388df04ba 0x1d200dc003159e)) (q (w 0x7400388df04ba 0xbf200fc01b0052 0x30e41fb82970c72 0x1f401a843d1492) (w 0x2b3c00780010052 0x97400d82f3003e 0xc38b802911be 0x16470c401b800e))))) (q (q (q (q (w 0x8d200fc001003a 0xb600d80030002 0x22c002c0510009 0x7c016824d0caa) (w 0x7400380030e2e 0x245c39b80b0803f 0x1412d402d84ae 0x1c4c00e801f011a)) (q (w 0x62c1688014800b 0x72002c003000a 0xbcc38b8015867a 0x64001401f800a) (w 0xb2001c005003e 0x32c3c1870f0172 0x195434b87250a1a 0x7c001824d080a))) (q (q (w 0x6c00e80070e2e 0x1c4a001c00505e6 0xc00282f30042 0x32c0074003800e) (w 0x1417987170006 0x1606580888007 0xe00587170006 0x343a040078a56)) (q (w 0xcf465d81f903e6 0x93420086550c62 0x4093871309ba 0x147438b8007003a) (w 0x3600080ec8017 0x49c045805101fd 0x93432a80010a42 0x2c0018717001a)))) (q (q (q (w 0x49c3898007003a 0xbcc00a40078002 0x1c5c0008127000e 0xf62001c0030a42) (w 0x1438b40078c22 0x16543f640038006 0x44a002c73d0ffe 0x2e001801d0252)) (q (w 0x65c0f8809b0225 0x3600e81e503c6 0xa641b989f3012d 0x159c06d400f8002) (w 0x155c113845f0276 0x5627882ef09ea 0xe9426082a71459 0xc7434f86810ece))) (q (q (w 0x106c1ac894d0e3e 0xa400a80e9024a 0x428e85270196 0xc07b871b0232) (w 0xc0a0839a802b 0xea00cc0010056 0x149406581db0056 0x6e000851d0a4e)) (q (w 0x6c08c80150075 0x32c29285270a3a 0x149c01d40158006 0x32c01580190a3a) (w 0x1fd200cc0150002 0x1e39d87ed000e 0x1c6c08c80cb0d5d 0x1494003c0070006))))))) (q (q (q (q (q (w 0x5600e80150032 0x3a00cc52b0045 0x35ec175400f8052 0x54401883168037) (w 0x244008401b8036 0x337404080cf01c6 0x1c72008c001025e 0x60438c82751516)) (q (w 0x267c14481cd0292 0x2534395899514fa 0x1a8433a8609119e 0xed40e0869f0d4a) (w 0x167c00e87230022 0x147c392852b0932 0x64065800f123a 0x1aba007c71f026e))) (q (q (w 0x16d2008c71b0232 0x10d41ac86690542 0x172c2e2838d18c6 0x1ac431080e704d2) (w 0xc3409c848d001a 0x1fdc3ab87c10fe2 0x126406580290022 0x464000852b0a3e)) (q (w 0x144c303824d0df2 0x3c38d84030d86 0x7400180150e46 0x3c48e801a801f) (w 0x32c28f852b0232 0x24ea007c003002a 0x464168587133a 0x40148033005d)))) (q (q (q (w 0xf2c04983688033 0x1c7438686791082 0x3200dc2c70676 0x1cac387801b196e) (w 0x144c17583d50c0e 0x24741d0872301ee 0x32c24980110032 0x7400780010006)) (q (w 0x65c1a6400d802a 0x1f7c33c83590ae6 0x1c8c07b800d0f82 0x4400c891d003a) (w 0x32c00a800f0926 0x1caa006c0010006 0x5c2b585750bd2 0x32c48e84930e46))) (q (q (w 0x148400bc0010e4a 0x32c0088019001a 0x5400784930002 0x172006c003004a) (w 0x32c017871f129a 0x147c295800f8002 0x66000802e8023 0x17640108547146d)) (q (w 0x1fd40ff81de8037 0x65c23a873b105e 0x64034801b132e 0x32c07b800f022e) (w 0x7400185130c0e 0x400a800d0022 0x140cb8220801f 0x7428986070016))))) (q (q (q (w 0x1600a800d0022 0x1484002815f002d 0x40088493001e 0xc00a800d01ee) (w 0x9c158873a800b 0x93434f806d1262 0x4065851f0a56 0x3134001871b0232)) (q (w 0x14003800d000a 0x752002c01d001a 0xc07a805f032e 0x18e400980ce800f) (w 0xc07b8001019a 0x7428f818c8017 0x632006c0070006 0x1c001801d0a3a))) (q (q (w 0x386400c80ae801f 0x2be2008c001003a 0x34007801102aa 0xa4060400d80f6) (w 0x32c28f852b0016 0x4d2005c0030232 0x7431f828f008a 0x2c00180f70002)) (q (w 0x14000c007001a 0x4ca002c0030bf2 0x1c4c00080050196 0x4800301ee) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h75 h79 h80 h94 h95 h111 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2567665 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4157,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1406,(R Z2299 u61 61),Z3325⟩,⟨(R u79 (R u75 Z556 75) 79),Z1628,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3716⟩,⟨(R Z964 u81 81),Z1905,Z2762,Z3881⟩,⟨Z1189,(R Z2116 u97 97),(R Z2989 u50 50),Z4038⟩⟩,⟨⟨(R u1 Z211 1),Z1437,Z2332,Z3495⟩,⟨(R u79 Z648 79),Z1751,Z2610,Z3759⟩,⟨Z1027,(R u98 Z1950 98),(R u127 (R u119 Z2840 119) 127),(R (R Z3912 u8 8) u72 72)⟩,⟨Z1247,Z2170,Z3085,Z4061⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z1490,Z2361,Z3578⟩,⟨(R Z719 u80 80),(R u34 Z1800 34),Z2656,Z3801⟩,⟨Z1076,Z2017,(R Z2884 u55 55),Z3936⟩,⟨(R u18 Z1290 18),Z2230,Z3177,Z4105⟩⟩,⟨⟨(R u65 Z450 65),Z1512,(R u63 Z2385 63),Z3620⟩,⟨(R u82 Z910 82),Z1867,Z2719,Z3837⟩,⟨Z1132,Z2076,(R (R Z2938 u59 59) u61 61),Z3959⟩,⟨(R (R Z1364 u11 11) u59 59),Z2257,(R u63 Z3236 63),Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4162,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1413,Z2309,Z3335⟩,⟨Z565,Z1632,Z2499,Z3722⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R Z2778 u50 50),Z3885⟩,⟨(R Z1205 u8 8),(R u34 Z2131 34),Z2994,Z4044⟩⟩,⟨⟨(R u65 Z226 65),Z1441,Z2339,Z3517⟩,⟨(R u79 Z656 79),Z1764,(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨Z1039,(R Z1982 u55 55),(R u127 (R u119 Z2847 119) 127),(R (R Z3916 u8 8) u72 72)⟩,⟨(R Z1256 u17 17),(R (R Z2195 u11 11) u59 59),(R Z3092 u59 59),Z4067⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2368,Z3589⟩,⟨(R (R Z723 u80 80) u94 94),(R u34 Z1811 34),(R Z2671 u50 50),Z3813⟩,⟨(R u18 Z1087 18),(R Z2034 u8 8),(R u119 Z2891 119),Z3943⟩,⟨(R u18 Z1302 18),Z2235,(R Z3198 u61 61),Z4111⟩⟩,⟨⟨(R Z509 u66 66),Z1519,(R u63 Z2396 63),Z3639⟩,⟨Z924,(R Z1875 u33 33),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨(R Z1153 u55 55),(R Z2088 u33 33),Z2958,Z4019⟩,⟨(R u75 Z1370 75),Z2262,(R u63 Z3266 63),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4166,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1425,(R Z2324 u111 111),Z3384⟩,⟨Z624,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2525,Z3735⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2788,(R (R Z3900 u8 8) u72 72)⟩,⟨Z1223,(R u98 Z2148 98),Z3003,Z4049⟩⟩,⟨⟨(R u65 Z237 65),Z1452,Z2344,Z3543⟩,⟨(R u79 Z660 79),Z1777,(R u119 Z2632 119),Z3773⟩,⟨Z1051,(R u119 Z1990 119),(R u119 Z2855 119),Z3924⟩,⟨Z1268,(R u75 Z2211 75),Z3111,Z4073⟩⟩,⟨⟨(R u1 Z423 1),Z1502,Z2374,Z3596⟩,⟨Z790,(R u98 Z1828 98),Z2682,Z3826⟩,⟨(R u82 Z1103 82),Z2051,(R Z2911 u128 128),Z3949⟩,⟨(R u82 Z1323 82),Z2242,Z3220,Z4115⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u63 Z1562 63),Z2448,Z3661⟩,⟨Z936,Z1887,(R u119 Z2738 119),Z3860⟩,⟨(R u119 Z1162 119),Z2097,(R Z2962 u123 123),Z4025⟩,⟨Z1394,Z2268,(R u63 Z3270 63),Z4137⟩⟩⟩,⟨⟨⟨Z194,Z1430,(R (R Z2328 u111 111) u125 125),Z3488⟩,⟨Z638,(R u98 Z1736 98),Z2594,Z3741⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z2799,(R (R Z3906 u8 8) u72 72)⟩,⟨Z1236,(R u98 Z2158 98),(R Z3015 u114 114),Z4055⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z1469 u61 61),Z2356,Z3572⟩,⟨Z687,(R Z1794 u97 97),Z2652,Z3789⟩,⟨Z1063,Z2011,Z2878,Z3930⟩,⟨Z1280,Z2226,(R (R Z3120 u123 123) u128 128),Z4077⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1507,Z2378,Z3616⟩,⟨(R (R Z799 u8 8) u15 15),Z1852,(R Z2696 u114 114),Z3830⟩,⟨(R u82 Z1121 82),Z2064,Z2932,Z3955⟩,⟨Z1341,Z2253,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4121⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z1606,Z2459,Z3684⟩,⟨Z951,Z1898,Z2753,Z3873⟩,⟨Z1182,Z2109,Z2969,Z4032⟩,⟨Z1400,Z2275,(R u63 Z3274 63),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1407,(R Z2300 u61 61),Z3327⟩,⟨(R u79 (R u75 Z557 75) 79),Z1629,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3718⟩,⟨(R Z966 u81 81),(R u34 Z1906 34),Z2767,Z3882⟩,⟨Z1191,(R u34 Z2119 34),(R Z2990 u50 50),Z4039⟩⟩,⟨⟨(R u1 Z212 1),Z1438,Z2333,Z3496⟩,⟨Z650,Z1752,(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨Z1032,Z1958,(R u127 (R u119 Z2841 119) 127),(R (R Z3913 u8 8) u72 72)⟩,⟨Z1248,Z2171,Z3086,Z4062⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1494 u94 94) u95 95),Z2363,Z3579⟩,⟨(R (R Z720 u80 80) u94 94),(R u34 Z1801 34),Z2664,Z3803⟩,⟨(R u18 Z1077 18),Z2019,(R u119 Z2886 119),Z3937⟩,⟨(R u18 Z1293 18),Z2231,Z3194,Z4108⟩⟩,⟨⟨(R u65 Z452 65),Z1513,(R u63 Z2388 63),Z3632⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,(R (R Z2721 u55 55) u61 61),Z3840⟩,⟨Z1140,Z2077,Z2946,Z3960⟩,⟨(R (R Z1366 u11 11) u59 59),Z2258,(R u63 Z3246 63),Z4128⟩⟩⟩,⟨⟨⟨⟨Z88,Z4163,Z88,Z88⟩,Z1418,Z2311,Z3337⟩,⟨Z584,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3724⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R Z2779 u50 50),Z3886⟩,⟨Z1210,(R u34 Z2132 34),Z2995,Z4045⟩⟩,⟨⟨(R u65 Z231 65),Z1444,Z2341,Z3521⟩,⟨(R u79 Z657 79),Z1766,(R u119 Z2621 119),Z3764⟩,⟨Z1043,(R Z1983 u55 55),(R u127 (R u119 Z2849 119) 127),(R (R Z3917 u8 8) u72 72)⟩,⟨(R Z1259 u17 17),(R (R Z2196 u11 11) u59 59),(R Z3093 u59 59),Z4068⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1498 u94 94) u125 125),Z2369,Z3591⟩,⟨(R u79 (R u75 Z761 75) 79),(R u34 Z1813 34),(R Z2673 u50 50),Z3816⟩,⟨(R u18 Z1088 18),Z2039,Z2898,Z3944⟩,⟨(R u18 Z1303 18),Z2236,(R Z3199 u61 61),Z4112⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z1520,(R u63 Z2399 63),Z3641⟩,⟨Z926,(R Z1877 u33 33),(R u119 Z2727 119),Z3854⟩,⟨(R Z1154 u55 55),Z2091,(R (R Z2959 u123 123) u125 125),Z4022⟩,⟨(R u75 Z1375 75),Z2265,(R u63 Z3267 63),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4167,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1426,(R (R Z2325 u111 111) u125 125),Z3456⟩,⟨Z625,(R u34 Z1719 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3737⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z2789,(R (R Z3901 u8 8) u72 72)⟩,⟨Z1226,(R u98 Z2151 98),Z3004,Z4050⟩⟩,⟨⟨(R u65 Z238 65),Z1453,Z2345,Z3546⟩,⟨Z664,Z1780,(R u119 Z2633 119),Z3774⟩,⟨Z1052,(R u119 Z1994 119),Z2859,Z3925⟩,⟨Z1273,(R (R Z2217 u111 111) u123 123),Z3113,Z4074⟩⟩,⟨⟨(R u1 Z424 1),Z1503,Z2375,Z3613⟩,⟨Z793,(R u98 Z1836 98),Z2690,Z3827⟩,⟨(R u82 Z1109 82),Z2054,Z2912,Z3950⟩,⟨(R u82 Z1328 82),Z2247,(R (R Z3224 u125 125) u128 128),Z4118⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R u63 Z1566 63),Z2450,Z3665⟩,⟨Z937,Z1892,(R u119 Z2739 119),Z3861⟩,⟨(R u119 Z1165 119),Z2102,(R (R Z2964 u123 123) u125 125),Z4028⟩,⟨Z1395,Z2269,(R u63 Z3271 63),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1432,Z2329,Z3489⟩,⟨(R u79 Z645 79),(R u98 Z1739 98),Z2597,Z3745⟩,⟨(R u82 Z1011 82),(R u98 Z1944 98),(R Z2802 u114 114),(R (R Z3907 u8 8) u72 72)⟩,⟨Z1239,(R u98 Z2160 98),(R Z3016 u114 114),Z4056⟩⟩,⟨⟨Z300,(R Z1470 u61 61),Z2357,Z3574⟩,⟨Z694,(R Z1795 u97 97),Z2653,Z3794⟩,⟨Z1064,Z2013,(R Z2880 u55 55),Z3931⟩,⟨(R Z1282 u81 81),Z2227,(R Z3121 u123 123),Z4078⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1508,Z2379,Z3617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1854,(R Z2697 u114 114),Z3831⟩,⟨(R Z1126 u94 94),Z2065,(R (R Z2933 u59 59) u61 61),Z3956⟩,⟨Z1342,Z2254,(R (R Z3228 u94 94) u125 125),Z4122⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z1617,Z2460,Z3686⟩,⟨Z952,(R Z1900 u97 97),Z2755,Z3874⟩,⟨Z1184,(R Z2112 u97 97),Z2972,Z4033⟩,⟨Z1401,Z2276,Z3317,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1411,(R Z2302 u61 61),Z3328⟩,⟨(R u75 Z558 75),Z1630,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3719⟩,⟨Z970,(R u34 Z1910 34),Z2768,Z3883⟩,⟨Z1197,(R u34 Z2122 34),(R Z2991 u50 50),Z4040⟩⟩,⟨⟨(R u65 Z221 65),Z1439,Z2335,Z3498⟩,⟨Z651,Z1754,(R (R Z2616 u55 55) u59 59),Z3761⟩,⟨Z1037,Z1971,(R u127 (R u119 Z2843 119) 127),(R (R Z3914 u8 8) u72 72)⟩,⟨Z1251,(R Z2191 u59 59),Z3087,Z4063⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2365,Z3582⟩,⟨(R (R Z721 u80 80) u94 94),(R u34 Z1802 34),Z2665,Z3806⟩,⟨(R u18 Z1081 18),Z2025,(R u119 Z2888 119),Z3938⟩,⟨(R u18 Z1297 18),Z2232,Z3195,Z4109⟩⟩,⟨⟨Z486,Z1515,(R u63 Z2390 63),Z3633⟩,⟨Z917,Z1872,(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨Z1141,Z2080,Z2947,Z4017⟩,⟨(R (R Z1367 u11 11) u59 59),Z2259,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4164,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1421,Z2320,Z3339⟩,⟨(R u75 Z594 75),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3726⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),Z2781,(R (R Z3895 u8 8) u72 72)⟩,⟨Z1213,(R u34 Z2134 34),Z2997,Z4046⟩⟩,⟨⟨(R u65 Z232 65),Z1446,Z2342,Z3536⟩,⟨(R u79 Z658 79),(R Z1768 u33 33),Z2623,Z3765⟩,⟨(R Z1046 u17 17),(R Z1984 u55 55),(R u127 (R u119 Z2850 119) 127),Z3918⟩,⟨Z1262,(R u75 Z2200 75),(R Z3094 u59 59),Z4069⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1499 u95 95) u125 125),Z2370,Z3594⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1826 98),Z2678,Z3817⟩,⟨(R u18 Z1089 18),Z2042,Z2901,Z3945⟩,⟨(R u18 Z1306 18),Z2240,(R Z3200 u61 61),Z4113⟩⟩,⟨⟨(R u75 Z541 75),(R u63 Z1557 63),Z2435,Z3644⟩,⟨Z934,Z1880,(R u119 Z2730 119),Z3858⟩,⟨(R Z1155 u55 55),Z2093,(R (R Z2960 u123 123) u125 125),Z4023⟩,⟨(R u75 Z1381 75),Z2266,(R u63 Z3268 63),Z4135⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1427,(R (R Z2326 u111 111) u125 125),Z3469⟩,⟨Z628,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3738⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z2793,(R (R Z3902 u8 8) u72 72)⟩,⟨(R Z1231 u72 72),(R u98 Z2154 98),Z3010,Z4053⟩⟩,⟨⟨(R u65 Z239 65),Z1455,Z2349,Z3553⟩,⟨Z669,Z1782,(R Z2644 u123 123),Z3784⟩,⟨Z1057,(R u119 Z2000 119),Z2872,Z3928⟩,⟨Z1274,Z2223,(R (R Z3118 u123 123) u128 128),Z4075⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1504,Z2376,Z3614⟩,⟨Z796,(R u98 Z1837 98),Z2691,Z3828⟩,⟨(R u82 Z1114 82),(R Z2060 u72 72),Z2921,Z3951⟩,⟨(R u82 Z1329 82),Z2250,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4119⟩⟩,⟨⟨(R u75 Z547 75),(R u63 Z1568 63),Z2456,Z3680⟩,⟨(R Z940 u17 17),Z1893,(R u119 Z2742 119),Z3866⟩,⟨(R u119 Z1171 119),Z2103,Z2965,Z4029⟩,⟨Z1398,Z2271,(R u63 Z3272 63),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1433,Z2330,Z3491⟩,⟨(R u79 Z646 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2598,Z3756⟩,⟨Z1023,(R u98 Z1948 98),(R u127 (R u119 Z2834 119) 127),(R (R Z3908 u8 8) u72 72)⟩,⟨Z1242,(R u98 Z2161 98),(R Z3017 u114 114),Z4059⟩⟩,⟨⟨Z316,(R Z1471 u61 61),Z2358,Z3575⟩,⟨Z695,(R Z1796 u97 97),Z2654,Z3799⟩,⟨Z1069,Z2014,(R Z2881 u55 55),Z3934⟩,⟨(R Z1285 u81 81),Z2228,(R (R Z3122 u123 123) u128 128),Z4103⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1509,Z2380,Z3618⟩,⟨(R u82 Z906 82),Z1855,Z2700,Z3833⟩,⟨Z1129,Z2070,(R (R Z2934 u59 59) u61 61),Z3957⟩,⟨Z1343,Z2255,(R (R Z3229 u94 94) u128 128),Z4123⟩⟩,⟨⟨(R u75 Z554 75),Z1618,Z2472,Z3690⟩,⟨Z960,(R Z1901 u97 97),Z2756,Z3875⟩,⟨Z1186,(R Z2114 u97 97),Z2977,Z4034⟩,⟨Z1403,Z2294,Z3318,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4161,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1412,Z2307,Z3333⟩,⟨(R u75 Z562 75),Z1631,Z2488,Z3721⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R Z2776 u50 50),Z3884⟩,⟨Z1200,(R u34 Z2125 34),Z2992,Z4041⟩⟩,⟨⟨(R u65 Z225 65),Z1440,Z2337,Z3506⟩,⟨Z652,Z1763,(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨Z1038,(R Z1979 u55 55),(R u127 (R u119 Z2846 119) 127),(R (R Z3915 u8 8) u72 72)⟩,⟨Z1254,(R (R Z2193 u11 11) u59 59),Z3091,Z4064⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2367,Z3587⟩,⟨(R Z722 u94 94),(R u34 Z1810 34),(R Z2670 u50 50),Z3810⟩,⟨(R u18 Z1083 18),Z2028,(R u119 Z2889 119),Z3939⟩,⟨(R u18 Z1299 18),Z2233,Z3196,Z4110⟩⟩,⟨⟨Z491,Z1516,(R u63 Z2394 63),Z3635⟩,⟨Z922,(R Z1874 u33 33),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨(R Z1151 u55 55),Z2083,Z2948,Z4018⟩,⟨Z1369,Z2261,(R u63 Z3265 63),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4165,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1424,(R (R Z2323 u111 111) u125 125),Z3341⟩,⟨Z618,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3733⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z2787,(R (R Z3896 u8 8) u72 72)⟩,⟨Z1217,(R u98 Z2145 98),Z2998,Z4048⟩⟩,⟨⟨(R u65 Z233 65),Z1447,Z2343,Z3540⟩,⟨(R u79 Z659 79),(R Z1769 u33 33),(R u119 Z2626 119),Z3771⟩,⟨(R Z1048 u17 17),(R u119 Z1987 119),(R u127 (R u119 Z2852 119) 127),Z3923⟩,⟨Z1265,(R u75 Z2205 75),(R Z3096 u59 59),Z4070⟩⟩,⟨⟨Z406,Z1501,Z2371,Z3595⟩,⟨Z789,(R u98 Z1827 98),Z2681,Z3823⟩,⟨(R u18 Z1094 18),Z2045,Z2904,Z3946⟩,⟨(R u82 Z1316 82),Z2241,(R Z3201 u61 61),Z4114⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R u63 Z1560 63),Z2446,Z3651⟩,⟨Z935,Z1886,Z2733,Z3859⟩,⟨(R u119 Z1159 119),Z2096,(R (R Z2961 u123 123) u125 125),Z4024⟩,⟨(R (R Z1389 u95 95) u123 123),Z2267,(R u63 Z3269 63),Z4136⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1429,(R Z2327 u125 125),Z3471⟩,⟨Z637,(R u98 Z1735 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),Z2794,(R (R Z3903 u8 8) u72 72)⟩,⟨Z1235,(R u98 Z2157 98),(R Z3013 u114 114),Z4054⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1464,Z2354,Z3561⟩,⟨Z671,Z1789,Z2647,Z3787⟩,⟨Z1058,(R Z2006 u111 111),Z2875,Z3929⟩,⟨Z1277,Z2224,(R (R Z3119 u123 123) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z437 65),Z1506,Z2377,Z3615⟩,⟨(R (R Z798 u8 8) u15 15),(R u98 Z1839 98),Z2693,Z3829⟩,⟨(R u82 Z1115 82),(R Z2063 u72 72),Z2922,Z3952⟩,⟨(R u82 Z1334 82),Z2252,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4120⟩⟩,⟨⟨(R u75 Z548 75),(R u63 Z1571 63),Z2458,Z3683⟩,⟨(R Z941 u17 17),Z1894,(R Z2751 u125 125),Z3868⟩,⟨(R Z1176 u95 95),Z2106,Z2966,Z4031⟩,⟨Z1399,Z2273,(R u63 Z3273 63),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1436,Z2331,Z3493⟩,⟨(R u79 Z647 79),Z1746,Z2604,Z3758⟩,⟨Z1025,(R u98 Z1949 98),(R u127 (R u119 Z2837 119) 127),(R (R Z3909 u8 8) u72 72)⟩,⟨Z1245,(R u98 Z2163 98),Z3071,Z4060⟩⟩,⟨⟨Z319,(R Z1473 u61 61),Z2359,Z3577⟩,⟨(R (R Z718 u80 80) u94 94),Z1799,Z2655,Z3800⟩,⟨(R Z1072 u81 81),Z2016,(R Z2883 u55 55),Z3935⟩,⟨(R Z1286 u81 81),Z2229,(R Z3123 u128 128),Z4104⟩⟩,⟨⟨(R u65 Z449 65),Z1510,Z2381,Z3619⟩,⟨(R u82 Z907 82),Z1866,Z2710,Z3835⟩,⟨Z1130,Z2074,(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨(R Z1363 u59 59),Z2256,(R u63 Z3235 63),Z4124⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z1623,(R (R Z2482 u111 111) u128 128),Z3697⟩,⟨Z963,(R Z1903 u97 97),Z2757,Z3880⟩,⟨Z1187,(R Z2115 u97 97),Z2978,Z4035⟩,⟨Z1404,(R Z2297 u61 61),Z3319,Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
